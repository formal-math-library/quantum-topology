/-
The states of powers of the strand 1⁺ are the words of letters.
-/
import Canon.Lemmas.WebCategory.CKM.ModelCrossing
import Canon.Lemmas.WebCategory.CKM.ModelDescent
import Canon.Lemmas.WebCategory.CKM.Strands

/-!
# The operators of webs between powers of `1⁺` on words

* `Skein.CKM.exists_wordState`: every state of a power of `1⁺` is a word.
* `Skein.CKM.strandsOp`: the operator of a web between powers of `1⁺` on words of letters.
* `Skein.CKM.strandsOp_eq_zero_iff`: it vanishes when the operator of a combination kills all
  states.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [Field K] (v : Kˣ) (hn : 1 < n)

/-- A state of strands labelled one is the state of a word. -/
theorem exists_wordState {a : ℕ} {s : List (Finset (Fin n))}
    (hs : s ∈ (model n v).states (ones hn a)) : ∃ f : Fin a → Fin n, wordState f = s := by
  have hl : s.length = a := ((model n v).length_eq hs).trans (List.length_replicate ..)
  have h1 : ∀ T ∈ s, T.card = 1 := by
    intro T hT
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
    have h := (List.forall₂_iff_get.1 hs).2 i (by simpa [hl] using hi) hi
    simp only [List.get_eq_getElem, List.getElem_replicate] at h
    exact h
  choose c hc using fun T (hT : T ∈ s) => Finset.card_eq_one.1 (h1 T hT)
  refine ⟨fun i => c s[i.1] (List.getElem_mem (by omega)), ?_⟩
  refine List.ext_getElem (by simp [wordState, hl]) fun i h₁ h₂ => ?_
  simp only [wordState, List.getElem_ofFn]
  exact (hc _ _).symm

/-- Words as combinations of states of strands labelled one. -/
noncomputable def wordEmbedding (a : ℕ) :
    ((Fin a → Fin n) →₀ K) →ₗ[K] Finsupp.supported K K ((model n v).states (ones hn a)) :=
  (wordStates K).codRestrict _ fun w => by
    refine (Finsupp.mem_supported K _).2 fun s hs => ?_
    classical
    have h := Finsupp.mapDomain_support hs
    simp only [Finset.mem_image] at h
    obtain ⟨f, -, rfl⟩ := h
    exact wordState_mem v hn f

variable (hq : ∀ j : ℕ, IsSMulRegular K (qInt v ((j : ℤ) + 1)))

/-- The operator of a web between powers of `1⁺` on words. -/
noncomputable def strandsOp (a b : ℕ) :
    (strands v hn).Hom a b →ₗ[K] ((Fin a → Fin n) →₀ K) →ₗ[K] (List (Finset (Fin n)) →₀ K) :=
  (LinearMap.lcomp K _ (wordEmbedding v hn a)).comp
    (modelHom v hq (X := ⟨ones hn a⟩) (Y := ⟨ones hn b⟩))

variable {v hn hq}

/-- The operator of a web given by a combination of diagrams. -/
theorem strandsOp_webMor {a b : ℕ} {m : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn b)) (w : (Fin a → Fin n) →₀ K) :
    strandsOp v hn hq a b (webMor v hn m h) w = modelOp v m (wordStates K w) :=
  rfl

/-- The operator on words vanishes exactly when the states are killed. -/
theorem strandsOp_eq_zero_iff {a b : ℕ} {m : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn b)) :
    strandsOp v hn hq a b (webMor v hn m h) = 0 ↔
      ∀ s ∈ (model n v).states (ones hn a), modelOp v m (Finsupp.single s 1) = 0 := by
  constructor
  · intro h0 s hs
    obtain ⟨f, rfl⟩ := exists_wordState v hn hs
    have h1 := LinearMap.congr_fun h0 (HeckeAlgebraB.TensorRep.bas f)
    rwa [strandsOp_webMor, wordStates_bas] at h1
  · intro h0
    refine HeckeAlgebraB.TensorRep.hom_ext_bas fun f => ?_
    rw [strandsOp_webMor, wordStates_bas, LinearMap.zero_apply]
    exact h0 _ (wordState_mem v hn f)

/-- Operators that vanish stay zero with strands on the left. -/
theorem strandsOp_tens_eq_zero {a b a' b' : ℕ} (g : (strands v hn).Hom a b)
    (f : (strands v hn).Hom a' b') (hf : strandsOp v hn hq a' b' f = 0) :
    strandsOp v hn hq _ _ ((strands v hn).tens g f) = 0 := by
  obtain ⟨mg, hg, rfl⟩ := Hom₂.exists_mk g
  obtain ⟨mf, hf', rfl⟩ := Hom₂.exists_mk f
  change strandsOp v hn hq _ _ ((strands v hn).tens (webMor v hn mg hg) (webMor v hn mf hf')) = 0
  rw [tens_webMor, strandsOp_eq_zero_iff]
  intro s hs
  have h0 := (strandsOp_eq_zero_iff hf').1 hf
  rw [ones_add] at hs
  obtain ⟨pre, post, rfl, hpre, hpost⟩ := forall₂_append_left hs
  rw [modelOp_mul]
  have e : Finsupp.single (pre ++ post) (1 : K) = embed K [] post (Finsupp.single pre 1) := by
    simp
  rw [e, modelOp_whisk v (l := []) (r := ones hn a') mg rfl ((model n v).length_eq hpost)]
  refine map_eq_zero_of_forall_single
    ((modelOp v (PresentedBicategory.whisk K (ones hn b) [] mf)).comp (embed K [] post))
    (fun t ht => ?_) ((model n v).stateOp_mem hg (Finsupp.single_mem_supported K 1 hpre))
  rw [LinearMap.comp_apply, embed_single,
    show [] ++ t ++ post = t ++ post ++ ([] : List (Finset (Fin n))) by simp, ← embed_single,
    modelOp_whisk v (l := ones hn b) (r := []) mf ((model n v).length_eq ht) rfl,
    h0 post hpost, map_zero]

end Skein.CKM
