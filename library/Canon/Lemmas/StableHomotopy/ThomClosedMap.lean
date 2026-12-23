/-
Closed maps of Thom spaces over orbit spaces of compact groups.
-/
import Canon.AlgebraicTopology.StableHomotopy.SphereFamily
import Canon.Lemmas.StableHomotopy.StabInjective
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Thom spaces of compact groups

For a compact group acting continuously, the quotient map onto the Thom space is closed.  Hence
the Thom space is T1 over a Hausdorff space, and the stabilisation map over a closed embedding is
a closed map, a closed embedding when it is injective.
-/

open Matrix Set Topology

namespace StiefelThom

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  {n m : ℕ} {P : Type} [TopologicalSpace P] [MulAction Γ P]
  {ρ : Γ →* orthogonalGroup (Fin m) ℝ} {c : Bool} {q : ℕ}

omit [TopologicalSpace Γ] [CompactSpace Γ] [MulAction Γ P] [Group Γ] in
/-- The collapsed points form a closed set. -/
theorem isClosed_isCollapsed : IsClosed {a : Disc P c q n m ⊕ Unit | IsCollapsed a} := by
  refine isClosed_sum_iff.2 ⟨isClosed_eq ?_ continuous_const, isClosed_discrete _⟩
  have hv : Continuous fun x : Disc P c q n m => x.1.2.2 :=
    (continuous_snd.comp continuous_snd).comp continuous_subtype_val
  exact hv.dotProduct hv

/-- The quotient map onto the Thom space of a compact group is closed. -/
theorem Space.isClosedMap_mk (hρ : Continuous ρ) (hP : Continuous fun p : Γ × P => p.1 • p.2) :
    IsClosedMap (Quotient.mk _ : Disc P c q n m ⊕ Unit → Space ρ P c n q) := by
  intro A hA
  have : ContinuousSMul Γ P := ⟨hP⟩
  refine isQuotientMap_quotient_mk'.isClosed_preimage.1 ?_
  have hsat : IsClosed {b : Disc P c q n m ⊕ Unit |
      ∃ γ : Γ, Sum.map (Disc.smul ρ γ) id b ∈ A} := by
    refine isClosed_sum_iff.2 ⟨?_, isClosed_discrete _⟩
    have h : IsClosed {p : Γ × Disc P c q n m | Sum.inl (Disc.smul ρ p.1 p.2) ∈ A} :=
      hA.preimage (continuous_inl.comp (Disc.continuous_smul (P := P) ρ
        (continuous_subtype_val.comp hρ)))
    convert isClosedMap_snd_of_compactSpace _ h using 1
    ext x
    exact ⟨fun ⟨γ, h⟩ => ⟨(γ, x), h, rfl⟩, fun ⟨⟨γ, y⟩, h, e⟩ => ⟨γ, by subst e; exact h⟩⟩
  by_cases hmeet : ∃ a ∈ A, IsCollapsed a
  · obtain ⟨a₀, ha₀, hc₀⟩ := hmeet
    convert hsat.union isClosed_isCollapsed using 1
    ext b
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, e⟩
      rcases Quotient.exact e.symm with h | ⟨γ, h⟩
      · exact Or.inr h.1
      · exact Or.inl ⟨γ, by rw [h]; exact ha⟩
    · rintro (⟨γ, h⟩ | h)
      · exact ⟨_, h, (Quotient.sound (Or.inr ⟨γ, rfl⟩)).symm⟩
      · exact ⟨a₀, ha₀, Quotient.sound (Or.inl ⟨hc₀, h⟩)⟩
  · convert hsat using 1
    ext b
    refine ⟨?_, fun ⟨γ, h⟩ => ⟨_, h, (Quotient.sound (Or.inr ⟨γ, rfl⟩)).symm⟩⟩
    rintro ⟨a, ha, e⟩
    rcases Quotient.exact e.symm with h | ⟨γ, h⟩
    · exact absurd ⟨a, ha, h.2⟩ hmeet
    · exact ⟨γ, by rw [h]; exact ha⟩

/-- The Thom space of a compact group over a Hausdorff space is T1. -/
theorem Space.t1Space [T2Space P] (hρ : Continuous ρ)
    (hP : Continuous fun p : Γ × P => p.1 • p.2) : T1Space (Space ρ P c n q) := by
  have : T1Space (Disc P c q n m) :=
    inferInstanceAs (T1Space {x : P × Matrix (Fin q ⊕ Fin n) (Fin m) ℝ × (Fin q ⊕ Fin n → ℝ) //
      _})
  refine ⟨fun z => ?_⟩
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective z
  have ha : IsClosed ({a} : Set (Disc P c q n m ⊕ Unit)) := by
    rcases a with x | u
    · simpa using IsClosedEmbedding.inl.isClosedMap _ (isClosed_singleton (x := x))
    · simpa using IsClosedEmbedding.inr.isClosedMap _ (isClosed_singleton (x := u))
  have h := Space.isClosedMap_mk (ρ := ρ) hρ hP _ ha
  rw [image_singleton] at h
  exact h

section Stab

variable {Γ' : Type} [Group Γ'] [TopologicalSpace Γ'] [CompactSpace Γ']
  {P' : Type} [TopologicalSpace P'] [MulAction Γ' P']

omit [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [MulAction Γ P]
  [Group Γ'] [TopologicalSpace Γ'] [CompactSpace Γ'] [MulAction Γ' P'] in
/-- The stabilisation of disc bundles over a closed embedding is a closed embedding. -/
theorem Disc.isClosedEmbedding_stab {f : P → P'} (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (Disc.stab f : Disc P c q n n → Disc P' c q (n + 1) (n + 1)) := by
  have hF : IsClosedEmbedding
      (consFrame : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ →
        Matrix (Fin q ⊕ Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    Function.LeftInverse.isClosedEmbedding
      (f := fun B => Matrix.of fun i j => B (Sum.map id Fin.succ i) j.succ)
      (fun A => by ext i j; rcases i with i | i <;> simp)
      (continuous_pi fun i => continuous_pi fun j => (continuous_apply j.succ).comp
        (continuous_apply (A := fun _ => Fin (n + 1) → ℝ) _)) continuous_consFrame
  have hv : IsClosedEmbedding fun v : Fin q ⊕ Fin n → ℝ => cons v (0 : ℝ) :=
    Function.LeftInverse.isClosedEmbedding (f := fun w i => w (Sum.map id Fin.succ i))
      (fun v => by ext i; rcases i with i | i <;> simp)
      (continuous_pi fun i => continuous_apply _)
      (continuous_cons continuous_id continuous_const)
  have hd : ∀ {R : Type} [TopologicalSpace R] {a b k : ℕ}, IsClosedEmbedding
      (Subtype.val : Disc R c a b k → R × Matrix (Fin a ⊕ Fin b) (Fin k) ℝ × _) := by
    intro R _ a b k
    refine IsClosed.isClosedEmbedding_subtypeVal ?_
    have hA : Continuous fun x : R × Matrix (Fin a ⊕ Fin b) (Fin k) ℝ × (Fin a ⊕ Fin b → ℝ) =>
      x.2.1 := continuous_fst.comp continuous_snd
    have hw : Continuous fun x : R × Matrix (Fin a ⊕ Fin b) (Fin k) ℝ × (Fin a ⊕ Fin b → ℝ) =>
      x.2.2 := continuous_snd.comp continuous_snd
    refine (isClosed_eq (hA.matrix_transpose.matrix_mul hA) continuous_const).inter ?_
    refine IsClosed.inter ?_ (isClosed_le (hw.dotProduct hw) continuous_const)
    exact isClosed_imp isOpen_const
      (isClosed_eq (hA.matrix_transpose.matrix_mulVec hw) continuous_const)
  exact (IsClosedEmbedding.of_comp_iff hd).1
    ((hf.prodMap (hF.prodMap hv)).comp hd)

omit [TopologicalSpace Γ] [CompactSpace Γ] in
/-- The stabilisation map of Thom spaces over a closed embedding is a closed embedding when it is
injective and the target group is compact. -/
theorem Space.isClosedEmbedding_stab {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ)) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hfc : IsClosedEmbedding f) (hρc : Continuous ρ')
    (hP : Continuous fun p : Γ' × P' => p.1 • p.2)
    (hinj : Function.Injective (Space.stab hρ hf : Space ρ P c n q → Space ρ' P' c (n + 1) q)) :
    IsClosedEmbedding (Space.stab hρ hf : Space ρ P c n q → Space ρ' P' c (n + 1) q) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (Space.continuous_stab hρ hf hfc.continuous) hinj fun C hC => ?_
  have hs : IsClosedMap (Sum.map (Disc.stab f) id :
      Disc P c q n n ⊕ Unit → Disc P' c q (n + 1) (n + 1) ⊕ Unit) :=
    (Disc.isClosedEmbedding_stab hfc).isClosedMap.sumMap IsClosedMap.id
  have := Space.isClosedMap_mk (ρ := ρ') hρc hP _
    (hs _ (hC.preimage (continuous_quotient_mk' (s := setoid ρ P c n q))))
  rw [image_image] at this
  have e : (Space.stab hρ hf : Space ρ P c n q → Space ρ' P' c (n + 1) q) '' C =
      (fun a => Quotient.mk _ (Sum.map (Disc.stab f) id a)) ''
        (Quotient.mk (setoid ρ P c n q) ⁻¹' C) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective x
      exact ⟨a, hx, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ha, rfl⟩
  rw [e]
  exact this

end Stab

end StiefelThom
