/-
The tower of groups of the free model with protected handles.
-/
import Canon.Lemmas.StableMappingClass.Boundaries.Groups
import Canon.Lemmas.StableMappingClass.Tower.SuffixStabiliser

/-!
# The tower of groups

With `p` protected handles the group of stage `N` is, in the free group of genus
`⌈(2 p + N) / 2⌉`, the subgroup of the stabiliser of the surface word and of the protected
`a i` that fixes the loops of the standard chain from `2 p + N` on: all of the protected
stabiliser for even `N`, the stabiliser in it of the last `a` for odd `N`.  The inclusions add
handles at the end; their images are the subgroups fixing a suffix of the chain.

## Main definitions

* `StableMappingClass.Tower.stageGroup p N`, `StableMappingClass.Tower.stageIncl`.

## Main results

* `StableMappingClass.Tower.exists_stageIncl_eq`: the image of an inclusion.
-/

open Surface Surface.Johnson
open StableMappingClass.Handles
open StableMappingClass.Boundaries (protectedStabilizer mem_protectedStabilizer)

noncomputable section

namespace StableMappingClass.Tower

variable {p : ℕ}

/-- The automorphisms in the protected stabiliser that fix the chain from `m` on. -/
def suffixStabilizer (g p m : ℕ) : Subgroup (MulAut (FreeGroup (Fin g ⊕ Fin g))) :=
  protectedStabilizer g p ⊓ ⨅ i : {i : Fin (2 * g) // m ≤ i.1},
    MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (chainLoop g i.1)

/-- The conditions defining the suffix stabiliser. -/
theorem mem_suffixStabilizer {g m : ℕ} {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))} :
    θ ∈ suffixStabilizer g p m ↔ θ ∈ protectedStabilizer g p ∧
      ∀ i : Fin (2 * g), m ≤ i.1 → θ (chainLoop g i) = chainLoop g i := by
  simp [suffixStabilizer, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, MulAut.smul_def]

/-- The genus of the stage `N` with `p` protected handles. -/
def stageGenus (p N : ℕ) : ℕ := (2 * p + N + 1) / 2

/-- The genus grows with the stage. -/
theorem stageGenus_mono (p : ℕ) {a b : ℕ} (h : a ≤ b) : stageGenus p a ≤ stageGenus p b :=
  Nat.div_le_div_right (by omega)

/-- The group of the stage `N` with `p` protected handles. -/
abbrev stageGroup (p N : ℕ) : Type :=
  suffixStabilizer (stageGenus p N) p (2 * p + N)

/-- An extension lands in the larger stage. -/
theorem ext_mem_stage {a b : ℕ} (hab : a ≤ b)
    {α : MulAut (FreeGroup (Fin (stageGenus p a) ⊕ Fin (stageGenus p a)))}
    (hα : α ∈ suffixStabilizer (stageGenus p a) p (2 * p + a)) :
    ext (Fin.castLEOrderEmb (stageGenus_mono p hab)) α ∈
      suffixStabilizer (stageGenus p b) p (2 * p + a) := by
  obtain ⟨hp, hc⟩ := mem_suffixStabilizer.1 hα
  obtain ⟨hw, hA⟩ := mem_protectedStabilizer.1 hp
  have hle := stageGenus_mono p hab
  refine mem_suffixStabilizer.2 ⟨mem_protectedStabilizer.2
    ⟨ext_mem_wordStabilizer _ hw, fun i hi => ?_⟩, fun i hi => ?_⟩
  · have hi' : i.1 < stageGenus p a := by simp only [stageGenus]; omega
    have e : genA i = Handles.incl (Fin.castLEOrderEmb hle)
        (genA (⟨i, hi'⟩ : Fin (stageGenus p a))) := by
      rw [incl_castLE_of]; rfl
    rw [e, ext_incl, hA ⟨i, hi'⟩ hi]
  · rcases Nat.lt_or_ge i.1 (2 * stageGenus p a) with h | h
    · rw [(ext_chainLoop hle α i).1 h, hc ⟨i, h⟩ hi, chainLoop_castLE hle ⟨i, h⟩]
    · exact (ext_chainLoop hle α i).2 h

/-- An extension lands in the stage of its target. -/
theorem ext_mem_stageGroup {a b : ℕ} (hab : a ≤ b) (α : stageGroup p a) :
    ext (Fin.castLEOrderEmb (stageGenus_mono p hab)) α.1 ∈
      suffixStabilizer (stageGenus p b) p (2 * p + b) :=
  mem_suffixStabilizer.2 ⟨(mem_suffixStabilizer.1 (ext_mem_stage hab α.2)).1,
    fun i hi => (mem_suffixStabilizer.1 (ext_mem_stage hab α.2)).2 i (by omega)⟩

/-- The extension along all handles is the identity. -/
theorem ext_castLE_refl {g : ℕ} (θ : MulAut (FreeGroup (Fin g ⊕ Fin g))) :
    Handles.ext (Fin.castLEOrderEmb le_rfl) θ = θ := by
  refine (Handles.eq_ext _ (fun y => ?_) fun x hx => (hx ⟨Sum.elim id id x, rfl⟩).elim).symm
  have hid : Handles.incl (Fin.castLEOrderEmb (le_refl g)) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun y => by rw [incl_castLE_of]; rcases y with i | i <;> rfl
  rw [← Handles.incl_of, hid]
  rfl

/-- The inclusion of a stage in a later one. -/
def stageIncl (p : ℕ) {a b : ℕ} (hab : a ≤ b) : stageGroup p a →* stageGroup p b :=
  ((ext (Fin.castLEOrderEmb (stageGenus_mono p hab))).comp
    (suffixStabilizer (stageGenus p a) p (2 * p + a)).subtype).codRestrict _
    (ext_mem_stageGroup hab)

/-- The inclusion, as automorphisms. -/
theorem coe_stageIncl {a b : ℕ} (hab : a ≤ b) (α : stageGroup p a) :
    (stageIncl p hab α).1 = ext (Fin.castLEOrderEmb (stageGenus_mono p hab)) α.1 := rfl

/-- The inclusions compose. -/
theorem stageIncl_trans {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (stageIncl p hbc).comp (stageIncl p hab) = stageIncl p (hab.trans hbc) := by
  refine MonoidHom.ext fun α => Subtype.ext ?_
  rw [MonoidHom.comp_apply, coe_stageIncl, coe_stageIncl, coe_stageIncl, ext_ext]
  rfl

/-- The inclusions are injective. -/
theorem stageIncl_injective {a b : ℕ} (hab : a ≤ b) : Function.Injective (stageIncl p hab) := by
  intro α β h
  refine Subtype.ext (MulEquiv.ext fun w =>
    incl_castLE_injective (stageGenus_mono p hab) ?_)
  rw [← ext_incl, ← ext_incl, ← coe_stageIncl hab α, ← coe_stageIncl hab β, h]

/-- **The image of an inclusion.** An element of stage `b` fixing the chain from `2 p + a` on
comes from stage `a`. -/
theorem exists_stageIncl_eq {a b : ℕ} (hab : a ≤ b) {θ : stageGroup p b}
    (hθ : ∀ i : Fin (2 * stageGenus p b), 2 * p + a ≤ i.1 →
      θ.1 (chainLoop _ i) = chainLoop _ i) :
    θ ∈ (stageIncl p hab).range := by
  obtain ⟨hp, -⟩ := mem_suffixStabilizer.1 θ.2
  obtain ⟨hw, hA⟩ := mem_protectedStabilizer.1 hp
  have hle := stageGenus_mono p hab
  obtain ⟨α, hα, he⟩ := exists_eq_ext_castLE hle hw
    (fixes_of_fixes_chainLoop fun i hi => hθ i (by simp only [stageGenus] at hi; omega))
  have hinj := incl_castLE_injective hle
  have hmem : α ∈ suffixStabilizer (stageGenus p a) p (2 * p + a) := by
    refine mem_suffixStabilizer.2 ⟨mem_protectedStabilizer.2 ⟨hα, fun i hi => hinj ?_⟩,
      fun i hi => hinj (mul_right_cancel (b := chainTail (stageGenus p b) (stageGenus p a)) ?_)⟩
    · rw [← ext_incl, he, incl_castLE_of]
      exact hA (Fin.castLE hle i) hi
    · rw [← (ext_chainLoop hle α ⟨i, by omega⟩).1 i.2, he, hθ _ hi, chainLoop_castLE hle i]
  exact ⟨⟨α, hmem⟩, Subtype.ext he⟩

end StableMappingClass.Tower
