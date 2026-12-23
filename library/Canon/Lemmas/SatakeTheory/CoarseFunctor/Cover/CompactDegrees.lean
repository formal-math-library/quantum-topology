import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Compact objects are bounded above

Let the coconnective objects of a t-structure be closed under countable coproducts, and let objects
that lie in arbitrarily large degrees be zero.  Then there are only zero maps from a compact object
to the objects of large degree: the colimit of its truncations to large degrees is zero, so the
object dies in one of them.

## Main results

* `SatakeTheory.CoarseFunctor.exists_forall_isGE_hom_eq_zero`
-/

universe w v u

open CategoryTheory Category Limits Pretriangulated Triangulated Triangulated.CompactThick

namespace SatakeTheory.CoarseFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

section Shift

variable (W : ℕ → C) (s : ∀ n, W n ⟶ W (n + 1))

/-- One minus the shift of a sequence is bijective on the maps from an object to the coproduct if
there are only zero maps from the object to the coproducts of the late members. -/
theorem bijective_comp_telescopeMap_of_late {x : C} {m : ℕ}
    (hx : ∀ f : x ⟶ ∐ fun n : ULift.{w} ℕ => W (n.down + m), f = 0) :
    Function.Bijective fun f : x ⟶ ∐ fun n : ULift.{w} ℕ => W n.down =>
      f ≫ telescopeMap.{w} W s := by
  let T : ULift.{w} ℕ → C := fun n => W n.down
  let S : End (∐ T) := Sigma.desc fun n => s n.down ≫ Sigma.ι T ⟨n.down + 1⟩
  have hS : telescopeMap.{w} W s = 𝟙 _ - S := Sigma.hom_ext _ _ fun ⟨n⟩ => by
    rw [telescopeMap, Preadditive.comp_sub, comp_id, Sigma.ι_desc, Sigma.ι_desc]
  have hfac (j : ℕ) : ∃ σ : ∐ T ⟶ ∐ fun n : ULift.{w} ℕ => W (n.down + j),
      σ ≫ Sigma.desc (fun n => Sigma.ι T ⟨n.down + j⟩) = S ^ j := by
    induction j with
    | zero => exact ⟨𝟙 _, Sigma.hom_ext _ _ fun n => by simp [T, End.one_def]⟩
    | succ j ih =>
      obtain ⟨σ, hσ⟩ := ih
      refine ⟨σ ≫ Limits.Sigma.map fun n => s (n.down + j), ?_⟩
      rw [pow_succ', End.mul_def, ← hσ, assoc, assoc]
      refine congrArg (σ ≫ ·) (Sigma.hom_ext _ _ fun n => ?_)
      simp [S, T]
      rfl
  have hz (f : x ⟶ ∐ T) : f ≫ S ^ m = 0 := by
    obtain ⟨σ, hσ⟩ := hfac m
    rw [← hσ, ← assoc, hx (f ≫ σ), zero_comp]
  refine ⟨fun f f' h => sub_eq_zero.1 ?_, fun f => ⟨f ≫ ∑ i ∈ Finset.range m, S ^ i, ?_⟩⟩
  · have h₁ : (f - f') ≫ S = f - f' := by
      have h : (f - f') ≫ telescopeMap.{w} W s = 0 :=
        (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 h)
      rw [hS, Preadditive.comp_sub, comp_id] at h
      exact (sub_eq_zero.1 h).symm
    have hj (j : ℕ) : (f - f') ≫ S ^ j = f - f' := by
      induction j with
      | zero => exact comp_id _
      | succ j ih => rw [pow_succ, End.mul_def, ← assoc, h₁, ih]
    rw [← hj m, hz]
  · have h : (1 - S) * ∑ i ∈ Finset.range m, S ^ i = 1 - S ^ m := mul_neg_geom_sum S m
    refine (assoc _ _ _).trans ((congrArg (f ≫ ·) ((congrArg (_ ≫ ·) hS).trans h)).trans ?_)
    exact (Preadditive.comp_sub _ _ _).trans ((congrArg (_ - ·) (hz f)).trans ((sub_zero _).trans
      (comp_id f)))

end Shift

variable [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : TStructure C)

omit [HasCoproducts.{w} C] in
/-- If coconnective objects are closed under countable coproducts, so are those of degree at least
`n`. -/
theorem isClosedUnderColimitsOfShape_ge
    [(t.ge 0).IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))] (n : ℤ) :
    (t.ge n).IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ)) := by
  rw [← t.shift_ge n 0 n (add_zero n)]
  exact inferInstanceAs (((t.ge 0).inverseImage (shiftFunctor C n)).IsClosedUnderColimitsOfShape _)

section Late

variable [(t.ge 0).IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
  (h : ∀ X, (∀ n, t.ge n X) → IsZero X)
include h

/-- **One minus the shift of a sequence** whose members lie in larger and larger degrees is
invertible. -/
theorem isIso_telescopeMap_of_isGE [IsTriangulated C] (W : ℕ → C) (s : ∀ n, W n ⟶ W (n + 1)) {c : ℤ}
    (hW : ∀ n : ℕ, t.IsGE (W n) (c + n)) : IsIso (telescopeMap.{w} W s) := by
  have := isClosedUnderColimitsOfShape_ge.{w} t
  refine isIso_of_bijective_of_detects (fun A : {A : C // ∃ n, t.IsLE A n} => A.1)
    (fun A n => ⟨⟨A.1⟦n⟧, ?_⟩, ⟨Iso.refl _⟩⟩) (fun Z hZ => h Z fun n => ?_) _
    fun ⟨A, m, hA⟩ => bijective_comp_telescopeMap_of_late W s (m := (m + 1 - c).toNat) fun f => ?_
  · obtain ⟨m, hm⟩ := A.2
    exact ⟨m - n, t.isLE_shift _ m n (m - n)⟩
  · exact ((t.isGE_iff_orthogonal (n - 1) n (by lia) Z).2 fun Y f hY => hZ ⟨Y, _, hY⟩ f).ge
  · have : t.IsGE (∐ fun n : ULift.{w} ℕ => W (n.down + (m + 1 - c).toNat)) (m + 1) :=
      ⟨(t.ge (m + 1)).prop_colimit _ fun n =>
        have := hW (n.as.down + (m + 1 - c).toNat)
        (t.isGE_of_ge (W (n.as.down + (m + 1 - c).toNat)) (m + 1)
          (c + (n.as.down + (m + 1 - c).toNat : ℕ)) (by lia)).ge⟩
    exact t.zero f m (m + 1) (by lia)

/-- **Compact objects are bounded above**: there are only zero maps from a compact object to the
objects of large degree. -/
theorem exists_forall_isGE_hom_eq_zero [IsTriangulated C] {x : C} (hx : factorsFiniteSums.{w} C x) :
    ∃ a, ∀ X, t.IsGE X a → ∀ f : x ⟶ X, f = 0 := by
  let W : ℕ → C := fun n => (t.truncGE n).obj x
  let T : ULift.{w} ℕ → C := fun n => W n.down
  let s (n : ℕ) : W n ⟶ W (n + 1) := (t.natTransTruncGEOfLE n (n + 1 : ℕ) (by lia)).app x
  have := isIso_telescopeMap_of_isGE.{w} t h W s (c := 0) fun n =>
    t.isGE_truncGE_obj x n _ (zero_add _).le
  obtain ⟨g, hg⟩ : ∃ g : x ⟶ ∐ T, g ≫ telescopeMap.{w} W s = (t.truncGEπ 0).app x ≫ Sigma.ι T ⟨0⟩ :=
    ⟨_ ≫ inv (telescopeMap.{w} W s), by rw [assoc, IsIso.inv_hom_id, comp_id]⟩
  have hgn (n : ℕ) : g ≫ sigmaProj T ⟨n⟩ = (t.truncGEπ n).app x := by
    rw [← telescopeMap_telescopeTo W s n, ← assoc, hg, assoc, telescopeTo, Sigma.ι_desc]
    induction n with
    | zero => rw [stepTo_self]; exact comp_id _
    | succ n ih =>
      rw [← stepTo_comp W s n.zero_le, ← assoc, ih]
      exact t.π_natTransTruncGEOfLE_app _ _ _ x
  obtain ⟨E, hE⟩ := hx T g
  obtain ⟨⟨n⟩, hn⟩ := Infinite.exists_notMem_finset E
  refine ⟨n, fun X hX f => ?_⟩
  have h₀ : sigmaRestrict T E ≫ sigmaProj T ⟨n⟩ = 0 := by
    rw [sigmaRestrict, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : j ≠ ⟨n⟩ := fun e => hn (e ▸ hj)
    rw [assoc, ι_sigmaProj_of_ne _ hne, comp_zero]
  rw [← t.π_descTruncGE f n, ← hgn, ← hE, assoc g, h₀, comp_zero, zero_comp]

end Late

end SatakeTheory.CoarseFunctor
