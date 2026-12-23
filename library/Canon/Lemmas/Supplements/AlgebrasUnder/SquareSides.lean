import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.Supplements.AlgebrasUnder.RelativeEquivalence

/-!
# Two sides of a square that start at the same corner

A square of maps to a coCartesian fibration has two sides that start at its first corner.  If one of
the other sides is coCartesian and the other one is constant, then these two are equivalent relative
to the corner, since both are equivalent to the diagonal.

## Main results

* `InfinityCat.areEquivalentRel_of_square`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.Straightening

namespace InfinityCat

/-- The infimum with the vertex `0` in the second coordinate is the vertex `0`. -/
theorem lift_const_zero_infSquare {Y : SSet.{u}} (f : Y ⟶ Δ[1]) :
    lift f (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ infSquare =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext m y
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (f.app _ y) i ⊓ 0 = 0
  generalize (f.app _ y) i = a
  revert a
  decide

/-- The two sides of a square that start at its first corner are equivalent relative to it, if
one of the other sides is coCartesian and the other one is constant. -/
theorem areEquivalentRel_of_square {Z Y T : SSet.{u}} {q : Y ⟶ T} (hq : IsCoCartesianFibration q)
    {b : Z ⟶ T} {b' : Z ⟶ Y} {R : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y} (hR : R ≫ q = fst _ _ ≫ fst _ _ ≫ b)
    (h₁ : ι₁ ≫ R = fst _ _ ≫ b')
    (hc : ∀ z : Z _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const (ι₁.app _ z)) (𝟙 Δ[1]) ≫ R))) :
    AreEquivalentRel q (Subcomplex.range ι₀) (ι₀ ≫ R) (ι₀ ▷ Δ[1] ≫ R) := by
  let m : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) := snd _ _ ▷ _ ≫ infSquare
  have hm₀ : ι₀ ≫ m = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [ι₀_comp_assoc]
    exact (congrArg (snd Z Δ[1] ≫ ·) (lift_const_zero_infSquare (𝟙 _))).trans (comp_const _ _)
  have hm₁ : ι₁ ≫ m = snd Z Δ[1] := by
    rw [ι₁_comp_assoc]
    exact (congrArg (snd Z Δ[1] ≫ ·) (lift_const_one_infSquare (𝟙 _))).trans (Category.comp_id _)
  have hcorner : ∀ z : Z _⦋0⦌, (SSet.const ((z, stdSimplex.obj₀Equiv.symm 0),
      stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ (Z ⊗ Δ[1]) ⊗ Δ[1]) ≫ R =
        SSet.const (R.app _ ((z, stdSimplex.obj₀Equiv.symm 0), stdSimplex.obj₀Equiv.symm 0)) :=
    fun z => const_comp _ _
  have hconst : ∀ {g : (Δ[1] : SSet.{u}) ⟶ Y} {y : Y _⦋0⦌}, g = SSet.const y →
      IsCoCartesianEdge q (SSet.yonedaEquiv g) := fun {g y} hg => by
    rw [hg, yonedaEquiv_const_edge]
    exact isCoCartesianEdge_degenerateEdge hq y
  have hm : ∀ (z : Z _⦋0⦌) (i : Fin 2), lift (SSet.const (z, stdSimplex.obj₀Equiv.symm i))
      (𝟙 (Δ[1] : SSet.{u})) ≫ m = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        infSquare := fun z i => by
    rw [lift_whiskerRight_assoc]
    rfl
  have h0 (d) (t : (Δ[1] : SSet.{u}).obj d) : infSquare.app d
      ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ _).app d t, t) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ _).app d t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (lift_zero_const_infSquare (𝟙 _)) d) t
  have hD₁ : AreEquivalentRel q (Subcomplex.range ι₀) (ι₀ ≫ R) (lift (𝟙 _) (snd _ _) ≫ R) := by
    refine ⟨lift (fst _ _) m ≫ R, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hR, lift_fst_assoc, ι₀_fst_assoc]
    · rintro ⟨z, v⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      rw [comp_lift_assoc, hm]
      match i with
      | 0 =>
        refine hconst (y := R.app _ ((z, stdSimplex.obj₀Equiv.symm 0),
          stdSimplex.obj₀Equiv.symm 0)) ?_
        rw [lift_zero_const_infSquare, lift_fst]
        exact hcorner z
      | 1 =>
        rw [lift_one_const_infSquare, lift_fst]
        exact hc z
    · rw [comp_lift_assoc, hm₀, ι₀_fst]
      rfl
    · rw [comp_lift_assoc, hm₁, ι₁_fst]
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨_, z, rfl⟩, t⟩ => ?_
      exact congrArg (fun w => R.app d ((ι₀ : Z ⟶ _).app d z, w)) (h0 d t)
  have hD₂ : AreEquivalentRel q (Subcomplex.range ι₀) (ι₀ ▷ Δ[1] ≫ R)
      (lift (𝟙 _) (snd _ _) ≫ R) := by
    refine ⟨lift (lift (fst _ _ ≫ fst _ _) m) (fst _ _ ≫ snd _ _) ≫ R, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hR, lift_fst_assoc, lift_fst_assoc, Category.assoc,
        whiskerRight_fst_assoc, ι₀_fst_assoc]
    · rintro ⟨z, v⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      rw [comp_lift_assoc, comp_lift, hm]
      match i with
      | 0 =>
        refine hconst (y := R.app _ ((z, stdSimplex.obj₀Equiv.symm 0),
          stdSimplex.obj₀Equiv.symm 0)) ?_
        rw [lift_zero_const_infSquare, lift_fst_assoc, lift_fst_assoc]
        exact hcorner z
      | 1 =>
        refine hconst (y := b'.app _ z) ?_
        rw [lift_one_const_infSquare, lift_fst_assoc, lift_fst_assoc]
        refine (congrArg (lift (SSet.const z) (𝟙 _) ≫ ·) h₁).trans ?_
        rw [lift_fst_assoc, const_comp]
    · rw [comp_lift_assoc, comp_lift, hm₀, ι₀_fst_assoc, ι₀_fst_assoc]
      rfl
    · rw [comp_lift_assoc, comp_lift, hm₁, ι₁_fst_assoc, ι₁_fst_assoc]
      rfl
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨_, z, rfl⟩, t⟩ => ?_
      exact congrArg (fun w => R.app d ((z, w), ((ι₀ : Z ⟶ _).app d z).2)) (h0 d t)
  exact hD₁.of_common_end hq hD₂

end InfinityCat
