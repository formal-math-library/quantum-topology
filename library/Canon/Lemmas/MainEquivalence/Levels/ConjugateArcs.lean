import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.MainEquivalence.Levels.LevelSections
import Canon.Lemmas.SatakeTheory.PointWindow.LoopWindows

/-!
# Conjugates of arcs that are the unit to high order

Loops whose matrices have poles of bounded order carry the arcs of a group that are the unit to
twice this order to arcs.

## Main results

* `SatakeTheory.OneLabel.HasLevel.conj_mem_range`: conjugates of arcs.
* `ClassicalLanglands.exists_conj_levelArcs`: the same for maps of discs to the group.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {R : CommAlgCat.{u} k} {g : LoopGroup k H R}

variable (H R) in
/-- The truncation of arcs. -/
def truncateArc (m : ℕ) : ArcGroup k H R →* Points k H (TruncatedDisc R m) :=
  pointsMap k H ((TruncatedDisc.ofSeries : PowerSeries R →ₐ[R] _).restrictScalars k)

variable {m : ℕ} {b : ArcGroup k H R}

/-- The matrices of an arc that is the unit to order `m` are the unit to order `m`. -/
theorem coeff_matrix_toLoopGroup_sub_one (hb : truncateArc H R m b = 1) (j : Fin ρ.count)
    (p q : Fin (ρ.size j)) {i : ℤ} (hi : i < m) :
    ((ρ.matrix (ArcGroup.toLoopGroup k H R b) j - 1) p q).coeff i = 0 := by
  let c := ρ.coeff j p q
  have e : (ρ.matrix (ArcGroup.toLoopGroup k H R b) j - 1) p q = HahnSeries.ofPowerSeries ℤ R
      (b.val.ofConv c - algebraMap k _ (Coalgebra.counit (R := k) c)) := by
    rw [Matrix.sub_apply, map_sub, Matrix.one_apply, (ρ.isComatrix j).2]
    congr 1
    split_ifs <;> simp
  rw [e, PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · have hc : (TruncatedDisc.ofSeries (b.val.ofConv c) : TruncatedDisc R m) =
        TruncatedDisc.ofSeries (algebraMap k _ (Coalgebra.counit (R := k) c)) :=
      (congrArg (fun u => u.val.ofConv c) hb).trans
        (((TruncatedDisc.ofSeries : PowerSeries R →ₐ[R] TruncatedDisc R m).restrictScalars
          k).commutes _).symm
    rw [← TruncatedDisc.coeff_ofSeries (m := m) (by omega), map_sub, hc, sub_self, map_zero]

/-- **Loops of bounded level carry arcs that are the unit to high order to arcs.** -/
theorem HasLevel.conj_mem_range (hg : HasLevel ρ N g) (hm : 2 * N ≤ m)
    (hb : truncateArc H R m b = 1) :
    g * ArcGroup.toLoopGroup k H R b * g⁻¹ ∈ (ArcGroup.toLoopGroup k H R).range := by
  have key {y : ArcGroup k H R} (hy : truncateArc H R m y = 1) :
      HasPoleOrder ρ 0 (g * ArcGroup.toLoopGroup k H R y * g⁻¹) := fun j a b i hi => by
    rw [matrix_mul, matrix_mul, ← sub_add_cancel (ρ.matrix (ArcGroup.toLoopGroup k H R y) j) 1,
      mul_add, add_mul, mul_one, matrix_mul_inv, Matrix.add_apply, HahnSeries.coeff_add,
      coeff_matrix_mul_eq_zero (m := N) (m' := -N) (fun a b i hi => coeff_matrix_mul_eq_zero
        (m := -N) (m' := m) (hg.1 j) (fun a b i hi => coeff_matrix_toLoopGroup_sub_one hy j a b hi)
        a b (by omega)) (hg.2 j) a b (by simpa using hi), zero_add, Matrix.one_apply]
    split_ifs
    · exact HahnSeries.coeff_single_of_ne (by simp at hi; exact hi.ne)
    · rfl
  refine HasLevel.exists_toLoopGroup_eq (ρ := ρ) ⟨key hb, ?_⟩
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, ← map_inv]
  exact key (by rw [map_inv, hb, inv_one])

end SatakeTheory.OneLabel

namespace ClassicalLanglands

open SatakeTheory.OneLabel
open scoped MonObj

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N m : ℕ} {R : CommAlgCat.{u} k} {g : LoopGroup k H R}

/-- **Loops of bounded level carry arcs that are the unit to high order to arcs**, as maps of
discs to the group. -/
theorem exists_conj_levelArcs (hg : HasLevel ρ N g) (hm : 2 * N ≤ m)
    {h : discOver k R ⟶ hopfGroup k H} (hh : h ∈ levelArcs (hopfGroup k H) m R) :
    ∃ h' : discOver k R ⟶ hopfGroup k H, puncturedDiscInclusion k R ≫ h' =
      loopSection k H R g * (puncturedDiscInclusion k R ≫ h) * (loopSection k H R g)⁻¹ := by
  obtain ⟨a, rfl⟩ := algHomEquivSpec.surjective h
  have hb : truncateArc H R m (Points.ofAlgHom k H a) = 1 :=
    Units.ext (WithConv.ofConv_injective (algHomEquivSpec.injective
      ((algHomEquivSpec_comp _ _).trans (Eq.trans hh algHomEquivSpec_one.symm))))
  obtain ⟨b, hb⟩ := hg.conj_mem_range hm hb
  have hi : loopSection k H R g⁻¹ = (loopSection k H R g)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← loopSection_mul, inv_mul_cancel]
    exact algHomEquivSpec_one)
  refine ⟨algHomEquivSpec b.val.ofConv, (loopSection_toLoopGroup k H R b).symm.trans ?_⟩
  rw [hb, loopSection_mul, loopSection_mul, hi]
  congr 2
  exact loopSection_toLoopGroup k H R _

end ClassicalLanglands

end
