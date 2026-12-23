import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.LineBundleMaps.Proofs.ClassifyingBundle

/-!
# Classes trivial on affine prestacks are pulled back from a generating line bundle

A line bundle on `pt/𝔾ₘ` that pulls back to every line bundle is a power of every generating one,
so it is that or inverse to it, the powers of a generator being distinct; hence every class trivial
on affine prestacks is a pullback of a generating line bundle or inverse to one.

See more: Toën–Vezzosi, *Homotopical algebraic geometry II*, 1.3.7.

## Main results

* `LanglandsSpectral.LineBundleMaps.eq_or_mul_eq_one_of_isGeneratingLineBundle`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

open SatakeTheory.RankOne

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

variable {Z : Prestack k} {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)

include hη in
/-- **A line bundle pulling back to every line bundle on `pt/𝔾ₘ` is any generating one, or inverse
to it.** -/
theorem eq_or_mul_eq_one_of_isGeneratingLineBundle {L₁ : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hL₁ : IsLineBundle Z L₁) (hline : ∀ M : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsLineBundle Z M →
      ∃ h : Z ⟶ Z, pullbackClass h (sheafClass L₁) = sheafClass M)
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle Z L) :
    sheafClass L = sheafClass L₁ ∨ sheafClass L * sheafClass L₁ = 1 := by
  obtain ⟨u, hu, hpow⟩ := hL.1.exists_sheafClass_zpow
  obtain ⟨n, hn⟩ := RK1.exists_zpow_of_isLineBundle hL hu hL₁
  obtain ⟨h, hh⟩ := hline L hL.1
  obtain ⟨j, hj⟩ := RK1.exists_zpow_of_isLineBundle hL hu (hL.1.pullback h)
  rw [← pullbackClass_sheafClass] at hj
  have hju : Units.map (pullbackClass h) u = u ^ j :=
    Units.ext ((congrArg (pullbackClass h) hu).trans hj)
  have hjn : j * n = 1 := by
    have e : u ^ (j * n) = u := by
      rw [zpow_mul, ← hju, ← map_zpow]
      refine Units.ext ?_
      exact (congrArg (pullbackClass h) hn.symm).trans (hh.trans hu.symm)
    refine sub_eq_zero.1 (LanglandsStatement.eq_zero_of_toSkeleton_zpow_eq_one hη
      (isSymmetricMonoidal_qcoh Z) hL hu ?_)
    rw [zpow_sub, e, zpow_one, mul_inv_cancel, Units.val_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm j n ▸ hjn) with h₁ | h₁ <;> rw [h₁] at hn
  · left
    rw [hn, zpow_one, hu]
  · right
    rw [hn, zpow_neg, zpow_one, ← hu, Units.mul_inv]

end SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

end
