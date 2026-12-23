import Canon.Lemmas.ModularData.PseudoUnitary
import Canon.Lemmas.SphericalCover.Integral
import Canon.Lemmas.TensorCat.CenterData

/-!
# The positive lifts in the spherical cover of an integral braided fusion category

Let `C` be a braided fusion category over an algebraically closed field of characteristic zero
in which the Frobenius–Perron dimensions of all objects are integers.  Each class of simple
objects of `C` has two lifts in the spherical cover, with opposite dimensions for the twist of
the spherical structure; by pseudo-unitarity the square of either is the square of the
Frobenius–Perron dimension.

* `TensorCat.SphericalCover.exists_positiveLift`: the lifts on which the dimension is the
  Frobenius–Perron dimension form a set of classes closed under the fusion rule, with exactly
  one lift over each class of `C`, the unit class over the unit class.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

namespace SphericalCover

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [IsFusion k C]

/-- **The positive lifts.** In the spherical cover of an integral braided fusion category `C`
there are a function `F` with natural values on the classes of simple objects and a map `ℓ`
from the classes of `C` to the classes of the cover such that: the classes on which the
dimension of the cover is `F` are closed under the fusion rule; they are the values of `ℓ`,
which is injective; the underlying object of a representative of `ℓ c` is isomorphic to the
representative of `c`; `F (ℓ c)` is the Frobenius–Perron dimension of `c`; and `ℓ` carries the
unit class to the unit class. -/
theorem exists_positiveLift [IsFusion k (SphericalCover C)]
    [Fintype (SimpleClass (SphericalCover C))] (hC : ∀ X : C, ∃ n : ℤ, FPdim X = n) :
    ∃ (F : SimpleClass (SphericalCover C) → ℕ)
      (ℓ : SimpleClass C → SimpleClass (SphericalCover C)),
      ModularData.IsFusionClosed
        (fun x y z : SimpleClass (SphericalCover C) => fusionCoeff k x.out y.out z.out)
        (SimpleClass.dual k) (SimpleClass.unit k (SphericalCover C))
        (fun y => ribbonScalarDim k (pivotalTwist (SphericalCover C)
          pivotalIso pivotalIso_naturality) y.out = F y) ∧
      (∀ c, ribbonScalarDim k (pivotalTwist (SphericalCover C)
        pivotalIso pivotalIso_naturality) (ℓ c).out = F (ℓ c)) ∧
      (∀ y, ribbonScalarDim k (pivotalTwist (SphericalCover C)
        pivotalIso pivotalIso_naturality) y.out = F y → ∃ c, ℓ c = y) ∧
      Function.Injective ℓ ∧
      (∀ c, Nonempty ((forget C).obj (ℓ c).out ≅ c.out)) ∧
      (∀ c, (F (ℓ c) : ℝ) = FPdim c.out) ∧
      ℓ (SimpleClass.unit k C) = SimpleClass.unit k (SphericalCover C) := by
  classical
  have hpre := isPremodular_pivotalTwist (C := C) k
  have hR : IsRibbon (pivotalTwist (SphericalCover C) pivotalIso pivotalIso_naturality) := hpre.2
  obtain ⟨e, F, hFR, hFmul, hFone, hF0, hFdual, heunit, hsign, hforget⟩ :=
    exists_equiv_simpleClass_prod_bool k (C := C) hC
  obtain ⟨J, _, _, M, dualJ, oneJ, S, dJ, Fm, g, hcd⟩ :=
    IsRibbon.exists_isCenterData k (C := SphericalCover C) hR
  have hsq := hcd.sq_eq_natCast_sq hFmul hFone hF0 hFdual
  have hP0 := ModularData.isFusionClosed_eq_natCast hcd.hd hcd.hd1 hcd.hddual hFmul hFone hF0
    hFdual hsq
  -- the two classes of the cover over one class of `C`: same `F`, opposite dimensions
  have hFe : ∀ y y' : SimpleClass (SphericalCover C), (e y).1 = (e y').1 → F y = F y' := by
    intro y y' hyy
    have h1 := hFR y
    rw [hyy, ← hFR y'] at h1
    exact_mod_cast h1
  have hF0k : ∀ y, (F y : k) ≠ 0 := fun y => Nat.cast_ne_zero.mpr (hF0 y)
  have hkey : ∀ a : SimpleClass C,
      (ribbonScalarDim k (pivotalTwist (SphericalCover C)
        pivotalIso pivotalIso_naturality) (e.symm (a, true)).out =
          F (e.symm (a, true)) ∧
        ribbonScalarDim k (pivotalTwist (SphericalCover C)
          pivotalIso pivotalIso_naturality) (e.symm (a, false)).out ≠
          F (e.symm (a, false))) ∨
      (ribbonScalarDim k (pivotalTwist (SphericalCover C)
        pivotalIso pivotalIso_naturality) (e.symm (a, true)).out ≠
          F (e.symm (a, true)) ∧
        ribbonScalarDim k (pivotalTwist (SphericalCover C)
          pivotalIso pivotalIso_naturality) (e.symm (a, false)).out =
          F (e.symm (a, false))) := by
    intro a
    have hFa : F (e.symm (a, false)) = F (e.symm (a, true)) :=
      hFe _ _ (by simp)
    have h2 : (2 : k) ≠ 0 := two_ne_zero
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq (e.symm (a, true))) with h1 | h1
    · refine Or.inl ⟨h1, fun h0 => ?_⟩
      rw [hsign a, h1, hFa] at h0
      have h3 : (2 : k) * (F (e.symm (a, true)) : k) = 0 := by linear_combination -h0
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact h2 h4
      · exact hF0k _ h4
    · refine Or.inr ⟨fun h0 => ?_, ?_⟩
      · rw [h1] at h0
        have h3 : (2 : k) * (F (e.symm (a, true)) : k) = 0 := by linear_combination -h0
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact h2 h4
        · exact hF0k _ h4
      · rw [hsign a, h1, hFa, neg_neg]
  -- a class of `C` has exactly one lift on which the dimension is `F`
  have huniq : ∀ y y' : SimpleClass (SphericalCover C),
      ribbonScalarDim k (pivotalTwist (SphericalCover C)
        pivotalIso pivotalIso_naturality) y.out = F y →
      ribbonScalarDim k (pivotalTwist (SphericalCover C)
        pivotalIso pivotalIso_naturality) y'.out = F y' →
      (e y).1 = (e y').1 → y = y' := by
    intro y y' hy hy' hyy
    apply e.injective
    refine Prod.ext hyy ?_
    have hy1 : y = e.symm ((e y).1, (e y).2) := by simp
    have hy1' : y' = e.symm ((e y).1, (e y').2) := by rw [hyy]; simp
    rw [hy1] at hy
    rw [hy1'] at hy'
    rcases hkey (e y).1 with ⟨-, hf⟩ | ⟨ht, -⟩
    · cases hb : (e y).2 <;> cases hb' : (e y').2
      · rfl
      · rw [hb] at hy
        exact absurd hy hf
      · rw [hb'] at hy'
        exact absurd hy' hf
      · rfl
    · cases hb : (e y).2 <;> cases hb' : (e y').2
      · rfl
      · rw [hb'] at hy'
        exact absurd hy' ht
      · rw [hb] at hy
        exact absurd hy ht
      · rfl
  -- the lift of a class on which the dimension is `F`
  let ℓ : SimpleClass C → SimpleClass (SphericalCover C) := fun c =>
    if ribbonScalarDim k (pivotalTwist (SphericalCover C)
      pivotalIso pivotalIso_naturality) (e.symm (c, true)).out =
        F (e.symm (c, true)) then e.symm (c, true) else e.symm (c, false)
  have hℓ1 : ∀ c, (e (ℓ c)).1 = c := by
    intro c
    dsimp only [ℓ]
    split_ifs <;> simp
  have hℓ : ∀ c, ribbonScalarDim k (pivotalTwist (SphericalCover C)
    pivotalIso pivotalIso_naturality) (ℓ c).out = F (ℓ c) := by
    intro c
    dsimp only [ℓ]
    split_ifs with h
    · exact h
    · rcases hkey c with ⟨ht, -⟩ | ⟨-, hf⟩
      · exact absurd ht h
      · exact hf
  refine ⟨F, ℓ, hP0, hℓ, fun y hy => ⟨(e y).1, huniq _ _ (hℓ _) hy (hℓ1 _)⟩,
    fun c c' hcc => ?_, fun c => ?_, fun c => ?_, ?_⟩
  · rw [← hℓ1 c, hcc, hℓ1]
  · obtain ⟨i⟩ := hforget (ℓ c)
    rw [hℓ1] at i
    exact ⟨i⟩
  · rw [hFR, hℓ1]
  · exact huniq _ _ (hℓ _) hP0.one_mem (by rw [hℓ1, heunit])

end SphericalCover

end TensorCat
