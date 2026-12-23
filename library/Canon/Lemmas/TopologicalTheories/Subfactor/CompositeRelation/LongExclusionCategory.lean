/-
The first coincidence in a pseudo-unitary fusion category is at most three.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.CategoryWords
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.LongExclusion
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.Pseudounitary

/-!
# Composites with a long relation do not exist in fusion categories

In a pseudo-unitary fusion category whose classes carry the word data of `g` and `τ`, a first
coincidence `a (2 K) = b (2 K)` has `K ≤ 3`: otherwise the two-dimensional representation would
give a central natural element of dimension `D / f`, which there is not.

## Main results

* `FarTopology.Subfactor.coincidence_le_three`: the bound.
-/

open CategoryTheory MonoidalCategory Module TensorCat CategoryTheory.Semisimple

universe v u

namespace FarTopology.Subfactor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [IsFusion ℂ C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] in
/-- The fusion multiplicities are the multiplicities of the classes in a product. -/
theorem classVec_tensor_apply (a b c : SimpleClass C) :
    classVec (a.out ⊗ b.out) c = fusionCoeff ℂ a.out b.out c.out :=
  classVec_apply _ _

omit [RightRigidCategory C] in
/-- The fusion multiplicities are associative. -/
theorem sum_fusionCoeff_assoc [Fintype (SimpleClass C)] (x y z w : SimpleClass C) :
    ∑ u : SimpleClass C, fusionCoeff ℂ x.out y.out u.out * fusionCoeff ℂ u.out z.out w.out =
      ∑ u : SimpleClass C, fusionCoeff ℂ y.out z.out u.out * fusionCoeff ℂ x.out u.out w.out := by
  have h : classVec ((x.out ⊗ y.out) ⊗ z.out) w = classVec (x.out ⊗ (y.out ⊗ z.out)) w := by
    rw [classVec_congr (α_ x.out y.out z.out)]
  rw [classVec_tensor_right (x.out ⊗ y.out) z.out, classVec_tensor_left x.out (y.out ⊗ z.out)] at h
  simpa [Finsupp.sum_fintype, Finsupp.finsetSum_apply, classVec_tensor_apply] using h

omit [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The dual class is the class of duals of a fusion category. -/
theorem dualClass_eq_dual (a : SimpleClass C) : dualClass a = SimpleClass.dual ℂ a := by
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ a
  rw [← SimpleClass.mk_out a, dualClass_mk a.out (SimpleClass.dual ℂ a).out (p := p),
    SimpleClass.mk_out, SimpleClass.mk_out]

/-- **The first coincidence is at most three.** -/
theorem coincidence_le_three [Fintype (SimpleClass C)] (g τ : C) [Simple g] [Simple τ]
    [Simple (𝟙_ C)] (W : WordData (SimpleClass C)) (he : W.e = SimpleClass.mk (𝟙_ C))
    (hG : ∀ a, classVec (g ⊗ a.out) = Finsupp.single (W.G a) 1)
    (hRg : ∀ a, classVec (a.out ⊗ g) = Finsupp.single (W.Rg a) 1)
    (hT : ∀ a, classVec (τ ⊗ a.out) = W.T a) (hd : ∀ a, W.d a = FPdim a.out)
    (hstar : W.star = dualClass)
    (hnorm : ∀ a : SimpleClass C, squaredNorm ℂ a.out = (FPdim a.out : ℂ) ^ 2)
    {k : ℕ} (hk : W.NoCoincidence (k + 1)) (heq : W.a (2 * (k + 1)) = W.b (2 * (k + 1))) :
    k + 1 ≤ 3 := by
  classical
  by_contra hlt
  let N : SimpleClass C → SimpleClass C → SimpleClass C → ℕ :=
    fun x y z => fusionCoeff ℂ x.out y.out z.out
  obtain ⟨eg⟩ := SimpleClass.nonempty_out_mk_iso g
  obtain ⟨eτ⟩ := SimpleClass.nonempty_out_mk_iso τ
  obtain ⟨e1⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  have hone : ∀ x z, N W.e x z = if x = z then 1 else 0 := fun x z => by
    simp only [N]
    rw [he, ← classVec_tensor_apply, classVec_congr (whiskerRightIso e1 x.out ≪≫ λ_ x.out),
      classVec_simple, SimpleClass.mk_out, Finsupp.single_apply]
  have hg : ∀ x z, N (SimpleClass.mk g) x z = if W.G x = z then 1 else 0 := fun x z => by
    simp only [N]
    rw [← classVec_tensor_apply, classVec_congr (whiskerRightIso eg x.out), hG,
      Finsupp.single_apply]
  have hgr : ∀ x z, N x (SimpleClass.mk g) z = if W.Rg x = z then 1 else 0 := fun x z => by
    simp only [N]
    rw [← classVec_tensor_apply, classVec_congr
        (whiskerLeftIso x.out eg), hRg, Finsupp.single_apply]
  have ht : ∀ x z, N (SimpleClass.mk τ) x z = W.T x z := fun x z => by
    simp only [N]
    rw [← classVec_tensor_apply, classVec_congr (whiskerRightIso eτ x.out), hT]
  have hdual : ∀ x, SimpleClass.dual ℂ x = W.star x := fun x => by
    rw [hstar, dualClass_eq_dual]
  have hts : W.star (SimpleClass.mk τ) = SimpleClass.mk τ := by
    obtain ⟨y, hy, hys⟩ := W.T_e
    have h : classVec (τ ⊗ (W.e).out) = Finsupp.single (SimpleClass.mk τ) 1 := by
      rw [he, classVec_congr (whiskerLeftIso τ e1 ≪≫ ρ_ τ), classVec_simple]
    rw [hT, hy] at h
    rwa [Finsupp.single_left_injective one_ne_zero h] at hys
  have htr : ∀ x z, N x (SimpleClass.mk τ) z = W.T (W.star x) (W.star z) := fun x z => by
    calc N x (SimpleClass.mk τ) z
        = N (SimpleClass.dual ℂ x) z (SimpleClass.mk τ) := fusionCoeff_frobenius_left ℂ _ _ _
      _ = N (SimpleClass.mk τ) (SimpleClass.dual ℂ z) (SimpleClass.dual ℂ x) :=
          fusionCoeff_frobenius_right ℂ _ _ _
      _ = W.T (W.star x) (W.star z) := by rw [ht, hdual, hdual, W.T_symm]
  obtain ⟨ρ, hρ1, hρ, hirr, hf⟩ := W.exists_twoDim_rep hk heq (N := N) (g := SimpleClass.mk g)
    (t := SimpleClass.mk τ) (by omega) sum_fusionCoeff_assoc hone hg hgr ht
  have hu : SimpleClass.unit ℂ C = W.e := by
    rw [he]
    rfl
  obtain ⟨v, hv, hsq⟩ := exists_central_mul_sq_eq_of_squaredNorm hnorm (ρ := ρ) hρ
    (by rw [hu, hρ1]) hirr (by simpa only [hdual] using hf)
  refine W.not_exists_central_sq hk heq (N := N) (g := SimpleClass.mk g) (t := SimpleClass.mk τ)
    (by omega) hg hgr ht htr ⟨v, hv, ?_⟩
  simpa only [hd] using hsq

end FarTopology.Subfactor
