/-
The inclusions of the objects of a diagram in its homotopy colimit.
-/
import Canon.Lemmas.StatementNotions.HomotopyColimit.Differential
import Canon.Lemmas.FieldTheoryResults.BlobGluing.Hocolim
import Mathlib.Algebra.Homology.Homotopy

/-!
# The objects of a diagram in its homotopy colimit

## Main definitions

* `ChainFactorization.hocolim.vertex F x`: the inclusion of the object at `x`.
* `ChainFactorization.hocolim.vertexHomotopy F h`: the inclusions are compatible with the maps of
  the diagram up to homotopy.
-/

open CategoryTheory Limits

universe w v u

noncomputable section

namespace ChainFactorization.hocolim

variable {P : Type} [Preorder P] {C : Type u} [Category.{v} C] [Preadditive C]
  [∀ J : Type, HasColimitsOfShape (Discrete J) C] (F : P ⥤ ChainComplex C ℕ)

/-- The inclusion of an object of a diagram in the homotopy colimit. -/
def vertex (x : P) : F.obj x ⟶ hocolim F where
  f q := ι₀ F x q
  comm' := by
    rintro i j rfl
    exact ι_point_d F x j

/-- The inclusion of an object at a sequence of two terms. -/
def edge {x y : P} (h : x ≤ y) (q : ℕ) : (F.obj x).X q ⟶ (hocolim F).X (q + 1) :=
  ι F (pair h) q rfl

variable {x y : P} (h : x ≤ y)

theorem edge_zero_d : edge F h 0 ≫ (hocolim F).d 1 0 =
    (F.map (homOfLE h) ≫ vertex F y).f 0 - (vertex F x).f 0 :=
  ι_pair_d_zero F h

theorem edge_succ_d (q : ℕ) : edge F h (q + 1) ≫ (hocolim F).d (q + 2) (q + 1) =
    (F.obj x).d (q + 1) q ≫ edge F h q + (-1 : ℤ) ^ (q + 1) •
      ((F.map (homOfLE h) ≫ vertex F y).f (q + 1) - (vertex F x).f (q + 1)) :=
  ι_pair_d F h q

/-- The inclusions are compatible with the maps of the diagram, **up to homotopy**. -/
def vertexHomotopy : Homotopy (F.map (homOfLE h) ≫ vertex F y) (vertex F x) where
  hom i j := if hij : i + 1 = j then (-1 : ℤ) ^ i • hij ▸ edge F h i else 0
  zero i j hij := dif_neg hij
  comm
    | 0 => by
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, pow_zero,
        one_smul, edge_zero_d, zero_add, sub_add_cancel]
    | i + 1 => by
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, dif_pos rfl,
        Preadditive.zsmul_comp, edge_succ_d, smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul,
        neg_one_sq, one_pow, one_smul, Preadditive.comp_zsmul, ← add_assoc, ← add_smul, pow_succ,
        mul_neg_one, add_neg_cancel, zero_smul, zero_add, sub_add_cancel]

open FieldTheoryResults.BlobGluing in
theorem vertex_desc {F : P ⥤ ChainComplex C ℕ} (c : Cocone F) (x : P) :
    vertex F x ≫ hocolimDesc c = c.ι.app x := by
  ext q : 1
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ιTotal_zero_hocolimDesc c q)).trans ?_)
  exact (HomologicalComplex.comp_f _ _ _).symm.trans
    (congrArg (fun f => HomologicalComplex.Hom.f f q)
      (Sigma.ι_desc (fun τ : Fin ((SimplexCategory.mk 0).len + 1) →o P => c.ι.app (τ 0)) (point x)))

open FieldTheoryResults.BlobGluing in
/-- A chain map to a complex in degree zero is determined on the objects. -/
theorem hom_ext_of_isZero {K : Type w} [CommRing K] {F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
    {T : ChainComplex (ModuleCat.{w} K) ℕ} (hT : ∀ n, n ≠ 0 → IsZero (T.X n)) {f g : hocolim F ⟶ T}
    (h : ∀ x, vertex F x ≫ f = vertex F x ≫ g) : f = g := by
  ext n : 1
  obtain rfl | hn := eq_or_ne n 0
  · refine HomologicalComplex₂.total.hom_ext _ fun q m hqm => ?_
    obtain ⟨rfl, rfl⟩ : q = 0 ∧ m = 0 := by simpa using hqm
    refine sequenceTerm_hom_ext 0 fun σ => ?_
    obtain ⟨x, rfl⟩ : ∃ x, σ = point x :=
      ⟨σ 0, OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)⟩
    exact (Category.assoc _ _ _).symm.trans
      (congr(HomologicalComplex.Hom.f $(h x) 0).trans (Category.assoc _ _ _))
  · exact (hT n hn).eq_of_tgt _ _

end ChainFactorization.hocolim

end
