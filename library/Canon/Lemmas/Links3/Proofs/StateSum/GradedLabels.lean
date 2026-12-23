import Canon.Lemmas.HQFT.StateSum.Labels
import Canon.Published3.StateSum.FusionBases
import Canon.Published3.StateSum.TetrahedronForm
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Labels and weights of the state sum of a graded category

The proofs on the state sum of a graded spherical category fix representatives of the simple objects
of every degree, with a dual pair of families of morphisms for every triple of them.  These are the
official dual bases `Published3.FusionBases` of the representatives.  The multiplicity of a triple,
the weight of a label and the weights of the two tetrahedra are the official ones.

## Main definition

* `Published3.Links.GradedLabels.equiv`: the data of the proofs are representatives of every degree
  with official dual bases.

## Main results

* `Published3.Links.GradedLabels.rank_eq`: the multiplicity of a triple.
* `Published3.Links.GradedLabels.algebraMap_weight`: the weight of a label.
* `Published3.Links.GradedLabels.gp_eq`, `gn_eq`: the weights of the tetrahedra.
-/

universe w w' v u

open CategoryTheory MonoidalCategory TensorCat TensorNetwork Module
open scoped TensorProduct

noncomputable section

namespace Published3.Links.GradedLabels

section DualPair

variable {k : Type*} [Field k] {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
  [Module k Y] {p : X →ₗ[k] Y →ₗ[k] k}

section Families

variable {B : Fin (finrank k X) → X} {B' : Fin (finrank k X) → Y}

/-- The first family of a dual pair with as many members as the dimension is a basis. -/
def basisFst (h : IsDualPair p B B') : Basis (Fin (finrank k X)) k X :=
  basisOfTopLeSpanOfCardEqFinrank B (fun x _ => by
    rw [← h.1 x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (Fintype.card_fin _)

/-- The members of the first basis are those of the first family. -/
theorem coe_basisFst (h : IsDualPair p B B') : ⇑(basisFst h) = B :=
  coe_basisOfTopLeSpanOfCardEqFinrank _ _ _

/-- The members of a dual pair with as many members as the dimension are dual to each other. -/
theorem pairing_apply (h : IsDualPair p B B') (i j : Fin (finrank k X)) :
    p (B i) (B' j) = if i = j then 1 else 0 := by
  have h₁ := (basisFst h).repr_sum_self fun j => p (B i) (B' j)
  have h₂ : (basisFst h).repr (B i) = Finsupp.single i 1 := by
    rw [← congrFun (coe_basisFst h) i, Basis.repr_self]
  rw [coe_basisFst, h.1 (B i), h₂] at h₁
  exact (congrFun h₁ j).symm.trans Finsupp.single_apply

/-- The second family of a dual pair with as many members as the dimension is a basis. -/
def basisSnd (h : IsDualPair p B B') : Basis (Fin (finrank k X)) k Y :=
  Basis.mk (v := B') (Fintype.linearIndependent_iff.2 fun g hg i => by
      have := congrArg (p (B i)) hg
      simpa [pairing_apply h] using this)
    fun y _ => by
      rw [← h.2 y]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The members of the second basis are those of the second family. -/
theorem coe_basisSnd (h : IsDualPair p B B') : ⇑(basisSnd h) = B' :=
  Basis.coe_mk _ _

/-- The bases of a dual pair are dual to each other. -/
theorem pairing_basis (h : IsDualPair p B B') (i j : Fin (finrank k X)) :
    p (basisFst h i) (basisSnd h j) = if i = j then 1 else 0 := by
  rw [coe_basisFst, coe_basisSnd, pairing_apply h]

end Families

/-- Two bases that are dual to each other, extended by zero, are a dual pair. -/
theorem isDualPair_of_basis {n : ℕ} (b : Basis (Fin n) k X) (b' : Basis (Fin n) k Y)
    (h : ∀ i j, p (b i) (b' j) = if i = j then 1 else 0) :
    IsDualPair p (fun i : Fin n => if hi : (i : ℕ) < n then b ⟨i, hi⟩ else 0)
      fun i : Fin n => if hi : (i : ℕ) < n then b' ⟨i, hi⟩ else 0 := by
  simp only [Fin.is_lt, dite_true, Fin.eta]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · conv_rhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • b i) ?_
    conv_lhs => rw [← b.sum_repr x, map_sum, LinearMap.sum_apply]
    simp [-Basis.sum_repr, h]
  · conv_rhs => rw [← b'.sum_repr y]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • b' i) ?_
    conv_lhs => rw [← b'.sum_repr y, map_sum]
    simp [-Basis.sum_repr, h]

end DualPair

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : HQFT.StateSum.Reps k γ)

/-- The multiplicity of a triple of labels is the official fusion multiplicity. -/
theorem rank_eq (a b c : R.Label) : R.rank a b c = fusionCoeff k (R.obj a) (R.obj c) (R.obj b) :=
  rfl

/-- The weight of a label is the official dimension of its object, as a scalar. -/
theorem algebraMap_weight (j : R.Label) :
    algebraMap k (End (𝟙_ C)) (R.weight j) = PivotalCategoryB.dim (R.obj j) :=
  (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C))).apply_symm_apply _

/-- The weight of the positive tetrahedron is the value of the official functional on the members
of the dual bases. -/
theorem gp_eq (a b c d e f : R.Label) (i₀ i₁ i₂ i₃ : ℕ) :
    R.gp a b c d e f i₀ i₁ i₂ i₃ =
      posTetrahedronForm k (R.obj a) (R.obj b) (R.obj c) (R.obj d) (R.obj e) (R.obj f)
        ((R.B' d e c i₀ ⊗ₜ R.B d f b i₁) ⊗ₜ (R.B' e f a i₂ ⊗ₜ R.B c b a i₃)) :=
  rfl

/-- The weight of the negative tetrahedron is the value of the official functional on the members
of the dual bases. -/
theorem gn_eq (a b c d e f : R.Label) (i₀ i₁ i₂ i₃ : ℕ) :
    R.gn a b c d e f i₀ i₁ i₂ i₃ =
      negTetrahedronForm k (R.obj a) (R.obj b) (R.obj c) (R.obj d) (R.obj e) (R.obj f)
        ((R.B d e c i₀ ⊗ₜ R.B' d f b i₁) ⊗ₜ (R.B e f a i₂ ⊗ₜ R.B' c b a i₃)) :=
  rfl

variable (k γ) in
/-- Representatives of the simple objects of every degree. -/
abbrev Representatives : Type (max w' u) :=
  {D : Σ n : G → ℕ, ∀ a, Fin (n a) → C // ∀ a, γ.IsRepresentativeSimples k a (D.2 a)}

/-- The object of a label. -/
abbrev Representatives.obj (D : Representatives k γ) (j : Σ g, Fin (D.1.1 g)) : C :=
  D.1.2 j.1 j.2

/-- The representatives of the data of the proofs. -/
abbrev representatives : Representatives k γ :=
  ⟨⟨R.n, R.S⟩, R.isRepresentative⟩

/-- The dual pairs of families of the proofs, as official dual bases. -/
def fusionBases : FusionBases k (representatives R).obj where
  basis a c b := basisSnd (R.isDualPair a b c)
  dualBasis a c b := basisFst (R.isDualPair a b c)
  trace_comp a c b x y := by
    simp only [eq_comm (a := x)]
    exact pairing_basis (R.isDualPair a b c) y x

/-- Official dual bases of representatives, extended by zero to families indexed by the natural
numbers. -/
def ofFusionBases (D : Representatives k γ) (F : FusionBases k D.obj) :
    HQFT.StateSum.Reps k γ where
  n := D.1.1
  S := D.1.2
  isRepresentative := D.2
  B a b c i :=
    if h : i < fusionCoeff k (D.obj a) (D.obj c) (D.obj b) then F.dualBasis a c b ⟨i, h⟩ else 0
  B' a b c i :=
    if h : i < fusionCoeff k (D.obj a) (D.obj c) (D.obj b) then F.basis a c b ⟨i, h⟩ else 0
  isDualPair a b c := isDualPair_of_basis (F.dualBasis a c b) (F.basis a c b) fun i j =>
    (F.trace_comp a c b j i).trans (if_congr eq_comm rfl rfl)
  B_eq_zero _ _ _ _ h := dif_neg h.not_gt
  B'_eq_zero _ _ _ _ h := dif_neg h.not_gt

/-- The data of the proofs are representatives of the simple objects of every degree with official
dual bases. -/
def equiv : HQFT.StateSum.Reps k γ ≃ Σ D : Representatives k γ, FusionBases k D.obj where
  toFun R := ⟨representatives R, fusionBases R⟩
  invFun D := ofFusionBases D.1 D.2
  left_inv R := by
    obtain ⟨n, S, hS, B, B', hd, h₁, h₂⟩ := R
    refine (HQFT.StateSum.Reps.mk.injEq ..).mpr ⟨rfl, HEq.rfl, heq_of_eq ?_, heq_of_eq ?_⟩
    · funext a b c i
      split_ifs with h
      · exact congrFun (coe_basisFst (hd a b c)) _
      · exact (h₁ a b c i (not_lt.1 h)).symm
    · funext a b c i
      split_ifs with h
      · exact congrFun (coe_basisSnd (hd a b c)) _
      · exact (h₂ a b c i (not_lt.1 h)).symm
  right_inv D := by
    obtain ⟨D, F, F', h⟩ := D
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine (FusionBases.mk.injEq ..).mpr ⟨?_, ?_⟩ <;> funext a c b <;>
      refine Basis.eq_of_apply_eq fun i => ?_
    · exact (congrFun (coe_basisSnd _) i).trans (dif_pos i.2)
    · exact (congrFun (coe_basisFst _) i).trans (dif_pos i.2)

end Published3.Links.GradedLabels
