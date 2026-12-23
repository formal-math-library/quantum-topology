import Canon.Lemmas.DerivedGeometry.Covectors.SmoothLocal
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Eigenvectors
import Canon.Lemmas.LaurentPolynomial.GradedAlgebra
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCohomology
import Canon.Lemmas.SatakeTheory.VacuumChart.DualFrame

/-!
# Eigenvectors of the Euler operator in the modules of a crystal

The multiplicative group acts on a chart around an affine space. The modules of a crystal on the
chart are equivariant, so they are spanned by eigenvectors of the Euler operator.

## Main results

* `DerivedGeometry.ClassicalPrestack.Scaling.exists_algEquiv`: the action on a product with the
  multiplicative group.
* `DerivedGeometry.ClassicalPrestack.Scaling.exists_derivation`: the derivation along the fibres.
* `DerivedGeometry.ClassicalPrestack.Scaling.euler_apply`: the Euler operator on functions.
* `SatakeTheory.CoarseFunctor.Joint.closure_eigenvectors_operator`,
  `SatakeTheory.CoarseFunctor.Joint.closure_eigenvectors`: the eigenvectors span.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open scoped LaurentPolynomial

/-- **The action on the product** of a point with the multiplicative group: the projection `j` and
the action `a` are both projections of a product. -/
theorem DerivedGeometry.ClassicalPrestack.Scaling.exists_algEquiv {k : Type u} [Field k]
    {X : ClassicalPrestack k} {w : X.obj} (s : Scaling w) :
    ∃ (w' : X.obj) (j a : w ⟶ w') (E E' : (X.p.obj w)[T;T⁻¹] ≃ₐ[k] X.p.obj w'),
      (∀ r, E (.C r) = (X.p.map j).hom r) ∧ (∀ r, E' (.C r) = (X.p.map a).hom r) ∧
        (∀ n, E' (.T n) = E (.T n)) ∧
          (∀ n, ∀ r ∈ s.functionWeight n, (X.p.map a).hom r = E (.C r * .T n)) ∧
            ∃ t : (X.p.obj w')ˣ, ↑t = E (.T 1) ∧ a = s.smul t j := by
  obtain ⟨w', j, e, hj⟩ := X.exists_lift_iso w (S := .of k (X.p.obj w)[T;T⁻¹])
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj w) (X.p.obj w)[T;T⁻¹]))
  let E : (X.p.obj w)[T;T⁻¹] ≃ₐ[k] X.p.obj w' := CommAlgCat.algEquivOfIso e
  have hE (r) : E (.C r) = (X.p.map j).hom r := (congrArg (fun f => f.hom r) hj).symm
  let t : Multiplicative ℤ →* (X.p.obj w')ˣ :=
    ((E : (X.p.obj w)[T;T⁻¹] →* X.p.obj w').comp (AddMonoidAlgebra.of (X.p.obj w) ℤ)).toHomUnits
  have ht (n : ℤ) : (↑(t (.ofAdd 1) ^ n) : X.p.obj w') = E (.T n) := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  let a : w ⟶ w' := s.smul (t (.ofAdd 1)) j
  have ha (n : ℤ) (r) (hr : r ∈ s.functionWeight n) :
      (X.p.map a).hom r = E (.C r * .T n) := by
    rw [hr, ht, ← hE, ← map_mul, mul_comm]
  obtain ⟨σ, hσ, hσT⟩ := LaurentPolynomial.exists_algEquiv
    (α := E.symm.toAlgHom.comp (X.p.map a).hom) (top_unique (s.iSup_functionWeight ▸
      iSup_le fun n r hr => Submodule.subset_span ⟨n, (E.symm_apply_eq).2 (ha n r hr)⟩))
  exact ⟨w', j, a, E, σ.trans E, hE, fun r => (congrArg E (hσ r)).trans (E.apply_symm_apply _),
    fun n => congrArg E (hσT n), ha, t (.ofAdd 1), rfl, rfl⟩

/-- **The derivation along the fibres** of the product extends the operators that multiply functions
by their weights. -/
theorem DerivedGeometry.ClassicalPrestack.Scaling.exists_derivation {k : Type u} [Field k]
    {X : ClassicalPrestack k} {w w' : X.obj} (s : Scaling w) {j a : w ⟶ w'}
    {E : (X.p.obj w)[T;T⁻¹] ≃ₐ[k] X.p.obj w'} (hj : ∀ r, E (.C r) = (X.p.map j).hom r)
    (ha : ∀ n, ∀ r ∈ s.functionWeight n, (X.p.map a).hom r = E (.C r * .T n)) :
    ∃ θ : Derivation k (X.p.obj w') (X.p.obj w'), (∀ r, θ ((X.p.map j).hom r) = 0) ∧
      (∀ (n : ℤ) b, θ (E (.T n) * b) = E (.T n) * (n • b + θ b)) ∧
        (∀ n, ∀ r ∈ s.functionWeight n, θ ((X.p.map a).hom r) = n • (X.p.map a).hom r) ∧
          ∀ D : X.p.obj w →ₗ[k] X.p.obj w, (∀ n, ∀ r ∈ s.functionWeight n, D r = n • r) →
            ∀ r, θ ((X.p.map a).hom r) = (X.p.map a).hom (D r) := by
  obtain ⟨θ, hθC, hθT⟩ := LaurentPolynomial.exists_derivation E
  have h (n : ℤ) (r) (hr : r ∈ s.functionWeight n) :
      θ ((X.p.map a).hom r) = n • (X.p.map a).hom r := by
    rw [ha n r hr, map_mul, θ.leibniz, hθC, hθT, smul_zero, add_zero, smul_eq_mul, mul_smul_comm]
  refine ⟨θ, fun r => hj r ▸ hθC r, fun n b => ?_, h, fun D hD r => ?_⟩
  · rw [θ.leibniz, hθT, smul_eq_mul, smul_eq_mul, mul_add, mul_smul_comm, mul_smul_comm, add_comm,
      mul_comm b]
  · have hr : r ∈ ⨆ m, s.functionWeight m := s.iSup_functionWeight ▸ trivial
    induction hr using Submodule.iSup_induction' with
    | zero => simp only [map_zero]
    | add r r' _ _ h h' => simp only [map_add, h, h']
    | mem m r hr => rw [h m r hr, hD m r hr, map_zsmul]

/-- A derivation of a larger algebra that multiplies coordinates by integers extends their Euler
operator. -/
private theorem derivation_eq_euler {k A B : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] {n : ℕ} {c : CoordinateSystem k A (Fin n)} {φ : A →ₐ[k] B}
    {θ : Derivation k B B} {x : Fin n → A} {μ : Fin n → ℤ}
    (hx : ∀ i l, c.deriv i (x l) = if i = l then 1 else 0)
    (h : ∀ l, θ (φ (x l)) = μ l • φ (x l)) (r : A) :
    θ (φ r) = φ ((∑ l, μ l • (mulOperator (k := k) (x l) * c.derivOperator l)).1 r) := by
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have h1 : (∑ l, μ l • (mulOperator (k := k) (x l) * c.derivOperator l)).1 r =
      ∑ l, μ l • (x l * c.deriv l r) := by
    refine (congrArg (fun f : Module.End k A => f r)
      (map_sum (differentialOperators k A).val _ _)).trans ?_
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun l _ =>
      LinearMap.congr_fun (map_zsmul (differentialOperators k A).val (μ l) _) r
  have h2 (l : Fin n) : θ (φ (x l)) = θ (φ (c.coord l)) := by
    refine (c.deriv_algebraMap θ (x l)).trans ((Finset.sum_eq_single l (fun i _ hi => ?_)
      fun h => absurd (Finset.mem_univ l) h).trans ?_)
    · refine (congrArg (φ · * _) ((hx i l).trans (if_neg hi))).trans ?_
      rw [map_zero, zero_mul]
    · refine (congrArg (φ · * _) ((hx l l).trans (if_pos rfl))).trans ?_
      rw [map_one, one_mul]
      rfl
  refine Eq.trans ?_ (congrArg φ h1).symm
  rw [map_sum]
  refine (c.deriv_algebraMap θ r).trans (Finset.sum_congr rfl fun l _ => ?_)
  refine (congrArg (φ (c.deriv l r) * ·) ((h2 l).symm.trans (h l))).trans ?_
  rw [map_zsmul, map_mul, mul_smul_comm, mul_comm (φ _)]

/-- **The Euler operator** of coordinates with weights multiplies functions by their weights. -/
theorem DerivedGeometry.ClassicalPrestack.Scaling.euler_apply {k : Type u} [Field k] [CharZero k]
    {X : ClassicalPrestack k} {w : X.obj} {n : ℕ} {c : CoordinateSystem k (X.p.obj w) (Fin n)}
    (s : Scaling w) {x : Fin n → X.p.obj w} {μ : Fin n → ℤ}
    (hx : ∀ i l, c.deriv i (x l) = if i = l then 1 else 0) (hμ : ∀ l, x l ∈ s.functionWeight (μ l))
    {m : ℤ} {r : X.p.obj w} (hr : r ∈ s.functionWeight m) :
    (∑ l, μ l • (mulOperator (k := k) (x l) * c.derivOperator l)).1 r = m • r := by
  obtain ⟨w', j, a, E, E', hj, ha, -, hw, -⟩ := s.exists_algEquiv
  obtain ⟨θ, -, -, hθ, -⟩ := s.exists_derivation hj hw
  refine LaurentPolynomial.injective_of_algEquiv ha ((derivation_eq_euler hx
    (fun l => hθ _ _ (hμ l)) r).symm.trans ((hθ m r hr).trans ?_))
  exact (map_zsmul (X.p.map a).hom m r).symm

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] SmoothCrystals.functionsModule

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k}

/-- The modules of a crystal at a point over a smooth chart have generators that are killed by the
derivations along the fibres. -/
private theorem exists_generators_of_derivation {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)]
    [Algebra.Smooth k (X.p.obj w')] {j : w ⟶ w'} (hj : (X.p.map j).hom.toRingHom.Smooth)
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) (i : ℤ)
    {P : differentialOperators k (X.p.obj w')} (hP : P.1 1 = 0)
    (hPj : ∀ s r, P.1 (s * (X.p.map j).hom r) = P.1 s * (X.p.map j).hom r) :
    ∃ g : (chartCohomology w i).obj F → (chartCohomology w' i).obj F,
      Submodule.span (X.p.obj w') (Set.range g) = ⊤ ∧ ∀ x, P • g x = 0 := by
  let _ := (X.p.map j).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    .of_algebraMap_eq fun c => ((X.p.map j).hom.commutes c).symm
  obtain ⟨e⟩ := nonempty_chartCohomology_iso i j hj
  obtain ⟨g, hg, h⟩ := SmoothCrystals.exists_generators (e.app F)
  refine ⟨g, hg, fun x => ?_⟩
  have h1 := h P hPj 1 x
  rwa [hP, zero_smul, one_smul] at h1

variable {w : X.obj} [Algebra.Smooth k (X.p.obj w)]

/-- **Eigenvectors of an operator** that multiplies functions by their weights span the modules of a
crystal. -/
theorem closure_eigenvectors_operator (s : ClassicalPrestack.Scaling w)
    {D : differentialOperators k (X.p.obj w)} (hD : ∀ m, ∀ r ∈ s.functionWeight m, D.1 r = m • r)
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) (i : ℤ) :
    AddSubgroup.closure {x : (chartCohomology w i).obj F | ∃ ν : ℤ, D • x = ν • x} = ⊤ := by
  obtain ⟨w', j, a, E, E', hj, ha, hT, hw, -⟩ := s.exists_algEquiv
  have hjs := LaurentPolynomial.smooth_of_algEquiv hj
  have has := LaurentPolynomial.smooth_of_algEquiv ha
  have : Algebra.Smooth k (X.p.obj w') := smooth_of_smooth_map hjs
  obtain ⟨θ, hθj, hθT, hθa, hθ⟩ := s.exists_derivation hj hw
  specialize hθ D.1 hD
  let P : differentialOperators k (X.p.obj w') :=
    ⟨(θ : X.p.obj w' →ₗ[k] X.p.obj w'), 1, Derivation.isDifferentialOperatorLE_one _⟩
  obtain ⟨g, hg, hg0⟩ := exists_generators_of_derivation hjs F i (P := P) θ.map_one_eq_zero
    fun s r => by
      change θ (s * (X.p.map j).hom r) = θ s * (X.p.map j).hom r
      rw [θ.leibniz, hθj, smul_zero, zero_add, smul_eq_mul, mul_comm]
  let _ := (X.p.map a).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    .of_algebraMap_eq fun c => ((X.p.map a).hom.commutes c).symm
  obtain ⟨e⟩ := nonempty_chartCohomology_iso i a has
  obtain ⟨b, hb⟩ := LaurentPolynomial.exists_basis ha
  refine SmoothCrystals.closure_eigenvectors (e.app F) b (θ := P) hθ
    (fun n r => by rw [hb, hT]; exact hθT n r) hg hg0 ((AddSubgroup.eq_top_iff' _).2 fun r => ?_)
  have hr : r ∈ ⨆ m, s.functionWeight m := s.iSup_functionWeight ▸ trivial
  induction hr using Submodule.iSup_induction' with
  | zero => exact zero_mem _
  | add r r' _ _ h h' => exact add_mem h h'
  | mem m r hr =>
    refine AddSubgroup.subset_closure ⟨m, fun r' => LaurentPolynomial.injective_of_algEquiv ha
      ((hθ _).symm.trans ?_)⟩
    rw [map_mul, θ.leibniz, hθa m r hr, map_mul, map_add, map_zsmul, hθ, smul_eq_mul, smul_eq_mul,
      mul_smul_comm, mul_add, mul_smul_comm, add_comm, mul_comm ((X.p.map a).hom r')]

variable {n : ℕ} {c : CoordinateSystem k (X.p.obj w) (Fin n)}
  (W : c.differentialFrame.WeightedCoordinates k) {q : ℤ}

/-- **Eigenvectors of the Euler operator** of an action of the multiplicative group span the modules
of a crystal. -/
theorem closure_eigenvectors_scaling (s : ClassicalPrestack.Scaling w)
    (hW : ∀ l, W.coord l ∈ s.functionWeight (q * W.weight l))
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) (i : ℤ) :
    AddSubgroup.closure {x : (chartCohomology w i).obj F |
      ∃ ν : ℤ, q • W.euler • x = ν • x} = ⊤ := by
  have h : ∑ l, (q * W.weight l) • (mulOperator (k := k) (W.coord l) * c.derivOperator l) =
      (q : differentialOperators k (X.p.obj w)) * W.euler := by
    rw [← zsmul_eq_mul, DifferentialFrame.WeightedCoordinates.euler, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_smul _ _ _
  have key := closure_eigenvectors_operator s
    (D := (q : differentialOperators k (X.p.obj w)) * W.euler)
    (fun m r hr => h ▸ s.euler_apply W.der_coord hW hr) F i
  refine (congrArg AddSubgroup.closure (Set.ext fun x => exists_congr fun ν => ?_)).trans key
  exact iff_of_eq (congrArg (· = ν • x) ((Int.cast_smul_eq_zsmul _ q _).symm.trans
    (mul_smul _ _ x).symm))

/-- **Eigenvectors of the Euler operator** span the modules of a crystal on a chart around an affine
space. -/
theorem closure_eigenvectors {a : X.obj} (S : SliceChart X a n) {c : Fin n → k}
    (hc : ∀ i, S.weight i ≠ 1 → c i = 0) (F : StableHomotopy (isStableCategory_qcoh X.deRham))
    (i : ℤ) : haveI := S.smooth
    AddSubgroup.closure {x : (chartCohomology S.point i).obj F |
      ∃ μ : ℤ, S.scale • (S.weightedCoordinates hc).euler • x = μ • x} = ⊤ :=
  have := S.smooth
  closure_eigenvectors_scaling (S.weightedCoordinates hc) S.scaling S.coord_mem F i

end SatakeTheory.CoarseFunctor.Joint

end
