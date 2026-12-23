/-
Points near a closed orbit with trivially acting stabiliser.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.Average
import Canon.Lemmas.ShortProofs.GoodLocus.Birational
import Canon.Lemmas.ShortProofs.GoodLocus.OrbitMap
import Canon.Lemmas.Unicity.Density
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Closed orbits with trivially acting stabiliser form an open set of the quotient

A connected linearly reductive group acts on an affine scheme in characteristic zero; `x` is a
point with closed orbit whose stabiliser acts trivially.  The matrix of the action on a finite
stable space of generators is then a function on the orbit.  Averaging gives a matrix of functions
`F` with `F (y g) = F y * n g` and `F x = 1`.  Where an invariant supported in `det F ≠ 0` is not
zero, orbits are closed and stabilisers act trivially.

## Main results

* `ShortProofs.GoodLocus.exists_invariant_forall_closedOrbit`.
-/

noncomputable section

open Coalgebra TensorProduct AffineGroup Matrix

namespace ShortProofs.GoodLocus

variable {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- The orbit of `x` is closed: every point at which the functions vanishing on the orbit vanish
is a translate of `x`. -/
def IsClosedOrbit (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] k) : Prop :=
  ∀ χ : A →ₐ[k] k, (∀ a, orbitMap hP x a = 0 → χ a = 0) →
    ∃ g : Points k H k, χ = x.comp (hP.point g.hom)

/-- The stabiliser of `x` acts trivially. -/
def HasTrivialStabilizer (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] k) : Prop :=
  ∀ g : Points k H k, x.comp (hP.point g.hom) = x → hP.point g.hom = AlgHom.id k A

/-- A generating family of `A` on which the points act by the matrix `n`. -/
structure ActionMatrix (hP : P.IsAlgebraCoaction) (ι : Type*) [Fintype ι] where
  /-- The generators. -/
  gen : ι → A
  /-- The matrix. -/
  mat : Matrix ι ι H
  adjoin_gen : Algebra.adjoin k (Set.range gen) = ⊤
  linearIndependent_gen : LinearIndependent k gen
  point_gen : ∀ (g : Points k H k) j, hP.point g.hom (gen j) = ∑ i, g.hom (mat i j) • gen i

/-- A finitely generated comodule algebra has an action matrix. -/
theorem exists_actionMatrix (hP : P.IsAlgebraCoaction) [Algebra.FiniteType k A] :
    ∃ d : ℕ, Nonempty (ActionMatrix hP (Fin d)) := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k A).out
  obtain ⟨W, hsW, hfin, hW⟩ : ∃ W : Submodule k A, (∀ x ∈ s, x ∈ W) ∧ Module.Finite k W ∧
      P.IsStable W := by
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, by simp, inferInstance, fun x hx => by
        rw [(Submodule.mem_bot k).1 hx, map_zero]; exact zero_mem _⟩
    | insert x t _ ih =>
      obtain ⟨W, hW1, hW2, hW3⟩ := ih
      obtain ⟨U, hU1, hU2, hU3⟩ := P.exists_finite_stable x
      refine ⟨U ⊔ W, fun y hy => ?_, inferInstance, hU3.sup hW3⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact Submodule.mem_sup_left hU1
      · exact Submodule.mem_sup_right (hW1 y hy)
  let b := Module.finBasis k W
  choose z hz using fun j => hW _ (b j).2
  refine ⟨_, ⟨⟨fun j => (b j : A), fun i j => TensorProduct.lid k H ((b.coord i).rTensor H (z j)),
    ?_, ?_, fun g j => ?_⟩⟩⟩
  · rw [eq_top_iff, ← hs, Algebra.adjoin_le_iff]
    intro x hx
    refine Algebra.span_le_adjoin k _ ?_
    have : Submodule.span k (Set.range fun j => (b j : A)) = W := by
      rw [show (fun j => (b j : A)) = W.subtype ∘ b from rfl, Set.range_comp, Submodule.span_image,
        b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [this]
    exact hsW x hx
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · have key : ∀ w : W ⊗[k] H, TensorProduct.rid k W (g.hom.toLinearMap.lTensor W w) =
        ∑ i, g.hom (TensorProduct.lid k H ((b.coord i).rTensor H w)) • b i := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv, add_smul, Finset.sum_add_distrib]
      | tmul v h =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, map_smul, AlgHom.toLinearMap_apply, Module.Basis.coord_apply,
          smul_eq_mul]
        simp_rw [mul_comm (b.repr v _), ← smul_smul, ← Finset.smul_sum, b.sum_repr]
    rw [RightComodule.IsAlgebraCoaction.point_apply, RightComodule.reynolds_apply, ← hz j,
      RightComodule.rid_lTensor_rTensor, key, map_sum]
    simp only [map_smul, Submodule.subtype_apply]

namespace ActionMatrix

variable {ι : Type*} [Fintype ι] {hP : P.IsAlgebraCoaction} (M : ActionMatrix hP ι)

/-- Coefficients on the generators are unique. -/
theorem coeff_eq {c c' : ι → k} (h : ∑ l, c l • M.gen l = ∑ l, c' l • M.gen l) (i : ι) :
    c i = c' i :=
  sub_eq_zero.1 <| Fintype.linearIndependent_iff.1 M.linearIndependent_gen (fun l => c l - c' l)
    (by simp [sub_smul, Finset.sum_sub_distrib, h]) i

/-- A point with identity matrix acts trivially. -/
theorem point_eq_id [DecidableEq ι] {g : Points k H k} (h : M.mat.map g.hom = 1) :
    hP.point g.hom = AlgHom.id k A := by
  refine AlgHom.ext_of_adjoin_eq_top M.adjoin_gen ?_
  rintro _ ⟨j, rfl⟩
  rw [M.point_gen]
  have hij : ∀ i, g.hom (M.mat i j) = (1 : Matrix ι ι k) i j := fun i => by
    rw [← h]; rfl
  simp [hij, Matrix.one_apply]

/-- Points that act alike have the same matrix. -/
theorem map_eq_of_point_eq {g g' : Points k H k} (h : hP.point g.hom = hP.point g'.hom) :
    M.mat.map g.hom = M.mat.map g'.hom := by
  ext i j
  have e := (M.point_gen g j).symm.trans ((DFunLike.congr_fun h (M.gen j)).trans (M.point_gen g' j))
  exact M.coeff_eq e i

/-- The matrix is multiplicative. -/
theorem map_mul_points (f g : Points k H k) :
    M.mat.map (f * g).hom = M.mat.map f.hom * M.mat.map g.hom := by
  ext i j
  have e : ∑ l, (f * g).hom (M.mat l j) • M.gen l =
      ∑ l, (M.mat.map f.hom * M.mat.map g.hom) l j • M.gen l := by
    rw [← M.point_gen, point_mul, AlgHom.comp_apply, M.point_gen, map_sum]
    simp only [map_smul, M.point_gen, Finset.smul_sum, smul_smul, Matrix.mul_apply,
      Matrix.map_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  exact M.coeff_eq e i

/-- The matrix of the unit. -/
theorem map_one_point [DecidableEq ι] : M.mat.map (1 : Points k H k).hom = 1 := by
  ext i j
  have e : ∑ l, (1 : Points k H k).hom (M.mat l j) • M.gen l =
      ∑ l, (1 : Matrix ι ι k) l j • M.gen l := by
    rw [← M.point_gen, point_one]
    simp [Matrix.one_apply]
  exact M.coeff_eq e i

/-- Right translation of an entry. -/
theorem apply_reynolds_mat (g h : Points k H k) (i j : ι) :
    g.hom ((RightComodule.self k H).reynolds h.hom.toLinearMap (M.mat i j)) =
      g.hom (∑ l, h.hom (M.mat l j) • M.mat i l) := by
  rw [apply_reynolds_self, map_sum]
  have := congrFun (congrFun (M.map_mul_points g h) i) j
  simp only [Matrix.map_apply, Matrix.mul_apply] at this
  simp [this, mul_comm]

end ActionMatrix

variable [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H]

/-- Two functions with the same values at the points are equal. -/
theorem ext_points {a b : H} (h : ∀ g : Points k H k, g.hom a = g.hom b) : a = b :=
  sub_eq_zero.1 <| MvPolynomial.eq_zero_of_forall_algHom_apply_eq_zero (k := k) fun χ => by
    rw [map_sub, sub_eq_zero]
    exact h (Points.of χ)

/-- Two vectors with the same images at the translates of `x` have the same orbit function. -/
theorem orbitMap_ext (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] k) {a b : A}
    (h : ∀ g : Points k H k, x (hP.point g.hom a) = x (hP.point g.hom b)) :
    orbitMap hP x a = orbitMap hP x b :=
  ext_points fun g => by rw [apply_orbitMap, apply_orbitMap, h]

variable [CharZero k] [Algebra.FiniteType k A]

/-- **The matrix of the action is a function on a closed orbit with trivially acting
stabiliser.** -/
theorem mat_mem_range {ι : Type*} [Fintype ι] {hP : P.IsAlgebraCoaction}
    (M : ActionMatrix hP ι) {x : A →ₐ[k] k} (hcl : IsClosedOrbit hP x)
    (hst : HasTrivialStabilizer hP x) (i j : ι) : M.mat i j ∈ (orbitMap hP x).range := by
  classical
  let R := (orbitMap hP x).range
  have hfrac : ∀ i j, ∃ r ∈ R, r ≠ 0 ∧ r * M.mat i j ∈ R := fun i j =>
    exists_fraction_of_forall_eq R (M.mat i j) fun g g' hgg => by
      have hx : x.comp (hP.point g) = x.comp (hP.point g') := AlgHom.ext fun a => by
        have := hgg _ ⟨a, rfl⟩
        exact (apply_orbitMap hP x (Points.of g) a).symm.trans
          (this.trans (apply_orbitMap hP x (Points.of g') a))
      let u : Points k H k := Points.of g
      let v : Points k H k := Points.of g'
      have h1 : x.comp (hP.point (v * u⁻¹).hom) = x := by
        rw [point_mul, ← AlgHom.comp_assoc, show x.comp (hP.point v.hom) = x.comp (hP.point u.hom)
          from hx.symm, AlgHom.comp_assoc, ← point_mul, mul_inv_cancel, point_one, AlgHom.comp_id]
      have h2 := hst _ h1
      have h3 : hP.point v.hom = hP.point u.hom := by
        rw [show v = v * u⁻¹ * u by group, point_mul, h2, AlgHom.id_comp]
      exact (congrFun (congrFun (M.map_eq_of_point_eq h3) i) j).symm
  choose r hr hr0 hrm using hfrac
  let J : Ideal A :=
    { carrier := {a | ∀ i j, orbitMap hP x a * M.mat i j ∈ R}
      add_mem' := fun ha hb i j => by rw [map_add, add_mul]; exact add_mem (ha i j) (hb i j)
      zero_mem' := fun i j => by rw [map_zero, zero_mul]; exact zero_mem R
      smul_mem' := fun c a ha i j => by
        rw [smul_eq_mul, map_mul, mul_assoc]; exact mul_mem ⟨c, rfl⟩ (ha i j) }
  suffices hJ : J = ⊤ by
    have := (Ideal.eq_top_iff_one J).1 hJ i j
    rwa [map_one, one_mul] at this
  by_contra hne
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
  obtain ⟨χ, hχ⟩ := Unicity.exists_algHom_ker_eq (k := k) m
  have hker : ∀ a ∈ J, χ a = 0 := fun a ha => RingHom.mem_ker.1 (hχ.symm ▸ hJm ha)
  obtain ⟨g, hg⟩ := hcl χ fun a ha => hker a fun i j => by rw [ha, zero_mul]; exact zero_mem R
  -- all common denominators vanish at `g`, hence, translating, everywhere
  let a₀ : A := ∏ p : ι × ι, (hr p.1 p.2).choose
  have ha₀ : orbitMap hP x a₀ = ∏ p : ι × ι, r p.1 p.2 := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun p _ => (hr p.1 p.2).choose_spec
  have ha₀J : a₀ ∈ J := fun i j => by
    rw [ha₀, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (i, j)), mul_assoc]
    exact mul_mem (prod_mem fun p _ => hr p.1 p.2) (hrm i j)
  have htrans : ∀ h : Points k H k, hP.point h.hom a₀ ∈ J := fun h i j => by
    have hmem : orbitMap hP x a₀ * (RightComodule.self k H).reynolds h⁻¹.hom.toLinearMap
        (M.mat i j) ∈ R := by
      rw [ext_points fun g : Points k H k => M.apply_reynolds_mat g h⁻¹ i j, Finset.mul_sum]
      exact sum_mem fun l _ => by
        rw [mul_smul_comm]; exact Subalgebra.smul_mem _ (ha₀J i l) _
    obtain ⟨c, hc⟩ := hmem
    refine ⟨hP.point h.hom c, ext_points (k := k) fun g => ?_⟩
    change g.hom (orbitMap hP x (hP.point h.hom c)) = _
    rw [apply_orbitMap_point, show orbitMap hP x c = _ from hc, map_mul, map_mul,
      apply_orbitMap_point, apply_reynolds_self, mul_assoc, mul_inv_cancel, mul_one]
  refine absurd ?_ (Finset.prod_ne_zero_iff.2 fun (p : ι × ι) (_ : p ∈ Finset.univ) => hr0 p.1 p.2)
  rw [← ha₀]
  refine ext_points (k := k) fun f => ?_
  have := hker _ (htrans (g⁻¹ * f))
  rw [hg, AlgHom.comp_apply, ← apply_orbitMap, apply_orbitMap_point, mul_inv_cancel_left] at this
  rw [this, map_zero]

/-- A matrix of functions on `A` that transforms by the action matrix and is `1` at `x`. -/
theorem exists_transforming_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {hP : P.IsAlgebraCoaction} (M : ActionMatrix hP ι) {x : A →ₐ[k] k}
    (hcl : IsClosedOrbit hP x) (hst : HasTrivialStabilizer hP x) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) :
    ∃ F : Matrix ι ι A, F.map x = 1 ∧ ∀ g : Points k H k,
      F.map (hP.point g.hom) = F * M.mat.map fun m => algebraMap k A (g.hom m) := by
  let o := (orbitMap hP x).toLinearMap
  let S := RightComodule.self k H
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend (p := LinearMap.range o) LinearMap.id
  obtain ⟨s, hs⟩ := o.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict o)
  let L : H →ₗ[k] A := s ∘ₗ π
  have hoL : ∀ a, o (L (o a)) = o a := fun a => by
    have h1 : π (o a) = ⟨o a, ⟨a, rfl⟩⟩ := LinearMap.congr_fun hπ ⟨o a, ⟨a, rfl⟩⟩
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hs ⟨o a, ⟨a, rfl⟩⟩)
    simpa [L, h1] using h2
  let φ : H →ₗ[k] A := S.averageMap P μ L
  have hoeq := isEquivariant_orbitMap hP x
  have hφo : ∀ w ∈ (orbitMap hP x).range, orbitMap hP x (φ w) = w := by
    rintro _ ⟨a, rfl⟩
    have h1 := LinearMap.congr_fun (hoeq.averageMap_comp (P := S) μ L) (o a)
    have h2 := LinearMap.congr_fun
      ((RightComodule.IsEquivariant.averageMap_eq
        (show S.IsEquivariant S LinearMap.id from LinearMap.ext fun y => by simp) hμ)) (o a)
    refine h1.trans (Eq.trans ?_ h2)
    simp only [RightComodule.averageMap, LinearMap.comp_apply, o, AlgHom.toLinearMap_apply]
    rw [show S.coact (orbitMap hP x a) = _ from (hoeq.apply a).symm]
    induction P.coact a using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u h => simp [show orbitMap hP x (L (orbitMap hP x u)) = _ from hoL u, S, o]
  refine ⟨Matrix.of fun i j => φ (M.mat i j), ?_, fun g => ?_⟩
  · ext i j
    rw [Matrix.map_apply, Matrix.of_apply]
    have := congrArg (1 : Points k H k).hom (hφo _ (mat_mem_range M hcl hst i j))
    rw [apply_orbitMap, point_one] at this
    rw [show x (φ (M.mat i j)) = _ from this]
    exact congrFun (congrFun M.map_one_point i) j
  · ext i j
    rw [Matrix.map_apply, Matrix.of_apply, RightComodule.IsAlgebraCoaction.point_apply,
      ← (RightComodule.isEquivariant_averageMap S P hμ L).reynolds_apply,
      ext_points fun f : Points k H k => M.apply_reynolds_mat f g i j, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Matrix.map_apply, Matrix.of_apply, Algebra.smul_def, mul_comm]

/-- **Nearby orbits are closed with trivially acting stabiliser.**  Let `x` have a closed orbit and
a stabiliser that acts trivially.  Some invariant is not zero at `x`, and every point where it is
not zero has these two properties. -/
theorem exists_invariant_forall_closedOrbit (hP : P.IsAlgebraCoaction) {x : A →ₐ[k] k}
    (hcl : IsClosedOrbit hP x) (hst : HasTrivialStabilizer hP x) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) :
    ∃ f ∈ P.invariants, x f ≠ 0 ∧ ∀ y : A →ₐ[k] k, y f ≠ 0 →
      IsClosedOrbit hP y ∧ HasTrivialStabilizer hP y := by
  classical
  obtain ⟨d, ⟨M⟩⟩ := exists_actionMatrix hP
  obtain ⟨F, hFx, hF⟩ := exists_transforming_matrix M hcl hst hμ
  have hFy : ∀ (y : A →ₐ[k] k) (g : Points k H k),
      F.map (y.comp (hP.point g.hom)) = F.map y * M.mat.map g.hom := fun y g => by
    rw [show F.map (y.comp (hP.point g.hom)) = (F.map (hP.point g.hom)).map y from rfl, hF,
      Matrix.map_mul, Matrix.map_map]
    congr 2
    funext m
    exact AlgHom.commutes y _
  have hdet : ∀ g : Points k H k, IsUnit (M.mat.map g.hom).det := fun g =>
    IsUnit.of_mul_eq_one (M.mat.map g⁻¹.hom).det (by
      rw [← Matrix.det_mul, ← M.map_mul_points, mul_inv_cancel, M.map_one_point, Matrix.det_one])
  have hdety : ∀ (y : A →ₐ[k] k) (g : Points k H k),
      y (hP.point g.hom F.det) = y F.det * (M.mat.map g.hom).det := fun y g => by
    rw [← AlgHom.comp_apply, AlgHom.map_det, AlgHom.map_det, AlgHom.mapMatrix_apply,
      AlgHom.mapMatrix_apply, hFy, Matrix.det_mul]
  -- an element that is `1` on the orbit of `x` and divisible by `det F`
  obtain ⟨a, ha⟩ : ∃ a, orbitMap hP x (a * F.det) = 1 := by
    by_contra hne
    have htop : Ideal.span {F.det} ⊔ RingHom.ker (orbitMap hP x) ≠ ⊤ := fun h => by
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h)
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hu
      refine hne ⟨a, ?_⟩
      rw [← map_one (orbitMap hP x), ← huv, map_add, RingHom.mem_ker.1 hv, add_zero]
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
    obtain ⟨χ, hχ⟩ := Unicity.exists_algHom_ker_eq (k := k) m
    have hker : ∀ b ∈ m, χ b = 0 := fun b hb => RingHom.mem_ker.1 (hχ.symm ▸ hb)
    obtain ⟨g, hg⟩ := hcl χ fun b hb => hker b (hle (Submodule.mem_sup_right hb))
    have h0 := hker F.det (hle (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)))
    rw [hg, AlgHom.comp_apply, hdety, AlgHom.map_det, AlgHom.mapMatrix_apply, hFx,
      Matrix.det_one, one_mul] at h0
    exact (hdet g).ne_zero h0
  refine ⟨P.reynolds μ (a * F.det), P.reynolds_mem_invariants hμ _, ?_, fun y hy => ?_⟩
  · rw [← apply_orbitMap_linear hP, ha, hμ.map_one]
    exact one_ne_zero
  have hd : y F.det ≠ 0 := fun h0 => hy <| by
    have : orbitMap hP y F.det = 0 := ext_points fun g => by
      rw [apply_orbitMap, hdety, h0, zero_mul, map_zero]
    rw [← apply_orbitMap_linear hP, map_mul, this, mul_zero, map_zero]
  let N := F.map y
  have hN : IsUnit N.det := by
    rw [isUnit_iff_ne_zero]
    rwa [AlgHom.map_det] at hd
  refine ⟨fun χ hχ => ?_, fun g hg => M.point_eq_id ?_⟩
  swap
  · have := hFy y g
    rw [hg] at this
    exact ((Matrix.isUnit_iff_isUnit_det N).2 hN).mul_left_cancel (this.symm.trans (mul_one N).symm)
  -- the polynomial relations between the entries of `M.mat` hold at `N⁻¹ * F χ`
  have hχd : χ F.det ≠ 0 := fun h0 => by
    have hinv := P.reynolds_mem_invariants hμ (a * F.det)
    have h1 := hχ (P.reynolds μ (a * F.det) - algebraMap k A (y (P.reynolds μ (a * F.det))))
      (ext_points fun g => by
        rw [apply_orbitMap, map_sub, AlgHom.commutes, map_sub, AlgHom.commutes,
          RightComodule.IsAlgebraCoaction.point_apply,
          RightComodule.reynolds_point_of_mem_invariants P g.hom hinv, map_zero]
        exact sub_self _)
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at h1
    refine hy (h1.symm.trans ?_)
    have : orbitMap hP χ F.det = 0 := ext_points fun g => by
      rw [apply_orbitMap, hdety, h0, zero_mul, map_zero]
    rw [← apply_orbitMap_linear hP, map_mul, this, mul_zero, map_zero]
  let G : Matrix (Fin d) (Fin d) A := (N⁻¹).map (algebraMap k A) * F
  let T : Matrix (Fin d) (Fin d) k := N⁻¹ * F.map χ
  have hGy : ∀ p : Fin d × Fin d, orbitMap hP y (G p.1 p.2) = M.mat p.1 p.2 := fun p =>
    ext_points fun g => by
      rw [apply_orbitMap]
      have : G.map (y.comp (hP.point g.hom)) = M.mat.map g.hom := by
        rw [Matrix.map_mul, hFy, Matrix.map_map, ← mul_assoc]
        rw [show ((N⁻¹).map (y.comp (hP.point g.hom) ∘ algebraMap k A)) = N⁻¹ from by
          ext i j; simp, Matrix.nonsing_inv_mul _ hN, one_mul]
      exact congrFun (congrFun this p.1) p.2
  have hGχ : ∀ p : Fin d × Fin d, χ (G p.1 p.2) = T p.1 p.2 := fun p => by
    have : G.map χ = T := by
      rw [Matrix.map_mul, Matrix.map_map]
      congr 1
      ext i j; simp
    exact congrFun (congrFun this p.1) p.2
  let ev : MvPolynomial (Fin d × Fin d) k →ₐ[k] H := MvPolynomial.aeval fun p => M.mat p.1 p.2
  let evT : MvPolynomial (Fin d × Fin d) k →ₐ[k] k := MvPolynomial.aeval fun p => T p.1 p.2
  have hrel : ∀ q, ev q = 0 → evT q = 0 := fun q hq => by
    have h1 : orbitMap hP y (MvPolynomial.aeval (fun p => G p.1 p.2) q) = ev q := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [hGy, ev]
    have h2 : χ (MvPolynomial.aeval (fun p => G p.1 p.2) q) = evT q := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [hGχ, evT]
    rw [← h2]
    exact hχ _ (h1.trans hq)
  let Ψ : ev.range →ₐ[k] k := (Ideal.Quotient.liftₐ (RingHom.ker ev) evT hrel).comp
    (Ideal.quotientKerEquivRange ev).symm.toAlgHom
  have hmem : ∀ b, orbitMap hP x b ∈ ev.range := fun b => by
    suffices (orbitMap hP x).range ≤ ev.range from this ⟨b, rfl⟩
    rw [← Algebra.map_top, ← M.adjoin_gen, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨∑ i, MvPolynomial.C (x (M.gen i)) * MvPolynomial.X (i, j),
      ext_points (k := k) fun g => ?_⟩
    change g.hom (ev _) = g.hom (orbitMap hP x (M.gen j))
    rw [apply_orbitMap, M.point_gen, map_sum, map_sum, map_sum]
    simp [ev, mul_comm]
  let χ' : A →ₐ[k] k := Ψ.comp ((orbitMap hP x).codRestrict ev.range hmem)
  obtain ⟨g, hg⟩ := hcl χ' fun b hb => by
    simp only [χ', AlgHom.comp_apply]
    rw [show (orbitMap hP x).codRestrict ev.range hmem b = 0 from Subtype.ext hb, map_zero]
  have hgT : M.mat.map g.hom = T := by
    ext i j
    obtain ⟨c, hc⟩ := mat_mem_range M hcl hst i j
    have h1 : χ' c = g.hom (M.mat i j) := by
      rw [hg, AlgHom.comp_apply, ← apply_orbitMap]
      exact congrArg g.hom hc
    rw [Matrix.map_apply, ← h1]
    have hX : (orbitMap hP x).codRestrict ev.range hmem c =
        Ideal.quotientKerEquivRange ev (Ideal.Quotient.mk _ (MvPolynomial.X (i, j))) :=
      Subtype.ext (hc.trans (by simp [ev, Ideal.quotientKerEquivRange]))
    simp only [χ', Ψ, AlgHom.comp_apply, hX, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    exact (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (MvPolynomial.aeval_X _ _)
  refine ⟨g, AlgHom.ext_of_adjoin_eq_top M.adjoin_gen ?_⟩
  rintro _ ⟨j, rfl⟩
  have h1 := hχ (M.gen j - ∑ i, algebraMap k A (y (M.gen i)) * G i j) (by
    rw [map_sub, map_sum, sub_eq_zero]
    refine ext_points (k := k) fun f => ?_
    rw [apply_orbitMap, M.point_gen, map_sum, map_sum]
    simp [hGy (_, j), mul_comm])
  rw [map_sub, map_sum, sub_eq_zero] at h1
  rw [h1, AlgHom.comp_apply, M.point_gen, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, AlgHom.commutes, hGχ (i, j), map_smul]
  simp [← hgT, mul_comm]

end ShortProofs.GoodLocus

end
