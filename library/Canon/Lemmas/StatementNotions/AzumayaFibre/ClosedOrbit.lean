/-
Functions and equivariant maps on a closed orbit.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Reduction
import Canon.Lemmas.ShortProofs.GoodLocus.FreeOrbit

/-!
# Functions on a closed orbit

A connected group in characteristic zero acts on an affine scheme, and the orbit of the point `x` is
closed. Then the functions on the orbit are the functions on the group that are invariant under the
stabiliser of `x`. If the group is linearly reductive, a vector of a representation that is fixed by
the stabiliser is the value at `x` of an equivariant map.

## Main results

* `StatementNotions.AzumayaFibre.mem_range_orbitMap`: functions on a closed orbit.
* `StatementNotions.AzumayaFibre.exists_equivariant`: equivariant maps.
-/

noncomputable section

open AffineGroup Coalgebra TensorProduct ShortProofs.GoodLocus

namespace StatementNotions.AzumayaFibre

variable {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- An equivariant section of the orbit map on the functions on the orbit. -/
private theorem exists_section (hP : P.IsAlgebraCoaction) (x : A →ₐ[k] k) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) : ∃ φ : H →ₗ[k] A,
      (RightComodule.self k H).IsEquivariant P φ ∧
        ∀ w ∈ (orbitMap hP x).range, orbitMap hP x (φ w) = w := by
  let o := (orbitMap hP x).toLinearMap
  let S := RightComodule.self k H
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend (p := LinearMap.range o) LinearMap.id
  obtain ⟨s, hs⟩ := o.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict o)
  let L : H →ₗ[k] A := s ∘ₗ π
  have hoL (a : A) : o (L (o a)) = o a := by
    have h1 : π (o a) = ⟨o a, ⟨a, rfl⟩⟩ := LinearMap.congr_fun hπ ⟨o a, ⟨a, rfl⟩⟩
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hs ⟨o a, ⟨a, rfl⟩⟩)
    simpa [L, h1] using h2
  have hoeq := isEquivariant_orbitMap hP x
  refine ⟨S.averageMap P μ L, RightComodule.isEquivariant_averageMap S P hμ L, ?_⟩
  rintro _ ⟨a, rfl⟩
  have h1 := LinearMap.congr_fun (hoeq.averageMap_comp (P := S) μ L) (o a)
  have h2 := LinearMap.congr_fun ((RightComodule.IsEquivariant.averageMap_eq
    (show S.IsEquivariant S LinearMap.id from LinearMap.ext fun y => by simp) hμ)) (o a)
  refine h1.trans (Eq.trans ?_ h2)
  simp only [RightComodule.averageMap, LinearMap.comp_apply, o, AlgHom.toLinearMap_apply]
  rw [show S.coact (orbitMap hP x a) = _ from (hoeq.apply a).symm]
  induction P.coact a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u h => simp [show orbitMap hP x (L (orbitMap hP x u)) = _ from hoL u, S, o]

variable [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H]

/-- Elements of `A ⊗ H` with the same values at the points of `H` are equal. -/
private theorem ext_tensor {z w : A ⊗[k] H} (h : ∀ g : Points k H k,
    TensorProduct.rid k A (g.hom.toLinearMap.lTensor A z) =
      TensorProduct.rid k A (g.hom.toLinearMap.lTensor A w)) : z = w := by
  classical
  let b := Module.Basis.ofVectorSpace k A
  have key (g : Points k H k) (i) (z : A ⊗[k] H) :
      g.hom (TensorProduct.equivFinsuppOfBasisLeft b z i) =
        b.coord i (TensorProduct.rid k A (g.hom.toLinearMap.lTensor A z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
    | tmul a f => simp [mul_comm]
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  exact ext_points (k := k) fun g => by rw [key, key, h]

variable [CharZero k] [Algebra.FiniteType k A]

/-- **Functions on a closed orbit** are the functions that are invariant under the stabiliser. -/
theorem mem_range_orbitMap (hP : P.IsAlgebraCoaction) {x : A →ₐ[k] k} (hcl : IsClosedOrbit hP x)
    {f : H} (hf : ∀ h : Points k H k, x.comp (hP.point h.hom) = x →
      ∀ g : Points k H k, (h * g).hom f = g.hom f) : f ∈ (orbitMap hP x).range := by
  classical
  let R := (orbitMap hP x).range
  let T (h : Points k H k) : H →ₗ[k] H := (RightComodule.self k H).reynolds h.hom.toLinearMap
  have hT (g h : Points k H k) (a : H) : g.hom (T h a) = (g * h).hom a := apply_reynolds_self g h a
  -- the right translates of the function
  let W := Submodule.span k (Set.range fun h => T h f)
  obtain ⟨U, hfU, hU, hUs⟩ := (RightComodule.self k H).exists_finite_stable f
  have hWU : W ≤ U := Submodule.span_le.2 (Set.range_subset_iff.2 fun h => hUs.reynolds_mem _ hfU)
  have hWfin : Module.Finite k W := Submodule.finiteDimensional_of_le hWU
  have hWT (h : Points k H k) (w : H) (hw : w ∈ W) : T h w ∈ W := by
    refine (Submodule.map_span_le (T h) _ W).2 ?_ (Submodule.mem_map_of_mem hw)
    rintro _ ⟨h', rfl⟩
    exact Submodule.subset_span ⟨h * h', ext_points (k := k) fun g => by simp only [hT, mul_assoc]⟩
  have hWf (w : H) (hw : w ∈ W) (h : Points k H k) (hh : x.comp (hP.point h.hom) = x)
      (g : Points k H k) : (h * g).hom w = g.hom w := by
    refine LinearMap.eqOn_span (f := (h * g).hom.toLinearMap) (g := g.hom.toLinearMap) ?_ hw
    rintro _ ⟨h', rfl⟩
    exact (hT _ _ _).trans ((congrArg (fun g : Points k H k => g.hom f) (mul_assoc h g h')).trans
      ((hf h hh _).trans (hT g h' f).symm))
  have hfrac (w : H) (hw : w ∈ W) : ∃ r ∈ R, r ≠ 0 ∧ r * w ∈ R :=
    exists_fraction_of_forall_eq R w fun g g' hgg => by
      have hx : x.comp (hP.point g) = x.comp (hP.point g') := AlgHom.ext fun a => by
        have := hgg _ ⟨a, rfl⟩
        exact (apply_orbitMap hP x (Points.of g) a).symm.trans
          (this.trans (apply_orbitMap hP x (Points.of g') a))
      let u : Points k H k := Points.of g
      let v : Points k H k := Points.of g'
      have h1 : x.comp (hP.point (v * u⁻¹).hom) = x := by
        rw [point_mul, ← AlgHom.comp_assoc, show x.comp (hP.point v.hom) = x.comp (hP.point u.hom)
          from hx.symm, AlgHom.comp_assoc, ← point_mul, mul_inv_cancel, point_one, AlgHom.comp_id]
      have h2 := hWf w hw _ h1 u
      rw [inv_mul_cancel_right] at h2
      exact h2.symm
  let b := Module.finBasis k W
  choose r hr hr0 hrm using fun i => hfrac (b i) (b i).2
  let J : Ideal A :=
    { carrier := {a | ∀ w ∈ W, orbitMap hP x a * w ∈ R}
      add_mem' := fun ha hb w hw => by
        rw [map_add, add_mul]
        exact add_mem (ha w hw) (hb w hw)
      zero_mem' := fun w _ => by
        rw [map_zero, zero_mul]
        exact zero_mem R
      smul_mem' := fun c a ha w hw => by
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact mul_mem ⟨c, rfl⟩ (ha w hw) }
  suffices hJ : J = ⊤ by
    have h1 := (Ideal.eq_top_iff_one J).1 hJ f (Submodule.subset_span ⟨1, ext_points (k := k)
      fun g => by simp only [hT, mul_one]⟩)
    rwa [map_one, one_mul] at h1
  by_contra hne
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
  obtain ⟨χ, hχ⟩ := Unicity.exists_algHom_ker_eq (k := k) m
  have hker (a : A) (ha : a ∈ J) : χ a = 0 := RingHom.mem_ker.1 (hχ.symm ▸ hJm ha)
  obtain ⟨g, hg⟩ := hcl χ fun a ha => hker a fun w _ => by
    rw [ha, zero_mul]
    exact zero_mem R
  -- all common denominators vanish at `g`, hence, translating, everywhere
  let a₀ : A := ∏ i, (hr i).choose
  have ha₀ : orbitMap hP x a₀ = ∏ i, r i := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => (hr i).choose_spec
  have ha₀J : a₀ ∈ J := fun w hw => by
    have h1 : w = ∑ i, b.repr ⟨w, hw⟩ i • (b i : H) :=
      (congrArg W.subtype (b.sum_repr ⟨w, hw⟩)).symm.trans (map_sum W.subtype _ _)
    rw [ha₀, h1, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [mul_smul_comm, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact R.smul_mem (mul_mem (prod_mem fun j _ => hr j) (hrm i)) _
  have htrans (h : Points k H k) : hP.point h.hom a₀ ∈ J := fun w hw => by
    obtain ⟨c, hc⟩ := ha₀J _ (hWT h⁻¹ w hw)
    refine ⟨hP.point h.hom c, ext_points (k := k) fun g => ?_⟩
    change g.hom (orbitMap hP x (hP.point h.hom c)) = _
    rw [apply_orbitMap_point, show orbitMap hP x c = _ from hc, map_mul, map_mul,
      apply_orbitMap_point, hT, mul_assoc, mul_inv_cancel, mul_one]
  refine absurd ?_ (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => hr0 i)
  rw [← ha₀]
  refine ext_points (k := k) fun f => ?_
  have := hker _ (htrans (g⁻¹ * f))
  rw [hg, AlgHom.comp_apply, ← apply_orbitMap, apply_orbitMap_point, mul_inv_cancel_left] at this
  rw [this, map_zero]

/-- **Equivariant maps on a closed orbit.** A vector of a representation that is fixed by the
stabiliser of a point with closed orbit is the value at the point of an equivariant map. -/
theorem exists_equivariant (hP : P.IsAlgebraCoaction) {x : A →ₐ[k] k} (hcl : IsClosedOrbit hP x)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : Matrix ι ι H}
    (hm : ∀ g h : Points k H k, m.map (g * h).hom = m.map g.hom * m.map h.hom)
    (hm1 : m.map (1 : Points k H k).hom = 1) {c : ι → k}
    (hc : ∀ h : Points k H k, x.comp (hP.point h.hom) = x → (m.map h.hom).mulVec c = c) :
    ∃ F : ι → A, (∀ i, x (F i) = c i) ∧
      ∀ i, ∑ j, P.coact (F j) * (1 ⊗ₜ[k] m i j) = F i ⊗ₜ[k] 1 := by
  obtain ⟨φ, hφ, hφo⟩ := exists_section hP x hμ
  let f (i : ι) : H := ∑ j, c j • HopfAlgebra.antipode k (m i j)
  have hf (g : Points k H k) (i : ι) : g.hom (f i) = (m.map g⁻¹.hom).mulVec c i := by
    simp [f, Matrix.mulVec, dotProduct, mul_comm]
  have hfR (i : ι) : f i ∈ (orbitMap hP x).range := mem_range_orbitMap hP hcl fun h hh g => by
    have h1 : x.comp (hP.point h⁻¹.hom) = x := by
      conv_lhs => rw [← hh]
      rw [AlgHom.comp_assoc, ← point_mul, mul_inv_cancel, point_one, AlgHom.comp_id]
    rw [hf, hf, mul_inv_rev, hm, ← Matrix.mulVec_mulVec, hc _ h1]
  refine ⟨fun i => φ (f i), fun i => ?_, fun i => ext_tensor fun g => ?_⟩
  · have h1 := congrArg (1 : Points k H k).hom (hφo _ (hfR i))
    rw [apply_orbitMap, point_one, hf, inv_one, hm1, Matrix.one_mulVec] at h1
    exact h1
  · have h1 (z : A ⊗[k] H) (h : H) : TensorProduct.rid k A (g.hom.toLinearMap.lTensor A
        (z * (1 ⊗ₜ[k] h))) = g.hom h • TensorProduct.rid k A (g.hom.toLinearMap.lTensor A z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [add_mul, map_add, smul_add, hu, hv]
      | tmul a f => simp [smul_smul, mul_comm]
    have h2 (j : ι) : TensorProduct.rid k A (g.hom.toLinearMap.lTensor A (P.coact (φ (f j)))) =
        ∑ l, g⁻¹.hom (m j l) • φ (f l) := by
      have h3 : (RightComodule.self k H).reynolds g.hom.toLinearMap (f j) =
          ∑ l, g⁻¹.hom (m j l) • f l := ext_points (k := k) fun g' => by
        rw [apply_reynolds_self, hf, mul_inv_rev, hm, ← Matrix.mulVec_mulVec, map_sum]
        simp only [map_smul, hf]
        rfl
      rw [← RightComodule.reynolds_apply, ← hφ.reynolds_apply, h3, map_sum]
      simp only [map_smul]
    have h3 (l : ι) : ∑ j, g.hom (m i j) * g⁻¹.hom (m j l) = (1 : Matrix ι ι k) i l := by
      rw [← hm1, ← mul_inv_cancel g, hm]
      rfl
    simp only [map_sum, h1, h2, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h3, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp

end StatementNotions.AzumayaFibre
