/-
The crossings of two spheres count their intersection number.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyCollapse
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Signs
import Canon.Lemmas.SingularHomology.ZeroSetDerivDegree

/-!
# The count of crossings of two spheres

The collapse onto the fibre of the second tube sends the first sphere to a map of two-spheres
whose regular zeros are the crossings, so its class is the sum of their signs.  The same map of
second homology is, up to one sign, the form on the class of the second sphere.

## Main results

* `HandleCalculus.Wall.IsSphereTube.exists_collapse_eq_form`: the collapse is the form.
* `HandleCalculus.Wall.IsSphereTube.natAbs_form_eq`: the form only sees how the cores meet.
* `HandleCalculus.Wall.IsSphereTube.sum_planeSign_eq_form`: the signed count is the form.
-/

open Set Function Filter Topology Metric Manifold AlgebraicTopology SingularHomology
open scoped Manifold OnePoint

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The complex numbers as pairs of reals. -/
private abbrev planePair : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin 2) ℝ)

variable {M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- The isometry of the complex numbers and the plane. -/
private abbrev toR2 : ℂ ≃ₗᵢ[ℝ] R2 := Complex.orthonormalBasisOneI.repr

/-- The chart of the compactified plane. -/
private abbrev planeTop : C(Fin 2 → ℝ, OnePoint R2) :=
  ⟨fun y => (((EuclideanSpace.equiv (Fin 2) ℝ).symm y : R2) : OnePoint R2),
    OnePoint.continuous_coe.comp (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous⟩

/-- It is an open embedding. -/
private theorem isOpenEmbedding_planeTop : IsOpenEmbedding planeTop :=
  OnePoint.isOpenEmbedding_coe.comp
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.isOpenEmbedding

/-- Its centre. -/
private theorem planeTop_zero : planeTop 0 = ((0 : R2) : OnePoint R2) :=
  congrArg (fun v : R2 => (v : OnePoint R2)) (map_zero (EuclideanSpace.equiv (Fin 2) ℝ).symm)

/-- The pull back of the chart of the compactified plane. -/
private def zeroChart (g : C(S2, OnePoint R2)) : ZeroSetChart S2 (Fin 2 → ℝ) where
  nhd := g ⁻¹' range planeTop
  isOpen_nhd := isOpenEmbedding_planeTop.isOpen_range.preimage g.continuous
  toMap := (ZeroSetChart.coordChart planeTop isOpenEmbedding_planeTop).toMap.comp
    ⟨fun x => ⟨g x, x.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  isClosed_zeroSet := by
    convert ((ZeroSetChart.coordChart planeTop isOpenEmbedding_planeTop).isClosed_zeroSet).preimage
      g.continuous using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨g y, y.2⟩, hy, rfl⟩
    · rintro ⟨⟨y, hy⟩, hy0, hyx⟩
      obtain rfl : y = g x := hyx
      exact ⟨⟨x, hy⟩, hy0, rfl⟩

/-- The value of the pulled back chart. -/
private theorem zeroChart_apply (g : C(S2, OnePoint R2)) {x : S2} {y : Fin 2 → ℝ}
    (h : g x = planeTop y) (hx : x ∈ (zeroChart g).nhd) : (zeroChart g).toMap ⟨x, hx⟩ = y := by
  show (ZeroSetChart.coordChart planeTop isOpenEmbedding_planeTop).toMap ⟨g x, hx⟩ = y
  exact (congrArg (ZeroSetChart.coordChart planeTop isOpenEmbedding_planeTop).toMap
    (Subtype.ext h : (⟨g x, hx⟩ : range planeTop) = ⟨planeTop y, mem_range_self y⟩)).trans
    (ZeroSetChart.coordChart_toMap_apply planeTop isOpenEmbedding_planeTop y _)

/-- The zeros of the pulled back chart. -/
private theorem mem_zeroSet_zeroChart (g : C(S2, OnePoint R2)) {x : S2} :
    x ∈ (zeroChart g).zeroSet ↔ g x = ((0 : R2) : OnePoint R2) := by
  rw [← planeTop_zero]
  constructor
  · rintro ⟨⟨x, y, hy⟩, h0, rfl⟩
    have hy0 : (zeroChart g).toMap ⟨x, y, hy⟩ = 0 := h0
    obtain rfl : y = 0 := (zeroChart_apply g hy.symm _).symm.trans hy0
    exact hy.symm
  · exact fun h => ⟨⟨x, 0, h.symm⟩, zeroChart_apply g h _, rfl⟩

/-- The parametrisation of the sphere less a point. -/
private abbrev planeBase (o : S2) : C(Fin 2 → ℝ, S2) :=
  ⟨fun y => planeChart o (planePair.symm y),
    (isLocalDiffeomorph_planeChart o).contMDiff.continuous.comp planePair.symm.continuous⟩

/-- It is an open embedding. -/
private theorem isOpenEmbedding_planeBase (o : S2) : IsOpenEmbedding (planeBase o) :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (isLocalDiffeomorph_planeChart o).contMDiff.continuous (injective_planeChart o)
    (isLocalDiffeomorph_planeChart o).isOpenMap).comp
    planePair.symm.toHomeomorph.isOpenEmbedding

/-- The class of a map of the sphere to the compactified plane is the signed count of its regular
zeros, for one identification of the second homology of the latter with the integers. -/
private theorem exists_degree {γ : H₂ S2} (hγ : ∀ y, ∃ n : ℤ, y = n • γ) (o : S2) :
    ∃ κ : H₂ (OnePoint R2) →+ ℤ, Bijective κ ∧ ∀ (g : C(S2, OnePoint R2)) (P : Finset ℂ),
      g (-o) ≠ ((0 : R2) : OnePoint R2) →
      (∀ z, g (planeChart o z) = ((0 : R2) : OnePoint R2) ↔ z ∈ P) →
      ∀ (n : ℂ → ℂ) (D : ℂ → ℂ →L[ℝ] ℂ),
        (∀ z ∈ P, ∀ᶠ w in 𝓝 z, g (planeChart o w) = ((toR2 (n w) : R2) : OnePoint R2)) →
        (∀ z ∈ P, HasFDerivAt n (D z) z) → (∀ z ∈ P, (D z).det ≠ 0) →
        κ (push₂ g γ) = ∑ z ∈ P, planeSign (D z) := by
  classical
  obtain ⟨f₀⟩ := nonempty_singularHomology_sphere_linearEquiv
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) two_ne_zero
  let ε₀ : H₂ S2 ≃+ ℤ := (f₀.trans ULift.moduleEquiv).toAddEquiv
  obtain ⟨u, hu⟩ : IsUnit (ε₀ γ) := by
    obtain ⟨n, hn⟩ := hγ (ε₀.symm 1)
    have h := congrArg ε₀ hn
    rw [AddEquiv.apply_symm_apply, map_zsmul, smul_eq_mul, mul_comm] at h
    exact IsUnit.of_mul_eq_one n h.symm
  have : ContractibleSpace ↥({planeTop 0}ᶜ : Set (OnePoint R2)) := exists_onePointHomology.2 _
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have : ContractibleSpace ↥({planeBase o 0}ᶜ : Set S2) :=
    contractibleSpace_sphere_compl_singleton _
  have hb₀ : Bijective ((ZeroSetChart.coordChart _ (isOpenEmbedding_planeBase o)).localClass ℤ
      2).hom.toAddMonoidHom :=
    ZeroSetChart.bijective_localClass_coordChart _ (isOpenEmbedding_planeBase o) 0
  have hbT : Bijective ((ZeroSetChart.coordChart _ isOpenEmbedding_planeTop).localClass ℤ
      2).hom.toAddMonoidHom :=
    ZeroSetChart.bijective_localClass_coordChart _ isOpenEmbedding_planeTop 0
  let L₀ := AddEquiv.ofBijective _ hb₀
  let LT := AddEquiv.ofBijective _ hbT
  let κ : H₂ (OnePoint R2) ≃+ ℤ := (LT.trans L₀.symm).trans ε₀
  refine ⟨(AddMonoidHom.mulLeft (↑u⁻¹ : ℤ)).comp κ.toAddMonoidHom,
    (u⁻¹.mulLeft_bijective).comp κ.bijective, fun g P hN hP n D hn hD hdet => ?_⟩
  have hnat : LT (push₂ g γ) = ((zeroChart g).localClass ℤ 2).hom γ :=
    congrArg (fun ψ => ψ.hom γ)
      ((ZeroSetChart.coordChart _ isOpenEmbedding_planeTop).localClass_comp_map ℤ (zeroChart g) g
        (fun x hx => hx) (fun x => rfl)
        (fun x hx => (ZeroSetChart.coordChart _ isOpenEmbedding_planeTop).zeroSet_subset hx) 2)
  let τ : P → (Fin 2 → ℝ) := fun z => planePair z
  let e : P → C(Fin 2 → ℝ, S2) := fun z => (planeBase o).comp ⟨fun y => y + τ z, by fun_prop⟩
  have he0 : ∀ z : P, e z 0 = planeChart o z := fun z => by simp [e, τ]
  let A : P → (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ := fun z =>
    (planePair : ℂ →L[ℝ] Fin 2 → ℝ).comp ((D z).comp (planePair.symm : (Fin 2 → ℝ) →L[ℝ] ℂ))
  have hAdet : ∀ z, (A z).det = (D z).det := fun z =>
    LinearMap.det_conj (D z : ℂ →ₗ[ℝ] ℂ) planePair.toLinearEquiv
  let fz : P → (Fin 2 → ℝ) → Fin 2 → ℝ := fun z y => planePair (n (planePair.symm (y + τ z)))
  have hfd : ∀ z, HasFDerivAt (fz z) (A z) 0 := fun z => by
    have h₁ : HasFDerivAt (fun y : Fin 2 → ℝ => planePair.symm y + (z : ℂ))
        (planePair.symm : (Fin 2 → ℝ) →L[ℝ] ℂ) 0 :=
      planePair.symm.hasFDerivAt.add_const _
    have h₂ : HasFDerivAt n (D z) (planePair.symm 0 + (z : ℂ)) := by
      rw [map_zero, zero_add]
      exact hD z z.2
    have h₃ := planePair.hasFDerivAt.comp (0 : Fin 2 → ℝ) (h₂.comp (0 : Fin 2 → ℝ) h₁)
    refine h₃.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    show planePair (n (planePair.symm (y + τ z))) = _
    rw [map_add, planePair.symm_apply_apply]
    rfl
  have hft : ∀ z : P, ∀ᶠ y in 𝓝 (0 : Fin 2 → ℝ), ∀ hy : e z y ∈ (zeroChart g).nhd,
      (zeroChart g).toMap ⟨e z y, hy⟩ = fz z y := fun z => by
    have hcont : Tendsto (fun y : Fin 2 → ℝ => planePair.symm (y + τ z)) (𝓝 0) (𝓝 z) :=
      (planePair.symm.continuous.comp (continuous_add_const _)).tendsto' 0 z (by simp [τ])
    filter_upwards [hcont.eventually (hn z z.2)] with y hy' hy
    refine zeroChart_apply g (Eq.trans hy' (congrArg _ ?_)) hy
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm_apply_apply _).symm
  have hsum := (zeroChart g).localClass_eq_sum_det ℤ e
    (fun z => (isOpenEmbedding_planeBase o).comp (Homeomorph.addRight (τ z)).isOpenEmbedding)
    (fun z w h => Subtype.ext (injective_planeChart o
      ((he0 z).symm.trans (h.trans (he0 w)))))
    (fun z => (mem_zeroSet_zeroChart g).2 (by rw [he0]; exact (hP z).2 z.2))
    (fun x hx => by
      have hxc := (mem_zeroSet_zeroChart g).1 hx
      have hxo : x ≠ -o := fun h => hN (h ▸ hxc)
      refine ⟨⟨planeCoord o x, (hP _).1 ?_⟩, ?_⟩
      · rwa [planeChart_planeCoord hxo]
      · rw [he0, planeChart_planeCoord hxo])
    fz hft A hfd (fun z => (hAdet z).symm ▸ hdet z z.2) (k := 2) (by simp)
  show (↑u⁻¹ : ℤ) * ε₀ (L₀.symm (LT (push₂ g γ))) = _
  let ev := AddMonoidHom.mk' (fun ψ : (singularChainComplexB ℤ S2).homology 2 ⟶
      relativeHomology ℤ (univ : Set (Fin 2 → ℝ)) {0}ᶜ (subset_univ _) 2 => ψ.hom γ)
    fun _ _ => rfl
  let ψ₀ := (ZeroSetChart.coordChart _ (isOpenEmbedding_planeBase o)).localClass ℤ 2
  have hL : LT (push₂ g γ) = (∑ z ∈ P, planeSign (D z)) • L₀ γ := by
    rw [hnat, hsum, ← Finset.sum_coe_sort P]
    show ev (∑ z : P, _) = zmultiplesHom _ (L₀ γ) (∑ z : P, planeSign (D z))
    rw [map_sum ev, map_sum (zmultiplesHom _ (L₀ γ))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ZeroSetChart.localClass_coordChart_translate ℤ _ (isOpenEmbedding_planeBase o) (τ z) 2,
      hAdet, planeSign]
    split_ifs
    · refine Eq.trans (b := L₀ γ) (congrArg ev (a₂ := ψ₀) ?_) (one_zsmul _).symm
      exact ModuleCat.hom_ext (LinearMap.ext fun x =>
        (int_smul_eq_zsmul _ _ _).trans (one_zsmul (ψ₀.hom x)))
    · refine Eq.trans (b := -L₀ γ) ((congrArg ev (a₂ := -ψ₀) ?_).trans (map_neg ev ψ₀))
        (neg_one_zsmul _).symm
      exact ModuleCat.hom_ext (LinearMap.ext fun x =>
        (int_smul_eq_zsmul _ _ _).trans (neg_one_zsmul (ψ₀.hom x)))
  have hε : ε₀ (L₀.symm (LT (push₂ g γ))) = (∑ z ∈ P, planeSign (D z)) * ε₀ γ := by
    rw [hL, map_zsmul]
    exact (congrArg (fun x => ε₀ (_ • x)) (L₀.symm_apply_apply γ)).trans
      ((map_zsmul ε₀.toAddMonoidHom _ γ).trans (smul_eq_mul _ _))
  rw [hε, ← hu, mul_left_comm, u.inv_mul, mul_one]

/-- **The collapse is the form**: the map of second homology to that of the compactified fibre of a
sphere tube is, up to one sign, the form on the class of its core. -/
theorem IsSphereTube.exists_collapse_eq_form (hF : IsSphereTube M F)
    (hH : Subsingleton (integralH1 ↥(sphereCore F)ᶜ))
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)} (hQ : IsHomologyIntersectionForm M.orientation Q)
    {γ : H₂ S2} (hγ : ∀ y, ∃ n : ℤ, y = n • γ) {c : C(M.carrier, OnePoint R2)}
    (hc : ∀ q, c (F q) = (q.2 : OnePoint R2)) (hc' : ∀ y ∉ range F, c y = ∞)
    (κ : H₂ (OnePoint R2) →+ ℤ) (hκ : Bijective κ) :
    ∃ ε : ℤ, IsUnit ε ∧ ∀ x, κ (push₂ c x) = ε * Q x (push₂ hF.coreMap γ) := by
  obtain ⟨hker, hsurj⟩ := hF.push₂_collapseFibre hc hc'
  obtain ⟨a, ha, -, hoff, hasurj⟩ := hF.exists_dualClass hQ
  obtain ⟨z₀, hz₀⟩ := hasurj hH 1
  have hφ : ∀ x, κ (push₂ c x) = Q a x * κ (push₂ c z₀) := fun x => by
    have hx : x - Q a x • z₀ ∈ classesOff (sphereCore F) :=
      (hoff _).2 (by rw [map_sub, map_zsmul, hz₀, smul_eq_mul, mul_one, sub_self])
    have h0 := congrArg κ ((hker _).1 hx)
    rw [map_sub, map_zsmul, map_sub, map_zsmul, map_zero, smul_eq_mul, sub_eq_zero] at h0
    exact h0
  have hz₀u : IsUnit (κ (push₂ c z₀)) := by
    obtain ⟨x, hx⟩ := (hκ.2.comp (hsurj hH)) 1
    exact IsUnit.of_mul_eq_one (Q a x) (by rw [mul_comm, ← hφ]; exact hx)
  obtain ⟨b, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hγ b
  have hm : IsUnit m := by
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hz₀
    exact IsUnit.of_mul_eq_one _ hz₀
  refine ⟨m * κ (push₂ c z₀), hm.mul hz₀u, fun x => ?_⟩
  rw [hφ x, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
    form_symm hQ (push₂ hF.coreMap γ) x]
  ring

/-- **The intersection number only sees how the cores meet the tubes**: two pairs of spheres in
two manifolds, in which the core of the first meets the tube of the second in the same coordinates,
have the same intersection number up to sign. -/
theorem IsSphereTube.natAbs_form_eq {N : ClosedFour} {E E' : SphereModel → N.carrier}
    (hF : IsSphereTube M F) (hF' : IsSphereTube M F') (hE : IsSphereTube N E)
    (hE' : IsSphereTube N E') (hH : Subsingleton (integralH1 ↥(sphereCore F')ᶜ))
    (hK : Subsingleton (integralH1 ↥(sphereCore E')ᶜ))
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)} (hQ : IsHomologyIntersectionForm M.orientation Q)
    {R : LinearMap.BilinForm ℤ (H₂ N.carrier)} (hR : IsHomologyIntersectionForm N.orientation R)
    {γ : H₂ S2} (hγ : ∀ y, ∃ n : ℤ, y = n • γ)
    (h : ∀ s q, F (s, 0) = F' q ↔ E (s, 0) = E' q) :
    (Q (push₂ hF.coreMap γ) (push₂ hF'.coreMap γ)).natAbs =
      (R (push₂ hE.coreMap γ) (push₂ hE'.coreMap γ)).natAbs := by
  obtain ⟨c, hc, hc'⟩ := hF'.exists_collapseFibre
  obtain ⟨d, hd, hd'⟩ := hE'.exists_collapseFibre
  obtain ⟨κ, hκ, -⟩ := exists_degree hγ ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨ε, hε, hcε⟩ := hF'.exists_collapse_eq_form hH hQ hγ hc hc' κ hκ
  obtain ⟨δ, hδ, hdδ⟩ := hE'.exists_collapse_eq_form hK hR hγ hd hd' κ hκ
  have hcomp : c.comp hF.coreMap = d.comp hE.coreMap := ContinuousMap.ext fun s => by
    show c (F (s, 0)) = d (E (s, 0))
    by_cases hs : F (s, 0) ∈ range F'
    · obtain ⟨q, hq⟩ := hs
      rw [← hq, hc, ((h s q).1 hq.symm), hd]
    · rw [hc' _ hs, hd' _ fun ⟨q, hq⟩ => hs ⟨q, ((h s q).2 hq.symm).symm⟩]
  have he : ε * Q (push₂ hF.coreMap γ) (push₂ hF'.coreMap γ) =
      δ * R (push₂ hE.coreMap γ) (push₂ hE'.coreMap γ) := by
    rw [← hcε, ← hdδ, push₂_comp, push₂_comp, hcomp]
  have := congrArg Int.natAbs he
  rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_of_isUnit hε, Int.natAbs_of_isUnit hδ, one_mul,
    one_mul] at this

/-- **The signed count of the crossings of two spheres is their intersection number**, up to one
sign. -/
theorem IsSphereTube.sum_planeSign_eq_form (hF : IsSphereTube M F) (hF' : IsSphereTube M F')
    (hH : Subsingleton (integralH1 ↥(sphereCore F')ᶜ))
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)} (hQ : IsHomologyIntersectionForm M.orientation Q)
    {γ : H₂ S2} (hγ : ∀ y, ∃ n : ℤ, y = n • γ)
    {o o' : S2} (hN : F (-o, 0) ∉ sphereCore F') {P : Finset ℂ}
    (hP : ∀ z, chartTube F o (z, 0) ∈ sphereCore F' ↔ z ∈ P)
    (hr : ∀ z ∈ P, chartTube F o (z, 0) ∈ range (chartTube F' o')) {D : ℂ → ℂ →L[ℝ] ℂ}
    (hD : ∀ z ∈ P, HasFDerivAt (fun w => crossingNormal F F' o o' (w, 0)) (D z) z)
    (hdet : ∀ z ∈ P, (D z).det ≠ 0) :
    ∃ ε : ℤ, IsUnit ε ∧
      ∑ z ∈ P, planeSign (D z) = ε * Q (push₂ hF.coreMap γ) (push₂ hF'.coreMap γ) := by
  classical
  obtain ⟨c, hc, hc'⟩ := hF'.exists_collapseFibre
  obtain ⟨κ, hκ, hdeg⟩ := exists_degree hγ o
  obtain ⟨ε, hε, hεQ⟩ := hF'.exists_collapse_eq_form hH hQ hγ hc hc' κ hκ
  have hg0 : ∀ x, c (F (x, 0)) = ((0 : R2) : OnePoint R2) ↔ F (x, 0) ∈ sphereCore F' := fun x => by
    constructor
    · intro h
      by_cases hx : F (x, 0) ∈ range F'
      · obtain ⟨q, hq⟩ := hx
        exact ⟨q, OnePoint.coe_injective ((hc q).symm.trans (hq.symm ▸ h)), hq⟩
      · exact absurd ((hc' _ hx).symm.trans h) (OnePoint.infty_ne_coe _)
    · rintro ⟨q, hq0, hq⟩
      rw [← hq, hc, show q.2 = 0 from hq0]
  have hval : κ (push₂ c (push₂ hF.coreMap γ)) = ∑ z ∈ P, planeSign (D z) := by
    rw [push₂_comp]
    refine hdeg _ P (fun h => hN ((hg0 _).1 h)) (fun z => ?_)
      (fun w => crossingNormal F F' o o' (w, 0)) D (fun z hz => ?_) hD hdet
    · rw [← hP, chartTube_zero]
      exact hg0 _
    · have hcont : Continuous fun w : ℂ => chartTube F o (w, 0) :=
        (hF.isLocalDiffeomorph_chartTube o).contMDiff.continuous.comp (by fun_prop)
      filter_upwards [((hF'.isOpen_range_chartTube o').preimage hcont).mem_nhds (hr z hz)]
        with w ⟨q, hq⟩
      show c (F (planeChart o w, 0)) = _
      have hq' : chartTube F' o' q = chartTube F o (w, 0) := hq
      rw [← chartTube_zero F o, crossingNormal, ← hq', hF'.tubeCoords_chartTube]
      exact hc _
  exact ⟨ε, hε, hval.symm.trans (hεQ _)⟩

end HandleCalculus.Wall
