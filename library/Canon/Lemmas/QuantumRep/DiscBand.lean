/-
The band around a disc without marked points in the operator space at a twelfth root of unity.
-/
import Canon.Lemmas.Skein.CylinderLinking
import Canon.Lemmas.Skein.Bracket.LinkingValue
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.QuantumRep.HalfCylinderDisc

/-!
# The band around a disc without marked points

A band over the boundary circle of a closed disc of a surface that contains no marked point is,
in the operator space, the scalar `-(A² + A⁻²)` of a trivial component, when `A ^ 12 = 1`: in
every embedding of the thickened punctured surface into `ℝ³` the band is the side of a solid
cylinder that meets nothing else, so that the difference lies in the radical.  This is the value
against which the relations of the marked points and of the boundary components are seen: a band
around a marked point or along a boundary component has the scalar of the colour instead.

* `QuantumRep.OperatorSpace.mk_band_disc_of_pow_twelve`: the statement.
* `QuantumRep.exists_framedLink_circle`: the framed link over the circle of radius `1` around
  any point of the plane, in the thickening of an open set containing the circle.
* `QuantumRep.image_halfCylinderDisc_sphere`: the boundary circle of the disc of the
  half-cylinder, in coordinates.
-/

open Set Function

open scoped Manifold ContDiff

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The band around a disc without marked points.**  Let `A ^ 12 = 1`, and let `e` map the
closed unit disc of `ℂ` continuously and injectively onto a closed disc of the surface that
misses the closure of the marked points.  If the framed link `L` has no point above this disc,
and `L'` is `L` with the band of height `[-1, 1]` above the boundary circle of the disc, then in
the operator space the class of `L'` is `-(A² + A⁻²)` times the class of `L`, whatever the
colours: the band is a trivial component. -/
theorem OperatorSpace.mk_band_disc_of_pow_twelve (o : Manifold.Orientation I S) {P : Set S}
    {A : ℂˣ} (hA : A ^ 12 = 1) (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
    {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)} {e : ℂ → S}
    (hec : ContinuousOn e (Metric.closedBall 0 1)) (hei : InjOn e (Metric.closedBall 0 1))
    (heP : Disjoint (e '' Metric.closedBall 0 1) (closure P))
    (hL : Disjoint (shadow L) ((e '' Metric.closedBall 0 1) ×ˢ univ))
    (hL' : shadow L' = shadow L ∪ (e '' Metric.sphere 0 1) ×ˢ Icc (-1) 1) :
    OperatorSpace.mk o P A c d L' =
      -(((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) •
        OperatorSpace.mk o P A c d L) := by
  set o₃ := Skein.thickenedOrientation (o.restrictOpens (punctured P)) with ho₃
  have hmemP : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, e z ∈ punctured P := fun z hz =>
    mem_punctured.2 fun h => Set.disjoint_left.1 heP ⟨z, hz, rfl⟩ h
  have hrad : Skein.SkeinModule.mk o₃ ℂ A L' +
      ((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) • Skein.SkeinModule.mk o₃ ℂ A L ∈
        radical o₃ A := by
    refine mem_radical_iff.2 fun j X hj hinj ho hdisj => ?_
    classical
    rw [map_add, map_smul, Skein.SkeinModule.unionRight_mk hj hinj ho hdisj,
      Skein.SkeinModule.unionRight_mk hj hinj ho hdisj]
    have hc0 := Skein.FramedLink.coe_map_union hj hinj ho L hdisj
    have hc1 := Skein.FramedLink.coe_map_union hj hinj ho L' hdisj
    -- the solid cylinder over the disc
    set Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
      if h : e p.1 ∈ punctured P then j (⟨e p.1, h⟩, p.2) else 0 with hΨ
    have hΨeq : ∀ (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (t : ℝ),
        Ψ (z, t) = j (⟨e z, hmemP z hz⟩, t) := fun z hz t => dif_pos (hmemP z hz)
    have hΨc : ContinuousOn Ψ Skein.solidCylinder := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hg : Continuous fun x : Skein.solidCylinder =>
          ((⟨e x.1.1, hmemP _ x.2.1⟩ : punctured P), x.1.2) :=
        ((hec.comp_continuous (continuous_fst.comp continuous_subtype_val)
          fun x => x.2.1).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val)
      refine (hj.continuous.comp hg).congr fun x => ?_
      exact (hΨeq x.1.1 x.2.1 x.1.2).symm
    have hΨi : InjOn Ψ Skein.solidCylinder := by
      rintro ⟨z, t⟩ ⟨hz, -⟩ ⟨z', t'⟩ ⟨hz', -⟩ h
      rw [hΨeq z hz, hΨeq z' hz'] at h
      have h' := hinj h
      rw [Prod.mk.injEq, Subtype.mk.injEq] at h'
      exact Prod.ext (hei hz hz' h'.1) h'.2
    have hdisjΨ : Disjoint (Ψ '' Skein.solidCylinder)
        ((((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).union X :
          Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3)))) := by
      rw [hc0, Set.disjoint_left]
      rintro x ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩ (⟨q, hq, hqx⟩ | hx)
      · rw [hΨeq z hz] at hqx
        have hq' := hinj hqx
        refine Set.disjoint_left.1 hL (⟨q, hq, rfl⟩ : Prod.map Subtype.val id q ∈ shadow L) ?_
        rw [hq']
        exact ⟨⟨z, hz, rfl⟩, mem_univ _⟩
      · rw [hΨeq z hz] at hx
        exact Set.disjoint_left.1 hdisj ⟨_, rfl⟩ hx
    have hside : j '' (L' : Set (punctured P × ℝ)) =
        j '' (L : Set (punctured P × ℝ)) ∪ Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hq' : Prod.map Subtype.val id q ∈ shadow L' := ⟨q, hq, rfl⟩
        rw [hL'] at hq'
        rcases hq' with ⟨q₀, hq₀, hqq⟩ | ⟨⟨z, hz, hzq⟩, ht⟩
        · have hq1 : (q₀.1 : S) = q.1 := congrArg Prod.fst hqq
          have hq2 : q₀.2 = q.2 := congrArg (fun x : S × ℝ => x.2) hqq
          have : q₀ = q := Prod.ext (Subtype.ext hq1) hq2
          exact Or.inl ⟨q, this ▸ hq₀, rfl⟩
        · refine Or.inr ⟨(z, q.2), ⟨hz, ht⟩, ?_⟩
          rw [hΨeq z (Metric.sphere_subset_closedBall hz)]
          exact congrArg j (Prod.ext (Subtype.ext hzq) rfl)
      · rintro (⟨q, hq, rfl⟩ | ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩)
        · have hq' : Prod.map Subtype.val id q ∈ shadow L' := by
            rw [hL']
            exact Or.inl ⟨q, hq, rfl⟩
          obtain ⟨q₁, hq₁, hqq⟩ := hq'
          have hq1 : (q₁.1 : S) = q.1 := congrArg Prod.fst hqq
          have hq2 : q₁.2 = q.2 := congrArg (fun x : S × ℝ => x.2) hqq
          have : q₁ = q := Prod.ext (Subtype.ext hq1) hq2
          exact ⟨q, this ▸ hq₁, rfl⟩
        · have hzt : (e z, t) ∈ shadow L' := by
            rw [hL']
            exact Or.inr ⟨⟨z, hz, rfl⟩, ht⟩
          obtain ⟨q, hq, hq'⟩ := hzt
          have hq1 : (q.1 : S) = e z := congrArg Prod.fst hq'
          have hq2 : q.2 = t := congrArg Prod.snd hq'
          rw [hΨeq z (Metric.sphere_subset_closedBall hz)]
          exact ⟨q, hq, congrArg j (Prod.ext (Subtype.ext hq1) hq2)⟩
    have hunion : ((((L'.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).union X :
          Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3)))) =
        ((((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).union X :
          Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3)))) ∪ Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) := by
      rw [hc0, hc1, hside, union_right_comm]
    obtain ⟨hn, hs⟩ :=
      Skein.FramedLink.numComponents_selfLinking_cylinderUnion hΨc hΨi hdisjΨ hunion
    rw [Skein.SkeinModule.mk_eq_linkingValue_smul hA ((L'.map j).union X),
      Skein.SkeinModule.mk_eq_linkingValue_smul hA ((L.map j).union X),
      Skein.linkingValue_trivialUnion 1 hn hs, neg_smul, smul_smul, neg_add_cancel]
  have hrel : Skein.SkeinModule.mk o₃ ℂ A L' +
      ((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) • Skein.SkeinModule.mk o₃ ℂ A L ∈
        relations o₃ A c d := Submodule.mem_sup_left hrad
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hrel
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- An open subset of `ℂ` which contains the circle of radius `1` around the point `a` carries,
in its thickening, the framed link over that circle at height `0` with its vertical framing:
the band of height `[-1, 1]` over the circle. -/
theorem exists_framedLink_circle (a : ℂ) (U : TopologicalSpace.Opens ℂ)
    (hU : Metric.sphere a 1 ⊆ U) :
    ∃ K : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (U × ℝ),
      Prod.map Subtype.val id '' (K : Set (U × ℝ)) = Metric.sphere a 1 ×ˢ Icc (-1 : ℝ) 1 := by
  have hsph : ∀ z : ℂ, a + z ∈ Metric.sphere a 1 ↔ ‖z‖ = 1 := fun z => by
    rw [mem_sphere_iff_norm, add_sub_cancel_left]
  have hmem : ∀ t : ℝ, a + Skein.CircleBand.curve t ∈ U := fun t =>
    hU ((hsph _).2 (Skein.CircleBand.norm_curve t))
  let γ : ℝ → U := fun t => ⟨a + Skein.CircleBand.curve t, hmem t⟩
  have hγ₀ : ContDiff ℝ ∞ fun t : ℝ => a + Skein.CircleBand.curve t :=
    contDiff_const.add Skein.CircleBand.contDiff_curve
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff U γ).1 (contMDiff_iff_contDiff.2 hγ₀)
  have hb : Skein.IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1 := by
    refine Skein.isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => 0)
      (r := fun _ => 1) (fun _ => one_pos) (fun _ => hγ)
      (fun _ t => Subtype.ext (congrArg (a + ·) (Skein.CircleBand.periodic_curve t)))
      (fun _ t h0 => ?_)
      (fun _ t t' h => Skein.CircleBand.curve_eq_imp (add_left_cancel (congrArg Subtype.val h)))
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ t => ?_)
    · apply Skein.CircleBand.mfderiv_curve_ne_zero t
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) (γ t) :=
        (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t := hγ.mdifferentiableAt (by simp)
      have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => a + Skein.CircleBand.curve t) t =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) (γ t)).comp
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t) := mfderiv_comp t h1 h2
      rw [h0, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv, fderiv_const_add] at h3
      rw [mfderiv_eq_fderiv]
      exact h3
    · exact (Skein.isInteriorPoint_opens_iff (γ t)).2
        BoundarylessManifold.isInteriorPoint
  refine ⟨⟨Skein.bandSet fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1, 1, _, hb, rfl⟩, ?_⟩
  change Prod.map Subtype.val id ''
    Skein.bandSet (fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1) = _
  rw [Skein.bandSet_verticalBand_const_const (fun _ : Fin 1 => γ) 0 one_pos, iUnion_const,
    prodMap_image_prod, image_id]
  have hr : Subtype.val '' range γ = Metric.sphere a 1 := by
    rw [← range_comp]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact (hsph _).2 (Skein.CircleBand.norm_curve t)
    · intro hz
      have h1 : z - a ∈ range Skein.CircleBand.curve := by
        rw [Skein.CircleBand.range_curve]
        exact mem_sphere_iff_norm.1 hz
      obtain ⟨t, ht⟩ := h1
      exact ⟨t, by change a + Skein.CircleBand.curve t = z; rw [ht, add_sub_cancel]⟩
  rw [hr]
  norm_num

/-- The boundary circle of the disc `halfCylinderDisc '' closedBall 0 1` of the half-cylinder,
in coordinates: the points `(3 + re z, exp (i im z))` with `‖z‖ = 1`. -/
theorem image_halfCylinderDisc_sphere :
    halfCylinderDisc '' Metric.sphere 0 1 =
      {p : EuclideanHalfSpace 1 × Circle |
        ∃ z : ℂ, ‖z‖ = 1 ∧ p.1.val 0 = 3 + z.re ∧ p.2 = Circle.exp z.im} := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, mem_sphere_zero_iff_norm.1 hz,
      halfLineCoord_halfCylinderDisc (Metric.sphere_subset_closedBall hz), rfl⟩
  · rintro ⟨z, hz, h1, h2⟩
    refine ⟨z, mem_sphere_zero_iff_norm.2 hz, Prod.ext ?_ h2.symm⟩
    change Manifold.halfLineMk (3 + z.re) = p.1
    rw [← h1]
    exact Manifold.halfLineMk_coord p.1

end QuantumRep
