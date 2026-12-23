/-
The model knot with its axis, in the normal form of an infection.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Model.AxisDiffeomorph
import Canon.Lemmas.TopologicalTheories.Rank.Model.MonotoneLoop
import Canon.Lemmas.TopologicalTheories.Rank.Model.Slice
import Canon.Lemmas.TopologicalTheories.Rank.Model.SurgeryModule
import Canon.Lemmas.FundamentalGroup.CollarCrossLoop
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.TopologicalFour.InfiniteRank.Infection.Pieces

/-!
# The model knot and its axis

The closure of the braid of `8₂₀`, moved by the diffeomorphism that carries an unknotted curve of
the class `x₀ x₁⁻¹` to the great circle `z = 0`, is a slice knot with a narrow zero-framed tube in
whose zero surgery that circle generates the Alexander module with annihilator `p²` and is zero
in first homology.

## Main results

* `FarTopology.Rank.exists_axis_knot`: the knot, the tube and the axis.
-/

open Set Metric Knot Knot.SphereTube FundamentalGroup TopologicalFour.InfiniteRank
open TopologicalFour.InfiniteRank.Infection SingularHomology
open TopologicalFour.InfiniteRank.Model (BraidGroupOf generatorLoop braidWord)
open CategoryTheory AlgebraicTopology
open scoped Manifold unitInterval

noncomputable section

namespace FarTopology.Rank

open CappedTube (Sphere₃ linkPoint)

/-- A loop is zero in first homology when its class is trivial in the abelianised group. -/
theorem homology_map_eq_zero_of_abelianization {X : Type} [TopologicalSpace X] (γ : C(Circle, X))
    (h : Abelianization.of (circleClass γ) = 1) (p : integralH1 Circle) :
    integralH1.map γ p = 0 := by
  obtain ⟨k, rfl⟩ := integralH1.exists_zsmul_circleGenerator p
  have h' := congrArg (fun x => (Abelianization.lift
    (AddMonoidHom.toMultiplicativeRight (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (γ 1))) x).toAdd) h
  rw [map_zsmul, integralH1.map_circleGenerator]
  simp at h'
  rw [h']
  exact zsmul_zero k

/-- The preimage of a loop of degree zero is trivial in the abelianised group of a knot with the
group of the braid. -/
theorem abelianization_eq_one_of_degree {K : Link (𝓡 3) Sphere₃ 1} (T : Tube K)
    {c₀ : K.complement} (E : BraidGroupOf ≃* FundamentalGroup K.complement c₀)
    (x : BraidGroupOf) (hx : Model.degree x = 1) : Abelianization.of (E x) = 1 := by
  have := K.pathConnectedSpace_complement_knot
  have : SimplyConnectedSpace Sphere₃ :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let m : C(Circle, K.complement) := ⟨fun u => T.exteriorInclusion (T.framingTorus (1, u)),
    T.exteriorInclusion.continuous.comp
      (T.isClosedEmbedding_framingTorus.continuous.comp (by fun_prop))⟩
  let q : Path c₀ (m 1) := PathConnectedSpace.somePath _ _
  let E' := E.trans (fundamentalGroupMulEquivOfPath q)
  set dd : FundamentalGroup K.complement (m 1) →* Multiplicative ℤ :=
    Model.degree.comp E'.symm.toMonoidHom with hdd
  have htop : Subgroup.zpowers (Abelianization.of (fromPath
      (Path.Homotopic.Quotient.mk (circleLoop m)))) = ⊤ :=
    T.zpowers_abelianization_meridian_complement _ fun s => by
      show ((T.framingTorus (1, Circle.exp (2 * Real.pi * s))) : Sphere₃) = _
      rw [← Circle.exp_zero, T.framingTorus_exp, Circle.coe_exp]
      push_cast
      ring_nf
  have hu := toAdd_eq_one_or_neg_one dd _ (Model.degree_surjective.comp E'.symm.surjective)
    fun g => htop ▸ Subgroup.mem_top (Abelianization.of g)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    (htop.symm ▸ Subgroup.mem_top (Abelianization.of (E' x)))
  have h := congrArg (fun y => Multiplicative.toAdd (Abelianization.lift dd y)) hk
  simp only [map_zpow, Abelianization.lift_apply_of, toAdd_zpow, smul_eq_mul] at h
  rw [show dd (E' x) = 1 by simp [hdd, hx], toAdd_one] at h
  obtain rfl : k = 0 := by
    rcases hu with hu | hu <;> rw [hu] at h <;> omega
  have h0 : Abelianization.of (E' x) = 1 := hk.symm.trans (zpow_zero _)
  refine (fundamentalGroupMulEquivOfPath q).abelianizationCongr.map_eq_one_iff.1 ?_
  rw [abelianizationCongr_of]
  exact h0

/-- **The model knot with its axis.** -/
theorem exists_axis_knot :
    ∃ (R : Link (𝓡 3) Sphere₃ 1) (r : ℝ) (T₁ : Tube R) (a : C(Circle, T₁.exterior)),
      IsSlice R ∧ 0 < r ∧ T₁.IsZeroFramed ∧ IsNarrow T₁ r ∧
      (∀ φ, (a φ : Sphere₃) = linkPoint φ 0) ∧
      HasCyclicRootModule T₁.ZeroSurgerySpace (T₁.toSurgery.comp a) ∧
      ∀ p, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (T₁.toSurgery.comp a))).hom p = 0 := by
  obtain ⟨L, hL, hslice⟩ := exists_isClosedBraidFrom_isSlice
  obtain ⟨x₀, e, he⟩ := exists_monotone_loop (w := braidWord) (by simp [braidWord]) ⟨_, hL⟩
  obtain ⟨P, θ₀, hP, hper, hpos, γ, hγ, hmem, hγP, heγ⟩ :=
    he (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)
  obtain ⟨Φ, hΦ, hΦs⟩ := exists_axis_diffeomorph hP hper hpos
  set R := L.toSphere.mapDiffeo Φ
  have hcarR : R.carrier = Φ '' (stereoInv '' L.carrier) := by
    rw [Link.carrier_mapDiffeo, Link.toSphere, Link.carrier_map]
  have hmemR : ∀ z, Φ (stereoInv z) ∈ R.complement ↔ z ∈ L.carrierᶜ := fun z => by
    rw [← SetLike.mem_coe]
    show Φ (stereoInv z) ∈ R.carrierᶜ ↔ _
    rw [hcarR, mem_compl_iff, (EquivLike.injective Φ).mem_set_image,
      stereoInv_injective.mem_set_image,
      mem_compl_iff]
  have haxis : ∀ φ : Circle, linkPoint φ 0 ∈ R.complement := fun φ => by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = φ := ⟨_, Circle.exp_arg φ⟩
    rw [← hΦ t, hmemR]
    exact hmem t
  have hR : ∀ t, zCoord (R 0 t).1 ≠ 0 := fun t h => by
    have hw : wCoord (R 0 t).1 ≠ 0 := fun hw => by
      have := CappedTube.norm_sq_zCoord_add (R 0 t)
      simp [h, hw] at this
    obtain ⟨φ, hφ⟩ := CappedTube.exists_eq_linkPoint hw
    rw [h, smul_zero] at hφ
    exact (show linkPoint φ 0 ∈ R.carrierᶜ from haxis φ) (hφ ▸ Link.apply_mem_carrier R 0 t)
  obtain ⟨T, hTz, -, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere R isOpen_univ (subset_univ _)
  obtain ⟨r, T₁, hr, hz, hn⟩ := exists_isNarrow T hTz hR
  have hae : ∀ φ : Circle, linkPoint φ 0 ∈ T₁.exterior := fun φ h => by
    obtain ⟨i, ⟨s, w⟩, -, hp⟩ := mem_iUnion.1 h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have := hn.zCoord_ne_zero (s, w)
    rw [hp, CappedTube.zCoord_linkPoint, smul_zero] at this
    exact this rfl
  let a : C(Circle, T₁.exterior) := ⟨fun φ => ⟨linkPoint φ 0, hae φ⟩,
    (CappedTube.continuous_linkPoint' continuous_id continuous_const).subtype_mk _⟩
  -- the group of the knot
  let f : C(↥(L.carrierᶜ), R.complement) := ⟨fun z => ⟨Φ (stereoInv z), (hmemR z).2 z.2⟩,
    (Φ.continuous.comp (continuous_stereoInv.comp continuous_subtype_val)).subtype_mk _⟩
  have hf : Function.Bijective (FundamentalGroup.map f x₀) := by
    let A : Set Sphere₃ := stereoInv '' L.carrier
    have hmA : ∀ y, Φ y ∈ R.complement ↔ y ∈ Aᶜ := fun y => by
      rw [← SetLike.mem_coe]
      show Φ y ∈ R.carrierᶜ ↔ _
      rw [hcarR, mem_compl_iff, (EquivLike.injective Φ).mem_set_image, mem_compl_iff]
    let h : ↥Aᶜ ≃ₜ R.complement := Φ.toHomeomorph.subtype fun y => (hmA y).symm
    have := R.pathConnectedSpace_complement_knot
    have : PathConnectedSpace ↥Aᶜ := h.symm.surjective.pathConnectedSpace h.symm.continuous
    have hAC : ∀ z, stereoInv z ∈ A ↔ z ∈ L.carrier :=
      fun z => stereoInv_injective.mem_set_image
    have hpole : spherePole ∉ A := by
      rintro ⟨z, -, hz⟩
      have h1 : stereoInv z ∈ range stereoInv := mem_range_self z
      rw [range_stereoInv_eq_compl_pole] at h1
      exact h1 hz
    let ι : C(↥(L.carrierᶜ), ↥Aᶜ) := ⟨fun z => ⟨stereoInv z, fun hz => z.2 ((hAC z).1 hz)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
    rw [show f = (h : C(↥Aᶜ, R.complement)).comp ι from rfl]
    have hcomp : ⇑(FundamentalGroup.map ((h : C(↥Aᶜ, R.complement)).comp ι) x₀) =
        FundamentalGroup.map (h : C(↥Aᶜ, R.complement)) (ι x₀) ∘ FundamentalGroup.map ι x₀ :=
      funext fun g => map_comp_apply _ _ _ g
    rw [hcomp]
    exact (map_homeomorph_bijective h _).comp (map_bijective_of_coe_eq_stereoInv
      (L.isCompact_carrier.image continuous_stereoInv).isClosed hpole hAC ι (fun _ => rfl) x₀)
  let E : BraidGroupOf ≃* FundamentalGroup R.complement (f x₀) :=
    e.trans (MulEquiv.ofBijective (FundamentalGroup.map f x₀) hf)
  have hgen : (generatorLoop : BraidGroupOf) =
      PresentedGroup.mk _ (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) := by
    rw [map_mul, map_inv]
    rfl
  have hrep : RepresentsLoop (E (generatorLoop : BraidGroupOf)) (T₁.exteriorInclusion.comp a) := by
    rw [hgen]
    show RepresentsLoop (FundamentalGroup.map f x₀ (e _)) _
    rw [heγ]
    refine representsLoop_of_forall_eq_exp (θ := θ₀) (T₁.exteriorInclusion.comp a)
      ((γ.subtypeMk hγ).map f.continuous)
      { toFun := fun u => θ₀ + 2 * Real.pi * u
        source' := by simp
        target' := by simp } fun u => Subtype.ext ?_
    show Φ (stereoInv (γ u)) = linkPoint (Circle.exp _) 0
    rw [hγP, hΦ]
    rfl
  refine ⟨R, r, T₁, a, hΦs _ hslice, hr, hz, hn, fun φ => rfl,
    hasCyclicRootModule_toSurgery T₁ hz E a hrep, fun p => ?_⟩
  refine homology_map_eq_zero_of_abelianization _ ?_ p
  obtain ⟨q, hq⟩ := hrep
  have h₁ : Abelianization.of (circleClass (T₁.exteriorInclusion.comp a)) = 1 := by
    have h := congrArg (fundamentalGroupMulEquivOfPath q).abelianizationCongr
      (abelianization_eq_one_of_degree T₁ E _ generatorLoop.2)
    rw [abelianizationCongr_of] at h
    exact ((congrArg Abelianization.of hq.symm).trans h).trans (map_one _)
  -- push the class into the surgery
  set F := T₁.toSurgery.comp T₁.exteriorRetraction
  have hF : F.comp (T₁.exteriorInclusion.comp a) = T₁.toSurgery.comp a := by
    ext φ
    exact congrArg T₁.toSurgery (T₁.exteriorRetraction_exteriorInclusion (a φ))
  have h := congrArg (Abelianization.map (FundamentalGroup.map F
    ((T₁.exteriorInclusion.comp a) 1))) h₁
  rw [Abelianization.map_of] at h
  replace h := h.trans (map_one _)
  rw [← hF]
  refine Eq.trans (congrArg Abelianization.of ?_) h
  rfl

end FarTopology.Rank

end
