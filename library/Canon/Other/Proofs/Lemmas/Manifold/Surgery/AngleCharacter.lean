import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedHomology
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryCharacter
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryFirstHomology
import Canon.Other.Proofs.Lemmas.Topology.FirstHomologyBasePoint

/-!
# Characters of a surgery off a curve

Let a closed curve `δ` in space miss a framed link, with vector `y` of linking numbers, and let
`A w = n y` for the linking matrix `A`. Then `n` times the solid angle of `δ` minus the combination
of the solid angles of the components by `w` does not turn along the longitudes, so its turns give
an integer character of the first homology of the surgery off the image of `δ`. Modulo `n` it is
minus the product of `w` with the linking numbers.

## Main results

* `Canon.GaussIntegral.exists_lift_sphereAngle`
* `Canon.SpatialFramedLink.exists_angleCharacter`
-/

noncomputable section

open Set Filter Topology Matrix
open scoped Manifold ContDiff Real

namespace Canon

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- The solid angle of a curve along a second one is a lift growing by the linking number. -/
theorem GaussIntegral.exists_lift_sphereAngle {γ δ : ℝ → V3} (h : AreDisjointLoops γ δ) :
    ∃ G : C(unitInterval, ℝ),
      (∀ t : unitInterval, ((G t : ℝ) : AddCircle (1 : ℝ)) =
        sphereAngle γ (toSphereThree (δ t))) ∧
      G 1 - G 0 = (Canon.linkingNumber h : ℝ) := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (solidAngle γ (δ 0))
  have hJ := continuous_inner_integral h.contDiff_left h.contDiff_right h.apply_ne
  have hS := intervalIntegral.continuous_primitive (fun a b => hJ.intervalIntegrable a b) 0
    (μ := MeasureTheory.volume)
  refine ⟨⟨fun t => a +
    (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..1, density γ δ s u) / (4 * π), by fun_prop⟩,
    fun t => ?_, ?_⟩
  · rw [sphereAngle, if_neg (toSphereThree_ne_northPole _), ofSphereThree_toSphereThree,
      solidAngle_comp_loop h, ← ha]
    exact QuotientAddGroup.mk_add (AddSubgroup.zmultiples (1 : ℝ)) a _
  · rw [linkingNumber_cast h, gaussLinkingIntegral_eq_density]
    simp [div_eq_inv_mul]

namespace SpatialFramedLink

variable {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- A longitude of any width links the components as the linking matrix says. -/
theorem linkingNumber_longitude_of_pos (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (i j : Fin F.numComponents) {r : ℝ} (hr : 0 < r)
    (h : AreDisjointLoops (F.curve j) fun t => τ i (t, (r : ℂ))) :
    Canon.linkingNumber h = F.linkingMatrix i j := by
  refine linkingNumber_eq_of_eq_intCast _ ?_
  have hf : ContDiff ℝ ∞ (Function.uncurry fun r t : ℝ => τ i (t, (r : ℂ))) :=
    (hτ.1.smooth i).comp
      (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  have hdis : ∀ r : Ioi (0 : ℝ), AreDisjointLoops (F.curve j) fun t => τ i (t, ((r : ℝ) : ℂ)) :=
    fun r =>
      { contDiff_left := (F.smooth j).of_le (by simp)
        contDiff_right := (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
        periodic_left := F.periodic j
        periodic_right := fun t => hτ.1.periodic i t _
        apply_ne := fun s t e => r.2.ne' (Complex.ofReal_eq_zero.1
          (hτ.1.eq_imp i j _ _ (e.symm.trans (hτ.1.core j s).symm)).2.1) }
  have : PreconnectedSpace (Ioi (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
  have key := gaussLinkingIntegral_eq_of_homotopy (Γ := fun _ : Ioi (0 : ℝ) => F.curve j)
    (Δ := fun r t => τ i (t, ((r : ℝ) : ℂ)))
    ((F.smooth j).continuous.comp continuous_snd)
    (((F.smooth j).continuous_deriv (by simp)).comp continuous_snd)
    (hf.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    ((contDiff_deriv_snd hf).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) hdis ⟨r, hr⟩ ⟨1,
        mem_Ioi.2 one_pos⟩
  simp only [Complex.ofReal_one] at key
  rw [key]
  have h1 := hdis ⟨1, mem_Ioi.2 one_pos⟩
  simp only [Complex.ofReal_one] at h1
  rw [← linkingNumber_cast h1, ← linkingNumber_comm h1, linkingNumber_longitude hτ i j h1.symm]

/-- A closed curve off the link links a thin longitude as it links the component. -/
theorem eventually_linkingNumber_longitude (hτ : F.toLink.IsOpenTubeFamily τ)
    {δ : ℝ → V3} (hδ : ∀ j, AreDisjointLoops δ (F.curve j)) (i : Fin F.numComponents) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ h : AreDisjointLoops δ (fun t => τ i (t, (r : ℂ))),
      Canon.linkingNumber h = Canon.linkingNumber (hδ i) := by
  have hf : ContDiff ℝ ∞ (Function.uncurry fun r t : ℝ => τ i (t, (r : ℂ))) :=
    (hτ.smooth i).comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  have hδc := (hδ i).contDiff_left
  have hev : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      δ q.1 ≠ τ i (q.2, (r : ℂ)) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q _ => ?_
    have hc : Continuous fun z : ℝ × ℝ × ℝ => δ z.2.1 - τ i (z.2.2, (z.1 : ℂ)) :=
      (hδc.continuous.comp (continuous_fst.comp continuous_snd)).sub
        (hf.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    exact ((hc.continuousAt (x := (0, q))).eventually_ne (by
      simpa [hτ.core, sub_eq_zero] using (hδ i).apply_ne q.1 q.2)).mono fun z hz => sub_ne_zero.1 hz
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hdis : ∀ x : Icc (0 : ℝ) r, AreDisjointLoops δ fun t => τ i (t, ((x : ℝ) : ℂ)) := fun x =>
    { contDiff_left := hδc
      contDiff_right := (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      periodic_left := (hδ i).periodic_left
      periodic_right := fun t => hτ.periodic i t _
      apply_ne := fun s t => by
        obtain ⟨s', hs', es⟩ := (hδ i).periodic_left.exists_mem_Ico₀ one_pos s
        obtain ⟨t', ht', et⟩ := Function.Periodic.exists_mem_Ico₀
          (f := fun t => τ i (t, ((x : ℝ) : ℂ))) (fun t => hτ.periodic i t _) one_pos t
        rw [es, et]
        exact hball (by
          rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg x.2.1]
          exact x.2.2.trans_lt hr.2) (s', t') ⟨Ico_subset_Icc_self hs', Ico_subset_Icc_self ht'⟩ }
  refine ⟨hdis ⟨r, hr.1.le, le_rfl⟩, linkingNumber_eq_of_eq_intCast _ ?_⟩
  have : PreconnectedSpace (Icc (0 : ℝ) r) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have key := gaussLinkingIntegral_eq_of_homotopy (Γ := fun _ : Icc (0 : ℝ) r => δ)
    (Δ := fun x t => τ i (t, ((x : ℝ) : ℂ)))
    (hδc.continuous.comp continuous_snd) ((hδc.continuous_deriv le_rfl).comp continuous_snd)
    (hf.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    ((contDiff_deriv_snd hf).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) hdis
    ⟨r, hr.1.le, le_rfl⟩ ⟨0, le_rfl, hr.1.le⟩
  rw [key, linkingNumber_cast (hδ i)]
  simp [hτ.core]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- For a curve `δ` off the link with linking numbers `y`, and `A w = n y`, an integer character
of the surgery off the image of `δ` counts `n` times the turns about `δ` less the linking numbers
weighted by `w`; modulo `n` it is minus these weighted linking numbers. -/
theorem exists_angleCharacter (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) {δ : ℝ → V3} (hδc : ContDiff ℝ 1 δ)
    (hδp : Function.Periodic δ 1) (hδ : ∀ j, AreDisjointLoops δ (F.curve j)) {Z : Set SphereThree}
    (hZ : Z = toSphereThree '' range δ) (hd : Disjoint Z F.toLink.sphereImage)
    [PathConnectedSpace ↥(F.toLink.sphereImage ∪ Z)ᶜ] (u₀ : ↥(F.toLink.sphereImage ∪ Z)ᶜ)
    {n : ℤ} {w : Fin F.numComponents → ℤ}
    (hw : F.linkingMatrix *ᵥ w = n • fun j => Canon.linkingNumber (hδ j)) :
    Function.Surjective (FundamentalGroup.map (g.offSetMap hd) u₀) ∧
    ∃ χ : AbelianizedFundamentalGroup ↥(ψ '' Z)ᶜ (g.offSetMap hd u₀) →+ ℤ,
      (∀ (y : ↥(F.toLink.sphereImage ∪ Z)ᶜ) (l : Path y y)
        (a : Path (g.offSetMap hd y) (g.offSetMap hd u₀)) (G : C(unitInterval, ℝ))
        (H : Fin F.numComponents → C(unitInterval, ℝ)) (d : ℤ) (v : Fin F.numComponents → ℤ),
        (∀ t, ((G t : ℝ) : AddCircle (1 : ℝ)) = GaussIntegral.sphereAngle δ (l t)) →
        (∀ j t, ((H j t : ℝ) : AddCircle (1 : ℝ)) =
          GaussIntegral.sphereAngle (F.curve j) (l t)) →
        G 1 - G 0 = d → (∀ j, H j 1 - H j 0 = v j) →
        χ (AbelianizedFundamentalGroup.conj a (abelianizedClass
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (l.map (g.offSetMap hd).continuous))))) =
            n * d - w ⬝ᵥ v) ∧
      ∀ a, n ∣ χ (abelianizedClass (FundamentalGroup.map (g.offSetMap hd) u₀ a)) +
        w ⬝ᵥ (F.toLink.angleHom ⟨u₀, fun h => u₀.2 (Or.inl h)⟩
          (FundamentalGroup.map (⟨inclusion (compl_subset_compl.2 subset_union_left),
            continuous_inclusion _⟩ :
              C(↥(F.toLink.sphereImage ∪ Z)ᶜ, ↥(F.toLink.sphereImage)ᶜ)) u₀ a)).toAdd := by
  classical
  let U := ↥(F.toLink.sphereImage ∪ Z)ᶜ
  have hδ0 : ∀ q : U, ∀ s, toSphereThree (δ s) ≠ q.1 := fun q s e =>
    q.2 (Or.inr (hZ.symm.subset ⟨δ s, ⟨s, rfl⟩, e⟩))
  have hL0 : ∀ (q : U) j, ∀ s, toSphereThree (F.curve j s) ≠ q.1 := fun q j s e =>
    q.2 (Or.inl ⟨_, mem_iUnion.2 ⟨j, s, rfl⟩, e⟩)
  have hδs : Continuous fun q : U => GaussIntegral.sphereAngle δ q.1 :=
    continuous_iff_continuousAt.2 fun q =>
      (GaussIntegral.continuousAt_sphereAngle hδc hδp (hδ0 q)).comp continuousAt_subtype_val
  have hLs : ∀ j, Continuous fun q : U => GaussIntegral.sphereAngle (F.curve j) q.1 := fun j =>
    continuous_iff_continuousAt.2 fun q =>
      (GaussIntegral.continuousAt_sphereAngle ((F.smooth j).of_le (by simp)) (F.periodic j)
        (hL0 q j)).comp continuousAt_subtype_val
  let Ω : C(U, Circle) := ⟨fun q => AddCircle.toCircle (n • GaussIntegral.sphereAngle δ q.1 -
    ∑ j, w j • GaussIntegral.sphereAngle (F.curve j) q.1),
      AddCircle.continuous_toCircle.comp ((hδs.zsmul n).sub
        (continuous_finsetSum _ fun j _ => (hLs j).zsmul (w j)))⟩
  let Q : FundamentalGroup U u₀ →* Multiplicative ℤ := windingHom Ω u₀
  -- the winding along a loop with lifts of the angles
  have hQval : ∀ (y : U) (c : Path u₀ y) (l : Path y y) (G : C(unitInterval, ℝ))
      (H : Fin F.numComponents → C(unitInterval, ℝ)) (d : ℤ) (v : Fin F.numComponents → ℤ),
      (∀ t, ((G t : ℝ) : AddCircle (1 : ℝ)) = GaussIntegral.sphereAngle δ (l t)) →
      (∀ j t, ((H j t : ℝ) : AddCircle (1 : ℝ)) =
        GaussIntegral.sphereAngle (F.curve j) (l t)) →
      G 1 - G 0 = d → (∀ j, H j 1 - H j 0 = v j) →
      Q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) =
        Multiplicative.ofAdd (n * d - w ⬝ᵥ v) := by
    intro y c l G H d v hG hH hGd hHv
    refine windingHom_conj Ω c l ⟨fun t => 2 * π * (n * G t - ∑ j, w j * H j t), by fun_prop⟩
      (fun t => ?_) ?_
    · show Circle.exp _ = AddCircle.toCircle _
      have hcoe : ((n * G t - ∑ j, w j * H j t : ℝ) : AddCircle (1 : ℝ)) =
          n • GaussIntegral.sphereAngle δ (l t) -
            ∑ j, w j • GaussIntegral.sphereAngle (F.curve j) (l t) := by
        simp only [← zsmul_eq_mul]
        rw [AddCircle.coe_sub, AddCircle.coe_zsmul, hG]
        congr 1
        refine (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _).trans
          (Finset.sum_congr rfl fun j _ => ?_)
        rw [← hH j t]
        exact (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_zsmul _ _
      rw [← hcoe, AddCircle.toCircle_apply_mk, div_one]
      rfl
    · simp only [ContinuousMap.coe_mk, ← mul_sub]
      push_cast [dotProduct]
      rw [← hGd]
      simp only [← hHv, mul_sub, Finset.sum_sub_distrib]
      ring
  have hQ : ∀ i, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (y : U) (c : Path u₀ y) (l : Path y y),
      (∀ t : unitInterval, (l t).1 = toSphereThree (τ i ((t : ℝ), (r : ℂ)))) →
        Q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) = 1 :=
          fun i => by
    filter_upwards [eventually_linkingNumber_longitude hτ.1 hδ i, self_mem_nhdsWithin]
      with r ⟨hdr, hlk⟩ (hr : 0 < r) y c l hl
    have hdj : ∀ j, AreDisjointLoops (F.curve j) fun t => τ i (t, (r : ℂ)) := fun j =>
      { contDiff_left := (F.smooth j).of_le (by simp)
        contDiff_right := hdr.contDiff_right
        periodic_left := F.periodic j
        periodic_right := hdr.periodic_right
        apply_ne := fun s t e => hr.ne' (Complex.ofReal_eq_zero.1
          (hτ.1.eq_imp i j _ _ (e.symm.trans (hτ.1.core j s).symm)).2.1) }
    obtain ⟨G, hG, hGd⟩ := GaussIntegral.exists_lift_sphereAngle hdr
    choose H hH hHv using fun j => GaussIntegral.exists_lift_sphereAngle (hdj j)
    rw [hQval y c l G H _ (F.linkingMatrix i) (fun t => by rw [hl]; exact hG t)
      (fun j t => by rw [hl]; exact hH j t) hGd fun j => by
        rw [hHv, linkingNumber_longitude_of_pos hτ i j hr (hdj j)], hlk]
    refine Multiplicative.toAdd.injective ?_
    have hwi := congrFun hw i
    rw [dotProduct_comm]
    simp only [mulVec, Pi.smul_apply, smul_eq_mul] at hwi
    show _ = (0 : ℤ)
    rw [toAdd_ofAdd, hwi, sub_self]
  have hZc : IsClosed Z := by
    rw [hZ]
    exact ((hδp.compact_of_continuous one_ne_zero hδc.continuous).image
      continuous_toSphereThree).isClosed
  obtain ⟨hsurj, χ₀, hχ₀⟩ := g.exists_hom_offSet hZc hd u₀ Q hQ
  refine ⟨hsurj, MonoidHom.toAdditiveLeft (Abelianization.lift χ₀),
    fun y l a G H d v hG hH hGd hHv => ?_, fun a => ?_⟩
  · let c := PathConnectedSpace.somePath u₀ y
    rw [AbelianizedFundamentalGroup.conj_eq a (c.map (g.offSetMap hd).continuous).symm,
      AbelianizedFundamentalGroup.conj_homologyClass]
    refine Eq.trans ?_ (congrArg Multiplicative.toAdd (hQval y c l G H d v hG hH hGd hHv))
    rw [← hχ₀]
    show (χ₀ _).toAdd = (χ₀ _).toAdd
    refine congrArg (fun z => (χ₀ z).toAdd) ?_
    show (Path.Homotopic.Quotient.mk (c.map _).symm).symm.trans
      ((Path.Homotopic.Quotient.mk (l.map _)).trans (Path.Homotopic.Quotient.mk (c.map _).symm)) =
        Path.Homotopic.Quotient.mk (((c.trans l).trans c.symm).map (g.offSetMap hd).continuous)
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, ← Path.Homotopic.Quotient.mk_symm,
      Path.symm_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
  · obtain ⟨p, rfl⟩ : ∃ p : Path u₀ u₀,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = a :=
      Quotient.inductionOn a fun p => ⟨p, rfl⟩
    let incl : C(U, ↥(F.toLink.sphereImage)ᶜ) :=
      ⟨inclusion (compl_subset_compl.2 subset_union_left), continuous_inclusion _⟩
    have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (GaussIntegral.sphereAngle δ u₀.1)
    let pG : C(unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun t => GaussIntegral.sphereAngle δ (p t), hδs.comp p.continuous⟩
    let G := cov.liftPath pG b (by simpa [pG] using hb.symm)
    have hG : ∀ t, ((G t : ℝ) : AddCircle (1 : ℝ)) = pG t :=
      congrFun (cov.liftPath_lifts _ _ _)
    let H := fun j => cov.liftPath (((p.map incl.continuous).map
      (F.toLink.componentAngle j).continuous).toContinuousMap)
        (F.toLink.angleLift (incl u₀) j : ℝ) (by
          simpa using (F.toLink.angleLift (incl u₀) j).2.symm)
    have hH : ∀ j t, ((H j t : ℝ) : AddCircle (1 : ℝ)) =
        GaussIntegral.sphereAngle (F.curve j) (p t) := fun j =>
      congrFun (cov.liftPath_lifts _ _ _)
    obtain ⟨d, hd'⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((QuotientAddGroup.eq_iff_sub_mem (x := G 1) (y := G 0)
        (N := AddSubgroup.zmultiples (1 : ℝ))).1 (by
        show ((G 1 : ℝ) : AddCircle (1 : ℝ)) = ((G 0 : ℝ) : AddCircle (1 : ℝ))
        rw [hG, hG]; simp [pG]))
    let v := (F.toLink.angleHom (incl u₀)
      (FundamentalGroup.map incl u₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))).toAdd
    have hv : ∀ j, H j 1 - H j 0 = (v j : ℝ) := fun j =>
      (turns_eq (F.toLink.angleLift (incl u₀) j) ((p.map incl.continuous).map
        (F.toLink.componentAngle j).continuous) (H j) (hH j) (cov.liftPath_zero _ _ _)).symm
    have h1 := hQval u₀ (Path.refl u₀) p G H d v hG hH (by simpa using hd'.symm) hv
    have e : Path.Homotopic.Quotient.mk (((Path.refl u₀).trans p).trans (Path.refl u₀).symm) = Path.Homotopic.Quotient.mk p := by
      simp [Path.Homotopic.Quotient.mk_trans]
    rw [e, ← hχ₀] at h1
    refine ⟨d, ?_⟩
    have h2 : MonoidHom.toAdditiveLeft (Abelianization.lift χ₀) (abelianizedClass
        (FundamentalGroup.map (g.offSetMap hd) u₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))) =
          n * d - w ⬝ᵥ v := congrArg Multiplicative.toAdd h1
    rw [h2]
    exact sub_add_cancel _ _

end SpatialFramedLink

end Canon
