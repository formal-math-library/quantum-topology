import Canon.Other.Proofs.Knot.PeripheralSystem.TopologicalTube
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.BandTube
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.OfRigidity

/-!
# Topological tubes narrowed to tubes

An orientation-preserving topological embedding of the solid torus becomes, when narrowed inside
its open part, an orientation-preserving tube with the same core, and the radial homotopy between
the two boundary tori carries one peripheral pair to the other.

## Main results

* `Canon.IsTube.isTopologicalTube`
* `Canon.IsTopologicalTube.IsPeripheralPair.exists_tube`
-/

noncomputable section

open Set Filter Topology Metric Real
open scoped unitInterval

namespace Canon

open SphereThree SolidTorus

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {τ : SolidTorus → SphereThree}

/-- The extension agrees with the embedding on the solid torus. -/
theorem solidTorusExtend_apply (τ : SolidTorus → SphereThree) (x : SolidTorus) :
    solidTorusExtend τ (x.1, x.2) = τ x :=
  (Function.Injective.extend_apply (f := fun p : SolidTorus => (p.1, (p.2 : ℂ)))
    (fun _ _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Subtype.ext h.2)) τ (fun _ => northPole) x : _)

/-- The extension of an embedding is continuous on the closed solid torus. -/
theorem continuousOn_solidTorusExtend (hτ : IsEmbedding τ) :
    ContinuousOn (solidTorusExtend τ) {x | ‖x.2‖ ≤ 1} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun x : {x : Circle × ℂ | ‖x.2‖ ≤ 1} =>
      τ (x.1.1, ⟨x.1.2, mem_closedBall_zero_iff.2 x.2⟩) :=
    hτ.continuous.comp (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _))
  exact hc.congr fun x => (solidTorusExtend_apply τ _).symm

/-- A tube that preserves orientation is an orientation-preserving topological embedding. -/
theorem IsTube.isTopologicalTube (hτ : IsTube τ) (ho : IsOrientationPreservingTube τ) :
    IsTopologicalTube τ := by
  obtain ⟨f, hf, hfτ, hfo⟩ := ho
  have hgf : ∀ u : E, ‖(circlePlane u).2‖ < 1 →
      solidTorusExtend τ (circlePlane u) = f (circlePlane u) := fun u hu =>
    (solidTorusExtend_apply τ ((circlePlane u).1,
      ⟨(circlePlane u).2, mem_closedBall_zero_iff.2 hu.le⟩)).trans (hfτ _)
  refine ⟨hτ.isEmbedding, fun v hv hpole => ?_⟩
  have h := hfo v (by rw [← circlePlane_apply, ← hgf v hv]; exact hpole)
  refine isOrientationPreservingAt_iff.2 ((isOrientationPreservingAt_iff.1 h).congr ?_)
  filter_upwards [(isOpen_lt circlePlane.continuous.snd.norm continuous_const).mem_nhds
    (show ‖(circlePlane v).2‖ < 1 from hv)] with u hu
  exact congrArg ofSphereThree (hgf u hu).symm

/-- The narrowed embedding is a tube that preserves orientation. -/
private theorem exists_narrowed (hτ : IsTopologicalTube τ) :
    ∃ (g : Circle × ℂ → Circle × ℂ), Continuous g ∧ (∀ x, ‖(g x).2‖ < 1) ∧
      (∀ z, g (z, 0) = (z, 0)) ∧ (∀ z w, ∃ c : ℝ, 0 < c ∧ g (z, w) = (z, c • w)) ∧
      IsOrientationPreservingTube fun x : SolidTorus => solidTorusExtend τ (g (x.1, x.2)) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  let g : Circle × ℂ → Circle × ℂ := squeezeTube (1 / 2) ∘ squeezeTube 1
  have hgo : IsOpenEmbedding g :=
    (isOpenEmbedding_squeezeTube _).comp (isOpenEmbedding_squeezeTube 1)
  have hlt : ∀ x, ‖(g x).2‖ < 1 := fun x => (norm_squeezeTube_lt hr _).trans (by norm_num)
  obtain ⟨G, hG, hgG, hdet⟩ := exists_lift_squeezeTube hr
  refine ⟨g, hgo.continuous, hlt, fun z => by simp [g], fun z w => ?_, ?_⟩
  · refine ⟨(1 / 2) / √(1 + 2 * ‖w‖ ^ 2), by positivity, ?_⟩
    exact squeezeTube_squeezeTube hr (z, w)
  let F : Circle × ℂ → SphereThree := solidTorusExtend τ ∘ g
  have hFc : Continuous F :=
    (continuousOn_solidTorusExtend hτ.isEmbedding).comp_continuous hgo.continuous
      fun x => (hlt x).le
  have hFi : Function.Injective F := fun x y e => by
    have hx := solidTorusExtend_apply τ ((g x).1, ⟨(g x).2, mem_closedBall_zero_iff.2 (hlt x).le⟩)
    have hy := solidTorusExtend_apply τ ((g y).1, ⟨(g y).2, mem_closedBall_zero_iff.2 (hlt y).le⟩)
    have h := hτ.isEmbedding.injective (hx.symm.trans (e.trans hy))
    exact hgo.injective (Prod.ext (congrArg (fun q : SolidTorus => q.1) h)
      (congrArg (fun q : SolidTorus => (q.2 : ℂ)) h))
  refine ⟨F, CompanionTorus.isOpenEmbedding_of_injective_circle_prod hFc hFi, fun _ => rfl,
    fun v hv => ?_⟩
  set φ : E → E := fun u => ofSphereThree (solidTorusExtend τ (circlePlane u))
  have hgv : g (circlePlane v) = circlePlane (G v) := hgG v
  have hGlt : ‖(circlePlane (G v)).2‖ < 1 := hgv ▸ hlt _
  have hpole : solidTorusExtend τ (circlePlane (G v)) ≠ northPole := by
    rw [← hgv]; exact hv
  have e : (fun u : E => ofSphereThree (F (Circle.exp (u 0), ⟨u 1, u 2⟩))) = φ ∘ G :=
    funext fun u => congrArg (fun x => ofSphereThree (solidTorusExtend τ x)) (hgG u)
  rw [e]
  let B : Set E := {u | ‖(circlePlane u).2‖ < 1}
  have hB : IsOpen B := isOpen_lt circlePlane.continuous.snd.norm continuous_const
  have hc : ContinuousOn (fun u => solidTorusExtend τ (circlePlane u)) B :=
    (continuousOn_solidTorusExtend hτ.isEmbedding).comp circlePlane.continuous.continuousOn
      fun u (hu : ‖(circlePlane u).2‖ < 1) => hu.le
  let D : Set E := B ∩ (fun u => solidTorusExtend τ (circlePlane u)) ⁻¹' {northPole}ᶜ
  have hD : IsOpen D := hc.isOpen_inter_preimage hB isOpen_compl_singleton
  have hφc : ContinuousOn φ D :=
    continuousOn_ofSphereThree.comp (hc.mono inter_subset_left) fun _ hu => hu.2
  have hGD : G v ∈ D := ⟨hGlt, hpole⟩
  have hd : LinearMap.det (fderiv ℝ G v : E →ₗ[ℝ] E) ≠ 0 := (hdet v).ne'
  have hL : HasFDerivAt G ((LinearMap.equivOfDetNeZero _ hd).toContinuousLinearEquiv : E →L[ℝ] E)
      v := ((hG.differentiable (by simp)) v).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun _ => rfl)
  refine IsOrientationPreservingAt.comp (hτ.orientation (G v) hGlt hpole)
    ((isOrientationPreservingAt_iff_det_pos hL
      (Eventually.of_forall fun _ => hG.continuous.continuousAt)).2 ?_)
    hG.continuous.continuousAt ?_ ?_
  · exact hdet v
  · filter_upwards [hD.mem_nhds hGD] with y hy using hφc.continuousAt (hD.mem_nhds hy)
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hD.mem_nhds hGD, ball_mem_nhds (G v) pi_pos] with y hy hyb hne e
    refine hne (injOn_circlePlane (G v) hyb (mem_ball_self pi_pos) ?_)
    have h' := congrArg toSphereThree e
    rw [toSphereThree_ofSphereThree hy.2, toSphereThree_ofSphereThree hpole] at h'
    have hx := solidTorusExtend_apply τ
      ((circlePlane y).1, ⟨(circlePlane y).2, mem_closedBall_zero_iff.2 hy.1.le⟩)
    have hy' := solidTorusExtend_apply τ
      ((circlePlane (G v)).1, ⟨(circlePlane (G v)).2, mem_closedBall_zero_iff.2 hGlt.le⟩)
    have h := hτ.isEmbedding.injective (hx.symm.trans (h'.trans hy'))
    exact Prod.ext (congrArg (fun q : SolidTorus => q.1) h) (congrArg (fun q : SolidTorus => (q.2 : ℂ)) h)

/-- An orientation-preserving topological embedding narrows to an orientation-preserving tube
with the same parametrised core, the classes of the loops on the two boundary tori corresponding
under an isomorphism of the knot groups. -/
theorem IsTopologicalTube.exists_tube (hτ : IsTopologicalTube τ) (p : Torus) :
    ∃ (ρ : SolidTorus → SphereThree) (hρ : IsTube ρ),
      IsOrientationPreservingTube ρ ∧ ρ ∘ core = τ ∘ core ∧
      ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p) ≃*
          FundamentalGroup ↥(tubeCore ρ)ᶜ (hρ.torusBasePoint p),
        ∀ a b, e (hτ.peripheralClass p a b) = hρ.peripheralClass p a b := by
  obtain ⟨g, hgc, hlt, hg0, hgw, hρo⟩ := exists_narrowed hτ
  set ρ : SolidTorus → SphereThree := fun x => solidTorusExtend τ (g (x.1, x.2))
  have hρ : IsTube ρ := let ⟨f, hf, hfρ, _⟩ := hρo; ⟨f, hf, hfρ⟩
  have hcore : ρ ∘ core = τ ∘ core := funext fun z => by
    show solidTorusExtend τ (g (z, 0)) = _
    rw [hg0]
    exact solidTorusExtend_apply τ (core z)
  have hK : tubeCore ρ = tubeCore τ := congrArg range hcore
  -- the radial segment from the boundary torus to the narrowed one
  let s : I × Torus → Circle × ℂ := fun x =>
    (x.2.1, (1 - (x.1 : ℝ)) • (x.2.2 : ℂ) + (x.1 : ℝ) • (g (x.2.1, x.2.2)).2)
  have hs : ∀ x, ‖(s x).2‖ ≤ 1 ∧ (s x).2 ≠ 0 := fun ⟨t, z, w⟩ => by
    obtain ⟨c, hc, hgc⟩ := hgw z w
    have h1 := hlt (z, w)
    rw [hgc, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc.le] at h1
    have e : (s (t, z, w)).2 = ((1 - (t : ℝ)) + t * c) • (w : ℂ) := by
      simp only [s, hgc, add_smul, mul_smul]
    have hpos : 0 < (1 - (t : ℝ)) + t * c := by
      rcases t.2.1.lt_or_eq with ht | ht
      · nlinarith [t.2.2, mul_pos ht hc]
      · rw [← ht]; norm_num
    rw [e, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hpos.le]
    exact ⟨by nlinarith [t.2.1, t.2.2], smul_ne_zero hpos.ne' (Circle.coe_ne_zero _)⟩
  have hmem : ∀ x, solidTorusExtend τ (s x) ∈ (tubeCore τ)ᶜ := fun x => by
    rintro ⟨z, hz⟩
    have hx := solidTorusExtend_apply τ ((s x).1, ⟨(s x).2, mem_closedBall_zero_iff.2 (hs x).1⟩)
    exact (hs x).2
      (congrArg (fun q : SolidTorus => (q.2 : ℂ)) (hτ.isEmbedding.injective (hz.trans hx))).symm
  let T : C(Torus, ↥(tubeCore ρ)ᶜ) := (tubeComplCongr hK.symm).comp hτ.torusToCompl
  have hom : T.Homotopic hρ.torusToCompl := by
    refine ⟨⟨⟨fun x => ⟨solidTorusExtend τ (s x), hK.symm ▸ hmem x⟩, ?_⟩,
      fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩
    · exact ((continuousOn_solidTorusExtend hτ.isEmbedding).comp_continuous (by fun_prop)
        fun x => (hs x).1).subtype_mk _
    · show solidTorusExtend τ (s (0, x)) = τ (boundaryMap x)
      rw [show s (0, x) = ((boundaryMap x).1, ((boundaryMap x).2 : ℂ)) from
        Prod.ext rfl (by simp [s, boundaryMap])]
      exact solidTorusExtend_apply τ _
    · show solidTorusExtend τ (s (1, x)) = solidTorusExtend τ (g (x.1, (x.2 : ℂ)))
      obtain ⟨c, -, hgc⟩ := hgw x.1 (x.2 : ℂ)
      exact congrArg _ (Prod.ext (by simp [s, hgc]) (by simp [s]))
  let L : C(Torus, Torus) := ⟨(p * ·), continuous_const_mul p⟩
  obtain ⟨q, hq⟩ := exists_mulEquiv_of_homotopic
    (hom.comp (ContinuousMap.Homotopic.refl L)) (x := (1 : Torus))
    (y := tubeComplCongr hK.symm (hτ.torusBasePoint p)) (z := hρ.torusBasePoint p)
    (congrArg (fun a => tubeComplCongr hK.symm (hτ.torusBasePoint a)) (mul_one p))
    (congrArg hρ.torusBasePoint (mul_one p))
  let φ : ↥(tubeCore τ)ᶜ ≃ₜ ↥(tubeCore ρ)ᶜ := Homeomorph.setCongr (by rw [hK])
  obtain ⟨e₁, he₁⟩ := exists_mulEquiv_mapOfEq φ
    (x := hτ.torusBasePoint p) (y := tubeComplCongr hK.symm (hτ.torusBasePoint p)) (Subtype.ext rfl)
  let e := e₁.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath q)
  have he : ∀ a b, e (hτ.peripheralClass p a b) = hρ.peripheralClass p a b := fun a b => by
    have hb : L (torusCurve a b 1) = p := by simp [L, torusCurve, ← Prod.one_eq_mk]
    have h1 : (ρ' : C(Torus, ↥(tubeCore ρ)ᶜ)) → ∀ y, ρ' p = y →
        ((ρ'.comp L).comp (torusCurve a b)) 1 = y := fun ρ' y hy => (congrArg ρ' hb).trans hy
    show FundamentalGroup.fundamentalGroupMulEquivOfPath q (e₁ _) = _
    refine Eq.trans (congrArg _ ?_) ((hq (torusBaseClass a b)).trans
      ((mapOfEq_comp (hρ.torusToCompl.comp L) (torusCurve a b) _ _
          (h1 hρ.torusToCompl _ rfl) _).trans
        (mapOfEq_congr rfl _ _ _)))
    rw [he₁]
    refine (mapOfEq_comp (φ : C(↥(tubeCore τ)ᶜ, ↥(tubeCore ρ)ᶜ))
      ((hτ.torusToCompl.comp L).comp (torusCurve a b)) _ _ (h1 T _ rfl) _).trans
      ((mapOfEq_congr (ContinuousMap.ext fun z => Subtype.ext rfl) _ _ _).trans
        (mapOfEq_comp (T.comp L) (torusCurve a b) (y := (1 : Torus)) (by simp [torusCurve, ← Prod.one_eq_mk]) _
          (h1 T _ rfl) _).symm)
  exact ⟨ρ, hρ, hρo, hcore, e, he⟩

/-- An isomorphism of groups preserves and reflects vanishing in the abelianisation. -/
theorem isNullHomologous_mulEquiv_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : FundamentalGroup X x ≃* FundamentalGroup Y y)
    (γ : FundamentalGroup X x) : IsNullHomologous (e γ) ↔ IsNullHomologous γ := by
  show Abelianization.of (e γ) = 1 ↔ Abelianization.of γ = 1
  rw [← abelianizationCongr_of e, MulEquiv.map_eq_one_iff]

/-- A peripheral pair of an orientation-preserving topological embedding is that of a tube with
the same parametrised core, up to an isomorphism of the knot groups. -/
theorem IsTopologicalTube.IsPeripheralPair.exists_tube {hτ : IsTopologicalTube τ} {p : Torus}
    {μ ℓ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p)}
    (h : hτ.IsPeripheralPair p μ ℓ) :
    ∃ (ρ : SolidTorus → SphereThree) (hρ : IsTube ρ),
      ρ ∘ core = τ ∘ core ∧
      ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p) ≃*
          FundamentalGroup ↥(tubeCore ρ)ᶜ (hρ.torusBasePoint p),
        hρ.IsPeripheralPair p (e μ) (e ℓ) := by
  obtain ⟨ρ, hρ, hρo, hcore, e, he⟩ := hτ.exists_tube p
  obtain ⟨hμ, k, hℓ, hnull⟩ := h
  exact ⟨ρ, hρ, hcore, e, hρo, by rw [hμ, he], k, by rw [hℓ, he],
    (isNullHomologous_mulEquiv_iff e ℓ).2 hnull⟩

end Canon

end
