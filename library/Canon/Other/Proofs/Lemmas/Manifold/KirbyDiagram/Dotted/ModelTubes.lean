import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Ball
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.HighPoint
import Canon.Other.Proofs.Lemmas.Manifold.SampleDiscs
import Canon.Other.Proofs.Manifold.KirbyDiagram

/-!
# Tubes about the rims of the model

The orbits through the slabs of the pairs meet the unit sphere in tubes about the rims, which are
the circles of the standard unlink; their longitudes are concentric circles, so the framings are
zero.

## Main definitions

* `Canon.DottedModel.tube m`: the tube about a circle of the unlink.

## Main results

* `Canon.DottedModel.isSpanningDiscs_shiftedDisc`, `Canon.DottedModel.hasTubeFramings_tube`;
* `Canon.DottedModel.sphereImage_unlink`: the unlink is the set of the rims.
-/

noncomputable section

open Set Filter Real Metric Function
open scoped ContDiff Topology

namespace Canon.DottedModel

open DottedBirth (Space exit slab rimRadius)

variable {k : ℕ}

theorem two_le_pairRadius : 2 ≤ pairRadius := by
  have := shiftWidth_pos
  unfold pairRadius
  linarith

/-- The tube about the `m`-th circle: the places where the orbits of the slab rise. -/
def tube (m : ℕ) (q : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  plane m (exit pairRadius q).1 (exit pairRadius q).2

theorem place_three (m : ℕ) (p : ℝ × ℂ) :
    place m (3, p) = (toSphereThree (plane m p.1 p.2) : EuclideanSpace ℝ (Fin 4)) := by
  simp [place, spherePart]

theorem flow_exit_mem_cylinder (q : ℝ × ℂ) :
    (exit pairRadius q).1 ^ 2 ≤ 5 ∧ ‖(exit pairRadius q).2‖ ^ 2 ≤ pairRadius ^ 2 + 1 := by
  obtain ⟨h1, h2⟩ := DottedBirth.slab_mem_cylinder pairRadius q
  exact DottedBirth.flow_mem_cylinder pairRadius h1 h2 _

/-- In the model the orbit of a point of the slab crosses the sphere at the tube. -/
theorem exists_flow_eq_tube (j : Fin k) (q : ℝ × ℂ) :
    ∃ t, flow k t (place j (slab q)) =
      (toSphereThree (tube j q) : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨t, ht, e, hy⟩ := DottedBirth.exists_flow_slab_eq pairRadius two_le_pairRadius q
  obtain ⟨h1, h2⟩ := DottedBirth.slab_mem_cylinder pairRadius q
  refine ⟨t, ?_⟩
  rw [flow_place j le_rfl ht.le h1 h2 (fun u hu => (hy u hu).trans (by norm_num)) ⟨ht.le, le_rfl⟩,
    e, place_three]
  rfl

/-- The core of a tube is the circle of the unlink. -/
theorem tube_zero (m : ℕ) (t : ℝ) : tube m (t, 0) = Link.unitCircleAt m t := by
  have h := DottedBirth.exit_of_real pairRadius t 0
  rw [Complex.ofReal_zero, DottedBirth.norm_exit_zero pairRadius two_le_pairRadius] at h
  have hr := rim_pos.ne'
  simp only [rim] at hr
  ext i
  fin_cases i <;> simp [tube, h, plane, rim, Link.unitCircleAt, unitPoint_eq_exp,
    Complex.exp_re, Complex.exp_im] <;> field_simp

/-- The longitude of a tube is a concentric circle in the same plane. -/
theorem exists_tube_one (m : ℕ) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≠ 1 ∧
    ∀ t, tube m (t, 1) = !₂[3 * (m : ℝ) + ρ * cos (2 * π * t), ρ * sin (2 * π * t), 0] := by
  set ρ := ‖(exit pairRadius (0, ((1 : ℝ) : ℂ))).2‖
  have hr := rim_pos
  refine ⟨ρ / rim, by positivity, fun h => ?_, fun t => ?_⟩
  · rw [div_eq_one_iff_eq hr.ne', rim, ← DottedBirth.norm_exit_zero pairRadius two_le_pairRadius,
      ← Complex.ofReal_zero] at h
    have h0 := DottedBirth.exit_of_real pairRadius 0 0
    have h1 := DottedBirth.exit_of_real pairRadius 0 1
    rw [← h] at h0
    have := (DottedBirth.exit_eq_imp pairRadius two_le_pairRadius (h1.trans h0.symm)).1
    simp at this
  · have h := DottedBirth.exit_of_real pairRadius t 1
    rw [Complex.ofReal_one] at h
    ext i
    fin_cases i <;> simp [tube, h, plane, ρ, unitPoint_eq_exp, Complex.exp_re,
      Complex.exp_im] <;> ring

theorem contDiff_plane (m : ℕ) : ContDiff ℝ ∞ fun p : ℝ × ℂ => plane m p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [plane]
  · exact contDiff_const.add ((Complex.reCLM.contDiff.comp contDiff_snd).div_const _)
  · exact (Complex.imCLM.contDiff.comp contDiff_snd).div_const _
  · exact contDiff_fst.div_const _

theorem bijective_fderiv_tube (m : ℕ) (q : ℝ × ℂ) : Bijective (fderiv ℝ (tube m) q) := by
  set P : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => plane m p.1 p.2
  set g : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun x =>
    (rim * x 2, ((rim * (x 0 - 3 * m) : ℝ) : ℂ) + ((rim * x 1 : ℝ) : ℂ) * Complex.I)
  have hr := rim_pos.ne'
  have hgP : g ∘ P = id := funext fun p => by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [g, P, plane] <;> field_simp
  have hP := ((contDiff_plane m).differentiable (by simp) (exit pairRadius q)).hasFDerivAt
  have hg : DifferentiableAt ℝ g (P (exit pairRadius q)) := by
    simp only [g]
    fun_prop
  have hPi : Injective (fderiv ℝ P (exit pairRadius q)) :=
    injective_fderiv_of_leftInverse hP.differentiableAt hg (.of_forall (congrFun hgP))
  have hPb : Bijective (fderiv ℝ P (exit pairRadius q)) := ⟨hPi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ((fderiv ℝ P
      (exit pairRadius q) : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) (by simp [Module.finrank_prod])).1 hPi⟩
  have e := fderiv_comp q hP.differentiableAt
    ((DottedBirth.contDiff_exit pairRadius).differentiable (by simp) q)
  rw [show tube m = P ∘ exit pairRadius from rfl, e, ContinuousLinearMap.coe_comp]
  exact hPb.comp (DottedBirth.bijective_fderiv_exit pairRadius two_le_pairRadius q)

/-- The tubes are disjoint and embedded. -/
theorem isOpenTubeFamily_tube :
    (Link.unlink k).IsOpenTubeFamily fun i => tube (i : ℕ) where
  smooth i := (contDiff_plane _).comp (DottedBirth.contDiff_exit _)
  periodic i t z := by simp [tube, DottedBirth.exit_periodic]
  deriv_bijective i p := bijective_fderiv_tube _ p
  eq_imp i j p q h := by
    have hc : ∀ r, ((3, exit pairRadius r) : Space) ∈ column := fun r =>
      mem_column_of_cylinder (flow_exit_mem_cylinder r).1 (flow_exit_mem_cylinder r).2
    have e : place (i : ℕ) ((3, exit pairRadius p) : Space) =
        place (j : ℕ) ((3, exit pairRadius q) : Space) := by
      rw [place_three, place_three]
      exact congrArg (fun w => (toSphereThree w : EuclideanSpace ℝ (Fin 4))) h
    obtain rfl : i = j := Fin.ext (eq_of_place_mem_column (hc p) (hc q) e)
    have e' := congrArg (unplace (i : ℕ)) e
    rw [unplace_place, unplace_place] at e'
    obtain ⟨h1, n, hn⟩ :=
      DottedBirth.exit_eq_imp pairRadius two_le_pairRadius (Prod.ext_iff.1 e').2
    exact ⟨rfl, h1, n, hn⟩
  core i t := tube_zero _ t

/-- The framings of the tubes are zero. -/
theorem hasTubeFramings_tube : (Link.unlink k).HasTubeFramings (fun i => tube (i : ℕ)) 0 := by
  refine ⟨isOpenTubeFamily_tube, fun i => ?_⟩
  obtain ⟨ρ, hρ, hρ1, hl⟩ := exists_tube_one (i : ℕ)
  have hd : AreDisjointLoops ((Link.unlink k).curve i) fun t => tube (i : ℕ) (t, 1) :=
    ⟨((Link.unlink k).smooth i).of_le (by simp),
      ((isOpenTubeFamily_tube.smooth i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp),
      (Link.unlink k).periodic i, fun t => isOpenTubeFamily_tube.periodic i t 1, fun s t h => by
        rw [← show tube (i : ℕ) (s, 0) = (Link.unlink k).curve i s from tube_zero _ s] at h
        exact zero_ne_one (isOpenTubeFamily_tube.eq_imp i i (s, 0) (t, 1) h).2.1⟩
  refine ⟨hd, linkingNumber_eq_of_eq_intCast hd ?_⟩
  -- coplanar curves have vanishing integrand
  have hz : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ), ContDiff ℝ 1 γ → (∀ t, γ t 2 = 0) →
      deriv γ s 2 = 0 := fun γ s hγ h0 => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
      (hγ.differentiable one_ne_zero s).hasDerivAt
    rw [show (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ γ = fun _ => (0 : ℝ) from funext h0]
      at this
    exact this.unique (hasDerivAt_const s (0 : ℝ))
  have hc : ∀ t, (Link.unlink k).curve i t 2 = 0 := fun t => by
    simp [Link.unlink, Link.unitCircleAt]
  have hc' : ∀ t, tube (i : ℕ) (t, 1) 2 = 0 := fun t => by simp [hl]
  simp [gaussLinkingIntegral, Matrix.det_fin_three, hz _ _ hd.contDiff_left hc,
    hz _ _ hd.contDiff_right hc', hc, hc']

/-- The shifted flat discs span the standard unlink. -/
theorem isSpanningDiscs_shiftedDisc : (Link.unlink k).IsSpanningDiscs Finset.univ
    fun i => SampleDiscs.shiftedDisc ((i : ℕ) : ℝ) where
  smooth i _ := (SampleDiscs.shiftedDisc_embedded _).1
  immersive i _ z _ := (SampleDiscs.shiftedDisc_embedded _).2.2 z
  boundary i _ := SampleDiscs.image_shiftedDisc_sphere i
  eq_imp i _ j _ z hz w hw h := by
    rw [mem_closedBall_zero_iff] at hz hw
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    simp [SampleDiscs.shiftedDisc] at h0
    obtain ⟨z1, z2⟩ := DottedBirth.re_bounds hz
    obtain ⟨w1, w2⟩ := DottedBirth.re_bounds hw
    have hij : i = j := by
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with hl | hl | hl
      · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hl
        linarith
      · exact Fin.ext hl
      · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hl
        linarith
    subst hij
    exact ⟨rfl, (SampleDiscs.shiftedDisc_embedded _).2.1 h⟩

/-- The standard unlink, seen in the sphere, is the union of the rims. -/
theorem sphereImage_unlink : (Link.unlink k).sphereImage = rims k := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Link.image, mem_iUnion, mem_range] at hx
    obtain ⟨i, t, rfl⟩ := hx
    refine ⟨i, (3, exit pairRadius (t, 0)), ?_, ?_⟩
    · obtain ⟨l, -, hl, -⟩ :=
        DottedBirth.exists_flow_slab_eq pairRadius two_le_pairRadius (t, 0)
      rw [← hl]
      refine (DottedBirth.flow_mem_bowl_iff pairRadius _ l).2 ?_
      have := DottedBirth.plateau_mem_bowl pairRadius (v := unitPoint t)
        (by rw [norm_unitPoint]; linarith [two_le_pairRadius])
      simpa [slab, DottedBirth.highPoint] using this
    · rw [place_three]
      exact congrArg (fun w => (toSphereThree w : EuclideanSpace ℝ (Fin 4))) (tube_zero _ t)
  · rintro ⟨j, ⟨y, z, v⟩, hp, hq⟩
    have hy : y = 3 := by
      have := congrArg norm hq
      rw [norm_place, norm_eq_of_mem_sphere, exp_eq_one_iff] at this
      exact sub_eq_zero.1 this
    subst hy
    rcases (DottedBirth.mem_bowl_iff_profile pairRadius pairRadius_pos _).1 hp with
      h | ⟨hz, t, ht, hv⟩
    · simp at h
      norm_num at h
    simp only at hz hv ht
    have hrim : ‖v‖ = rim := hv.trans (DottedBirth.profileRadius_eq_rimRadius pairRadius
      pairRadius_pos (by rw [← ht]; norm_num) (by rw [← ht]; norm_num))
    refine ⟨Link.unitCircleAt ((j : ℕ) : ℝ) (v.arg / (2 * π)), ?_, Subtype.ext ?_⟩
    · simp only [Link.image, mem_iUnion, mem_range]
      exact ⟨j, _, rfl⟩
    · rw [← hq, place_three]
      refine congrArg (fun w => (toSphereThree w : EuclideanSpace ℝ (Fin 4))) ?_
      have hr := rim_pos.ne'
      have e := norm_mul_unitPoint_arg v
      rw [hrim] at e
      generalize v.arg / (2 * π) = θ at e ⊢
      subst e
      ext c
      fin_cases c <;> simp [plane, Link.unitCircleAt, hz, unitPoint_eq_exp,
        Complex.exp_re, Complex.exp_im] <;> field_simp

end Canon.DottedModel

end
