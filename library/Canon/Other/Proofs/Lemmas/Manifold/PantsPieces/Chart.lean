import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Reflection
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandSide
import Canon.Other.Proofs.Lemmas.Manifold.Surface.EmbeddedEdge
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlaneExhaustion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Round discs in a plane chart of a punctured surface

On a closed surface that is a plane off one point, the complement of a small round disc at this
point is a round disc of radius three in a plane chart, and the chart can be changed so that
given small discs at other points become round discs of given centres and radius.

## Main results

* `Canon.isPreconnected_compl_image_closedBall`: a small closed disc does not separate;
* `Canon.SimpleClosedCurve.exists_range_eq_image_sphere`: round circles of embedded planes;
* `Canon.exists_planeChart_compl_ball`: the complement of a disc as a round disc;
* `Canon.exists_roundDiscs`: several discs made round at once;
* `Canon.exists_roundChart`: the chart.
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff Pointwise

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [T2Space M]

/-- A closed disc inside an embedded plane does not separate a connected surface. -/
theorem isPreconnected_compl_image_closedBall [PreconnectedSpace M]
    {c : EuclideanSpace ℝ (Fin 2) → M}
    (hc : IsOpenEmbedding c) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsPreconnected (c '' closedBall 0 δ)ᶜ := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  set A := (c '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ)ᶜ with hA
  have hAo : IsOpen A := ((isCompact_closedBall _ _).image hc.continuous).isClosed.isOpen_compl
  have hB : IsPreconnected (c '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ)ᶜ) := by
    refine IsPreconnected.image ?_ c hc.continuous.continuousOn
    have h := (isPreconnected_compl_closedBall (0 : ℂ) δ).image _
      Complex.orthonormalBasisOneI.repr.continuous.continuousOn
    rwa [image_compl_eq Complex.orthonormalBasisOneI.repr.bijective,
      LinearIsometryEquiv.image_closedBall, map_zero] at h
  have hBA : c '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ)ᶜ ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact hz (hc.injective hwz ▸ hw)
  have key : ∀ x ∈ A, ∃ y ∈ c '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ)ᶜ, y ∈
      connectedComponentIn A x := by
    intro x hx
    by_contra! hno
    have hcl : IsClosed (connectedComponentIn A x) := isClosed_of_closure_subset fun y hy => by
      by_cases hyA : y ∈ A
      · obtain ⟨w, hwy, hwx⟩ := _root_.mem_closure_iff.1 hy _ hAo.connectedComponentIn
          (mem_connectedComponentIn hyA)
        rw [connectedComponentIn_eq hwx, ← connectedComponentIn_eq hwy]
        exact mem_connectedComponentIn hyA
      · obtain ⟨z, hz, rfl⟩ := not_not.1 hyA
        obtain ⟨_, ⟨v, rfl⟩, hv⟩ :=
          _root_.mem_closure_iff.1 hy _ hc.isOpen_range (mem_range_self z)
        refine (hno _ ⟨v, fun hvb => ?_, rfl⟩ hv).elim
        exact connectedComponentIn_subset _ _ hv ⟨v, hvb, rfl⟩
    have := IsClopen.eq_univ ⟨hcl, hAo.connectedComponentIn⟩ ⟨x, mem_connectedComponentIn hx⟩
    exact connectedComponentIn_subset _ _ (this.ge (mem_univ (c 0)))
      ⟨0, mem_closedBall_self hδ, rfl⟩
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨a, ha, hax⟩ := key x hx
  obtain ⟨b, hb, hby⟩ := key y hy
  refine ⟨connectedComponentIn A x, connectedComponentIn_subset _ _, mem_connectedComponentIn hx,
    ?_, isPreconnected_connectedComponentIn⟩
  have : b ∈ connectedComponentIn A a := hB.subset_connectedComponentIn ha hBA hb
  rw [connectedComponentIn_eq hax, connectedComponentIn_eq this, ← connectedComponentIn_eq hby]
  exact mem_connectedComponentIn hy

omit [T2Space M] in
/-- A round circle of an embedded plane is a simple closed curve. -/
theorem SimpleClosedCurve.exists_range_eq_image_sphere {f : EuclideanSpace ℝ (Fin 2) → M}
    (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hfi : Injective f) (c : EuclideanSpace ℝ (Fin 2))
        {r : ℝ} (hr : 0 < r) :
    ∃ γ : SimpleClosedCurve (𝓡 2) M, γ.range = f '' sphere c r := by
  set a : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => c + turnPolar (t, r) with ha
  have has : ContDiff ℝ ∞ a :=
    contDiff_const.add (contDiff_turnPolar.comp (contDiff_id.prodMk contDiff_const))
  have had : ∀ t, deriv a t ≠ 0 := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := by
      simpa using (((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I)
    have h2 := ((h1.cexp.const_mul (r : ℂ)))
    have h3 : HasDerivAt a (Complex.orthonormalBasisOneI.repr
        ((r : ℂ) * (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I)))) t :=
      (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivAt t h2).const_add c
    rw [h3.deriv]
    simp [hr.ne', Complex.exp_ne_zero, Real.pi_ne_zero, Complex.I_ne_zero]
  have hper : ∀ t, turnPolar (t + 1, r) = turnPolar (t, r) := fun t => by
    simp only [turnPolar, mul_add, mul_one, Complex.ofReal_add, add_mul, Complex.exp_add]
    simp [Complex.exp_two_pi_mul_I]
  refine ⟨{ toFun := f ∘ a
            contMDiff_toFun := hf.contMDiff.comp has.contMDiff
            periodic := fun t => congrArg f (congrArg (c + ·) (hper t))
            injective_mod := fun s t h =>
              (turnPolar_eq (p := (s, r)) (q := (t, r)) hr hr (add_left_cancel (hfi h))).2
            immersion := fun t h0 => ?_ }, ?_⟩
  · rw [mfderiv_comp t (hf.mdifferentiable (by simp) _)
      (has.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h0
    refine had t ?_
    rw [← fderiv_apply_one_eq_deriv]
    exact (bijective_differential (hf (a t)) (by simp)).1 (h0.trans (map_zero _).symm)
  · show Set.range (f ∘ a) = _
    rw [range_comp]
    refine congrArg _ (Subset.antisymm ?_ fun v hv => ?_)
    · rintro _ ⟨t, rfl⟩
      simp [ha, norm_turnPolar, abs_of_pos hr]
    · refine ⟨(Complex.orthonormalBasisOneI.repr.symm (v - c)).arg / (2 * Real.pi), ?_⟩
      rw [mem_sphere_iff_norm] at hv
      simp only [ha]
      rw [← hv, turnPolar_arg, add_sub_cancel]

omit [T2Space M] in
/-- A map which is injective on a simple closed curve and a local diffeomorphism at its points
carries it to a simple closed curve. -/
theorem SimpleClosedCurve.exists_range_eq_image {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] (δ : SimpleClosedCurve (𝓡 2) N) {f : N → M}
    (hf : ∀ y ∈ δ.range, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f y) (hfi : InjOn f δ.range) :
    ∃ γ : SimpleClosedCurve (𝓡 2) M, γ.range = f '' δ.range := by
  have hld : ∀ t, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f (δ t) := fun t => hf _ ⟨t, rfl⟩
  refine ⟨{ toFun := f ∘ δ.toFun
            contMDiff_toFun := fun t => (hld t).contMDiffAt.comp t (δ.contMDiff_toFun t)
            periodic := fun t => congrArg f (δ.periodic t)
            injective_mod := fun s t h => δ.injective_mod s t (hfi ⟨s, rfl⟩ ⟨t, rfl⟩ h)
            immersion := fun t h => ?_ }, range_comp f δ.toFun⟩
  rw [mfderiv_comp t ((hld t).mdifferentiableAt (by simp))
    ((δ.contMDiff_toFun t).mdifferentiableAt (by simp))] at h
  exact δ.immersion t (((hld t).mfderivToContinuousLinearEquiv (by simp)).injective
    (h.trans (map_zero _).symm))

/-- A sphere of the standard chart of a ball is a round sphere of the ball. -/
lemma exists_image_univBall {r R : ℝ} (hR : 0 < R) (hRr : R < r) :
    ∃ ρ > 0, OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r '' closedBall 0 ρ =
        closedBall 0 R ∧
      OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r '' sphere 0 ρ = sphere 0 R
        := by
  have hr : 0 < r := hR.trans hRr
  set u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r
  have hnorm : ∀ x, ‖u x‖ = r * (‖x‖ / √(1 + ‖x‖ ^ 2)) := fun x => by
    have hu : u x = r • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) + 0 := by
      simp only [u, OpenPartialHomeomorph.univBall]
      rw [dif_pos hr]
      rfl
    rw [hu, add_zero, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    ring
  have hd : 0 < r ^ 2 - R ^ 2 := by nlinarith
  set ρ := √(R ^ 2 / (r ^ 2 - R ^ 2))
  have hρ : 0 < ρ := Real.sqrt_pos.2 (div_pos (pow_pos hR 2) hd)
  have hρ2 : ρ ^ 2 * (r ^ 2 - R ^ 2) = R ^ 2 := by
    rw [Real.sq_sqrt (div_pos (pow_pos hR 2) hd).le, div_mul_cancel₀ _ hd.ne']
  have key : ∀ x, (‖u x‖ ≤ R ↔ ‖x‖ ≤ ρ) ∧ (‖u x‖ = R ↔ ‖x‖ = ρ) := fun x => by
    have hq : 0 < √(1 + ‖x‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [hnorm, mul_div_assoc', div_le_iff₀ hq, div_eq_iff hq.ne']
    have h0 : (0 : ℝ) ≤ r * ‖x‖ := mul_nonneg hr.le (norm_nonneg _)
    have h1 : (0 : ℝ) ≤ R * √(1 + ‖x‖ ^ 2) := by positivity
    have h2 : (R * √(1 + ‖x‖ ^ 2)) ^ 2 - (r * ‖x‖) ^ 2 =
        (r ^ 2 - R ^ 2) * (ρ ^ 2 - ‖x‖ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2)]
      linear_combination -hρ2
    constructor
    · rw [← sq_le_sq₀ h0 h1, ← sub_nonneg, h2, mul_nonneg_iff_of_pos_left hd, sub_nonneg,
        sq_le_sq₀ (norm_nonneg _) hρ.le]
    · rw [← sq_eq_sq₀ h0 h1, eq_comm, ← sub_eq_zero, h2, mul_eq_zero, or_iff_right hd.ne',
        sub_eq_zero, sq_eq_sq₀ hρ.le (norm_nonneg _), eq_comm]
  have hsur : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, ∃ x, u x = y := fun y hy =>
    ⟨u.symm y, u.right_inv (by
      rw [OpenPartialHomeomorph.univBall_target _ hr]
      exact closedBall_subset_ball hRr hy)⟩
  refine ⟨ρ, hρ, Subset.antisymm ?_ fun y hy => ?_, Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.2 ((key x).1.2 (mem_closedBall_zero_iff.1 hx))
  · obtain ⟨x, rfl⟩ := hsur y hy
    exact ⟨x, mem_closedBall_zero_iff.2 ((key x).1.1 (mem_closedBall_zero_iff.1 hy)), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_sphere_zero_iff_norm.2 ((key x).2.2 (mem_sphere_zero_iff_norm.1 hx))
  · obtain ⟨x, rfl⟩ := hsur y (sphere_subset_closedBall hy)
    exact ⟨x, mem_sphere_zero_iff_norm.2 ((key x).2.1 (mem_sphere_zero_iff_norm.1 hy)), rfl⟩

variable [IsManifold (𝓡 2) ∞ M]

/-- A small disc at the centre of a round disc of an embedded plane is made equal to a round disc
of given radius by an isotopy inside a larger one. -/
theorem exists_roundDisc (o : ManifoldOrientation (𝓡 2) M) {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ g) (hgi : Injective g) (q : EuclideanSpace ℝ (Fin 2))
        {R r : ℝ} (hR : 0 < R)
    (hRr : R < r) {c : EuclideanSpace ℝ (Fin 2) → M} (hc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c 0)
        (hc0 : c 0 = g q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ, ∃ δ ∈ Ioc 0 ε, IsIsotopicToIdIn (𝓡 2) (g '' ball q r) Φ ∧
      Φ '' (c '' closedBall 0 δ) = g '' closedBall q R ∧
      Φ '' (c '' sphere 0 δ) = g '' sphere q R := by
  have hr : 0 < r := hR.trans hRr
  have : IsManifold (𝓡 2) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ρ, hρ, hρb, hρs⟩ := exists_image_univBall hR hRr
  set u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r
  let A : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := Equiv.addLeft q
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  set e : EuclideanSpace ℝ (Fin 2) → M := g ∘ (A ∘ u) with hedef
  have he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e := fun x =>
    ((isLocalDiffeomorph_univBall hr x).comp (g := A) (hg := A.isLocalDiffeomorph _)).comp (g := g)
      (hg := hg _)
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hei : Injective e := hgi.comp (A.injective.comp (u.isOpenEmbedding hus).injective)
  have he0 : e 0 = g q := congrArg g (show q + u 0 = q by simp [u])
  have hee : range e = g '' ball q r := by
    rw [range_comp, range_comp, ← image_univ, ← hus, u.image_source_eq_target,
      OpenPartialHomeomorph.univBall_target _ hr]
    congr 1
    show (fun x => q + x) '' ball 0 r = ball q r
    rw [image_add_left]
    simp [preimage_add_ball]
  have hadd : ∀ s : Set (EuclideanSpace ℝ (Fin 2)), e '' s = g '' ((q + ·) '' (u '' s)) := fun s
      => by
    rw [image_comp, image_comp]; rfl
  obtain ⟨p, hp⟩ : ∃ p : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))),
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o e 0 := by
    let q₀ := (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
    rcases preservesOrientationAt_or_neg (o := ManifoldOrientation.ofVectorSpace q₀) (o' := o)
      (bijective_differential (he 0) (by simp)) with h | h
    · exact ⟨q₀, h⟩
    · refine ⟨-q₀, ?_⟩
      rw [show ManifoldOrientation.ofVectorSpace (-q₀) = -ManifoldOrientation.ofVectorSpace q₀ by
        ext x; rfl]
      exact preservesOrientationAt_neg_left_iff.2 h
  obtain ⟨T, hT, hTp⟩ : ∃ T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c ∘ T) 0 ∧
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o (c ∘ T) 0 := by
    rcases preservesOrientationAt_or_comp o hc p (PuncturedSum.reflect 1)
      (PuncturedSum.det_reflect 1) with h | h
    · exact ⟨LinearIsometryEquiv.refl ℝ _, by simpa using hc, by simpa using h⟩
    · exact ⟨_, ((PuncturedSum.reflect 1).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
        0).comp (g := c) (hg := (map_zero (PuncturedSum.reflect 1)).symm ▸ hc), h⟩
  obtain ⟨h, hh, hgerm⟩ := exists_isIsotopicToIdIn_germ hT (he 0) hTp hp
    (show (c ∘ T) 0 = e 0 by rw [comp_apply, map_zero, hc0, he0]) he.isOpen_range
    (show (c ∘ T) 0 ∈ range e by rw [comp_apply, map_zero, hc0, ← he0]; exact mem_range_self 0)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgerm
  set δ := min ε (η / 2)
  have hδ : 0 < δ := lt_min hε (half_pos hη)
  -- the squeeze
  obtain ⟨L, hL, hLe⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := (ρ / δ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (by
      rw [show ((ρ / δ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap =
        (ρ / δ) • LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos (div_pos hρ hδ) _) δ
  refine ⟨extendById e L ∘ h, δ, ⟨hδ, min_le_left _ _⟩, ?_, ?_⟩
  · rw [← hee]
    exact (isIsotopicToIdIn_extendById_of_supported he hei subset_rfl hL).comp hh
  have key : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ,
      extendById e L (h (c (T x))) = e ((ρ / δ) • x) := fun x hx => by
      rw [show h (c (T x)) = e x from hball x
          (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hη)) hx),
        extendById_apply hei, hLe x hx]
      rfl
  have hgo : ∀ s ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ, T '' s = s →
      (extendById e L ∘ h) '' (c '' s) = g '' ((q + ·) '' (u '' ((ρ / δ) • s))) := by
    intro s hs hTs
    rw [← hadd, ← image_smul, image_image e, image_image (extendById e L ∘ h)]
    conv_lhs => rw [← hTs, image_image]
    exact image_congr fun x hx => key x (hs hx)
  refine ⟨?_, ?_⟩
  · rw [hgo _ subset_rfl (by simp [LinearIsometryEquiv.image_closedBall]),
      smul_closedBall' (div_pos hρ hδ).ne', smul_zero, Real.norm_of_nonneg (div_pos hρ hδ).le,
      div_mul_cancel₀ _ hδ.ne', hρb]
    simp [image_add_left, preimage_add_closedBall]
  · rw [hgo _ sphere_subset_closedBall (by simp [LinearIsometryEquiv.image_sphere]),
      smul_sphere' (div_pos hρ hδ).ne', smul_zero, Real.norm_of_nonneg (div_pos hρ hδ).le,
      div_mul_cancel₀ _ hδ.ne', hρs]
    simp [image_add_left, preimage_add_sphere]

/-- Finitely many points of a round disc of an embedded plane are moved to given distinct points
of it by an isotopy inside the disc. -/
lemma exists_movePoints {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U) :
    ∀ {n : ℕ} {P Q : Fin n → M}, Injective P → Injective Q → (∀ i, P i ∈ U) → (∀ i, Q i ∈ U) →
      ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ ∀ i, h (P i) = Q i := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ => ⟨id, .id, fun i => i.elim0⟩
  | succ n ih =>
    intro P Q hP hQ hPU hQU
    obtain ⟨g, hg, hgP⟩ := ih (hP.comp (Fin.castSucc_injective n))
      (hQ.comp (Fin.castSucc_injective n)) (fun i => hPU _) fun i => hQU _
    set S : Set M := range (Q ∘ Fin.castSucc)
    have hS : S.Finite := finite_range _
    have hVc : IsPreconnected (U \ S) := isPreconnected_diff_finite
        (E := (EuclideanSpace ℝ (Fin 2)))
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast one_lt_two)
      hU hUc hS
    have hy : Q (Fin.last n) ∈ U \ S := by
      refine ⟨hQU _, ?_⟩
      rintro ⟨i, hi⟩
      exact (Fin.castSucc_lt_last i).ne (hQ hi)
    have hx : g (P (Fin.last n)) ∈ U \ S := by
      refine ⟨hg.mapsTo (hPU _), ?_⟩
      rintro ⟨i, hi⟩
      exact (Fin.castSucc_lt_last i).ne (hP (hg.bijective.1 ((hgP i).trans hi)))
    obtain ⟨g', hg', hg'x⟩ :=
      exists_isIsotopicToIdIn_apply_eq (n := 2) (hU.sdiff hS.isClosed) hVc hx hy
    refine ⟨g' ∘ g, (hg'.mono sdiff_subset).comp hg, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => exact hg'x
    | cast i =>
      show g' (g (P i.castSucc)) = _
      rw [show g (P i.castSucc) = Q i.castSucc from hgP i]
      exact hg'.apply_of_notMem fun h => h.2 ⟨i, rfl⟩

/-- Small discs at distinct points of a round disc of an embedded plane are made equal to given
separated round discs by one isotopy inside it. -/
theorem exists_roundDiscs (o : ManifoldOrientation (𝓡 2) M) {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ g) (hgi : Injective g) {s : ℝ} {n : ℕ}
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) {R r : ℝ} (hR : 0 < R) (hRr : R < r)
        (hq : ∀ i, ball (q i) r ⊆ ball 0 s)
    (hqd : Pairwise (Disjoint on fun i => ball (q i) r)) {c : Fin n → EuclideanSpace ℝ (Fin 2) → M}
    (hc : ∀ i, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c i) 0) (hci : Injective fun i => c i 0)
    (hcs : ∀ i, c i 0 ∈ g '' ball 0 s) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ, ∃ δ : Fin n → ℝ, IsIsotopicToIdIn (𝓡 2) (g '' ball 0 s) Φ ∧ ∀ i, δ i ∈ Ioc 0 ε ∧
      Φ '' (c i '' closedBall 0 (δ i)) = g '' closedBall (q i) R ∧
      Φ '' (c i '' sphere 0 (δ i)) = g '' sphere (q i) R := by
  classical
  have hr : 0 < r := hR.trans hRr
  have hU : IsOpen (g '' ball 0 s) := hg.isOpenMap _ isOpen_ball
  have hqi : Injective q := fun i j hij => by_contra fun hne =>
    disjoint_left.1 (hqd hne) (mem_ball_self hr) (hij ▸ mem_ball_self hr)
  obtain ⟨h, hh, hhc⟩ := exists_movePoints hU
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) s).isPreconnected.image g
        hg.contMDiff.continuous.continuousOn)
    hci (hgi.comp hqi) hcs fun i => mem_image_of_mem g (hq i (mem_ball_self hr))
  suffices key : ∀ I : Finset (Fin n), ∃ Φ, ∃ δ : Fin n → ℝ, IsIsotopicToIdIn (𝓡 2)
      (g '' ball 0 s) Φ ∧
      (∀ i ∉ I, Φ (c i 0) = g (q i)) ∧ ∀ i ∈ I, δ i ∈ Ioc 0 ε ∧
      Φ '' (c i '' closedBall 0 (δ i)) = g '' closedBall (q i) R ∧
      Φ '' (c i '' sphere 0 (δ i)) = g '' sphere (q i) R by
    obtain ⟨Φ, δ, hΦ, -, hΦI⟩ := key Finset.univ
    exact ⟨Φ, δ, hΦ, fun i => hΦI i (Finset.mem_univ i)⟩
  intro I
  induction I using Finset.induction with
  | empty => exact ⟨h, fun _ => 0, hh, fun i _ => hhc i, by simp⟩
  | @insert j I hj ih =>
    obtain ⟨Φ, δ, hΦ, hΦc, hΦI⟩ := ih
    obtain ⟨φ, hφ⟩ := hΦ.exists_diffeomorph
    have hcj : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Φ ∘ c j) 0 := by
      rw [← hφ]
      exact (hc j).comp (g := φ) (hg := φ.isLocalDiffeomorph _)
    obtain ⟨Ψ, d, hd, hΨ, hΨb, hΨs⟩ :=
      exists_roundDisc o hg hgi (q j) hR hRr hcj (hΦc j hj) hε
    have hout : ∀ i, i ≠ j → ∀ x ∈ g '' ball (q i) r, Ψ x = x := by
      rintro i hij _ ⟨v, hv, rfl⟩
      refine hΨ.apply_of_notMem ?_
      rintro ⟨w, hw, hwv⟩
      exact disjoint_left.1 (hqd hij) hv (hgi hwv ▸ hw)
    refine ⟨Ψ ∘ Φ, update δ j d, (hΨ.mono (image_mono (hq j))).comp hΦ, fun i => ?_, fun i hi => ?_⟩
    · intro hi
      rw [Finset.mem_insert, not_or] at hi
      rw [comp_apply, hΦc i hi.2]
      exact hout i hi.1 _ (mem_image_of_mem g (mem_ball_self hr))
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [update_self]
      exact ⟨hd, by rw [image_comp, ← image_comp Φ]; exact hΨb,
        by rw [image_comp, ← image_comp Φ]; exact hΨs⟩
    · have hij : i ≠ j := fun h' => hj (h' ▸ hi)
      obtain ⟨hδi, hb, hs⟩ := hΦI i hi
      rw [update_of_ne hij]
      refine ⟨hδi, ?_, ?_⟩
      · rw [image_comp, hb]
        exact (image_congr fun x hx => hout i hij x
          (image_mono (closedBall_subset_ball hRr) hx)).trans (image_id' _)
      · rw [image_comp, hs]
        exact (image_congr fun x hx => hout i hij x
          (image_mono (sphere_subset_closedBall.trans (closedBall_subset_ball hRr)) hx)).trans
          (image_id' _)

variable {W : ClosedOrientedManifold 2} [ConnectedSpace W.carrier]

/-- On a closed surface that is a plane off a point, the complement of a small round disc at the
point is the disc of radius three of a plane chart. -/
theorem exists_planeChart_compl_ball {q : W.carrier} {φ : EuclideanSpace ℝ (Fin 2) → W.carrier}
    (hφ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ) (hφi : Injective φ) (hφr : Set.range φ = {q}ᶜ)
    {c : EuclideanSpace ℝ (Fin 2) → W.carrier} (hc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ c)
        (hci : Injective c)
    (hc0 : c 0 = q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → W.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ g ∧ Injective g ∧
      g '' closedBall 0 3 = (c '' ball 0 δ)ᶜ ∧ g '' sphere 0 3 = c '' sphere 0 δ ∧
      g '' ball 0 3 = (c '' closedBall 0 δ)ᶜ := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) W.carrier
  obtain ⟨γ, hγ⟩ := SimpleClosedCurve.exists_range_eq_image_sphere hc hci 0 hδ
  obtain ⟨f, hfc, hfi, hfr⟩ := γ.exists_circleMap
  set L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hφe : IsOpenEmbedding φ :=
    .of_continuous_injective_isOpenMap hφ.contMDiff.continuous hφi hφ.isOpenMap
  have hce : IsOpenEmbedding c :=
    .of_continuous_injective_isOpenMap hc.contMDiff.continuous hci hc.isOpenMap
  have hmem : ∀ u, f u ∈ Set.range φ := fun u => by
    rw [hφr]
    obtain ⟨v, hv, hve⟩ := (hfr.trans hγ).le (mem_range_self u)
    intro h
    rw [← hve, mem_singleton_iff, ← hc0] at h
    rw [hci h, mem_sphere_zero_iff_norm, norm_zero] at hv
    exact hδ.ne hv
  choose a ha using hmem
  have hac : Continuous a := hφe.isInducing.continuous_iff.2 (by simpa [comp_def, ha] using hfc)
  obtain ⟨F, hFc, hFi, hFS, -⟩ := exists_jordan_disc (γ := fun u => L.symm (a u))
    (L.symm.continuous.comp hac)
    fun u v h => hfi (by rw [← ha u, ← ha v, L.symm.injective h])
  set D : ℂ → W.carrier := fun z => φ (L (F z))
  have hD : IsDiscMap D :=
    ⟨hφe.continuous.comp_continuousOn (L.continuous.comp_continuousOn hFc),
      fun x hx y hy h => hFi hx hy (L.injective (hφi h))⟩
  have hDS : D '' sphere 0 1 = γ.range := by
    rw [show D = φ ∘ L ∘ F from rfl, image_comp, image_comp, hFS, ← range_comp, ← range_comp,
      ← hfr]
    congr 1
    funext u
    simp [ha]
  -- the two sides of the circle
  set A := (c '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ)ᶜ
  have hAo : IsOpen A :=
    ((isCompact_closedBall _ _).image hce.continuous).isClosed.isOpen_compl
  have hBo : IsOpen (c '' ball 0 δ) := hce.isOpenMap _ isOpen_ball
  have hAB : Disjoint A (c '' ball 0 δ) :=
    disjoint_compl_left.mono_right (image_mono ball_subset_closedBall)
  have hAγ : A ⊆ γ.rangeᶜ := fun x hx hxγ =>
    hx (image_mono sphere_subset_closedBall (hγ ▸ hxγ))
  have hγAB : γ.rangeᶜ ⊆ A ∪ c '' ball 0 δ := fun x hx => by
    by_cases h : x ∈ c '' closedBall 0 δ
    · obtain ⟨v, hv, rfl⟩ := h
      rw [← ball_union_sphere] at hv
      exact hv.elim (fun hv => .inr (mem_image_of_mem c hv))
        fun hv => (hx (hγ ▸ mem_image_of_mem c hv)).elim
    · exact .inl h
  have hDb : IsOpen (D '' ball 0 1) := hD.isOpen_image_ball
    (hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace)
  have hdom : IsEmbeddedDomain D (ball 0 1) :=
    { isOpen := isOpen_ball
      isPreconnected := (convex_ball _ _).isPreconnected
      isCompact_closure := by rw [closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _
      continuousOn := by rw [closure_ball _ one_ne_zero]; exact hD.continuousOn
      injOn := by rw [closure_ball _ one_ne_zero]; exact hD.injOn
      exists_nhds := fun z _ O hO => by
        obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
        exact ⟨ball z ε, ball_mem_nhds z hε, hεO,
          ((convex_ball z ε).inter (convex_ball 0 1)).isPreconnected⟩ }
  have h0 : D 0 ∈ D '' ball 0 1 := mem_image_of_mem D (mem_ball_self one_pos)
  have hcomp := hdom.image_eq_connectedComponentIn h0
  rw [frontier_ball _ one_ne_zero, hDS] at hcomp
  have hq : q ∉ D '' ball 0 1 := fun ⟨z, _, hz⟩ =>
    (hφr.le (mem_range_self (L (F z)))) hz
  have hDA : D '' ball 0 1 = A := by
    rcases (hcomp ▸ isPreconnected_connectedComponentIn).subset_or_subset hAo hBo hAB
      (hcomp.le.trans ((connectedComponentIn_subset _ _).trans hγAB)) with h | h
    · refine h.antisymm ?_
      rw [hcomp]
      exact (isPreconnected_compl_image_closedBall hce hδ.le).subset_connectedComponentIn (h h0) hAγ
    · refine absurd ?_ hq
      rw [hcomp]
      refine ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) δ).isPreconnected.image c
        hce.continuous.continuousOn
        ).subset_connectedComponentIn (h h0) ?_ ⟨0, mem_ball_self hδ, hc0⟩
      rintro _ ⟨v, hv, rfl⟩ hvγ
      obtain ⟨w, hw, hwv⟩ := hγ ▸ hvγ
      rw [hci hwv, mem_sphere_zero_iff_norm] at hw
      exact (mem_ball_zero_iff.1 hv).ne hw
  have hDc : D '' closedBall 0 1 = (c '' ball 0 δ)ᶜ := by
    rw [← ball_union_sphere, image_union, hDA, hDS, hγ]
    refine Subset.antisymm (union_subset (disjoint_left.1 hAB) ?_) fun x hx => ?_
    · rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
      rw [hci hwv, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at hw
      exact lt_irrefl _ hw
    · by_cases hxγ : x ∈ γ.range
      · exact .inr (hγ ▸ hxγ)
      · exact .inl ((hγAB hxγ).resolve_right hx)
  obtain ⟨g, hg, hgs, hgd, hgb, hgS⟩ := γ.exists_planeChart_of_isDiscMap hD hDS
  have hgl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ g :=
    isLocalDiffeomorph_of_bijective_mfderiv hgs fun z => bijective_mfderiv_of_injective (hgd z)
  let T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (3⁻¹ : ℝ) (by norm_num))).trans
    L.symm.toContinuousLinearEquiv
  have hT : ∀ v, ‖T v‖ = ‖v‖ / 3 := fun v => by
    simp [T, div_eq_inv_mul]
  have himage : ∀ (S : Set ℂ) (S' : Set (EuclideanSpace ℝ (Fin 2))), (∀ v, T v ∈ S ↔ v ∈ S') →
      (g ∘ T) '' S' = g '' S := fun S S' h => by
    rw [image_comp]
    refine congrArg _ (Subset.antisymm (image_subset_iff.2 fun v hv => (h v).2 hv) fun z hz => ?_)
    exact ⟨T.symm z, (h _).1 (by rwa [T.apply_symm_apply]), T.apply_symm_apply z⟩
  have hb := himage (closedBall 0 1) (closedBall 0 3) fun v => by
    simp [hT, div_le_one (by norm_num : (0 : ℝ) < 3)]
  have hs := himage (sphere 0 1) (sphere 0 3) fun v => by simp [hT, div_eq_one_iff_eq]
  refine ⟨g ∘ T, fun v => (T.toDiffeomorph.isLocalDiffeomorph v).comp (g := g) (hg := hgl _),
    hg.injective.comp T.injective, by rw [hb, hgb, hDc], by rw [hs, hgS, hγ], ?_⟩
  rw [himage (ball 0 1) (ball 0 3) fun v => by simp [hT, div_lt_one (by norm_num : (0 : ℝ) < 3)]]
  rw [show ball (0 : ℂ) 1 = closedBall 0 1 \ sphere 0 1 from closedBall_sdiff_sphere.symm,
    image_sdiff hg.injective, hgb, hgS, hDc, hγ, sdiff_eq_compl_inter, inter_comm, ← compl_union,
    ← image_union, ball_union_sphere]

/-- On a closed surface that is a plane off a point, a plane chart takes the disc of radius three
onto the complement of a round disc at that point, and round discs in it onto small discs about
given other points. -/
theorem exists_roundChart {q₀ : W.carrier} {φ : EuclideanSpace ℝ (Fin 2) → W.carrier}
    (hφ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ) (hφi : Injective φ) (hφr : Set.range φ = {q₀}ᶜ)
    {c₀ : EuclideanSpace ℝ (Fin 2) → W.carrier} (hc₀ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ c₀)
        (hc₀i : Injective c₀)
    (hc₀q : c₀ 0 = q₀) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 2))
        {R r : ℝ} (hR : 0 < R)
    (hRr : R < r) (hq : ∀ i, ball (q i) r ⊆ ball 0 3)
    (hqd : Pairwise (Disjoint on fun i => ball (q i) r))
        {c : Fin n → EuclideanSpace ℝ (Fin 2) → W.carrier}
    (hc : ∀ i, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (c i) 0) (hci : Injective fun i => c i 0)
    (hcm : ∀ i, c i 0 ∉ c₀ '' closedBall 0 δ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → W.carrier, ∃ δ : Fin n → ℝ, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞
        g ∧ Injective g ∧
      g '' closedBall 0 3 = (c₀ '' ball 0 δ₀)ᶜ ∧ g '' sphere 0 3 = c₀ '' sphere 0 δ₀ ∧
      ∀ i, δ i ∈ Ioc 0 ε ∧ g '' closedBall (q i) R = c i '' closedBall 0 (δ i) ∧
        g '' sphere (q i) R = c i '' sphere 0 (δ i) := by
  obtain ⟨g, hg, hgi, hgb, hgs, hgo⟩ :=
    exists_planeChart_compl_ball hφ hφi hφr hc₀ hc₀i hc₀q hδ₀
  obtain ⟨Φ, δ, hΦ, hδ⟩ := exists_roundDiscs W.orientation hg hgi q hR hRr hq hqd hc hci
    (fun i => hgo.ge (hcm i)) hε
  obtain ⟨Ψ, hΨ, hl, -⟩ := hΦ.exists_inverse
  obtain ⟨ψ, hψ⟩ := hΨ.exists_diffeomorph
  -- a set containing the disc or missing it is kept by the motion
  have hkeep : ∀ S : Set W.carrier,
      g '' ball 0 3 ⊆ S ∨ Disjoint (g '' ball 0 3) S → Ψ '' S = S := by
    intro S hS
    have hmem : ∀ x, Ψ x ∈ S ↔ x ∈ S := fun x => by
      by_cases hx : x ∈ g '' ball 0 3
      · rcases hS with hS | hS
        · exact iff_of_true (hS (hΨ.mapsTo hx)) (hS hx)
        · exact iff_of_false (disjoint_left.1 hS (hΨ.mapsTo hx)) (disjoint_left.1 hS hx)
      · rw [hΨ.apply_of_notMem hx]
    refine Subset.antisymm (image_subset_iff.2 fun x hx => (hmem x).2 hx) fun y hy => ?_
    obtain ⟨x, rfl⟩ := hΨ.bijective.2 y
    exact ⟨x, (hmem x).1 hy, rfl⟩
  have hback : ∀ S T : Set W.carrier, Φ '' S = T → Ψ '' T = S := fun S T h => by
    rw [← h, image_image]
    exact (image_congr fun x _ => hl x).trans (image_id' S)
  refine ⟨Ψ ∘ g, δ, fun v => ?_, hΨ.bijective.1.comp hgi, ?_, ?_, fun i =>
    ⟨(hδ i).1, by rw [image_comp]; exact hback _ _ (hδ i).2.1,
      by rw [image_comp]; exact hback _ _ (hδ i).2.2⟩⟩
  · rw [← hψ]
    exact (hg v).comp (g := ψ) (hg := ψ.isLocalDiffeomorph _)
  · rw [image_comp, hkeep _ (.inl (image_mono ball_subset_closedBall)), hgb]
  · rw [image_comp, hkeep _ (.inr ?_), hgs]
    refine disjoint_image_of_injective hgi ?_
    exact disjoint_left.2 fun x hx hx' =>
      (mem_ball_zero_iff.1 hx).ne (mem_sphere_zero_iff_norm.1 hx')

end Canon

end
