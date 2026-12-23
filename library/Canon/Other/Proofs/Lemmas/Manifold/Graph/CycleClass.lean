import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianLoop
import Canon.Other.Proofs.Lemmas.Manifold.Graph.MeridiansSphere
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# The linking number with a closed curve in a graph as a class

The linking number with a continuously differentiable closed curve extends to the first homology
of every path connected space that maps into the three-sphere off the curve. If the curve lies in
a closed ribbon graph, the value of this class on a meridian of a strand is `1` when the curve
runs once along the strand in its direction, `-1` when it runs once against it and `0` when it
keeps off the strand.

## Main results

* `Canon.exists_hom_linkingNumber_sphere`
* `Canon.EmbeddedRibbonGraph.exists_hom_cycle`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open GaussIntegral in
/-- The linking number with a closed curve in space extends to the first homology of a path
connected space that maps into the sphere off the curve. -/
theorem exists_hom_linkingNumber_sphere {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {α : ℝ → E3} (hα : ContDiff ℝ 1 α) (hαp : Periodic α 1) (ι : C(X, SphereThree))
    (hι : ∀ x s, toSphereThree (α s) ≠ ι x) :
    ∃ χ : singularHomology 1 X →+ ℤ, ∀ (γ₀ : ℝ → E3) (γ : C(Circle, X))
      (h : AreDisjointLoops γ₀ α),
      (∀ t : ℝ, ι (γ (Circle.exp (2 * π * t))) = toSphereThree (γ₀ t)) →
        χ (loopHomologyClass γ) = Canon.linkingNumber h := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty X)
  let θ : C(X, AddCircle (1 : ℝ)) := ⟨fun x => sphereAngle α (ι x), continuous_iff_continuousAt.2
    fun x => (continuousAt_sphereAngle hα hαp (hι x)).comp ι.continuous.continuousAt⟩
  let e : ∀ x, ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {θ x} := fun x =>
    ⟨_, (QuotientAddGroup.mk_surjective (θ x)).choose_spec⟩
  let φ : FundamentalGroup X w₀ →* Multiplicative ℤ :=
    (turns (e w₀)).comp (FundamentalGroup.map θ w₀)
  let H := AddEquiv.ofBijective (hurewiczHom w₀) (EulerSpider.bijective_hurewiczHom (x := w₀))
  refine ⟨(MonoidHom.toAdditiveLeft (Abelianization.lift φ)).comp H.symm.toAddMonoidHom,
    fun γ₀ γ h hγ => ?_⟩
  let l : Path (γ 1) (γ 1) := circlePath.map γ.continuous
  let a := PathConnectedSpace.somePath (γ 1) w₀
  let q : FundamentalGroup X w₀ := FundamentalGroup.fundamentalGroupMulEquivOfPath a
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
  have hq : q = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((a.symm.trans l).trans a.symm.symm)) := by
    show (Path.Homotopic.Quotient.mk a).symm.trans ((Path.Homotopic.Quotient.mk l).trans
      (Path.Homotopic.Quotient.mk a)) = _
    rw [Path.symm_symm, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  have h1 : H.symm (loopHomologyClass γ) = abelianizedClass q := by
    refine H.symm_apply_eq.2 ?_
    show _ = hurewiczHom w₀ (abelianizedClass q)
    rw [hq, hurewiczHom_conj]
    rfl
  show MonoidHom.toAdditiveLeft (Abelianization.lift φ) (H.symm (loopHomologyClass γ)) = _
  rw [h1]
  show (φ q).toAdd = _
  rw [show φ q = turns (e (γ 1)) (FundamentalGroup.map θ (γ 1)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) from
      turns_map_conj θ a (e (γ 1)) (e w₀) _]
  obtain ⟨G, hGc, hG, hG1⟩ := GridPolygon.exists_lift_solidAngle h.symm
  have hθ : ∀ t : ℝ, θ (γ (Circle.exp (2 * π * t))) = solidAngle α (γ₀ t) := fun t => by
    show sphereAngle α (ι _) = _
    rw [hγ, sphereAngle, if_neg (toSphereThree_ne_northPole _), ofSphereThree_toSphereThree]
  have h00 : θ (γ 1) = solidAngle α (γ₀ 0) := by simpa using hθ 0
  let Θ : C(unitInterval, ℝ) := ⟨fun t => G t - G 0 + (e (γ 1) : ℝ), by fun_prop⟩
  have hΘ : ∀ t, ((Θ t : ℝ) : AddCircle (1 : ℝ)) = (l.map θ.continuous) t := fun t => by
    show _ = θ (γ (Circle.exp (2 * π * t)))
    rw [hθ]
    simp only [Θ, ContinuousMap.coe_mk, AddCircle.coe_add, AddCircle.coe_sub, hG]
    rw [show ((e (γ 1) : ℝ) : AddCircle (1 : ℝ)) = solidAngle α (γ₀ 0) from (e (γ 1)).2.trans h00]
    abel
  have h2 := turns_eq (e (γ 1)) (l.map θ.continuous) Θ hΘ (by simp [Θ])
  have h3 : Θ 1 - Θ 0 = (Canon.linkingNumber h.symm : ℝ) := by
    simp only [Θ, ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero]
    linarith [hG1]
  rw [h3] at h2
  rw [← linkingNumber_comm h]
  exact_mod_cast h2

/-- The curve keeps off the punctured disc of a chart whose axis alone meets a set containing it:
then it links the circle of the chart not at all if it also keeps off the axis. -/
private lemma linkingNumber_eq_zero_of_disc {φ : E3 → E3} (hφ : ContDiff ℝ ∞ φ) {α : ℝ → E3}
    (hoff : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t u,
      φ !₂[r * Real.cos (2 * π * t), r * Real.sin (2 * π * t), 0] ≠ α u)
    (hd : AreDisjointLoops
      (fun t => φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]) α) :
    Canon.linkingNumber hd = 0 := by
  let Γ : ℝ × ℝ → E3 := fun p =>
    φ !₂[p.1 * Real.cos (2 * π * p.2), p.1 * Real.sin (2 * π * p.2), 0]
  have hΓ : ContDiff ℝ ∞ Γ := hφ.comp (contDiff_piLp' 2 fun k => by
    fin_cases k <;> simp <;> fun_prop)
  have : PreconnectedSpace ↥(Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hc : Continuous fun q : Icc (0 : ℝ) 1 × ℝ => ((q.1 : ℝ), q.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have h := gaussLinkingIntegral_eq_of_homotopy (X := Icc (0 : ℝ) 1)
    (Γ := fun x t => Γ ((x : ℝ), t)) (Δ := fun _ => α) (hΓ.continuous.comp hc)
    (((contDiff_deriv_snd (show ContDiff ℝ ∞ (uncurry fun x t => Γ (x, t)) from
      hΓ)).continuous).comp hc)
    (hd.contDiff_right.continuous.comp continuous_snd)
    ((hd.contDiff_right.continuous_deriv le_rfl).comp continuous_snd)
    (fun x => ⟨(hΓ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      hd.contDiff_right, fun t => by simp [Γ, mul_add], hd.periodic_right, hoff x x.2⟩)
    ⟨1, right_mem_Icc.2 zero_le_one⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩
  refine linkingNumber_eq_of_eq_intCast _ ?_
  rw [show (fun t => φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]) = fun t => Γ (1, t) from
    funext fun t => by simp [Γ], h]
  simp [gaussLinkingIntegral, Γ, Matrix.det_fin_three]

namespace EmbeddedRibbonGraph

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) E3)

/-- A meridian in the sphere of a strand of a graph in space is homotopic to the image of one in
space. -/
theorem exists_meridian_space (e : T.Strand) {γ : C(Circle, ↥(toSphereThree '' T.image)ᶜ)}
    (hγ : IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' T.image)
      (fun t => toSphereThree (T.curve e t)) (T.domain e) γ) :
    ∃ μ : C(Circle, ↥T.imageᶜ),
      IsMeridianLoop (standardOrientation 3) T.image (T.curve e) (T.domain e) μ ∧
        loopHomologyClass ((complToSphereThree T.image).comp μ) = loopHomologyClass γ := by
  obtain ⟨γ', hγ', hh, -⟩ := hγ.exists_avoiding (C := {SphereThree.northPole}) isClosed_singleton
    fun t _ => toSphereThree_ne_northPole _
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ'
  have hne : ∀ x, φ x ≠ SphereThree.northPole := fun x hx => by
    obtain ⟨h0, h1⟩ := (hK x).1 (Or.inr hx)
    rw [show x = !₂[0, 0, x 2] by ext k; fin_cases k <;> simp [h0, h1], (hsa _).2] at hx
    exact toSphereThree_ne_northPole _ hx
  have hback : ∀ x, toSphereThree (ofSphereThree (φ x)) = φ x := fun x =>
    toSphereThree_ofSphereThree (hne x)
  have hmem : ∀ x, ofSphereThree (φ x) ∈ T.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    rw [← hK x, mem_union, or_iff_left (show φ x ∉ ({SphereThree.northPole} : Set _) from hne x)]
    conv_rhs => rw [← hback x, toSphereThree_injective.mem_set_image]
  have hμ : ∀ w : Circle, ofSphereThree (γ' w : SphereThree) ∈ T.imageᶜ := fun w hm => by
    rw [hw] at hm
    obtain ⟨h0, h1⟩ := (hmem _).1 hm
    simp at h0 h1
    exact Circle.coe_ne_zero w (Complex.ext h0 h1)
  let μ : C(Circle, ↥T.imageᶜ) := ⟨fun w => ⟨_, hμ w⟩,
    (continuousOn_ofSphereThree.comp_continuous (continuous_subtype_val.comp γ'.continuous)
      fun w => by
        show (γ' w : SphereThree) ∈ ({SphereThree.northPole} : Set _)ᶜ
        rw [hw]
        exact hne _).subtype_mk _⟩
  refine ⟨μ, ⟨fun x => ofSphereThree (φ x),
    fun x => (hloc x).comp (K := 𝓡 3) (P := E3) (isLocalDiffeomorphAt_ofSphereThree (hne x)).1,
    fun x y h => hinj (by rw [← hback x, ← hback y]; exact congrArg toSphereThree h), fun x =>
      (isLocalDiffeomorphAt_ofSphereThree (hne x)).2.comp (f := φ) (hor x)
        ((isLocalDiffeomorphAt_ofSphereThree (hne x)).1.mdifferentiableAt (by simp))
        ((hloc x).mdifferentiableAt (by simp)),
    hmem, ⟨s, hs, hsc, fun z => ⟨(hsa z).1, ?_⟩⟩, fun w => congrArg ofSphereThree (hw w)⟩, ?_⟩
  · show ofSphereThree (φ _) = _
    rw [(hsa z).2]
    exact ofSphereThree_toSphereThree _
  · rw [← loopHomologyClass_eq_of_homotopic hh]
    refine congrArg loopHomologyClass (ContinuousMap.ext fun w => Subtype.ext ?_)
    show toSphereThree (ofSphereThree (γ' w : SphereThree)) = (γ' w : SphereThree)
    rw [hw]
    exact hback _

/-- A closed curve in a closed graph gives a class on the complement of the graph in the sphere,
the linking number with it. On the meridians of a strand it is `1`, `-1` or `0` as the curve runs
once along the strand, once against it or keeps off it. -/
theorem exists_hom_cycle {α : ℝ → E3} (hα : ContDiff ℝ 1 α) (hαp : Periodic α 1)
    (hαT : ∀ t, α t ∈ T.image) :
    ∃ χ : singularHomology 1 ↥(toSphereThree '' T.image)ᶜ →+ ℤ,
      (∀ (γ₀ : ℝ → E3) (γ : C(Circle, ↥(toSphereThree '' T.image)ᶜ)) (h : AreDisjointLoops γ₀ α),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (γ₀ t)) →
          χ (loopHomologyClass γ) = Canon.linkingNumber h) ∧
      ∀ (e : T.Strand) (γ : C(Circle, ↥(toSphereThree '' T.image)ᶜ)),
        IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' T.image)
          (fun t => toSphereThree (T.curve e t)) (T.domain e) γ →
        ((∀ τ ∈ interior (T.domain e), T.curve e τ ∉ range α) →
          χ (loopHomologyClass γ) = 0) ∧
        ∀ (sgn : Bool) (u : ℝ → ℝ), ContinuousOn u (interior (T.domain e)) →
          (if sgn then StrictMonoOn u (interior (T.domain e))
            else StrictAntiOn u (interior (T.domain e))) →
          (∀ τ ∈ interior (T.domain e), α (u τ) = T.curve e τ ∧
            ∀ t, α t = T.curve e τ → ∃ k : ℤ, t = u τ + k) →
          χ (loopHomologyClass γ) = if sgn then 1 else -1 := by
  have := pathConnectedSpace_compl_image_toSphereThree T.isCompact_image
    T.isPathConnected_compl_image
  obtain ⟨χ, hχ⟩ := exists_hom_linkingNumber_sphere (X := ↥(toSphereThree '' T.image)ᶜ) hα hαp
    ⟨Subtype.val, continuous_subtype_val⟩ fun x s h => x.2 (by
      rw [show (x : SphereThree) = toSphereThree (α s) from h.symm]
      exact mem_image_of_mem _ (hαT s))
  refine ⟨χ, fun γ₀ γ h hγ => hχ γ₀ γ h hγ, fun e γ hγ => ?_⟩
  obtain ⟨μ, hμ, heq⟩ := T.exists_meridian_space e hγ
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := hμ
  rw [← heq]
  have hφ : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 fun x => (hloc x).contMDiffAt
  -- the parameters of the axis are interior
  have hsi : ∀ z, s z ∈ interior (T.domain e) := fun z => by
    refine mem_interior.2 ⟨Ioo (s (z - 1)) (s (z + 1)), fun τ hτ => ?_, isOpen_Ioo,
      hs (sub_one_lt z), hs (lt_add_one z)⟩
    obtain ⟨z', -, rfl⟩ := intermediate_value_Ioo (show z - 1 ≤ z + 1 by linarith)
      hsc.continuousOn hτ
    exact (hsa z').1
  have hd : AreDisjointLoops (fun t => φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]) α := by
    refine ⟨(hφ.comp (contDiff_piLp' 2 fun k => by fin_cases k <;> simp <;> fun_prop)).of_le
      (by simp), hα, fun t => by simp [mul_add], hαp, fun t u h => ?_⟩
    obtain ⟨h0, h1⟩ := (hK _).1 (h ▸ hαT u)
    simp at h0 h1
    simpa [h0, h1] using Real.sin_sq_add_cos_sq (2 * π * t)
  have hval : χ (loopHomologyClass ((complToSphereThree T.image).comp μ)) =
      Canon.linkingNumber hd := by
    refine hχ _ _ hd fun t => congrArg toSphereThree ?_
    rw [hw, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hval]
  have haxis : ∀ x, φ x ∈ range α → φ x = T.curve e (s (x 2)) ∧ x 0 = 0 ∧ x 1 = 0 := by
    rintro x ⟨u, hu⟩
    obtain ⟨h0, h1⟩ := (hK x).1 (hu ▸ hαT u)
    refine ⟨?_, h0, h1⟩
    conv_lhs => rw [show x = !₂[0, 0, x 2] by ext k; fin_cases k <;> simp [h0, h1]]
    exact (hsa _).2
  refine ⟨fun hoff => linkingNumber_eq_zero_of_disc hφ (fun r _ t u h => ?_) hd,
    fun sgn u huc hum hu => ?_⟩
  · obtain ⟨hx, -, -⟩ := haxis _ ⟨u, h.symm⟩
    exact hoff _ (hsi _) ⟨u, h.symm.trans hx⟩
  -- read the curve backwards when it runs against the strand
  have key : ∀ {β : ℝ → E3} {v : ℝ → ℝ}, ContinuousOn v (interior (T.domain e)) →
      StrictMonoOn v (interior (T.domain e)) →
      (∀ τ ∈ interior (T.domain e), β (v τ) = T.curve e τ ∧
        ∀ t, β t = T.curve e τ → ∃ k : ℤ, t = v τ + k) →
      range β = range α →
      ∀ hdβ : AreDisjointLoops
        (fun t => φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0]) β,
      Canon.linkingNumber hdβ = 1 := by
    intro β v hvc hvm hv hrange hdβ
    let g : ℝ → ℝ := fun z => v (s z)
    have hg : Continuous g := hvc.comp_continuous hsc hsi
    have hgm : StrictMono g := fun a b hab => hvm (hsi a) (hsi b) (hs hab)
    have hgα : ∀ z, φ !₂[0, 0, z] = β (g z) := fun z => (hsa z).2.trans (hv _ (hsi z)).1.symm
    refine linkingNumber_chart_circle hloc hinj hor hg (fun z _ => hgα z) ?_ (fun t ht h => ?_)
      (fun r hr t u h => ?_) hdβ
    · by_contra hlt
      obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hg.continuousOn
        (show g (-1) + 1 ∈ Icc (g (-1)) (g 1) from ⟨by linarith, (not_le.1 hlt).le⟩)
      have h := congrArg (fun p : E3 => p 2) (hinj ((hgα z).trans
        ((congrArg β hz).trans ((hdβ.periodic_right _).trans (hgα (-1)).symm))))
      simp at h
      rw [h] at hz
      linarith
    · obtain ⟨k, hk⟩ := (hv _ (hsi 0)).2 t (h.trans
        ((congrArg φ (by ext i; fin_cases i <;> simp)).trans (hsa 0).2))
      have h1 : g (-1) < g 0 := hgm (by norm_num)
      have h2 : g 0 < g 1 := hgm one_pos
      have hk' : t = g 0 + k := hk
      have h3 : (0 : ℝ) < k := by linarith [ht.1]
      have h4 : (k : ℝ) < 1 := by linarith [ht.2]
      norm_cast at h3 h4
      omega
    · obtain ⟨-, h0, h1⟩ := haxis (!₂[r * Real.cos (2 * π * t), r * Real.sin (2 * π * t), 0])
        (hrange.le ⟨u, h.symm⟩)
      simp [hr.1.ne'] at h0 h1
      simpa [h0, h1] using Real.sin_sq_add_cos_sq (2 * π * t)
  cases sgn
  · simp only [Bool.false_eq_true, if_false] at hum ⊢
    have hrev := hd.comp_neg_right
    have := key (β := fun t => α (-t)) (v := fun τ => -u τ) huc.neg hum.neg
      (fun τ hτ => ⟨by simpa using (hu τ hτ).1, fun t ht => by
        obtain ⟨k, hk⟩ := (hu τ hτ).2 (-t) ht
        exact ⟨-k, by push_cast; linarith⟩⟩)
      (neg_surjective.range_comp α) hrev
    rw [linkingNumber_comp_neg_right hd] at this
    omega
  · simp only [if_true] at hum ⊢
    exact key huc hum hu rfl hd

end EmbeddedRibbonGraph

end Canon

end
