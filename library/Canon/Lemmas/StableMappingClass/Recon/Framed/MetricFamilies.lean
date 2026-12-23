/-
The framed classes of a family of metrics depend continuously on the parameter.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Action
import Canon.Lemmas.StableMappingClass.Recon.Framed.MetricLimit
import Canon.Lemmas.StableMappingClass.Recon.Framed.Slices
import Canon.Lemmas.StableMappingClass.Recon.Pinching.Continuity

/-!
# Framed classes of families of metrics

For a smooth family of metrics on a surface with fixed marks and tangent vectors the class of the
framed curve depends continuously on the parameter: near a parameter the curves are those of a
slice, the isomorphisms tend along subsequences to one of the limiting curves, and so do their
differentials at the marks.

## Main results

* `StableMappingClass.Recon.eventually_isMarkedNearlyConformal`: the nearby curves.
* `StableMappingClass.Recon.continuous_mk_framedOfMetric`: the continuity.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] (o : Manifold.Orientation (𝓡 2) X)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {g : P → MetricField X}
  {G n : ℕ} (hgen : Surface.genus X = G) {m : Fin n → X} (hm : Injective m)
  (hst : 3 ≤ 2 * G + n)

/-- The curves of nearby metrics are nearly conformal images of that of one, by the identity. -/
theorem eventually_isMarkedNearlyConformal (hg : IsMetricFamilyOn U g) (p₀ : U) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ p : U in 𝓝 p₀, IsMarkedNearlyConformal (n := n) (g := G)
      (C := structCurve o (hg.isMetric p₀.2) hgen m hm hst)
      (D := structCurve o (hg.isMetric p.2) hgen m hm hst) ε
      ((toIsothermal o (hg.isMetric p.2)) ∘ (toIsothermal o (hg.isMetric p₀.2)).symm) := by
  have hclose := eventually_forms_close (P := U) (g := fun p : U => g p)
    hg.continuousOn_subtype (p := p₀) ((hg.isMetric p₀.2).pos 0 trivial)
    (isDiffeoFamily_id (W := Plane) (M := X) (I := 𝓡 2)) (v := fun _ => 0) continuousAt_const rfl hε
  filter_upwards [hclose] with p hp
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
      (isothermalMap o (hg.isMetric p₀.2) o (hg.isMetric p.2) id) := fun y => by
    obtain ⟨x, rfl⟩ := (toIsothermal o (hg.isMetric p₀.2)).surjective y
    exact contMDiffAt_isothermalMap contMDiffAt_id
  have hd : HasDilatationLE (isothermalMap o (hg.isMetric p₀.2) o (hg.isMetric p.2) id) univ ε :=
    hasDilatationLE_isothermalMap (Φ := Diffeomorph.refl (𝓡 2) X ∞) (fun x => o.preservesAt_id x)
      (hg.isMetric p₀.2) (hg.isMetric p.2) hε.le hp
  exact ⟨((toIsothermal o (hg.isMetric p₀.2)).symm.trans
    (toIsothermal o (hg.isMetric p.2))).isHomeomorph, hc, hd, fun i => rfl⟩

/-- A point of the surface in the curve of a member of the family, carried to a curve `D`. -/
def carried {D : StableNodalCurve G n} (hg : IsMetricFamilyOn U g) (q : U)
    (f : RiemannSurface.Biholomorph (structCurve o (hg.isMetric q.2) hgen m hm hst).carrier
      D.carrier) (y : X) : D.carrier :=
  f.toEquiv (toIsothermal o (hg.isMetric q.2) y)

/-- A vector at a mark carried to a curve `D`. -/
def carriedVector {D : StableNodalCurve G n} (hg : IsMetricFamilyOn U g) (q : U)
    (f : RiemannSurface.Biholomorph (structCurve o (hg.isMetric q.2) hgen m hm hst).carrier
      D.carrier) (w : Fin n → Plane) (j : Fin n) : ℂ :=
  curveDeriv f.toEquiv (toIsothermal o (hg.isMetric q.2) (m j))
    (tangentVector o (hg.isMetric q.2) (m j) (w j))

/-- Isomorphisms of the curves of converging metrics onto converging fibres tend along a
subsequence to an isomorphism. -/
theorem exists_subseq_tendsto_carried (hg : IsMetricFamilyOn U g) {d : ℕ}
    (B : BallFamilyData G n d) {b₀ : BallBase d} {p : ℕ → U} {p₀ : U}
    (hp : Tendsto p atTop (𝓝 p₀)) {b : ℕ → BallBase d} (hb : Tendsto b atTop (𝓝 b₀))
    (e : ∀ k, RiemannSurface.Biholomorph
      (structCurve o (hg.isMetric (p k).2) hgen m hm hst).carrier (B.curve (b k)).carrier)
    (he : ∀ k, IsNodalIso _ _ (e k)) :
    ∃ (σ : ℕ → ℕ) (γ : RiemannSurface.Biholomorph
        (structCurve o (hg.isMetric p₀.2) hgen m hm hst).carrier (B.curve b₀).carrier),
      StrictMono σ ∧ IsNodalIso _ _ γ ∧
      ∀ x, ∀ V ∈ 𝓝 (B.incl b₀ (carried o hgen hm hst hg p₀ γ x)), ∃ N ∈ 𝓝 x, ∀ᶠ k in atTop,
        ∀ y ∈ N, B.incl (b (σ k)) (carried o hgen hm hst hg (p (σ k)) (e (σ k)) y) ∈ V := by
  obtain ⟨ψ, hψ, hψV, -⟩ := B.exists_trivialising b₀
  obtain ⟨σ, hσ, γ, hγ, hl⟩ := exists_subseq_tendsto_homeomorph
    (C := structCurve o (hg.isMetric p₀.2) hgen m hm hst) rfl (B.nodes_eq b₀)
    (D := fun k => structCurve o (hg.isMetric (p k).2) hgen m hm hst) (fun _ => rfl)
    (fun k => B.nodes_eq (b k))
    (h := fun k => toIsothermal o (hg.isMetric (p k).2) ∘
      (toIsothermal o (hg.isMetric p₀.2)).symm) (h' := fun k => ψ (b k))
    (fun ε hε => hp.eventually (eventually_isMarkedNearlyConformal o hgen hm hst hg p₀ hε))
    (fun ε hε => hb.eventually (hψ ε hε)) e he
  refine ⟨σ, γ, hσ, hγ, fun x V hV => ?_⟩
  obtain ⟨S, hS, W, hW, hSW⟩ := mem_nhds_prod_iff.1 (hψV _ hV)
  obtain ⟨N, hN, hevN⟩ := hl (toIsothermal o (hg.isMetric p₀.2) x) W hW
  refine ⟨_, (toIsothermal o (hg.isMetric p₀.2)).continuous.continuousAt.preimage_mem_nhds hN, ?_⟩
  filter_upwards [hevN, (hb.comp hσ.tendsto_atTop).eventually hS] with k hk hkS y hy
  obtain ⟨u, hu, hue⟩ := hk hy
  have : carried o hgen hm hst hg (p (σ k)) (e (σ k)) y = ψ (b (σ k)) u := hue.symm
  rw [this]
  exact hSW (mk_mem_prod hkS hu)

/-- **The carried vectors converge**, read against a holomorphic framing. -/
theorem tendsto_carriedVector_div (hU : IsOpen U) (hg : IsMetricFamilyOn U g) {d : ℕ}
    {B : BallFamilyData G n d} {v : Framing B} (hv : v.IsHolomorphic) {b₀ : BallBase d}
    {p : ℕ → U} {p₀ : U} (hp : Tendsto p atTop (𝓝 p₀)) {b : ℕ → BallBase d}
    (hb : Tendsto b atTop (𝓝 b₀))
    {e : ∀ k, RiemannSurface.Biholomorph
      (structCurve o (hg.isMetric (p k).2) hgen m hm hst).carrier (B.curve (b k)).carrier}
    (he : ∀ k, IsNodalIso _ _ (e k))
    {γ : RiemannSurface.Biholomorph
      (structCurve o (hg.isMetric p₀.2) hgen m hm hst).carrier (B.curve b₀).carrier}
    (hγ : IsNodalIso _ _ γ)
    (hlim : ∀ x, ∀ V ∈ 𝓝 (B.incl b₀ (carried o hgen hm hst hg p₀ γ x)), ∃ N ∈ 𝓝 x,
      ∀ᶠ k in atTop, ∀ y ∈ N, B.incl (b k) (carried o hgen hm hst hg (p k) (e k) y) ∈ V)
    (w : Fin n → Plane) (j : Fin n) :
    Tendsto (fun k => carriedVector o hgen hm hst hg (p k) (e k) w j / v.vector (b k) j) atTop
      (𝓝 (carriedVector o hgen hm hst hg p₀ γ w j / v.vector b₀ j)) := by
  set C : U → StableNodalCurve G n := fun q => structCurve o (hg.isMetric q.2) hgen m hm hst
  obtain ⟨Φ, hΦ, hmem, hone⟩ := hv j b₀
  set x := m j
  have hx₀ : B.incl b₀ (carried o hgen hm hst hg p₀ γ x) ∈ Φ.source := by
    change B.incl _ (γ.toEquiv ((C p₀).mark j)) ∈ _
    rw [← hγ.2 j]
    exact hmem
  obtain ⟨N, hN, hevN⟩ := hlim x _ (Φ.open_source.mem_nhds hx₀)
  set N₀ := interior N ∩ (fun y => B.incl b₀ (carried o hgen hm hst hg p₀ γ y)) ⁻¹' Φ.source
  have hE₀c : Continuous fun y => B.incl b₀ (carried o hgen hm hst hg p₀ γ y) :=
    (B.isFibre_incl _).1.continuous.comp (γ.mdifferentiable_toFun.continuous.comp
      (toIsothermal o (hg.isMetric p₀.2)).continuous)
  have hN₀ : IsOpen N₀ := isOpen_interior.inter (Φ.open_source.preimage hE₀c)
  have hxN : x ∈ N₀ := ⟨mem_interior_iff_mem_nhds.2 hN, hx₀⟩
  -- reading of a curve in the chart
  have hread : ∀ (q : U) (b' : BallBase d)
      (f : RiemannSurface.Biholomorph (C q).carrier (B.curve b').carrier) (y : (C q).carrier)
      (a : ℂ), B.incl b' (f.toEquiv y) ∈ Φ.source →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => (Φ (B.incl b' (f.toEquiv z))).1) y ∧
        curveDeriv (fun z => (Φ (B.incl b' (f.toEquiv z))).1) y a =
          (mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b') (f.toEquiv y)
            (curveDeriv f.toEquiv y a)).1 := fun q b' f y a hy => by
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b') (f.toEquiv y) :=
      ((hΦ.mdifferentiableOn _ hy).mdifferentiableAt (Φ.open_source.mem_nhds hy)).comp _
        ((B.isFibre_incl b').1 _)
    have hc := hd.comp y (f.mdifferentiable_toFun y)
    have hfst := (ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)).hasFDerivAt
      (x := (Φ ∘ B.incl b') (f.toEquiv y))
    refine ⟨hfst.differentiableAt.mdifferentiableAt.comp y hc, ?_⟩
    have h1 := mfderiv_comp_apply y (g := ⇑(ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)))
      hfst.differentiableAt.mdifferentiableAt hc a
    have h2 := mfderiv_comp_apply y hd (f.mdifferentiable_toFun y) a
    rw [ContinuousLinearMap.mfderiv_eq, h2] at h1
    exact h1
  have hval : ∀ (b' : BallBase d) (a : ℂ),
      mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b') ((B.curve b').mark j)
        (v.vector b' j) = ((1 : ℂ), (0 : Fin d → ℂ)) →
      (mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b') ((B.curve b').mark j) a).1 =
        a / v.vector b' j := fun b' a h => by
    have h1 : a = (a / v.vector b' j) • v.vector b' j := by
      rw [smul_eq_mul, div_mul_cancel₀ _ (v.vector_ne b' j)]
    let D : ℂ →L[ℂ] ℂ × (Fin d → ℂ) :=
      mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl b') ((B.curve b').mark j)
    have h2 : D a = (a / v.vector b' j) • ((1 : ℂ), (0 : Fin d → ℂ)) := by
      conv_lhs => rw [h1, D.map_smul]
      exact congrArg ((a / v.vector b' j) • ·) h
    exact (congrArg Prod.fst h2).trans (mul_one _)
  have key := tendsto_curveDeriv_tangentVector o hU hg hp
    (H := fun k y => (Φ (B.incl (b k) (carried o hgen hm hst hg (p k) (e k) y))).1)
    (H₀ := fun y => (Φ (B.incl b₀ (carried o hgen hm hst hg p₀ γ y))).1) hN₀ hxN
    (hevN.mono fun k hk y hy => (hread _ _ (e k)
      (toIsothermal o (hg.isMetric (p k).2) y) 0 (hk y (interior_subset hy.1))).1)
    (fun y hy => (hread _ _ γ (toIsothermal o (hg.isMetric p₀.2) y) 0 hy.2).1) ?_ (w j)
  · refine (key.congr' ?_).trans (le_of_eq ?_)
    · filter_upwards [hevN, hb.eventually hone] with k hk hk1
      refine ((hread _ _ (e k) ((C (p k)).mark j) _
        (hk x (mem_of_mem_nhds hN))).2).trans ?_
      rw [← (he k).2 j]
      exact hval _ _ hk1
    · refine congrArg 𝓝 (((hread _ _ γ ((C p₀).mark j) _ hx₀).2).trans ?_)
      rw [← hγ.2 j]
      exact hval _ _ hone.self_of_nhds
  · rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro η hη y hy
    have hc : ContinuousAt (fun z => (Φ z).1) (B.incl b₀ (carried o hgen hm hst hg p₀ γ y)) :=
      continuous_fst.continuousAt.comp (Φ.continuousAt hy.2)
    have hnear : (fun z => (Φ z).1) ⁻¹'
        ball (Φ (B.incl b₀ (carried o hgen hm hst hg p₀ γ y))).1 (η / 2) ∈
        𝓝 (B.incl b₀ (carried o hgen hm hst hg p₀ γ y)) :=
      hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos hη))
    obtain ⟨S, hS, hevS⟩ := hlim y _ hnear
    refine ⟨S ∩ (fun z => B.incl b₀ (carried o hgen hm hst hg p₀ γ z)) ⁻¹' _,
      mem_nhdsWithin_of_mem_nhds (inter_mem hS (hE₀c.continuousAt.preimage_mem_nhds hnear)), ?_⟩
    filter_upwards [hevS] with k hk z hz
    calc dist _ _ ≤ dist _ (Φ (B.incl b₀ (carried o hgen hm hst hg p₀ γ y))).1 +
          dist (Φ (B.incl (b k) (carried o hgen hm hst hg (p k) (e k) z))).1
            (Φ (B.incl b₀ (carried o hgen hm hst hg p₀ γ y))).1 :=
        dist_triangle_right ..
      _ < η := by linarith [mem_ball.1 (hk z hz.1), mem_ball.1 hz.2]

/-- **The class of the framed curve of a family of metrics is continuous.** -/
theorem continuous_mk_framedOfMetric (hU : IsOpen U) (hg : IsMetricFamilyOn U g)
    {w : Fin n → Plane} (hw : ∀ j, w j ≠ 0) :
    Continuous fun p : U =>
      FramedModuli.mk (framedOfMetric o (hg.isMetric p.2) hgen m hm hst w hw) := by
  refine continuous_iff_continuousAt.2 fun p₀ => tendsto_of_subseq_tendsto fun p hp => ?_
  obtain ⟨B₀, hB₀⟩ := hasRigidSlices (g := G) (n := n) (show 2 < 2 * G + n by omega)
    (structCurve o (hg.isMetric p₀.2) hgen m hm hst) rfl
  obtain ⟨r, hr, hsub, v, hv, hcen, -⟩ :=
    exists_isHolomorphic_framing B₀ (ballCentre _) (fun _ => 1) fun _ => one_ne_zero
  -- the curves are, along a subsequence, those of the slice at parameters tending to the centre
  have hcont : Continuous fun q : U => StableNodalCurve.Moduli.mk
      (structCurve o (hg.isMetric q.2) hgen m hm hst) :=
    continuous_mk_structCurve o (P := U) (g := fun q : U => g q) hg.continuousOn_subtype
      (fun q => hg.isMetric q.2) hgen (m := fun _ => m) continuous_const (fun _ => hm) hst
  have hcls := (hcont.tendsto p₀).comp hp
  have hev : ∀ i : ℕ, ∀ᶠ k in atTop, ∃ b : BallBase _, dist b (ballCentre _) < 1 / (i + 1) ∧
      Isomorphic (structCurve o (hg.isMetric (p k).2) hgen m hm hst)
        ((B₀.restrict hr hsub).curve b) := fun i => by
    have hV := image_ballShift_mem_nhds hr hsub (ball_mem_nhds (ballCentre _)
      (show (0 : ℝ) < 1 / (i + 1) by positivity))
    rw [hcen] at hV
    filter_upwards [hcls.eventually_mem (hB₀.nhds _ hV)] with k ⟨b', hb', he⟩
    obtain ⟨b, hb, rfl⟩ := hb'
    exact ⟨b, hb, mk_eq_mk_iff.1 he.symm⟩
  obtain ⟨φ, hφ, hb⟩ := extraction_forall_of_eventually hev
  choose b hbd e he using hb
  have hbc : Tendsto b atTop (𝓝 (ballCentre _)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun i => dist_nonneg) (fun i => (hbd i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  -- the isomorphisms and the vectors tend along a subsequence
  obtain ⟨σ, γ, hσ, hγ, hlim⟩ := exists_subseq_tendsto_carried o hgen hm hst hg
    (B₀.restrict hr hsub) (hp.comp hφ.tendsto_atTop) hbc e he
  refine ⟨φ ∘ σ, ?_⟩
  have ht := fun j => tendsto_carriedVector_div o hgen hm hst hU hg hv
    ((hp.comp hφ.tendsto_atTop).comp hσ.tendsto_atTop) (hbc.comp hσ.tendsto_atTop)
    (e := fun k => e (σ k)) (fun k => he (σ k)) hγ hlim w j
  -- so do the classes
  have hne : ∀ (q : U) (b' : BallBase _) (f : RiemannSurface.Biholomorph
      (structCurve o (hg.isMetric q.2) hgen m hm hst).carrier
      ((B₀.restrict hr hsub).curve b').carrier) (j : Fin n),
      carriedVector o hgen hm hst hg q f w j / v.vector b' j ≠ 0 := fun q b' f j =>
    div_ne_zero (curveDeriv_biholomorph_ne_zero f _ (tangentVector_ne_zero o _ (hw j)))
      (v.vector_ne _ j)
  let t : ℕ → Fin n → ℂˣ := fun k j => Units.mk0 _ (hne _ _ (e (σ k)) j)
  let t₀ : Fin n → ℂˣ := fun j => Units.mk0 _ (hne _ _ γ j)
  have htt : Tendsto t atTop (𝓝 t₀) := tendsto_pi_nhds.2 fun j =>
    Units.isEmbedding_val₀.tendsto_nhds_iff.2 (ht j)
  have hmk : ∀ (q : U) (b' : BallBase _) (f : RiemannSurface.Biholomorph
      (structCurve o (hg.isMetric q.2) hgen m hm hst).carrier
      ((B₀.restrict hr hsub).curve b').carrier),
      IsNodalIso _ _ f → ∀ (s : Fin n → ℂˣ),
      (∀ j, (s j : ℂ) = carriedVector o hgen hm hst hg q f w j / v.vector b' j) →
      s • v.classMap b' = FramedModuli.mk (framedOfMetric o (hg.isMetric q.2) hgen m hm hst w hw) :=
    fun q b' f hf s hs => (FramedModuli.mk_eq_mk_iff.2 ⟨f, hf, fun j => by
      change _ = (s j : ℂ) * v.vector b' j
      rw [hs, div_mul_cancel₀ _ (v.vector_ne b' j)]
      rfl⟩).symm
  have := ((v.continuous_smul_classMap).tendsto (ballCentre _, t₀)).comp
    ((hbc.comp hσ.tendsto_atTop).prodMk_nhds htt)
  rw [hmk p₀ _ γ hγ t₀ fun j => rfl] at this
  refine this.congr fun k => ?_
  exact hmk _ _ (e (σ k)) (he (σ k)) (t k) fun j => rfl

end StableMappingClass.Recon
