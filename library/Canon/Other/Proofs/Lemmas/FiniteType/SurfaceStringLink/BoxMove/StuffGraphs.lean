import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Analysis.RegularLevelCount
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabTangle
import Canon.Other.Proofs.Lemmas.Skein.Grading

/-!
# Arcs in a chart near a regular height

Near a height that is regular for the arcs of a tangle read in a chart, the arcs meet a compact
part of the plane of the chart in finitely many disjoint graphs over the height.

## Main results

* `Canon.SlabTangle.exists_graphs_near_level`
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon.SlabTangle

open PlaneMotion (point shadow)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h : ℕ}

/-- The inverse of a positive embedding is smooth on the image. -/
private theorem contDiffAt_invFun {e : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) (x : V) :
    ContDiffAt ℝ ∞ (invFun e) (e x) := by
  have hb : Bijective (fderiv ℝ e x) := by
    have h1 := he.bijective_mfderiv x
    rw [mfderiv_eq_fderiv] at h1
    exact h1
  obtain ⟨ψ, hx, -, heq, -, hsymm⟩ :=
    exists_smoothChart isOpen_univ he.2.1.contDiff.contDiffOn (mem_univ x) hb
  have hmem : e x ∈ ψ.target := heq hx ▸ ψ.map_source hx
  refine (hsymm.contDiffAt (ψ.open_target.mem_nhds hmem)).congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_target.mem_nhds hmem] with y hy
  have : e (ψ.symm y) = y := (heq (ψ.map_target hy)).symm.trans (ψ.right_inv hy)
  conv_lhs => rw [← this]
  exact leftInverse_invFun he.1.injective _

/-- Near a regular height, the arcs of a tangle read in a chart meet a compact part of the plane
in finitely many disjoint graphs. -/
theorem exists_graphs_near_level (γ : SlabTangle n h) {e : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) {C : Set ℂ} (hC : IsCompact C)
    {a b : ℝ} (hab : a < b)
    (hslab : ∀ v ∈ C, ∀ z ∈ Ioo a b, e (point v z) 2 ∈ Ioo (0 : ℝ) 1) :
    ∃ z₀ ∈ Ioo a b, ∃ η > (0 : ℝ), ∃ (W : Finset ℂ) (g : ℂ → ℝ → ℂ),
      (∀ w ∈ W, w ∈ C ∧ g w z₀ = w ∧ ContDiffOn ℝ ∞ (g w) (Ioo (z₀ - η) (z₀ + η))) ∧
      (∀ w ∈ W, ∀ w' ∈ W, ∀ z ∈ Ioo (z₀ - η) (z₀ + η), g w z = g w' z → w = w') ∧
      (∀ w ∈ W, ∀ z ∈ Ioo (z₀ - η) (z₀ + η), e (point (g w z) z) ∈ γ.image) ∧
      ∀ v ∈ C, ∀ z ∈ Ioo (z₀ - η) (z₀ + η), e (point v z) ∈ γ.image → ∃ w ∈ W, v = g w z := by
  classical
  have hec : Continuous e := he.1.continuous
  have hleft : ∀ x, invFun e (e x) = x := leftInverse_invFun he.1.injective
  let U : Fin n → Set ℝ := fun i => γ.toFun i ⁻¹' range e
  have hU : ∀ i, IsOpen (U i) := fun i => he.1.isOpen_range.preimage (γ.smooth i).continuous
  let X : Fin n → ℝ → V := fun i t => invFun e (γ.toFun i t)
  have hX : ∀ i, ∀ t ∈ U i, ContDiffAt ℝ ∞ (X i) t ∧ e (X i t) = γ.toFun i t := fun i t ht => by
    obtain ⟨x, hx⟩ := ht
    have h1 : ContDiffAt ℝ ∞ (invFun e) (γ.toFun i t) := hx ▸ contDiffAt_invFun he x
    refine ⟨h1.comp t (γ.smooth i).contDiffAt, ?_⟩
    show e (invFun e (γ.toFun i t)) = _
    rw [← hx, hleft]
  let f : Fin n → ℝ → ℝ := fun i t => X i t 2
  have hproj : ContDiff ℝ ∞ fun x : V => x 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i) := fun i t ht =>
    (hproj.contDiffAt.comp t (hX i t ht).1).contDiffWithinAt
  -- a height at which all are regular
  obtain ⟨z₀, hz₀, hreg⟩ : ∃ z₀ ∈ Ioo a b, ∀ i, ∀ t ∈ U i, f i t = z₀ → deriv (f i) t ≠ 0 := by
    have h0 := volume_iUnion_critical_eq_zero (f := f) (s := U) fun i t ht =>
      ((hf i).differentiableOn (by simp)).differentiableAt ((hU i).mem_nhds ht)
    obtain ⟨z₀, hz, hn⟩ : ∃ z ∈ Ioo a b, z ∉ ⋃ i, f i '' {x ∈ U i | deriv (f i) x = 0} := by
      by_contra hno
      push Not at hno
      have hle := measure_mono (μ := volume) hno
      rw [h0, Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
      linarith
    exact ⟨z₀, hz, fun i t ht hft hd => hn (mem_iUnion.2 ⟨i, t, ⟨ht, hd⟩, hft⟩)⟩
  -- the hits of the level and a chart of the time round each
  let A : Fin n → Set ℝ := fun i => Icc 0 1 ∩ γ.toFun i ⁻¹' (e '' ((fun v => point v z₀) '' C))
  have hA : ∀ i, IsCompact (A i) := fun i => isCompact_Icc.inter_right
    (((hC.image (PlaneMotion.contDiff_point.continuous.comp
      (continuous_id.prodMk continuous_const))).image hec).isClosed.preimage
        (γ.smooth i).continuous)
  have hAU : ∀ i, ∀ t ∈ A i, t ∈ U i ∧ f i t = z₀ ∧ shadow (X i t) ∈ C := by
    rintro i t ⟨-, x, ⟨v, hv, rfl⟩, hx⟩
    refine ⟨⟨_, hx⟩, ?_, ?_⟩
    · show invFun e (γ.toFun i t) 2 = z₀
      rw [← hx, hleft, PlaneMotion.point_two]
    · show shadow (invFun e (γ.toFun i t)) ∈ C
      rwa [← hx, hleft, PlaneMotion.shadow_point]
  have hchart : ∀ i, ∀ t : A i, ∃ φ : OpenPartialHomeomorph ℝ ℝ, (t : ℝ) ∈ φ.source ∧
      φ.source ⊆ U i ∧ EqOn φ (f i) φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := fun i t => by
    obtain ⟨htU, htf, -⟩ := hAU i t t.2
    have hd : Bijective (fderiv ℝ (f i) t) := by
      have hd0 := hreg i t htU htf
      refine ⟨fun x y hxy => ?_, fun y => ⟨y / deriv (f i) t, ?_⟩⟩
      · simpa [fderiv_eq_deriv_mul, hd0] using hxy
      · rw [fderiv_eq_deriv_mul, mul_div_cancel₀ _ hd0]
    obtain ⟨φ, h1, h2, h3, -, h5⟩ := exists_smoothChart (hU i) (hf i) htU hd
    exact ⟨φ, h1, h2, h3, h5⟩
  choose φ hφt hφU hφf hφs using hchart
  have hAfin : ∀ i, (A i).Finite := fun i => by
    obtain ⟨T, hT⟩ := (hA i).elim_finite_subcover (fun t : A i => (φ i t).source)
      (fun t => (φ i t).open_source) fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, hφt i _⟩
    refine (T.finite_toSet.image Subtype.val).subset fun t ht => ?_
    obtain ⟨s, hs, hts⟩ := mem_iUnion₂.1 (hT ht)
    refine ⟨s, hs, (φ i s).injOn (hφt i s) hts ?_⟩
    rw [hφf i s (hφt i s), hφf i s hts, (hAU i t ht).2.1, (hAU i s s.2).2.1]
  have : ∀ i, Fintype (A i) := fun i => (hAfin i).fintype
  let P : (Σ i, A i) → ℂ := fun p => shadow (X p.1 p.2)
  have hpt : ∀ p : Σ i, A i, point (P p) z₀ = X p.1 p.2 := fun p => by
    rw [← (hAU p.1 _ p.2.2).2.1]
    exact PlaneMotion.point_shadow _
  have hPinj : Injective P := fun p q hpq => by
    have e1 : γ.toFun p.1 p.2 = γ.toFun q.1 q.2 := by
      rw [← (hX p.1 _ (hAU p.1 _ p.2.2).1).2, ← (hX q.1 _ (hAU q.1 _ q.2.2).1).2, ← hpt p, ← hpt q,
        hpq]
    obtain ⟨i, t, ht⟩ := p
    obtain ⟨j, s, hs⟩ := q
    obtain ⟨rfl, rfl⟩ := γ.injective i j t ht.1 s hs.1 e1
    rfl
  let G : (Σ i, A i) → ℝ → ℂ := fun p z => shadow (X p.1 ((φ p.1 p.2).symm z))
  let g : ℂ → ℝ → ℂ := fun w => if hw : ∃ p, P p = w then G hw.choose else fun _ => w
  have hgP : ∀ p, g (P p) = G p := fun p => by
    have hw : ∃ q, P q = P p := ⟨p, rfl⟩
    simp only [g, dif_pos hw, hPinj hw.choose_spec]
  have htgt : ∀ p : Σ i, A i, z₀ ∈ (φ p.1 p.2).target ∧ (φ p.1 p.2).symm z₀ = p.2 := fun p => by
    have e1 : φ p.1 p.2 (p.2 : ℝ) = z₀ := by rw [hφf _ _ (hφt _ _), (hAU _ _ p.2.2).2.1]
    exact ⟨e1 ▸ (φ p.1 p.2).map_source (hφt _ _), e1 ▸ (φ p.1 p.2).left_inv (hφt _ _)⟩
  have hG0 : ∀ p, G p z₀ = P p := fun p => by simp only [G, (htgt p).2, P]
  have hGc : ∀ p, ContDiffOn ℝ ∞ (G p) (φ p.1 p.2).target := fun p z hz =>
    (PlaneMotion.contDiff_shadow.contDiffAt.comp z (ContDiffAt.comp z
      (hX p.1 _ (hφU _ _ ((φ p.1 p.2).map_target hz))).1
      ((hφs p.1 p.2).contDiffAt ((φ p.1 p.2).open_target.mem_nhds hz)))).contDiffWithinAt
  -- away from the graphs the arcs stay away from the level
  let D : Set V := ⋃ i, γ.toFun i '' (Icc 0 1 \ ⋃ t : A i, (φ i t).source)
  have hD : IsClosed D := isClosed_iUnion_of_finite fun i => ((isCompact_Icc.diff
    (isOpen_iUnion fun t => (φ i t).open_source)).image (γ.smooth i).continuous).isClosed
  let B : Set (ℂ × ℝ) := C ×ˢ Icc (z₀ - 1) (z₀ + 1) ∩ (fun q => e (point q.1 q.2)) ⁻¹' D
  have hB : IsCompact B := (hC.prod isCompact_Icc).inter_right
    (hD.preimage (hec.comp PlaneMotion.contDiff_point.continuous))
  have hB0 : ∀ q ∈ B, q.2 ≠ z₀ := by
    rintro ⟨v, z⟩ ⟨⟨hv, -⟩, hq⟩ (rfl : z = z₀)
    obtain ⟨i, t, ⟨ht, htn⟩, hte⟩ := mem_iUnion.1 hq
    exact htn (mem_iUnion.2 ⟨⟨t, ht, _, ⟨v, hv, rfl⟩, hte.symm⟩, hφt i _⟩)
  obtain ⟨η, hη, hη1, hwin⟩ : ∃ η > (0 : ℝ), η ≤ 1 ∧ ∀ z ∈ Ioo (z₀ - η) (z₀ + η),
      (∀ p : Σ i, A i, z ∈ (φ p.1 p.2).target ∧ (φ p.1 p.2).symm z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p q, p ≠ q → G p z ≠ G q z) ∧ ∀ q ∈ B, q.2 ≠ z := by
    have hev : ∀ᶠ z in 𝓝 z₀, (∀ p : Σ i, A i, z ∈ (φ p.1 p.2).target ∧
        (φ p.1 p.2).symm z ∈ Icc (0 : ℝ) 1) ∧
        (∀ p q, p ≠ q → G p z ≠ G q z) ∧ ∀ q ∈ B, q.2 ≠ z := by
      refine (eventually_all.2 fun p => ?_).and ((eventually_all.2 fun p => eventually_all.2
        fun q => ?_).and ?_)
      · have hop := (φ p.1 p.2).open_target.mem_nhds (htgt p).1
        have hc := ((hφs p.1 p.2).contDiffAt hop).continuousAt
        have h01 : (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
          obtain ⟨⟨t0, t1⟩, y, ⟨v, hv, rfl⟩, hy⟩ := p.2.2
          obtain ⟨δ, hδ, hvert⟩ := γ.vertical
          have h2 : γ.toFun p.1 p.2 2 ∈ Ioo (0 : ℝ) 1 := hy ▸ hslab v hv z₀ hz₀
          refine ⟨lt_of_le_of_ne t0 fun e0 => ?_, lt_of_le_of_ne t1 fun e1 => ?_⟩
          · rw [hvert p.1 _ (Or.inl (e0 ▸ hδ))] at h2
            simp [← e0] at h2
          · rw [hvert p.1 _ (Or.inr (by linarith))] at h2
            simp [e1] at h2
        filter_upwards [hop, hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rwa [(htgt p).2]))]
          with z hz hz' using ⟨hz, Ioo_subset_Icc_self hz'⟩
      · by_cases hpq : p = q
        · exact Eventually.of_forall fun z h => absurd hpq h
        · have hc : ∀ r : Σ i, A i, ContinuousAt (G r) z₀ := fun r =>
            ((hGc r).contDiffAt ((φ r.1 r.2).open_target.mem_nhds (htgt r).1)).continuousAt
          filter_upwards [((hc p).sub (hc q)).eventually_ne (y := (0 : ℂ)) (by
            show G p z₀ - G q z₀ ≠ 0
            rw [hG0, hG0, sub_ne_zero]
            exact fun e => hpq (hPinj e))] with z hz _
          exact sub_ne_zero.1 hz
      · have hcl : IsClosed (Prod.snd '' B) := (hB.image continuous_snd).isClosed
        filter_upwards [hcl.isOpen_compl.mem_nhds
          (fun ⟨q, hq, e⟩ => hB0 q hq e : z₀ ∈ (Prod.snd '' B)ᶜ)] with z hz q hq e
        exact hz ⟨q, hq, e⟩
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min η 1, lt_min hη one_pos, min_le_right _ _, fun z hz => h ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2, min_le_left η 1]
  refine ⟨z₀, hz₀, η, hη, Finset.univ.image P, g, fun w hw => ?_, fun w hw w' hw' z hz e1 => ?_,
    fun w hw z hz => ?_, fun v hv z hz hvz => ?_⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw
    rw [hgP]
    exact ⟨(hAU _ _ p.2.2).2.2, hG0 p, (hGc p).mono fun z hz => ((hwin z hz).1 p).1⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hw'
    rw [hgP, hgP] at e1
    by_contra hne
    exact (hwin z hz).2.1 p q (fun h => hne (congrArg P h)) e1
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hzt, ht⟩ := (hwin z hz).1 p
    have hs := (φ p.1 p.2).map_target hzt
    have e2 : X p.1 ((φ p.1 p.2).symm z) 2 = z :=
      (hφf _ _ hs).symm.trans ((φ p.1 p.2).right_inv hzt)
    refine mem_iUnion.2 ⟨p.1, (φ p.1 p.2).symm z, ht, ?_⟩
    rw [← (hX p.1 _ (hφU _ _ hs)).2, hgP]
    congr 1
    conv_lhs => rw [← PlaneMotion.point_shadow (X p.1 ((φ p.1 p.2).symm z)), e2]
  · obtain ⟨i, t, ht, hte⟩ := mem_iUnion.1 hvz
    by_cases hts : t ∈ ⋃ s : A i, (φ i s).source
    · obtain ⟨s, hs⟩ := mem_iUnion.1 hts
      have hXt : X i t = point v z := by
        show invFun e _ = _
        rw [hte, hleft]
      have e2 : φ i s t = z := by
        rw [hφf i s hs]
        show X i t 2 = z
        rw [hXt, PlaneMotion.point_two]
      refine ⟨P ⟨i, s⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [hgP]
      show v = shadow (X i ((φ i s).symm z))
      rw [← e2, (φ i s).left_inv hs, hXt, PlaneMotion.shadow_point]
    · refine absurd rfl ((hwin z hz).2.2 (v, z) ⟨⟨hv, ?_⟩, mem_iUnion.2 ⟨i, t, ⟨ht, hts⟩, hte⟩⟩)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

end Canon.SlabTangle
