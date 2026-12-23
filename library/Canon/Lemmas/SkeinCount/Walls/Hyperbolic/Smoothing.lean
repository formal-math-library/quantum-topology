/-
Lemmas only: the boundary class of the smoothed curves at a hyperbolic crossing.
-/
import Canon.Lemmas.SkeinCount.Stability.C1Filter
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.SmoothingLimit

/-!
# The boundary class of the smoothed curves

At times after the crossing the framed boundary of the smoothed curve has the class of the oriented
smoothing of the standard crossing
(`SkeinsOnBranes.HyperbolicData.Reference.eventually_hasLink_smoothAt`): moved in the window it has
lifts close to those of the cores of the smoothed bands.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}
  {d : HyperbolicData S γ t₀ c}

namespace HyperbolicData.Reference

omit [T2Space X] in
/-- The part `|θ| ≤ b` of the two strands in the space of the branes. -/
theorem isCompact_strands (b : ℝ) : IsCompact (⋃ w : Fin 2,
    (fun θ => B.map (S.time (γ t₀)) (d.chart t₀ (point (strandSign w * θ) θ 0))) ''
      Icc (-b) b) :=
  isCompact_iUnion fun _ => isCompact_Icc.image
    ((B.isLagrangian _).1.contMDiff.continuous.comp ((contMDiff_chart d.mem_times).continuous.comp
      (contDiff_point.continuous.comp ((continuous_const.mul continuous_id).prodMk
        (continuous_id.prodMk continuous_const)))))

/-- **The class after the crossing.**  At times after the crossing the framed boundary of the
smoothed curve has the class of the oriented smoothing `bz` of the crossing bands. -/
theorem eventually_hasLink_smoothAt (R : d.Reference) (hγ : Continuous γ) {μ : ℝ} (hμ : 0 < μ)
    (hle : μ * (radius + 2) ≤ R.wins.half) {bp : Fin R.count → ℝ × ℝ → Circle × ℂ}
    (hbp : bp = sheared (fun q : EuclideanSpace ℝ (Fin 3) => d.chart t₀ (μ • q)) 1 (-1)
      (crossingBand (d.chart t₀) R.wins R.width R.strip 1 μ) R.wins.idx R.wins.pos
      (fun w => R.wins.speed w * μ) 1)
    (hbpf : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) bp) {m : ℕ} {bz : Fin m → ℝ × ℝ → Circle × ℂ}
    (hz : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) bz)
    (hcore : ∀ x, (∃ i s, bz i (s, 0) = x) ↔
      ((∃ i s, bp i (s, 0) = x) ∧ x ∉ d.pictureBall μ) ∨
        x ∈ (fun p => d.chart t₀ (μ • picture p)) '' (KauffmanSphere.zeroArcs ∩ standardBall))
    (hloc : ∀ i s, (∃ (i₀ : Fin R.count) (a w e : ℝ), 0 < w ∧ |e| = 1 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bz i q = bp i₀ (a + w * q.1, e * q.2)) ∨
      (bz i (s, 0) ∈ (fun p => d.chart t₀ (μ • picture p)) '' KauffmanSphere.crossBox ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          bz i q ∈ (fun p => d.chart t₀ (μ • picture p)) '' {p | p 2 = 0})) :
    ∀ᶠ t in 𝓝[d.times] t₀, 0 < d.smoothParam t → (S.curve (d.smoothAt t)).IsEmbedded →
      (S.curve (d.smoothAt t)).IsTransverse B (S.time (γ t)) →
      ∀ L, (S.curve (d.smoothAt t)).HasLink B (S.time (γ t)) L →
        L = OrientedLinkClass.mk bz hz := by
  have h : R.IsSmoothedBands μ bp bz := ⟨hμ, hle, hbp, hbpf, hz, hcore, hloc⟩
  obtain ⟨V, hV, hVper, hVξ⟩ := B.exists_vectorField_lift
  obtain ⟨a₀, ha₀, hcov, hgm, hg₀, hcl⟩ := h.exists_germ hV hVξ
  have hπ := SolidTorus.isLatticeCover_cover
  set τ₀ := S.time (γ t₀) with hτ₀
  set v₀ : Fin m → ℝ → ℝ × ℂ := fun k s => V (τ₀, a₀ k s)
  have hper₀ : ∀ k s, v₀ k (s + 1) = v₀ k s := fun k s => by
    simp only [v₀]
    rw [← hVper τ₀ (a₀ k s) (a₀ k (s + 1) - a₀ k s)
      ((hπ.2.2.2 _ _).1 (by rw [hcov, hcov, hz.2.1])), add_sub_cancel]
  obtain ⟨ε, hε, hnear⟩ := SolidTorus.exists_pos_forall_fieldLift_near ha₀
    (fun k => hV.comp (contDiff_const.prodMk (ha₀ k))) hper₀ hgm
  obtain ⟨L, P, hL⟩ := R.exists_isNodalLoops
  -- neighbourhoods of the strands and of the node
  set K₈ := ⋃ w : Fin 2,
    (fun θ => B.map τ₀ (d.chart t₀ (point (strandSign w * θ) θ 0))) '' Icc (-(8 * μ)) (8 * μ)
  have hK₈ : IsCompact K₈ := isCompact_strands (8 * μ)
  obtain ⟨u, W, huo, hWo, htu, hKW', huW⟩ := generalized_tube_lemma isCompact_singleton hK₈
    d.isOpen_region (show ({t₀} : Set ℝ) ×ˢ K₈ ⊆ d.region by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      rw [mem_singleton_iff] at ht
      subst ht
      obtain ⟨w, θ, -, he⟩ := mem_iUnion.1 hy
      dsimp only at he
      rw [← he]
      exact (d.mem_dom_iff _ d.mem_times _).1 (map_chart_mem d.mem_times _))
  have hWdom : ∀ᶠ t in 𝓝[d.times] t₀, W ⊆ d.dom t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (huo.mem_nhds (htu rfl))] with t ht htu' y hy
    exact (d.mem_dom_iff t ht y).2 (huW ⟨htu', hy⟩)
  set U := W ∩ (d.dom t₀ ∩ d.coordsAt t₀ ⁻¹' {q | |q 1| < 2 * μ}) with hUdef
  have hUo : IsOpen U := hWo.inter
    (ContinuousOn.isOpen_inter_preimage
      (fun y hy => (contMDiffAt_coordsAt d.mem_times hy).continuousAt.continuousWithinAt)
      (d.isAdaptedChart t₀ d.mem_times).1
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const))
  have hU : ∀ y ∈ U, y ∈ d.dom t₀ ∧ |d.coordsAt t₀ y 1| < 2 * μ := fun y hy => hy.2
  have hnodes : ∀ p q, s(p, q) ∈ (S.curve d.nodal).nodes → (S.curve d.nodal).toFun p ∈ U := by
    intro p q hpq
    rw [hL.node p q hpq]
    refine ⟨hKW' (mem_iUnion.2 ⟨0, 0, ⟨by linarith, by linarith⟩, by simp [hτ₀]⟩),
      map_chart_mem d.mem_times _, ?_⟩
    rw [mem_preimage, mem_ofPred_eq, coordsAt_map, coords_chart d.mem_times]
    simp [point, hμ]
  set K := (𝓡∂ 2).boundary (S.curve d.nodal).carrier ∩ (S.curve d.nodal).toFun ⁻¹' K₈
  have hK : IsCompact K := (((𝓡∂ 2).isClosed_boundary (M := (S.curve d.nodal).carrier) (n := ∞)
    (by simp)).inter (hK₈.isClosed.preimage
      (S.curve d.nodal).contMDiff_toFun.continuous)).isCompact
  have hKW : MapsTo (S.curve d.nodal).toFun K W := fun p hp => hKW' hp.2
  -- what holds of the close maps
  have hev := ((h.eventually_isStraightOnBand hL hU).and
    (h.eventually_exists_lifts hL hU hγ ha₀ hcov hV.continuous hε))
  obtain ⟨pt, hpt, pf, hpf, hprop⟩ :=
    eventually_prod_iff.1 ((d.eventually_smoothings_iff U _).1 hev)
  have hrep := S.hasCurveTopology.eventually_exists_reparam_mapsTo d.nodal hUo hnodes hK hWo hKW
    hpf
  filter_upwards [self_mem_nhdsWithin, hWdom, (eventually_nhdsWithin_iff.1
      ((d.tendsto_smoothAt.eventually hrep).and hpt)).filter_mono nhdsWithin_le_nhds]
    with t ht hWt hBt hg hemb htr L' hL'
  obtain ⟨⟨-, Vs, ψ, hVs, hsub, hψs, -, hp, hpfx, hmapK, hrest⟩, hptt⟩ := hBt ⟨ht, hg⟩
  have hψ : d.IsReparam t U Vs ψ := ⟨hVs, hsub, hψs, hp⟩
  obtain ⟨hband, hlifts⟩ := hprop hptt hpfx fun y hy =>
    ((S.curve (d.smoothAt t)).contMDiff_toFun _).comp y
      ((hψs y (hsub hy)).contMDiffAt (hVs.mem_nhds (hsub hy)))
  obtain ⟨ℓ, hℓ⟩ := d.exists_isSmoothingLines ht hg
  -- the curves over the cores
  have hη := fun k => h.smoothingPath_isPath hL ht hℓ hU hψ hband k
  have hhit : ∀ {n'} (γ' : Fin n' → ℝ → (S.curve (d.smoothAt t)).carrier), IsBoundaryLoops γ' →
      ∀ j, ∃ k x x', d.smoothingPath t μ ℓ ψ P (bz k (x, 0)) = γ' j x' := by
    refine fun γ' hγ' j => h.exists_smoothingPath_eq hL hℓ hψ (fun i x hx hd hθ => ?_)
      (fun y hy => hWt (hrest hy).1) hγ' j
    obtain ⟨w, θ, hθe, -⟩ := R.exists_window_of_mem_dom hd
    rw [hθe, coords_chart d.mem_times] at hθ
    have hθ' : |θ| ≤ 8 * μ := by simpa [point] using hθ
    refine hWt (hmapK ⟨⟨hL.mem_boundary i x, ?_⟩, hx⟩)
    rw [mem_preimage, hL.toFun_eq, hθe]
    exact mem_iUnion.2 ⟨w, θ, abs_le.1 hθ', rfl⟩
  -- their lifts
  choose a ha hap hac han using hlifts ℓ hℓ Vs ψ hψ rfl htr
  set τ := S.time (γ t) with hτ
  set v : Fin m → ℝ → ℝ × ℂ := fun k x => V (τ, a k x)
  obtain ⟨w, hw, h₀, h₁, hEq⟩ := hnear a v ha
    (fun k => hV.comp (contDiff_const.prodMk (ha k))) hap
    (fun k x => by
      simp only [v]
      rw [← hVper τ (a k x) _ (hap k x), add_sub_cancel])
    (fun k x hx => han k x hx)
  have hgerm : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ))
      fun k p => SolidTorus.cover (SolidTorus.fieldLift (a k) (v k) p) := by
    have he : thinBand w⁻¹ (thinBand w fun k p =>
        SolidTorus.cover (SolidTorus.fieldLift (a k) (v k) p)) =
        fun k p => SolidTorus.cover (SolidTorus.fieldLift (a k) (v k) p) := by
      funext k p
      obtain ⟨x, y⟩ := p
      rw [thinBand_apply, thinBand_apply, mul_inv_cancel_left₀ hw.ne']
    exact he ▸ h₁.isBandGerm.thinBand (inv_ne_zero hw.ne')
  calc L' = hgerm.linkClass := eq_linkClass_of_smoothingMove ht hμ hℓ htr hL' hV hVper hVξ
        (η := fun k x => d.smoothingPath t μ ℓ ψ P (bz k (x, 0))) hη hhit ha hac hgerm
    _ = OrientedLinkClass.mk _ h₁ := hgerm.linkClass_eq_mk_thinBand hw h₁
    _ = OrientedLinkClass.mk _ h₀ := hEq.symm
    _ = hg₀.linkClass := (hg₀.linkClass_eq_mk_thinBand hw h₀).symm
    _ = OrientedLinkClass.mk bz hz := hcl

end HyperbolicData.Reference

end SkeinsOnBranes

end
