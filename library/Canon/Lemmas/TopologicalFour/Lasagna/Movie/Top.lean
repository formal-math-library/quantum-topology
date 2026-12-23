/-
The level links of an embedded Morse surface near several outgoing circles.
-/
import Canon.Lemmas.Bordism.CollarSlabChart
import Canon.Lemmas.Bordism.MorseSurface
import Canon.Lemmas.Bordism.SlabChartTransition
import Canon.Lemmas.Knot.Concordance.LevelTransfer
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.TopologicalFour.Lasagna.Movie.Circles

/-!
# The levels near several outgoing circles

Let a two-dimensional bordism whose outgoing end consists of `n` circles be embedded in `ℝ³ × ℝ`
with a normalised Morse function as height.  At a level close to `1` the surface is cut in the
`n` circles of the collar, and every level link of a slab chart at this level runs once through
each of them, in the direction of the circle: the change of parameters from the chart to the
collar preserves the orientation of the plane and carries the Hamiltonian field of the height to
a positive multiple of the horizontal field.

## Main results

* `TopologicalFour.Lasagna.isStripDiffeoAt_collarPath`: the collar of one of the circles is an
  oriented local diffeomorphism of the strip.
* `TopologicalFour.Lasagna.exists_equiv_isotopic_outCollar`: the level links near the top.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace TopologicalFour.Lasagna

open BordismB Manifold

variable {M : ClosedOrientedManifold 1} {n : ℕ}

/-- The out-collar over the `j`-th circle, read in the parameters `(θ, u)` of the strip: the
angle and the height `u`, the collar coordinate being `1 - u`. -/
def collarPath (W : BordismB M (circles n)) (j : Fin n) (p : ℝ × ℝ) : W.carrier :=
  W.outCollar (circleCylinder j (halfLineMk (1 - p.2), Circle.exp p.1))

/-- Two oriented local diffeomorphisms of the strip with a common value differ by a change of
parameters of positive Jacobian determinant. -/
theorem exists_transition_strip {N : ClosedOrientedManifold 1} {W : BordismB M N}
    {ψ ψ' : ℝ × ℝ → W.carrier} {p q : ℝ × ℝ} (h : IsStripDiffeoAt W.orientation ψ p)
    (h' : IsStripDiffeoAt W.orientation ψ' q) (hpq : ψ p = ψ' q) :
    ∃ τ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ τ p ∧ τ p = q ∧ (∀ᶠ x in 𝓝 p, ψ' (τ x) = ψ x) ∧
      0 < (fderiv ℝ τ p).det := by
  obtain ⟨hloc, hor⟩ := h
  obtain ⟨hloc', hor'⟩ := h'
  rw [← stripCoord_symm_apply] at hloc hor hloc' hor'
  obtain ⟨T, hTs, hTz, hTeq⟩ := hloc.exists_transition hloc' (by
    change ψ (stripCoord (stripCoord.symm p)) = ψ' (stripCoord (stripCoord.symm q))
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hpq])
  have hTc : ContDiffAt ℝ ∞ T (stripCoord.symm p) := contMDiffAt_iff_contDiffAt.1 hTs
  have hTd : DifferentiableAt ℝ T (stripCoord.symm p) := hTc.differentiableAt (by simp)
  refine ⟨fun x => stripCoord (T (stripCoord.symm x)),
    stripCoord.contDiff.contDiffAt.comp p (hTc.comp p stripCoord.symm.contDiff.contDiffAt), ?_,
    ?_, ?_⟩
  · show stripCoord (T (stripCoord.symm p)) = q
    rw [hTz, ContinuousLinearEquiv.apply_symm_apply]
  · filter_upwards [(stripCoord.symm.continuous.tendsto p).eventually hTeq] with x hx
    have hx' : ψ' (stripCoord (T (stripCoord.symm x))) = ψ (stripCoord (stripCoord.symm x)) := hx
    rw [hx', ContinuousLinearEquiv.apply_symm_apply]
  · have hdet : 0 < (fderiv ℝ T (stripCoord.symm p)).det := by
      refine Manifold.Orientation.det_fderiv_pos_of_preservesAt_comp
        (Ψ' := fun z : ℂ => ψ' (z.im, z.re)) PlanarDomain.complexOrientation hor ?_ ?_ hTd hTeq
      · rw [hTz]
        exact hor'
      · rw [hTz]
        exact hloc'.mdifferentiableAt (by simp)
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => T (stripCoord.symm x))
        ((fderiv ℝ T (stripCoord.symm p)).comp (stripCoord.symm : ℝ × ℝ →L[ℝ] ℂ)) p :=
      hTd.hasFDerivAt.comp p stripCoord.symm.hasFDerivAt
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => stripCoord (T (stripCoord.symm x)))
        ((stripCoord : ℂ →L[ℝ] ℝ × ℝ).comp ((fderiv ℝ T (stripCoord.symm p)).comp
          (stripCoord.symm : ℝ × ℝ →L[ℝ] ℂ))) p := stripCoord.hasFDerivAt.comp p h1
    rw [h2.fderiv, det_stripCoord_conj]
    exact hdet

variable {W : BordismB M (circles n)}

/-- The collar of one of the outgoing circles is, below the top, an oriented local diffeomorphism
of the strip. -/
theorem isStripDiffeoAt_collarPath (j : Fin n) {p : ℝ × ℝ} (hp : p.2 < 1) :
    IsStripDiffeoAt W.orientation (collarPath W j) p := by
  have hz : ((p.2 : ℂ) + p.1 * Complex.I).re < 1 := by simpa using hp
  have hA := isLocalDiffeomorphAt_halfLineMk_circleExp hz
  set A : ℂ → EuclideanHalfSpace 1 × Circle :=
    fun z => (halfLineMk (1 - z.re), Circle.exp z.im) with hAdef
  set z₀ : ℂ := (p.2 : ℂ) + p.1 * Complex.I
  have hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
      (W.outCollar ∘ circleCylinder j) (A z₀) :=
    IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier (isLocalDiffeomorph_circleCylinder j (A z₀))
      (W.isLocalDiffeomorph_outCollar _)
  refine ⟨IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier hA hc, ?_⟩
  have h0 : (BordismB.halfLine.prod (circles n).orientation).PreservesAt (-W.orientation)
      W.outCollar (circleCylinder j (A z₀)) := W.reverses_outCollar _
  have h1 : (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt (-W.orientation)
      (W.outCollar ∘ circleCylinder j) (A z₀) :=
    Orientation.PreservesAt.comp h0 (preserves_circleCylinder j (A z₀))
      ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_circleCylinder j _).mdifferentiableAt (by simp))
  have h2 := h1.neg
  rw [Orientation.neg_neg] at h2
  exact Orientation.PreservesAt.comp (M' := EuclideanHalfSpace 1 × Circle) h2
    (preservesAt_neg_halfLineMk_circleExp hz) (hc.mdifferentiableAt (by simp))
    (hA.mdifferentiableAt (by simp))

open Knot in
/-- **The level links near the top.**  For a level `t` close to `1` let `K` be a link whose
`j`-th component is the collar circle of the `j`-th outgoing circle at this level.  Every level
link at the height `t` of a slab map made from a slab chart of the height is, after a renumbering
of its components, isotopic to `K`. -/
theorem exists_equiv_isotopic_outCollar {f : W.carrier → ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : W.IsMorseEmbedding f Φ) :
    ∃ δ > 0, ∀ t ∈ Ioo (1 - δ) 1, ∀ (a b : ℝ) (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier)
      (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ), IsSlabChart W f a b g ψ → t ∈ Ioo a b →
      (∀ p, (F p).2 = g p) → (∀ p, g p = t → (F p).1 = Φ (ψ p)) →
      ∀ (m : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
        (γ : Fin m → ℝ → ℝ × ℝ), IsLevelLink F t L γ →
      ∀ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ j θ, K j θ = Φ (collarPath W j (θ, t))) →
      ∃ e : Fin n ≃ Fin m, (L.sublink e.toEmbedding).IsotopicB K := by
  obtain ⟨ε₀, hε₀, hcol⟩ := h.isMorseOn.outCollar
  obtain ⟨ε₁, hε₁, hsurj⟩ := h.isMorseOn.exists_outCollar_eq
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, ?_⟩
  intro t ht a b g ψ F hc htab hF2 hF1 m L γ hL K hK
  -- the height along the collar paths
  have hcolv : ∀ (j : Fin n) (q : ℝ × ℝ), q.2 ∈ Ioo (1 - ε₀) 1 → f (collarPath W j q) = q.2 := by
    intro j q hq
    have e : halfLineCoord (halfLineMk (1 - q.2)) = 1 - q.2 :=
      halfLineCoord_mk_of_nonneg (by linarith [hq.2])
    have h1 := hcol (circleCylinder j (halfLineMk (1 - q.2), Circle.exp q.1)) (by
      show halfLineCoord (halfLineMk (1 - q.2)) < ε₀
      rw [e]
      linarith [hq.1])
    refine h1.trans ?_
    show 1 - halfLineCoord (halfLineMk (1 - q.2)) = q.2
    rw [e]
    ring
  have htε : t ∈ Ioo (1 - ε₀) 1 := ⟨by linarith [ht.1, min_le_left ε₀ ε₁], ht.2⟩
  have hlev : ∀ x, f x = t → ∃ j θ, collarPath W j (θ, t) = x := by
    intro x hx
    obtain ⟨y, hy⟩ := hsurj x (by rw [hx]; linarith [ht.1, min_le_right ε₀ ε₁])
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (circleAngle y)
    refine ⟨circleIndex y, θ, ?_⟩
    show W.outCollar (halfLineMk (1 - t), circlePoint (circleIndex y) (Circle.exp θ)) = x
    rw [hθ, circlePoint_circleIndex, ← hx]
    exact hy
  have hinjΦ : ∀ x y, f x = t → f y = t → Φ x = Φ y → x = y := fun x y hx hy hxy =>
    h.injective (Prod.ext hxy (hx.trans hy.symm))
  -- the level link read in the bordism
  have hgγ : ∀ i s, g (γ i s) = t := fun i s => by rw [← hF2, hL.apply]
  have hfγ : ∀ i s, f (ψ (γ i s)) = t := fun i s => by
    rw [hc.apply_eq _ (by rw [hgγ i s]; exact htab), hgγ i s]
  have hΦγ : ∀ i s, Φ (ψ (γ i s)) = L i s := fun i s => by
    rw [← hF1 _ (hgγ i s), hL.apply]
  -- near its starting point a component is a circle of `K`, run forwards
  have hfwd : ∀ i, ∃ j θ, L i 0 = K j θ ∧
      ∃ c : ℝ, 0 < c ∧ deriv (L i) 0 = c • deriv (K j) θ := by
    intro i
    obtain ⟨j, θ, hx⟩ := hlev _ (hfγ i 0)
    obtain ⟨τ, hτ, hτp, hτe, hτd⟩ := exists_transition_strip
      (hc.isStripDiffeoAt (γ i 0) (by rw [hgγ i 0]; exact htab))
      (isStripDiffeoAt_collarPath (W := W) j (p := (θ, t)) ht.2) hx.symm
    have hgc : ContinuousAt g (γ i 0) := hc.isAnnulusHeight.contDiff.continuous.continuousAt
    have hheight : ∀ᶠ x in 𝓝 (γ i 0), (τ x).2 = (F x).2 := by
      have h1 : ∀ᶠ x in 𝓝 (γ i 0), g x ∈ Ioo a b :=
        hgc.eventually_mem (isOpen_Ioo.mem_nhds (by rw [hgγ i 0]; exact htab))
      have h2 : ∀ᶠ x in 𝓝 (γ i 0), (τ x).2 ∈ Ioo (1 - ε₀) 1 :=
        (hτ.continuousAt.snd).eventually_mem (isOpen_Ioo.mem_nhds (by rw [hτp]; exact htε))
      filter_upwards [hτe, h1, h2] with x hx1 hx2 hx3
      rw [hF2, ← hc.apply_eq x hx2, ← hx1, hcolv j _ hx3]
    have hγd : HasDerivAt (γ i) (deriv (γ i) 0) 0 :=
      ((hL.contDiff i).differentiable (by simp) 0).hasDerivAt
    have hτdiff : DifferentiableAt ℝ τ (γ i 0) := hτ.differentiableAt (by simp)
    obtain ⟨r, hr, hdir⟩ := hL.direction i 0
    have hH := hamiltonian_comp (g := fun q => (F q).2) (g' := Prod.snd) hτdiff
      differentiableAt_snd hheight
    have hH1 : hamiltonian (Prod.snd : ℝ × ℝ → ℝ) (τ (γ i 0)) = (1, 0) := by
      simp [hamiltonian, fderiv_snd]
    have hφ : HasDerivAt (fun s => (τ (γ i s)).1) (r * (fderiv ℝ τ (γ i 0)).det) 0 := by
      have h1 : HasDerivAt (fun s => τ (γ i s)) (fderiv ℝ τ (γ i 0) (deriv (γ i) 0)) 0 :=
        hτdiff.hasFDerivAt.comp_hasDerivAt 0 hγd
      have h2 : fderiv ℝ τ (γ i 0) (deriv (γ i) 0) =
          (r * (fderiv ℝ τ (γ i 0)).det) • ((1 : ℝ), (0 : ℝ)) := by
        rw [hdir, map_smul, hH, hH1, smul_smul]
      rw [h2] at h1
      exact ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt (0 : ℝ) h1).congr_deriv (by simp)
    have hLK : (fun s => L i s) =ᶠ[𝓝 0] fun s => K j (τ (γ i s)).1 := by
      filter_upwards [hγd.continuousAt.eventually hτe, hγd.continuousAt.eventually hheight]
        with s hs1 hs2
      rw [← hΦγ i s, ← hs1, hK, ← show (τ (γ i s)).2 = t by rw [hs2, hL.apply]]
    refine ⟨j, θ, ?_, r * (fderiv ℝ τ (γ i 0)).det, mul_pos hr hτd, ?_⟩
    · rw [← hΦγ i 0, ← hx, hK]
    · have hKd : HasDerivAt (K j) (deriv (K j) θ) (τ (γ i 0)).1 := by
        rw [hτp]
        exact ((K.contDiff j).differentiable (by simp) θ).hasDerivAt
      have h3 := (hKd.scomp 0 hφ).congr_of_eventuallyEq hLK
      exact h3.deriv
  choose σ θ₀ hval c₀ hc₀ hd₀ using hfwd
  -- each component runs inside one circle
  have hsub : ∀ i, range (L i) ⊆ range (K (σ i)) := by
    intro i
    have hmem : ∀ s, ∃ j, L i s ∈ range (K j) := fun s => by
      obtain ⟨j, θ, hx⟩ := hlev _ (hfγ i s)
      exact ⟨j, θ, by rw [hK, hx, hΦγ]⟩
    have huniq : ∀ j j' s, L i s ∈ range (K j) → L i s ∈ range (K j') → j = j' := by
      rintro j j' s ⟨θ, hθ⟩ ⟨θ', hθ'⟩
      exact (K.injective (hθ.trans hθ'.symm)).1
    choose J hJ using hmem
    have hJc : IsLocallyConstant J := by
      refine IsLocallyConstant.iff_isOpen_fiber.2 fun j => ?_
      have hfib : J ⁻¹' {j} = (⋃ j' ∈ ({j}ᶜ : Set (Fin n)), (fun s => L i s) ⁻¹' range (K j'))ᶜ := by
        ext s
        simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, exists_prop,
          not_exists, not_and]
        exact ⟨fun hs j' hj' hm => hj' ((huniq j' j s hm (hs ▸ hJ s))),
          fun hs => by_contra fun hne => hs (J s) hne (hJ s)⟩
      rw [hfib]
      exact ((Set.toFinite _).isClosed_biUnion fun j' _ =>
        ((K.isCompact_range_component j').isClosed.preimage
          (L.contDiff i).continuous)).isOpen_compl
    rintro _ ⟨s, rfl⟩
    have h0 : J 0 = σ i := huniq _ _ 0 (hJ 0) ⟨θ₀ i, (hval i).symm⟩
    have hs : J s = σ i := (hJc.apply_eq_of_preconnectedSpace s 0).trans h0
    exact hs ▸ hJ s
  have hrep : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧ ∀ s, L i s = K (σ i) (φ s) := fun i =>
    Link.exists_reparam_of_range_subset (K.contDiff _) (K.periodic _) (K.deriv_ne_zero _)
      (fun _ _ hh => (K.injective hh).2) (L.contDiff i) (L.periodic i) (L.deriv_ne_zero i)
      (fun _ _ hh => (L.injective hh).2) (hsub i)
      ⟨0, θ₀ i, hval i, c₀ i, hc₀ i, hd₀ i⟩
  choose φ hφ hpos hper hφL using hrep
  -- the numbering
  have hbij : Function.Bijective σ := by
    refine ⟨fun i i' hii' => ?_, fun j => ?_⟩
    · have hsurjφ : Function.Surjective (φ i) := by
        intro y
        obtain ⟨k, hk⟩ := exists_int_gt ((y - φ i 0) / (2 * Real.pi))
        obtain ⟨k', hk'⟩ := exists_int_lt ((y - φ i 0) / (2 * Real.pi))
        have hmul : ∀ l : ℤ, φ i (l * (2 * Real.pi)) = φ i 0 + l * (2 * Real.pi) := fun l => by
          have h' : Function.Periodic (fun y => φ i y - y) (2 * Real.pi) := fun y => by
            simp only [hper i y]
            ring
          have := h'.int_mul l 0
          simp only [zero_add, sub_zero] at this
          linarith
        have hpi := Real.two_pi_pos
        rw [lt_div_iff₀ hpi] at hk'
        rw [div_lt_iff₀ hpi] at hk
        exact intermediate_value_univ (k' * (2 * Real.pi)) (k * (2 * Real.pi)) (hφ i).continuous
          ⟨by rw [hmul]; linarith, by rw [hmul]; linarith⟩
      obtain ⟨θ, hθ⟩ := hsub i' ⟨0, rfl⟩
      obtain ⟨s, rfl⟩ := hsurjφ θ
      rw [← hii', ← hφL i s] at hθ
      exact (L.injective hθ).1
    · obtain ⟨p, hp, hpx⟩ := hc.surj (collarPath W j (0, t))
        (by rw [hcolv j _ htε]; exact htab)
      have hgp : g p = t := by rw [← hc.apply_eq p hp, hpx, hcolv j _ htε]
      obtain ⟨i, s, k, rfl⟩ := hL.surj p (by rw [hF2, hgp])
      refine ⟨i, (K.injective (t := 0) (s := φ i s) ?_).1⟩
      rw [← hφL i s, hK, ← hpx, hc.apply_add_deck, hΦγ]
  refine ⟨(Equiv.ofBijective σ hbij).symm, ?_⟩
  refine (Link.isotopic_of_reparam (fun j => φ ((Equiv.ofBijective σ hbij).symm j)) (fun _ => hφ _)
    (fun _ => hpos _) (fun _ => hper _) fun j s => ?_).symm
  show L ((Equiv.ofBijective σ hbij).symm j) s = _
  rw [hφL]
  congr 2
  exact (Equiv.ofBijective σ hbij).apply_symm_apply j

end TopologicalFour.Lasagna
