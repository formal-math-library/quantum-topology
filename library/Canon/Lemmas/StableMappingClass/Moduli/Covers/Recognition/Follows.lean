/-
Curves that follow the discs of a branched cover.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarFunctions
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Discs
import Canon.Lemmas.StableMappingClass.Moduli.Necks.FiniteCover

/-!
# Curves following the discs of a cover

A curve `D` with a function `G` follows a cover `f` on `C`, with discs cut at a small radius `η`,
when outside the small discs at branches and marks it is an image of `C`, leaving out necks and
caps, `G` is close to the central values on their rims and on the small critical discs, and off
all small discs a map `Φ` near the given one pulls `G` back to `f`.  On the pieces between the
rims `G` is then close to the value at the centre, and the region over a disc, the piece with its
collars, has its frontier over the big circle.

## Main definitions

* `StableMappingClass.Moduli.CoverDiscs.nearDiscs`, `StableMappingClass.Moduli.CoverDiscs.outside`.
* `StableMappingClass.Moduli.CoverDiscs.Follows`, `StableMappingClass.Moduli.CoverDiscs.IsPiece`.
* `StableMappingClass.Moduli.CoverDiscs.region`: a piece with its collars.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.IsPiece.norm_sub_le`
* `StableMappingClass.Moduli.CoverDiscs.IsPiece.frontier_region_subset`
* `StableMappingClass.Moduli.CoverDiscs.IsPiece.mem_region_cases`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- If two closed sets cover the space, the frontier of either lies in their intersection. -/
theorem frontier_subset_inter_of_union_eq_univ {Z : Type*} [TopologicalSpace Z] {N M : Set Z}
    (hN : IsClosed N) (hM : IsClosed M) (h : N ∪ M = univ) : frontier N ⊆ N ∩ M := fun _ hy =>
  ⟨hN.frontier_subset hy, by_contra fun hyM => hy.2 (interior_maximal
    (fun v (hv : v ∉ M) => (h.symm.subset (mem_univ v)).resolve_right hv) hM.isOpen_compl hyM)⟩

/-- A closed ring is preconnected. -/
theorem isPreconnected_closedRing {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsPreconnected (closedBall (0 : ℂ) b \ ball 0 a) := by
  have himg : closedBall (0 : ℂ) b \ ball 0 a =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Icc a b ×ˢ univ) := by
    ext z
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, mem_image,
      Set.mem_prod, mem_Icc, mem_univ, and_true, Prod.exists]
    refine ⟨fun hz => ⟨‖z‖, z.arg, ⟨hz.2, hz.1⟩, by simp⟩, ?_⟩
    rintro ⟨t, θ, ⟨ht, ht'⟩, rfl⟩
    simp [abs_of_pos (ha.trans_le ht), ht, ht']
  rw [himg]
  exact (isPreconnected_Icc.prod isPreconnected_univ).image _ (Continuous.continuousOn
    (by fun_prop))

/-- A holomorphic function constant near one point of a preconnected set is constant near all. -/
theorem eventually_eq_of_isPreconnected {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {G : Y → ℂ} {Ω N : Set Y} (hΩ : IsOpen Ω)
    (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G Ω) (hNΩ : N ⊆ Ω) (hN : IsPreconnected N) {v : ℂ} {y : Y}
    (hy : y ∈ N) (hv : ∀ᶠ z in 𝓝 y, G z = v) {y' : Y} (hy' : y' ∈ N) :
    ∀ᶠ z in 𝓝 y', G z = v := by
  set A := {z | ∀ᶠ w in 𝓝 z, G w = v}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun z hz => hz.eventually_nhds
  refine hN.subset_of_closure_inter_subset hA ⟨y, hy, hv⟩ (fun z hz => ?_) hy'
  obtain ⟨hzA, hzN⟩ := hz
  have hval : G z = v := by
    by_contra hne
    obtain ⟨w, hw, hwA⟩ := mem_closure_iff_nhds.1 hzA _
      ((hG.continuousOn.continuousAt (hΩ.mem_nhds (hNΩ hzN))).preimage_mem_nhds
        (isOpen_ne.mem_nhds hne))
    exact hw hwA.self_of_nhds
  by_contra hzA'
  obtain ⟨k, V, ζ, hk, hV, hzV, -, -, hinj, hζ0, hF⟩ := Necks.exists_power hΩ hG (hNΩ hzN)
    fun h => hzA' (h.mono fun w hw => hw.trans hval)
  obtain ⟨w, hw, hwA⟩ := mem_closure_iff_nhds.1 hzA V (hV.mem_nhds hzV)
  have hwv : G w = v := hwA.self_of_nhds
  rw [hF w hw, hval, add_eq_left] at hwv
  exact hzA' (hinj hw hzV ((eq_zero_of_pow_eq_zero hwv).trans hζ0.symm) ▸ hwA)

/-- A holomorphic function on a preconnected compact set meeting its frontier is bounded there by
a bound on the frontier, if the frontier is not empty. -/
theorem norm_le_of_isPreconnected {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {G : Y → ℂ} {Ω M : Set Y} (hΩ : IsOpen Ω)
    (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G Ω) (hM : IsCompact M) (hMc : IsPreconnected M)
    (hMΩ : M ⊆ Ω) (hfr : (frontier M).Nonempty) {B : ℝ} (hB : ∀ y ∈ frontier M, ‖G y‖ ≤ B) :
    ∀ y ∈ M, ‖G y‖ ≤ B := fun y₀ hy₀ => not_lt.1 fun hlt => by
  have hc := (hG.continuousOn.mono hMΩ).norm
  obtain ⟨a, ha, hmax⟩ := hM.exists_isMaxOn ⟨y₀, hy₀⟩ hc
  have hBa : B < ‖G a‖ := hlt.trans_le (hmax hy₀)
  have hint : ∀ y ∈ M, ‖G y‖ = ‖G a‖ → y ∈ interior M := fun y hy he => by
    by_contra h
    exact (hB y ⟨subset_closure hy, h⟩).not_gt (he ▸ hBa)
  set A := {y | ∀ᶠ z in 𝓝 y, z ∈ M ∧ ‖G z‖ = ‖G a‖}
  have hmem : ∀ y ∈ M, ‖G y‖ = ‖G a‖ → y ∈ A := fun y hy he => by
    have hi : ∀ᶠ z in 𝓝 y, z ∈ interior M := isOpen_interior.mem_nhds (hint y hy he)
    have h := Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax (I := 𝓘(ℂ))
      (hi.mono fun z hz => hG.mdifferentiableAt (hΩ.mem_nhds (hMΩ (interior_subset hz))))
      (hi.mono fun z hz => (hmax (interior_subset hz)).trans_eq he.symm)
    filter_upwards [hi, h] with z hz hz'
    exact ⟨interior_subset hz, hz'.trans he⟩
  obtain ⟨b, hb⟩ := hfr
  have hbA := hMc.subset_of_closure_inter_subset (u := A)
    (isOpen_iff_mem_nhds.2 fun y hy => hy.eventually_nhds) ⟨a, ha, hmem a ha rfl⟩
    (fun y hy => by
      refine hmem y hy.2 ?_
      by_contra hne
      obtain ⟨w, hw, hwA⟩ := mem_closure_iff_nhds.1 hy.1 _
        (((hG.continuousOn.continuousAt (hΩ.mem_nhds (hMΩ hy.2))).norm).preimage_mem_nhds
          (isOpen_ne.mem_nhds hne))
      exact hw hwA.self_of_nhds.2) (hM.isClosed.frontier_subset hb)
  exact hb.2 (mem_interior_iff_mem_nhds.2 (hbA.mono fun _ hz => hz.1))

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- Pairs of points whose coordinates are within `η` in every disc which either is deep in. -/
def nearDiscs (R η : ℝ) : Set (C.carrier × C.carrier) :=
  {x | ∀ s, x.1 ∈ F.disc s ((2 + R) / 2) ∨ x.2 ∈ F.disc s ((2 + R) / 2) →
    x.1 ∈ F.openDisc s R ∧ x.2 ∈ F.openDisc s R ∧ ‖F.coord s x.1 - F.coord s x.2‖ < η}

/-- What is left of `C` outside all open discs of radius `η`. -/
def outside (η : ℝ) : Set C.carrier :=
  {x | ∀ s, x ∉ F.openDisc s η}

variable {F} {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ} {R η : ℝ}

/-- Nearness in the discs is open. -/
theorem isOpen_nearDiscs (hR : F.HasNormalForms f P r R) : IsOpen (F.nearDiscs R η) := by
  have h2 := hR.two_lt
  refine isClosed_compl_iff.1 ?_
  have he : (F.nearDiscs R η)ᶜ = ⋃ s,
      (F.disc s ((2 + R) / 2) ×ˢ univ ∪ univ ×ˢ F.disc s ((2 + R) / 2)) \
        ((F.openDisc s R ×ˢ F.openDisc s R) ∩
          (fun x => F.coord s x.1 - F.coord s x.2) ⁻¹' ball 0 η) := by
    ext x
    simp only [nearDiscs, mem_compl_iff, mem_ofPred_eq, not_forall, exists_prop, mem_iUnion,
      Set.mem_sdiff, mem_union, Set.mem_prod, mem_univ, and_true, true_and, mem_inter_iff,
      mem_preimage, mem_ball_zero_iff]
    exact exists_congr fun s => by tauto
  rw [he]
  refine isClosed_iUnion_of_finite fun s => IsClosed.sdiff ?_ ?_
  · have hc := (hR.isCompact_disc s (t := (2 + R) / 2) (by linarith)).isClosed
    exact (hc.prod isClosed_univ).union (isClosed_univ.prod hc)
  · have hsrc : F.openDisc s R ⊆ (F.coord s).source := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hR.coord_symm (mem_ball_zero_iff.1 hz).le).1
    exact ((((F.coord s).continuousOn.mono hsrc).comp continuousOn_fst fun x hx => hx.1).sub
        (((F.coord s).continuousOn.mono hsrc).comp continuousOn_snd fun x hx => hx.2))
      |>.isOpen_inter_preimage ((hR.isOpen_openDisc s le_rfl).prod (hR.isOpen_openDisc s le_rfl))
        isOpen_ball

/-- Nearness in the discs contains the diagonal. -/
theorem mem_nearDiscs_self (hR : F.HasNormalForms f P r R) (hη : 0 < η) (x : C.carrier) :
    (x, x) ∈ F.nearDiscs R η := fun s hs => by
  obtain ⟨z, hz, rfl⟩ : x ∈ F.disc s ((2 + R) / 2) := hs.elim id id
  have hz' : z ∈ ball (0 : ℂ) R :=
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by linarith [hR.two_lt]))
  exact ⟨mem_image_of_mem _ hz', mem_image_of_mem _ hz', by simpa using hη⟩

variable (F) in
/-- The curve `D`, with the function `G` with poles `q`, follows the cover by the discs of radius
`R`, cut at the radius `η`, by the map `h` and the lift `Φ` on `U`, with necks and caps as given. -/
structure Follows (f : C.carrier → ℂ) (P : Finset C.carrier) (r : ℂ) (R η : ℝ)
    (D : StableNodalCurve g n) (h : C.carrier → D.carrier) (G : D.carrier → ℂ) (q : P → D.carrier)
    (neck : Fin C.nodes → Set D.carrier) (cap : Fin n → Set D.carrier) (U : Set C.carrier)
    (Φ : C.carrier → D.carrier) : Prop where
  forms : F.HasNormalForms f P r R
  scale_ne_zero : r ≠ 0
  node_eq : ∀ k, f (C.node k).1 = f (C.node k).2
  pos : 0 < η
  small : η < 1 / 32
  small_gap : η < R - 2
  continuousOn : ContinuousOn h (Moduli.core F.siteCoord (η / 8))
  injOn_core : InjOn h (Moduli.core F.siteCoord (η / 8))
  free : Disjoint (h '' Moduli.core F.siteCoord η) (D.branchSet ∪ range D.mark)
  isNeck : ∀ k, IsNeck D (h '' rim (F.siteCoord (.inl (k, false))) η)
    (h '' rim (F.siteCoord (.inl (k, true))) η) (neck k)
  neck_inter : ∀ k, neck k ∩ h '' Moduli.core F.siteCoord η =
    h '' rim (F.siteCoord (.inl (k, false))) η ∪ h '' rim (F.siteCoord (.inl (k, true))) η
  isCap : ∀ i, IsMarkedDisc D (h '' rim (F.siteCoord (.inr i)) η) (D.mark i) (cap i)
  cap_inter : ∀ i, cap i ∩ h '' Moduli.core F.siteCoord η = h '' rim (F.siteCoord (.inr i)) η
  disjoint : Pairwise (Disjoint on Sum.elim neck cap)
  cover : h '' Moduli.core F.siteCoord η ∪ (⋃ k, neck k) ∪ (⋃ i, cap i) = univ
  isOpen : IsOpen U
  subset : F.outside η ⊆ U
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ U
  injOn : InjOn Φ U
  apply_eq : ∀ x ∈ U, G (Φ x) = f x
  near : ∀ x ∈ U, ∃ x' ∈ Moduli.core F.siteCoord (η / 8),
    (x, x') ∈ F.nearDiscs R (η / 4) ∧ h x' = Φ x
  onto : h '' F.outside η ⊆ Φ '' U
  crit_close : ∀ j (z : ℂ), ‖z‖ ≤ η → ‖G (h ((F.coord (.inl (.inl j))).symm z)) -
    f (F.center (.inl (.inl j)))‖ < 2 * ‖r‖ ^ 2 * η ^ 2
  site_close : ∀ s (z : ℂ), ‖z‖ = η →
    ‖G (h ((F.siteCoord s).symm z)) - f (F.siteCentre s)‖ < 2 * ‖r‖ * η
  pole : ∀ j, ∃ x ∈ Moduli.core F.siteCoord η, (∀ s, x ∉ F.disc s R) ∧ h x = q j
  polar : G ∈ polarFunctions D.node q

/-- At a branch or a mark the normal form is linear. -/
theorem normalForm_site (r : ℂ) (s : (Fin C.nodes × Bool) ⊕ Fin n) (z : ℂ) :
    F.normalForm r (Sum.map Sum.inr id s) z = r * z := by
  rcases s with p | i <;> rfl

namespace Follows

variable {D : StableNodalCurve g n} {h : C.carrier → D.carrier} {G : D.carrier → ℂ}
  {q : P → D.carrier} {neck : Fin C.nodes → Set D.carrier} {cap : Fin n → Set D.carrier}
  {U : Set C.carrier} {Φ : C.carrier → D.carrier}
  (hF : F.Follows f P r R η D h G q neck cap U Φ)
include hF

/-- The middle radius is between `2` and `R`. -/
theorem radii : (2 : ℝ) + η / 2 < (2 + R) / 2 ∧ (2 + R) / 2 < R ∧ η < 2 := by
  have := hF.small
  have := hF.small_gap
  have := hF.forms.two_lt
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- A point of a disc is in the core of radius `t` when it is not deep in the disc of a site. -/
theorem symm_mem_core {s : Cut F.crit C.nodes ⊕ Fin n} {z : ℂ} {t : ℝ} (hz : ‖z‖ ≤ R)
    (ht : t ≤ η) (h' : ∀ s', Sum.map Sum.inr id s' = s → t ≤ ‖z‖) :
    (F.coord s).symm z ∈ Moduli.core F.siteCoord t := fun s' =>
  (hF.forms.symm_notMem_openDisc_iff hz (by linarith [hF.radii.2.1, hF.radii.1])).2
    fun he => h' s' he.symm

/-- A point of a disc off the small disc is outside all small discs. -/
theorem symm_mem_outside {s : Cut F.crit C.nodes ⊕ Fin n} {z : ℂ} (hz : ‖z‖ ≤ R)
    (h' : η ≤ ‖z‖) : (F.coord s).symm z ∈ F.outside η := fun _ =>
  (hF.forms.symm_notMem_openDisc_iff hz (by linarith [hF.radii.2.1, hF.radii.1])).2 fun _ => h'

/-- Off the small disc the curve is reached by `Φ` from a nearby coordinate. -/
theorem exists_lift_eq {s : Cut F.crit C.nodes ⊕ Fin n} {z : ℂ} (hz : ‖z‖ ≤ (2 + R) / 2)
    (hz' : η ≤ ‖z‖) : ∃ u : ℂ, ‖u‖ < R ∧ ‖u - z‖ < η / 4 ∧ (F.coord s).symm u ∈ U ∧
      Φ ((F.coord s).symm u) = h ((F.coord s).symm z) := by
  obtain ⟨hR1, hR2, -⟩ := hF.radii
  obtain ⟨x, hx, hxy⟩ := hF.onto (mem_image_of_mem h (hF.symm_mem_outside (s := s)
    (hz.trans hR2.le) hz'))
  obtain ⟨x', hx'c, hnear, hx'⟩ := hF.near x hx
  have hzc : (F.coord s).symm z ∈ Moduli.core F.siteCoord (η / 8) :=
    hF.symm_mem_core (hz.trans hR2.le) (by linarith [hF.pos]) fun _ _ => by linarith [hF.pos]
  obtain rfl := hF.injOn_core hx'c hzc (hx'.trans hxy)
  obtain ⟨⟨u, hu, rfl⟩, -, hd⟩ := hnear s (Or.inr ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩)
  rw [mem_ball_zero_iff] at hu
  rw [(hF.forms.coord_symm hu.le).2, (hF.forms.coord_symm (hz.trans hR2.le)).2] at hd
  exact ⟨u, hu, hd, hx, hxy⟩

/-- `Φ` of a point of the ring is the image of a nearby coordinate. -/
theorem exists_apply_eq {s : Cut F.crit C.nodes ⊕ Fin n} {z : ℂ} (hz : ‖z‖ ≤ 2)
    (hz' : 2 * η ≤ ‖z‖) : ∃ v : ℂ, η < ‖v‖ ∧ ‖v‖ < (2 + R) / 2 ∧ ‖v - z‖ < η / 4 ∧
      Φ ((F.coord s).symm z) = h ((F.coord s).symm v) := by
  obtain ⟨hR1, hR2, -⟩ := hF.radii
  have hzR : ‖z‖ ≤ R := by linarith [hF.forms.two_lt]
  obtain ⟨x', -, hnear, hx'⟩ := hF.near _ (hF.subset (hF.symm_mem_outside (s := s) hzR
    (by linarith [hF.pos])))
  obtain ⟨-, ⟨v, hv, rfl⟩, hd⟩ := hnear s (Or.inl ⟨z, mem_closedBall_zero_iff.2
    (by linarith [hF.pos]), rfl⟩)
  rw [mem_ball_zero_iff] at hv
  rw [(hF.forms.coord_symm hv.le).2, (hF.forms.coord_symm hzR).2, norm_sub_rev] at hd
  have h1 := norm_sub_norm_le z v
  rw [norm_sub_rev] at h1
  exact ⟨v, by linarith [hF.pos], by linarith [norm_sub_norm_le v z, hF.pos], hd, hx'.symm⟩

/-- The value of `G` over a point of a disc is the normal form. -/
theorem apply_symm {s : Cut F.crit C.nodes ⊕ Fin n} {z : ℂ} (hz : ‖z‖ ≤ R)
    (hzU : (F.coord s).symm z ∈ U) :
    G (Φ ((F.coord s).symm z)) = f (F.center s) + F.normalForm r s z :=
  (hF.apply_eq _ hzU).trans (hF.forms.apply_symm s z (mem_closedBall_zero_iff.2 hz))

omit hF in
/-- The set where `G` is holomorphic. -/
theorem isOpen_compl_range : IsOpen (range q)ᶜ :=
  (finite_range q).isClosed.isOpen_compl

/-- The core of radius `η` is compact. -/
theorem isCompact_core : IsCompact (Moduli.core F.siteCoord η) := by
  have := C.compactSpace
  have he : Moduli.core F.siteCoord η = ⋂ s, (F.openDisc (Sum.map Sum.inr id s) η)ᶜ := by
    ext x
    simp [Moduli.core, siteCoord, openDisc]
  rw [he]
  exact (isClosed_iInter fun s => (hF.forms.isOpen_openDisc _
    (by linarith [hF.radii.1, hF.radii.2.1])).isClosed_compl).isCompact

/-- A point of a disc in the core is not a pole. -/
theorem notMem_range {s : Cut F.crit C.nodes ⊕ Fin n} {z : ℂ} (hz : ‖z‖ ≤ R)
    (hc : (F.coord s).symm z ∈ Moduli.core F.siteCoord η) :
    h ((F.coord s).symm z) ∉ range q := by
  rintro ⟨j, hj⟩
  obtain ⟨x, hx, hxs, hxq⟩ := hF.pole j
  have hmono := core_antitone (z := F.siteCoord) (show η / 8 ≤ η by linarith [hF.pos])
  obtain rfl := hF.injOn_core (hmono hx) (hmono hc) (hxq.trans hj)
  exact hxs s ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩

end Follows

variable (F) in
/-- The set `M` is the connected piece of `D` between the rims of the sites `σ`, `O` the other
pieces. -/
structure IsPiece (f : C.carrier → ℂ) (η : ℝ) (D : StableNodalCurve g n)
    (h : C.carrier → D.carrier) (σ : Set ((Fin C.nodes × Bool) ⊕ Fin n)) (a : ℂ)
    (M O : Set D.carrier) : Prop where
  nonempty : σ.Nonempty
  centre_eq : ∀ s ∈ σ, f (F.siteCentre s) = a
  isCompact : IsCompact M
  isPreconnected : IsPreconnected M
  rim_subset : ∀ s ∈ σ, h '' rim (F.siteCoord s) η ⊆ M
  inter_core : M ∩ h '' Moduli.core F.siteCoord η ⊆ ⋃ s ∈ σ, h '' rim (F.siteCoord s) η
  isClosed_other : IsClosed O
  disjoint_other : Disjoint M O
  other_inter : O ∩ h '' Moduli.core F.siteCoord η ⊆ ⋃ s ∈ σᶜ, h '' rim (F.siteCoord s) η
  cover : h '' Moduli.core F.siteCoord η ∪ M ∪ O = univ

variable (F) in
/-- A piece with the collars of its sites up to the middle radius. -/
def region (R η : ℝ) {D : StableNodalCurve g n} (h : C.carrier → D.carrier)
    (σ : Set ((Fin C.nodes × Bool) ⊕ Fin n)) (M : Set D.carrier) : Set D.carrier :=
  M ∪ ⋃ s ∈ σ, h '' ((F.siteCoord s).symm '' (closedBall 0 ((2 + R) / 2) \ ball 0 η))

namespace IsPiece

variable {D : StableNodalCurve g n} {h : C.carrier → D.carrier} {G : D.carrier → ℂ}
  {q : P → D.carrier} {neck : Fin C.nodes → Set D.carrier} {cap : Fin n → Set D.carrier}
  {U : Set C.carrier} {Φ : C.carrier → D.carrier} {σ : Set ((Fin C.nodes × Bool) ⊕ Fin n)}
  {a : ℂ} {M O : Set D.carrier}
  (hF : F.Follows f P r R η D h G q neck cap U Φ) (hM : F.IsPiece f η D h σ a M O)
include hF hM

omit hM in
/-- The points of a collar are in the core. -/
theorem collar_subset_core (s : (Fin C.nodes × Bool) ⊕ Fin n) :
    (F.siteCoord s).symm '' (closedBall 0 ((2 + R) / 2) \ ball 0 η) ⊆
      Moduli.core F.siteCoord η := by
  rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_ball_zero_iff, not_lt] at hz'
  exact hF.symm_mem_core (hz.trans hF.radii.2.1.le) le_rfl fun _ _ => hz'

/-- The piece has no pole. -/
theorem piece_disjoint_range : Disjoint M (range q) := by
  rw [Set.disjoint_left]
  rintro y hy ⟨j, rfl⟩
  obtain ⟨x, hx, hxs, hxq⟩ := hF.pole j
  obtain ⟨s, -, x', ⟨v, hv, rfl⟩, hx'⟩ := mem_iUnion₂.1 (hM.inter_core ⟨hy, x, hx, hxq⟩)
  rw [mem_sphere_zero_iff_norm] at hv
  have hvR : ‖v‖ ≤ R := by linarith [hF.radii.1, hF.radii.2.1]
  exact hF.notMem_range hvR (hF.symm_mem_core hvR le_rfl fun _ _ => hv.ge) ⟨j, hx'.symm⟩

/-- The frontier of the piece lies in its rims. -/
theorem frontier_subset : frontier M ⊆ ⋃ s ∈ σ, h '' rim (F.siteCoord s) η := by
  have hcore : IsClosed (h '' Moduli.core F.siteCoord η) :=
    (hF.isCompact_core.image_of_continuousOn
      (hF.continuousOn.mono (core_antitone (by linarith [hF.pos])))).isClosed
  refine (frontier_subset_inter_of_union_eq_univ hM.isCompact.isClosed
    (hcore.union hM.isClosed_other) ?_).trans ?_
  · rw [← union_assoc, union_comm M, hM.cover]
  · rintro y ⟨hy, hy' | hy'⟩
    · exact hM.inter_core ⟨hy, hy'⟩
    · exact absurd hy' (Set.disjoint_left.1 hM.disjoint_other hy)

/-- The frontier of the piece is not empty. -/
theorem frontier_nonempty : (frontier M).Nonempty := by
  obtain ⟨s, hs⟩ := hM.nonempty
  by_contra hne
  have hopen : IsOpen M := by
    rw [not_nonempty_iff_eq_empty, hM.isCompact.isClosed.frontier_eq, sdiff_eq_empty] at hne
    exact interior_eq_iff_isOpen.1 (interior_subset.antisymm hne)
  have hη := hF.pos
  have hηR : η ≤ (2 + R) / 2 := by linarith [hF.radii.1, hF.radii.2.2]
  have hT := (isPreconnected_closedRing hη ((2 + R) / 2)).image _
    ((hF.continuousOn.comp ((F.siteCoord s).continuousOn_symm.mono
      (sdiff_subset.trans ((closedBall_subset_closedBall hF.radii.2.1.le).trans
        (hF.forms.subset_target _)))) fun z hz =>
      core_antitone (by linarith) (collar_subset_core hF s (mem_image_of_mem _ hz))))
  have hmem : ((η : ℂ)) ∈ closedBall (0 : ℂ) ((2 + R) / 2) \ ball 0 η := by
    simp [abs_of_pos hη, hηR]
  have hsub := hT.subset_isClopen ⟨hM.isCompact.isClosed, hopen⟩
    ⟨_, mem_image_of_mem _ hmem, hM.rim_subset s hs ⟨_, ⟨(η : ℂ), by simp [abs_of_pos hη], rfl⟩,
      rfl⟩⟩
  have h2 : ((2 : ℂ)) ∈ closedBall (0 : ℂ) ((2 + R) / 2) \ ball 0 η := by
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, Complex.norm_ofNat,
      not_lt]
    constructor <;> linarith [hF.radii.1, hF.radii.2.2]
  obtain ⟨s', -, x', ⟨v, hv, rfl⟩, hx'⟩ := mem_iUnion₂.1 (hM.inter_core
    ⟨hsub (mem_image_of_mem _ h2), mem_image_of_mem h (collar_subset_core hF s
      (mem_image_of_mem _ h2))⟩)
  rw [mem_sphere_zero_iff_norm] at hv
  have hvR : ‖v‖ ≤ R := by linarith [hF.radii.1, hF.radii.2.1]
  have hmono := core_antitone (z := F.siteCoord) (show η / 8 ≤ η by linarith)
  obtain ⟨-, rfl⟩ := hF.forms.eq_of_symm_eq hvR (z' := (2 : ℂ))
    (by rw [Complex.norm_ofNat]; exact hF.forms.two_lt.le)
    (hF.injOn_core (hmono (hF.symm_mem_core hvR le_rfl fun _ _ => hv.ge))
      (hmono (collar_subset_core hF s (mem_image_of_mem _ h2))) hx')
  rw [Complex.norm_ofNat] at hv
  linarith [hF.radii.2.2]

/-- On the piece `G` is close to the value at the centres. -/
theorem norm_sub_le {y : D.carrier} (hy : y ∈ M) : ‖G y - a‖ ≤ 2 * ‖r‖ * η := by
  refine norm_le_of_isPreconnected (G := fun y => G y - a) Follows.isOpen_compl_range ?_
    hM.isCompact hM.isPreconnected (disjoint_left.1 (hM.piece_disjoint_range hF))
    (hM.frontier_nonempty hF)
    (fun y hy => ?_) y hy
  · exact hF.polar.1.sub mdifferentiableOn_const
  · obtain ⟨s, hs, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion₂.1 (hM.frontier_subset hF hy)
    rw [← hM.centre_eq s hs]
    exact (hF.site_close s z (mem_sphere_zero_iff_norm.1 hz)).le

/-- The region is compact. -/
theorem isCompact_region : IsCompact (F.region R η h σ M) :=
  hM.isCompact.union ((Set.toFinite σ).isCompact_biUnion fun s _ =>
    (((isCompact_closedBall (0 : ℂ) _).diff isOpen_ball).image_of_continuousOn
      ((F.siteCoord s).continuousOn_symm.mono (sdiff_subset.trans
        ((closedBall_subset_closedBall hF.radii.2.1.le).trans (hF.forms.subset_target _))))
      ).image_of_continuousOn (hF.continuousOn.mono ((collar_subset_core hF s).trans
        (core_antitone (by linarith [hF.pos])))))

/-- The region is preconnected. -/
theorem isPreconnected_region : IsPreconnected (F.region R η h σ M) := by
  have hη := hF.pos
  have hmem : ((η : ℂ)) ∈ closedBall (0 : ℂ) ((2 + R) / 2) \ ball 0 η := by
    simp [abs_of_pos hη]
    linarith [hF.radii.1, hF.radii.2.2]
  obtain ⟨s₀, hs₀⟩ := hM.nonempty
  have hpt : ∀ s ∈ σ, h ((F.siteCoord s).symm η) ∈ M := fun s hs =>
    hM.rim_subset s hs ⟨_, ⟨(η : ℂ), by simp [abs_of_pos hη], rfl⟩, rfl⟩
  refine isPreconnected_of_forall (h ((F.siteCoord s₀).symm η)) ?_
  rintro y (hy | hy)
  · exact ⟨M, subset_union_left, hpt s₀ hs₀, hy, hM.isPreconnected⟩
  · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    refine ⟨M ∪ h '' ((F.siteCoord s).symm '' (closedBall 0 ((2 + R) / 2) \ ball 0 η)),
      union_subset_union_right _ (subset_biUnion_of_mem
        (u := fun s => h '' ((F.siteCoord s).symm '' (closedBall 0 ((2 + R) / 2) \ ball 0 η))) hs),
      Or.inl (hpt s₀ hs₀), Or.inr hys, IsPreconnected.union (h ((F.siteCoord s).symm η))
        (hpt s hs) (mem_image_of_mem _ (mem_image_of_mem _ hmem)) hM.isPreconnected ?_⟩
    exact ((isPreconnected_closedRing hη _).image _ ((F.siteCoord s).continuousOn_symm.mono
      (sdiff_subset.trans ((closedBall_subset_closedBall hF.radii.2.1.le).trans
        (hF.forms.subset_target _))))).image _ (hF.continuousOn.mono
          ((collar_subset_core hF s).trans (core_antitone (by linarith))))

/-- The region has no pole. -/
theorem region_disjoint_range : Disjoint (F.region R η h σ M) (range q) := by
  refine disjoint_union_left.2 ⟨hM.piece_disjoint_range hF, disjoint_iUnion₂_left.2 fun s _ => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact hF.notMem_range ((mem_closedBall_zero_iff.1 hz.1).trans hF.radii.2.1.le)
    (collar_subset_core hF s (mem_image_of_mem _ hz))

/-- Over the middle radius the value of `G` is far from the centre's. -/
theorem lt_norm_sub_of_sphere {s : (Fin C.nodes × Bool) ⊕ Fin n} (hs : s ∈ σ) {z : ℂ}
    (hz : ‖z‖ = (2 + R) / 2) : 2 * ‖r‖ < ‖G (h ((F.siteCoord s).symm z)) - a‖ := by
  obtain ⟨hR1, hR2, hη2⟩ := hF.radii
  obtain ⟨u, hu, hd, huU, hΦ⟩ := hF.exists_lift_eq (s := Sum.map Sum.inr id s) hz.le
    (hz ▸ by linarith [hF.pos])
  change 2 * ‖r‖ < ‖G (h ((F.coord (Sum.map Sum.inr id s)).symm z)) - a‖
  rw [← hΦ, hF.apply_symm hu.le huU, normalForm_site,
    show f (F.center (Sum.map Sum.inr id s)) = a from hM.centre_eq s hs, add_sub_cancel_left,
    norm_mul, mul_comm]
  have := norm_sub_norm_le z u
  rw [norm_sub_rev] at this
  exact mul_lt_mul_of_pos_left (by linarith [hF.pos]) (norm_pos_iff.2 hF.scale_ne_zero)

/-- The frontier of the region has values outside the disc of radius `2‖r‖`. -/
theorem frontier_region_subset :
    ∀ y ∈ frontier (F.region R η h σ M), G y ∉ closedBall a (2 * ‖r‖) := by
  classical
  obtain ⟨hR1, hR2, hη2⟩ := hF.radii
  have hη := hF.pos
  set B : Set C.carrier := Moduli.core F.siteCoord η ∩
    ⋂ s ∈ σ, (F.openDisc (Sum.map Sum.inr id s) ((2 + R) / 2))ᶜ
  have hB : IsCompact B := hF.isCompact_core.inter_right (isClosed_biInter fun s _ =>
    (hF.forms.isOpen_openDisc _ hR2.le).isClosed_compl)
  have hmono := core_antitone (z := F.siteCoord) (show η / 8 ≤ η by linarith)
  have hBc : IsClosed (h '' B ∪ O) := ((hB.image_of_continuousOn
    (hF.continuousOn.mono (inter_subset_left.trans hmono))).isClosed).union hM.isClosed_other
  intro y hy
  obtain ⟨hyN, hyO⟩ := frontier_subset_inter_of_union_eq_univ
    (hM.isCompact_region hF).isClosed hBc (eq_univ_of_forall fun y => by
      rcases hM.cover.symm.subset (mem_univ y) with (⟨x, hx, rfl⟩ | hy) | hy
      · by_cases hxB : x ∈ B
        · exact Or.inr (Or.inl (mem_image_of_mem h hxB))
        · simp only [B, mem_inter_iff, hx, true_and, mem_iInter, mem_compl_iff, not_forall,
            not_not] at hxB
          obtain ⟨s, hs, z, hz, rfl⟩ := hxB
          refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨s, hs, _, ⟨z, ⟨ball_subset_closedBall hz,
            fun hz' => hx s (mem_image_of_mem _ hz')⟩, rfl⟩, rfl⟩))
      · exact Or.inl (Or.inl hy)
      · exact Or.inr (Or.inr hy)) hy
  -- a rim point is deep in its disc
  have hrim : ∀ s' x, x ∈ rim (F.siteCoord s') η → ∀ s v, ‖v‖ ≤ (2 + R) / 2 →
      x = (F.coord (Sum.map Sum.inr id s)).symm v → s' = s ∧ ‖v‖ = η := by
    rintro s' _ ⟨v', hv', rfl⟩ s v hv he
    rw [mem_sphere_zero_iff_norm] at hv'
    obtain ⟨h1, rfl⟩ := hF.forms.eq_of_symm_eq (by linarith) (hv.trans hR2.le) he
    exact ⟨F.siteIndex_injective h1, hv'⟩
  rcases hyN with hyM | hyN
  · rcases hyO with ⟨x, ⟨hx, hxB⟩, rfl⟩ | hyO
    · obtain ⟨s, hs, x', hx', he⟩ := mem_iUnion₂.1 (hM.inter_core ⟨hyM, x, hx, rfl⟩)
      obtain ⟨v, hv, rfl⟩ := hx'
      have hv' := mem_sphere_zero_iff_norm.1 hv
      obtain rfl := hF.injOn_core (hmono (hF.symm_mem_core (by linarith) le_rfl
        fun _ _ => hv'.ge)) (hmono hx) he
      exact absurd (show _ ∈ F.openDisc (Sum.map Sum.inr id s) ((2 + R) / 2) from
        ⟨v, mem_ball_zero_iff.2 (by linarith), rfl⟩) (mem_iInter₂.1 hxB s hs)
    · exact absurd hyO (Set.disjoint_left.1 hM.disjoint_other hyM)
  · obtain ⟨s, hs, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion₂.1 hyN
    have hzc := collar_subset_core hF s (mem_image_of_mem _ hz)
    have hz1 : ‖z‖ ≤ (2 + R) / 2 := mem_closedBall_zero_iff.1 hz.1
    rcases hyO with ⟨x, ⟨hx, hxB⟩, he⟩ | hyO
    · obtain rfl := hF.injOn_core (hmono hx) (hmono hzc) he
      have hzr : ‖z‖ = (2 + R) / 2 := hz1.antisymm (not_lt.1 fun hlt =>
        mem_iInter₂.1 hxB s hs ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩)
      exact fun hball => (hM.lt_norm_sub_of_sphere hF hs hzr).not_ge
        (mem_closedBall_iff_norm.1 hball)
    · obtain ⟨s', hs', x', hx', he⟩ := mem_iUnion₂.1 (hM.other_inter ⟨hyO, _, hzc, rfl⟩)
      obtain ⟨v, hv, rfl⟩ := hx'
      have hv' := mem_sphere_zero_iff_norm.1 hv
      have := hrim s' _ ⟨v, hv, rfl⟩ s z hz1 (hF.injOn_core (hmono (hF.symm_mem_core
        (by linarith) le_rfl fun _ _ => hv'.ge)) (hmono hzc) he)
      exact absurd (this.1 ▸ hs) hs'

/-- A point of the region is over a ring, near the centres' value, or beyond `2‖r‖`. -/
theorem mem_region_cases {y : D.carrier} (hy : y ∈ F.region R η h σ M) :
    (∃ s ∈ σ, ∃ z : ℂ, 2 * η < ‖z‖ ∧ ‖z‖ < 2 ∧ y = Φ ((F.siteCoord s).symm z)) ∨
      ‖G y - a‖ ≤ 2 * ‖r‖ * η ∨ 2 * ‖r‖ ≤ ‖G y - a‖ := by
  rcases hy with hy | hy
  · exact Or.inr (Or.inl (hM.norm_sub_le hF hy))
  · obtain ⟨s, hs, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion₂.1 hy
    obtain ⟨u, hu, -, huU, hΦ⟩ := hF.exists_lift_eq (s := Sum.map Sum.inr id s)
      (mem_closedBall_zero_iff.1 hz.1) (not_lt.1 fun hlt => hz.2 (mem_ball_zero_iff.2 hlt))
    have hval : ‖G (h ((F.siteCoord s).symm z)) - a‖ = ‖r‖ * ‖u‖ := by
      change ‖G (h ((F.coord (Sum.map Sum.inr id s)).symm z)) - a‖ = _
      rw [← hΦ, hF.apply_symm hu.le huU, normalForm_site,
        show f (F.center (Sum.map Sum.inr id s)) = a from hM.centre_eq s hs, add_sub_cancel_left,
        norm_mul]
    rcases le_or_gt ‖u‖ (2 * η) with h1 | h1
    · exact Or.inr (Or.inl (hval.trans_le (by
        linarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg r)])))
    rcases lt_or_ge ‖u‖ 2 with h2 | h2
    · exact Or.inl ⟨s, hs, u, h1, h2, hΦ.symm⟩
    · exact Or.inr (Or.inr (by rw [hval]; linarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg r)]))

end IsPiece

end CoverDiscs

end StableMappingClass.Moduli
