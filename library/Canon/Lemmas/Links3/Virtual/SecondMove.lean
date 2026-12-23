/-
The second Reidemeister move in a given disc is unique up to a homeomorphism of the disc.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Links3.Virtual.ArcParameters
import Canon.Lemmas.Links3.Virtual.TwoCrossings
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Annulus
import Canon.Published3.Virtual.SurfaceBigon

/-!
# The second Reidemeister move in a given disc

A second Reidemeister move on a surface pushes an arc of a diagram across another arc, inside a
disc.  The disc and the two arcs determine the new diagram up to a homeomorphism of the surface that
fixes the points outside of the disc: in a chart the new arcs are two crosscuts of the unit disc
that cross transversally at two points.

## Main definitions

* `Published3.Links.FingerMoves.IsSecondMove`: a second move in a given disc.

## Main results

* `Published3.Links.FingerMoves.isOver_iff_of_inArc`: the upper points of the diagram in the disc.
* `Published3.Links.FingerMoves.exists_homeomorph_of_isSecondMove`: two second moves in one disc,
  between the same arcs, differ by a homeomorphism of the surface.
-/

open Set Filter Metric Topology Module Jordan Function
open Diagram.PlaneDiagram (InArc)
open scoped Manifold ContDiff

namespace Published3.Links.FingerMoves

section Chart

/-- The points inside the image of a set under a chart that is defined on the whole plane. -/
theorem interior_image_chart {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph ℂ M)
    (hs : e.source = univ) (K : Set ℂ) : interior (e '' K) = e '' interior K := by
  have he := e.isOpenEmbedding hs
  refine Subset.antisymm (fun x hx => ?_)
    (interior_maximal (image_mono interior_subset) (he.isOpenMap _ isOpen_interior))
  obtain ⟨z, -, rfl⟩ := interior_subset hx
  refine mem_image_of_mem e (mem_interior.2 ⟨e ⁻¹' interior (e '' K), fun w hw => ?_,
    isOpen_interior.preimage he.continuous, hx⟩)
  obtain ⟨y, hy, h⟩ := interior_subset hw
  exact he.injective h ▸ hy

/-- A homeomorphism of the closed unit disc that fixes the circle, carried to a surface by a chart
and continued by the identity. -/
theorem exists_homeomorph_of_disc {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (e : OpenPartialHomeomorph ℂ M) (hs : e.source = univ) {H : ℂ → ℂ}
    (hc : ContinuousOn H (closedBall 0 1)) (hi : InjOn H (closedBall 0 1))
    (himg : H '' closedBall 0 1 = closedBall 0 1) (hfix : ∀ z ∈ sphere (0 : ℂ) 1, H z = z) :
    ∃ φ : M ≃ₜ M, (∀ x ∉ e '' ball 0 1, φ x = x) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, φ (e z) = e (H z) := by
  have he := e.isOpenEmbedding hs
  have hinv (z : ℂ) : e.symm (e z) = z := e.left_inv (hs ▸ mem_univ z)
  have hsub : e '' closedBall 0 1 ⊆ e.target := by
    rintro _ ⟨z, -, rfl⟩
    exact e.map_source (hs ▸ mem_univ z)
  have hmaps : MapsTo e.symm (e '' closedBall 0 1) (closedBall 0 1) := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [hinv]
  have himg' : (fun x => e (H (e.symm x))) '' (e '' closedBall 0 1) = e '' closedBall 0 1 := by
    rw [image_image]
    simp only [hinv]
    rw [← image_image e H, himg]
  have hinter : e '' closedBall 0 1 ∩ (e '' ball 0 1)ᶜ = e '' sphere 0 1 := by
    rw [← sdiff_eq, ← image_sdiff he.injective, closedBall_sdiff_ball]
  obtain ⟨k, hkc, hki, hk₁, hk₂⟩ := exists_glue_of_isClosed (A₁ := e '' closedBall 0 1)
    (A₂ := (e '' ball 0 1)ᶜ) (f₁ := fun x => e (H (e.symm x))) (f₂ := id)
    ((isCompact_closedBall 0 1).image he.continuous).isClosed
    (he.isOpenMap _ isOpen_ball).isClosed_compl
    (he.continuous.comp_continuousOn (hc.comp (e.continuousOn_symm.mono hsub) hmaps))
    continuousOn_id (fun x hx y hy h => e.symm.injOn (hsub hx) (hsub hy)
      (hi (hmaps hx) (hmaps hy) (he.injective h))) (injOn_id _)
    (by
      rw [hinter]
      rintro _ ⟨z, hz, rfl⟩
      simp only [hinv, hfix z hz, id])
    (by
      rw [himg', image_id, hinter]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨e z, mem_image_of_mem e hz, by simp only [hinv, hfix z hz]⟩)
  have hu : e '' closedBall 0 1 ∪ (e '' ball 0 1)ᶜ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ e '' ball 0 1
    exacts [Or.inl (image_mono ball_subset_closedBall hx), Or.inr hx]
  rw [hu] at hkc hki
  have hsurj : Surjective k := by
    intro y
    by_cases hy : y ∈ e '' closedBall 0 1
    · rw [← himg'] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hk₁ hx⟩
    · exact ⟨y, hk₂ fun h => hy (image_mono ball_subset_closedBall h)⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k ⟨injOn_univ.1 hki, hsurj⟩)
    (continuousOn_univ.1 hkc), fun x hx => hk₂ hx, fun z hz => ?_⟩
  exact (hk₁ (mem_image_of_mem e hz)).trans (by simp only [hinv])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- An embedding of the plane in a surface as a chart that is defined on the complex numbers. -/
theorem exists_complex_chart {d : EuclideanSpace ℝ (Fin 2) → M}
    (hd : IsLocalDiffeomorph (𝓡 2) I ∞ d) (hi : Injective d) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ M ∞, Φ.source = univ ∧
      (∀ z, Φ z = d (Complex.orthonormalBasisOneI.repr z)) ∧
      Φ '' closedBall 0 1 = d '' closedBall 0 1 := by
  let r := Complex.orthonormalBasisOneI.repr
  have hr : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ r :=
    r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  obtain ⟨Φ, hs, -, hΦ⟩ := Manifold.exists_partialDiffeomorph_of_injOn (f := d ∘ r) (U := univ)
    (fun z _ => (hr z).comp _ _ (hd _)) (hi.comp r.injective).injOn isOpen_univ
  exact ⟨Φ, hs, congrFun hΦ, by rw [hΦ, image_comp, r.image_closedBall, map_zero]⟩

/-- A smooth curve in the image of a chart has a derivative in the chart, and curves that cross
transversally do so in the chart. -/
theorem exists_hasStrictDerivAt_chart (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ M ∞) {x : M}
    (hx : x ∈ Φ.target) : ∃ A : E →L[ℝ] ℂ, Injective A ∧ ∀ (γ : ℝ → M) (u : ℝ),
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → γ u = x →
        HasStrictDerivAt (fun t => Φ.symm (γ t)) (A (mfderiv 𝓘(ℝ, ℝ) I γ u 1)) u := by
  have hl : IsLocalDiffeomorphAt I 𝓘(ℝ, ℂ) ∞ Φ.symm x := ⟨Φ.symm, hx, fun _ _ => rfl⟩
  refine ⟨mfderiv I 𝓘(ℝ, ℂ) Φ.symm x, (hl.mfderivToContinuousLinearEquiv (by simp)).injective,
    fun γ u hγ e => ?_⟩
  subst e
  have h1 := (hl.contMDiffAt.comp u (hγ u)).contDiffAt.hasStrictDerivAt (by simp)
  have h2 := mfderiv_comp u (hl.mdifferentiableAt (by simp)) ((hγ u).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h2
  exact h1.congr_deriv (fderiv_apply_one_eq_deriv.symm.trans (DFunLike.congr_fun h2 (1 : ℝ)))

/-- An arc across a disc of a surface, read in the chart: a crosscut of the unit disc. -/
theorem arc_chart (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ M ∞) (hΦ : Φ.source = univ) {η : ℝ → M}
    {x y : ℝ} {z w : ℂ} (hη : Continuous η) (hi : InjOn η (Icc x y)) (hz : Φ z = η x)
    (hw : Φ w = η y) (hD : ∀ u ∈ Ioo x y, η u ∈ Φ '' ball 0 1) :
    (∀ u ∈ Icc x y, Φ (Φ.symm (η u)) = η u) ∧ ContinuousOn (fun u => Φ.symm (η u)) (Icc x y) ∧
      InjOn (fun u => Φ.symm (η u)) (Icc x y) ∧
      (fun u => Φ.symm (η u)) '' Icc x y = Φ ⁻¹' (η '' Icc x y) ∧
      Φ.symm (η x) = z ∧ Φ.symm (η y) = w ∧ ∀ u ∈ Ioo x y, Φ.symm (η u) ∈ ball (0 : ℂ) 1 := by
  have hinv (z : ℂ) : Φ.symm (Φ z) = z := Φ.left_inv (hΦ ▸ mem_univ z)
  have h0 : ∀ u ∈ Icc x y, ∃ v, Φ v = η u := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | h1
    · exact ⟨z, hz⟩
    · rcases hu.2.eq_or_lt with rfl | h2
      · exact ⟨w, hw⟩
      · obtain ⟨v, -, h3⟩ := hD u ⟨h1, h2⟩
        exact ⟨v, h3⟩
  have h1 : ∀ u ∈ Icc x y, Φ (Φ.symm (η u)) = η u := by
    intro u hu
    obtain ⟨v, hv⟩ := h0 u hu
    rw [← hv, hinv]
  refine ⟨h1, ?_, ?_, ?_, by rw [← hz, hinv], by rw [← hw, hinv], ?_⟩
  · refine Φ.contMDiffOn_invFun.continuousOn.comp hη.continuousOn fun u hu => ?_
    obtain ⟨v, hv⟩ := h0 u hu
    exact hv ▸ Φ.map_source (hΦ ▸ mem_univ v)
  · intro u hu v hv e
    have e' : Φ.symm (η u) = Φ.symm (η v) := e
    exact hi hu hv (by rw [← h1 u hu, e', h1 v hv])
  · ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, (h1 u hu).symm⟩
    · rintro ⟨u, hu, e⟩
      exact ⟨u, hu, by simp only [e, hinv]⟩
  · intro u hu
    obtain ⟨v, hv, e⟩ := hD u hu
    rwa [← e, hinv]

/-- An arc across a disc of a surface is a crosscut of the unit disc in the chart. -/
theorem isArc_preimage (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ M ∞) (hΦ : Φ.source = univ) {η : ℝ → M}
    {x y : ℝ} {z w : ℂ} (hη : Continuous η) (hxy : x < y) (hi : InjOn η (Icc x y)) (hz : Φ z = η x)
    (hw : Φ w = η y) (hD : ∀ u ∈ Ioo x y, η u ∈ Φ '' ball 0 1) :
    IsArc (Φ ⁻¹' (η '' Icc x y)) z w ∧ Φ ⁻¹' (η '' Icc x y) ⊆ ball 0 1 ∪ {z, w} := by
  obtain ⟨-, a2, a3, a4, a5, a6, a7⟩ := arc_chart Φ hΦ hη hi hz hw hD
  have h := IsArc.of_Icc hxy a2 a3
  rw [a4, a5, a6] at h
  refine ⟨h, ?_⟩
  rw [← a4]
  rintro _ ⟨u, hu, rfl⟩
  rcases hu.1.eq_or_lt with rfl | h3
  · exact Or.inr (Or.inl a5)
  · rcases hu.2.eq_or_lt with rfl | h4
    exacts [Or.inr (Or.inr a6), Or.inl (a7 u ⟨h3, h4⟩)]

/-- Two curves that cross a disc of a surface and meet there transversally at exactly two points:
in the chart they are two crosscuts of the unit disc that cross twice. -/
theorem isReturn_preimage (Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ M ∞) (hΦ : Φ.source = univ)
    {γ δ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hδ : ContMDiff 𝓘(ℝ, ℝ) I ∞ δ) {a b c d : ℝ}
    (hab : a < b) (hγi : InjOn γ (Icc a b)) (hδi : InjOn δ (Icc c d))
    {J₁ J₂ : Set ℂ} {p q r s : ℂ} (h₁ : IsArc J₁ p q) (h₂ : IsArc J₂ p q)
    (hun : J₁ ∪ J₂ = sphere 0 1) (hint : J₁ ∩ J₂ = {p, q}) (hp : Φ p = γ a) (hq : Φ q = γ b)
    (hr : Φ r = δ c) (hs : Φ s = δ d) (hrJ : r ∈ J₁ \ {p, q}) (hsJ : s ∈ J₁ \ {p, q})
    (hγD : ∀ u ∈ Ioo a b, γ u ∈ Φ '' ball 0 1) (hδD : ∀ t ∈ Ioo c d, δ t ∈ Φ '' ball 0 1)
    (hcard : (γ '' Icc a b ∩ δ '' Icc c d).ncard = 2)
    (htr : ∀ u ∈ Ioo a b, ∀ t ∈ Ioo c d, γ u = δ t → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) I γ u (1 : ℝ) : E), (mfderiv 𝓘(ℝ, ℝ) I δ t (1 : ℝ) : E)]) :
    IsReturn J₁ J₂ (Φ ⁻¹' (γ '' Icc a b)) (Φ ⁻¹' (δ '' Icc c d)) p q r s := by
  have hinv (z : ℂ) : Φ.symm (Φ z) = z := Φ.left_inv (hΦ ▸ mem_univ z)
  have hΦi : Injective Φ := fun z w h => by rw [← hinv z, h, hinv]
  have htgt (z : ℂ) : Φ z ∈ Φ.target := Φ.map_source (hΦ ▸ mem_univ z)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := arc_chart Φ hΦ hγ.continuous hγi hp hq hγD
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := arc_chart Φ hΦ hδ.continuous hδi hr hs hδD
  -- the two parameters of the crossings
  have hcross (t : ℝ) (ht : t ∈ Icc c d) : Φ.symm (δ t) ∈ (fun u => Φ.symm (γ u)) '' Icc a b ↔
      δ t ∈ γ '' Icc a b ∩ δ '' Icc c d := by
    rw [a4, mem_preimage, b1 t ht]
    exact ⟨fun h => ⟨h, mem_image_of_mem δ ht⟩, fun h => h.1⟩
  obtain ⟨t₁, h₁c, t₂, h₂c, h₁₂, hT⟩ : ∃ t₁ ∈ Icc c d, ∃ t₂ ∈ Icc c d, t₁ < t₂ ∧
      ∀ t ∈ Icc c d, δ t ∈ γ '' Icc a b ∩ δ '' Icc c d ↔ t = t₁ ∨ t = t₂ := by
    obtain ⟨x, y, hxy, e⟩ := ncard_eq_two.1 hcard
    obtain ⟨-, t₁, h₁c, rfl⟩ := e.symm.subset (Or.inl rfl)
    obtain ⟨-, t₂, h₂c, rfl⟩ := e.symm.subset (Or.inr rfl)
    have key : ∀ t ∈ Icc c d, δ t ∈ γ '' Icc a b ∩ δ '' Icc c d ↔ t = t₁ ∨ t = t₂ := by
      intro t ht
      rw [e]
      exact or_congr (hδi.eq_iff ht h₁c) (hδi.eq_iff ht h₂c)
    rcases lt_trichotomy t₁ t₂ with h | rfl | h
    · exact ⟨t₁, h₁c, t₂, h₂c, h, key⟩
    · exact absurd rfl hxy
    · exact ⟨t₂, h₂c, t₁, h₁c, h, fun t ht => (key t ht).trans or_comm⟩
  have hend {z : ℂ} (hz : z ∈ J₁ \ {p, q}) : Φ z ∉ γ '' Icc a b := by
    rintro ⟨u, hu, e⟩
    rcases hu.1.eq_or_lt with rfl | h3
    · exact hz.2 (Or.inl (hΦi (e.symm.trans hp.symm)))
    · rcases hu.2.eq_or_lt with rfl | h4
      · exact hz.2 (Or.inr (hΦi (e.symm.trans hq.symm)))
      · have h5 := a7 u ⟨h3, h4⟩
        rw [e, hinv] at h5
        exact (mem_ball.1 h5).ne (hun.subset (Or.inl hz.1))
  have hc₁ : c < t₁ := by
    refine h₁c.1.lt_of_ne fun h => hend hrJ ?_
    rw [hr, h]
    exact ((hT t₁ h₁c).2 (Or.inl rfl)).1
  have hd₂ : t₂ < d := by
    refine h₂c.2.lt_of_ne fun h => hend hsJ ?_
    rw [hs, ← h]
    exact ((hT t₂ h₂c).2 (Or.inr rfl)).1
  have hins : inside (J₁ ∪ J₂) = ball 0 1 := by rw [hun, inside_sphere one_pos]
  have hcut : IsCut (J₁ ∪ J₂) J₁ J₂ ((fun u => Φ.symm (γ u)) '' Icc a b) p q := by
    obtain ⟨h3, h4⟩ := isArc_preimage Φ hΦ hγ.continuous hab hγi hp hq hγD
    rw [a4]
    exact ⟨hun ▸ isJordanCurve_sphere one_pos, h₁, h₂, rfl, hint, h3, hins.symm ▸ h4⟩
  have := isReturn_of_transverse (J₁ := J₁) (J₂ := J₂) (α := fun u => Φ.symm (γ u))
    (β := fun t => Φ.symm (δ t)) (a := a) (b := b) (c := c) (d := d) (t₁ := t₁) (t₂ := t₂)
    (by rwa [a5, a6]) a2 a3 b2 b3 (fun t ht => hins ▸ b7 t ht) (by rwa [a5, a6, b5])
    (by rwa [a5, a6, b6]) hc₁ h₁₂ hd₂ (fun t ht => (hcross t ht).trans (hT t ht))
    fun u hu t ht e => ?_
  · rwa [a4, a5, a6, b4, b5, b6] at this
  · have e' : γ u = δ t := by
      rw [← a1 u (Ioo_subset_Icc_self hu), ← b1 t (Ioo_subset_Icc_self ht), e]
    obtain ⟨A, hA, hA'⟩ := exists_hasStrictDerivAt_chart Φ (x := γ u)
      (a1 u (Ioo_subset_Icc_self hu) ▸ htgt _)
    have lin (v w : E) (x y : ℝ) : A (x • v + y • w) = x • A v + y • A w := by simp
    exact ⟨_, _, hA' γ u hγ rfl, (hA' δ t hδ e'.symm).hasDerivAt,
      LinearIndependent.pair_iff.2 fun x y h => LinearIndependent.pair_iff.1 (htr u hu t ht e') x y
        (hA ((lin _ _ x y).trans (h.trans (map_zero A).symm)))⟩

end Chart

section Link

variable {P : Virtual.SurfaceLink} {D : Set P.S} {i j : Fin P.n} {a b c d : ℝ}

/-- The two arcs of a diagram in a disc, in the other order. -/
theorem meetsInTwoArcs_symm (h : SurfaceLink.MeetsInTwoArcs P D i j a b c d) :
    SurfaceLink.MeetsInTwoArcs P D j i c d a b :=
  ⟨fun k u => (h.1 k u).trans or_comm, fun k u => (h.2.1 k u).trans or_comm, h.2.2.2, h.2.2.1⟩

/-- The points of the projection have the period of the link. -/
theorem proj_add_int_mul (k : Fin P.n) (u : ℝ) (m : ℤ) :
    P.proj k (u + m * (2 * Real.pi)) = P.proj k u :=
  congrArg Prod.fst ((P.link.periodic k).int_mul m u)

/-- The ends of two disjoint arcs in a disc are not inside the disc. -/
theorem end_notMem_interior (h : SurfaceLink.MeetsInTwoArcs P D i j a b c d)
    (h0 : SurfaceLink.arcCrossings P i j a b c d = ∅) {u : ℝ} (hu : u ∈ Icc a b)
    (hu' : u ∉ Ioo a b) : P.proj i u ∉ interior D := by
  rw [h.2.1]
  rintro (⟨-, m, hm⟩ | ⟨rfl, m, hm⟩)
  · have := h.2.2.1 (Ioo_subset_Icc_self hm) hu (proj_add_int_mul i u m)
    exact hu' (this ▸ hm)
  · exact h0.subset ⟨mem_image_of_mem _ hu, _, Ioo_subset_Icc_self hm, proj_add_int_mul i u m⟩

/-- The heights have the period of the link. -/
theorem height_add_int_mul (k : Fin P.n) (u : ℝ) (m : ℤ) :
    P.height k (u + m * (2 * Real.pi)) = P.height k u :=
  congrArg (fun x : P.S × unitInterval => (x.2 : ℝ)) ((P.link.periodic k).int_mul m u)

/-- The upper points of a diagram in a disc where it consists of two arcs, the first of which passes
over the second one. -/
theorem isOver_iff_of_inArc (hP : SurfaceLink.MeetsInTwoArcs P D i j a b c d)
    (ho : ∀ s ∈ Icc a b, P.proj i s ∈ SurfaceLink.arcCrossings P i j a b c d →
      SurfaceLink.IsOver P i s) (k : Fin P.n) (u : ℝ) :
    (InArc i a b k u →
      (SurfaceLink.IsOver P k u ↔ P.proj k u ∈ SurfaceLink.arcCrossings P i j a b c d)) ∧
    (InArc j c d k u → ¬SurfaceLink.IsOver P k u) := by
  have over (k : Fin P.n) (u : ℝ) (m : ℤ) :
      SurfaceLink.IsOver P k (u + m * (2 * Real.pi)) ↔ SurfaceLink.IsOver P k u := by
    simp only [SurfaceLink.IsOver, proj_add_int_mul, height_add_int_mul]
  have cases {k l : Fin P.n} {u t : ℝ} (hu : P.proj k u ∈ interior D)
      (e : P.proj l t = P.proj k u) :
      (∃ s ∈ Icc a b, P.proj i s = P.proj k u ∧ P.height i s = P.height l t) ∨
        ∃ s ∈ Icc c d, P.proj j s = P.proj k u ∧ P.height j s = P.height l t := by
    rcases (hP.2.1 l t).1 (e ▸ hu) with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
    · exact Or.inl ⟨_, Ioo_subset_Icc_self hm, (proj_add_int_mul l t m).trans e,
        height_add_int_mul l t m⟩
    · exact Or.inr ⟨_, Ioo_subset_Icc_self hm, (proj_add_int_mul l t m).trans e,
        height_add_int_mul l t m⟩
  have below {s : ℝ} (hs : s ∈ Icc a b) (hs' : P.proj i s ∈ interior D)
      (h : SurfaceLink.IsOver P i s) :
      ∃ t ∈ Icc c d, P.proj j t = P.proj i s ∧ P.height j t < P.height i s := by
    obtain ⟨l, t, e, h⟩ := h
    rcases cases hs' e with ⟨s', h1, h2, h3⟩ | ⟨t', h1, h2, h3⟩
    · rw [← h3, hP.2.2.1 h1 hs h2] at h
      exact absurd h (lt_irrefl _)
    · exact ⟨t', h1, h2, h3.trans_lt h⟩
  constructor
  · rintro ⟨rfl, m, hm⟩
    have h1 := (hP.2.1 k u).2 (Or.inl ⟨rfl, m, hm⟩)
    rw [← over k u m, ← proj_add_int_mul k u m] at *
    refine ⟨fun h => ?_, ho _ (Ioo_subset_Icc_self hm)⟩
    obtain ⟨t, ht, e, -⟩ := below (Ioo_subset_Icc_self hm) h1 h
    exact ⟨mem_image_of_mem _ (Ioo_subset_Icc_self hm), t, ht, e⟩
  · rintro ⟨rfl, m, hm⟩ ⟨l, t, e, h⟩
    have h1 := (hP.2.1 k u).2 (Or.inr ⟨rfl, m, hm⟩)
    have same {t : ℝ} (ht : t ∈ Icc c d) (e : P.proj k t = P.proj k u) :
        P.height k t = P.height k u := by
      rw [← height_add_int_mul k u m]
      exact congrArg (P.height k)
        (hP.2.2.2 ht (Ioo_subset_Icc_self hm) (e.trans (proj_add_int_mul k u m).symm))
    rcases cases h1 e with ⟨s, h2, h3, h4⟩ | ⟨s, h2, h3, h4⟩
    · obtain ⟨t', h5, h6, h7⟩ := below h2 (h3 ▸ h1) (ho s h2 ⟨mem_image_of_mem _ h2, _,
        Ioo_subset_Icc_self hm, (proj_add_int_mul k u m).trans h3.symm⟩)
      rw [same h5 (h6.trans h3), h4] at h7
      exact h7.asymm h
    · rw [← h4, same h2 h3] at h
      exact lt_irrefl _ h

/-- The diagram of the link `L` arises from that of `P` by a second Reidemeister move in the disc
`D`, which pushes the arc `[a, b]` of the `i`-th component across the arc `[c, d]` of the `j`-th
component, over it.  The conditions on the diagram of `P` itself are left out. -/
structure IsSecondMove (P : Virtual.SurfaceLink) (D : Set P.S) (i j : Fin P.n) (a b c d : ℝ)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n) : Prop where
  mem_interior : ∀ i t, ((L i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1
  meets : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x
  isRegular : (P.withLink L mem_interior meets).IsRegular
  meetsInTwoArcs :
    SurfaceLink.MeetsInTwoArcs (P.withLink L mem_interior meets) D i j a b c d
  outside : ∀ k u, P.proj k u ∉ interior D → (L k u).1 = P.proj k u ∧
    (SurfaceLink.IsOver (P.withLink L mem_interior meets) k u ↔ SurfaceLink.IsOver P k u)
  ncard_crossings :
    (SurfaceLink.arcCrossings (P.withLink L mem_interior meets) i j a b c d).ncard = 2
  isOver : ∀ s ∈ Icc a b,
    (L i s).1 ∈ SurfaceLink.arcCrossings (P.withLink L mem_interior meets) i j a b c d →
      SurfaceLink.IsOver (P.withLink L mem_interior meets) i s

/-- Arcs that cross at two points are no points. -/
theorem lt_of_ncard_crossings (h : (SurfaceLink.arcCrossings P i j a b c d).ncard = 2) :
    a < b ∧ c < d := by
  obtain ⟨x, y, hxy, e⟩ := ncard_eq_two.1 h
  constructor <;> by_contra! hab
  · exact hxy (((subsingleton_Icc_of_ge hab).image _).anti inter_subset_left
      (e.symm.subset (Or.inl rfl)) (e.symm.subset (Or.inr rfl)))
  · exact hxy (((subsingleton_Icc_of_ge hab).image _).anti inter_subset_right
      (e.symm.subset (Or.inl rfl)) (e.symm.subset (Or.inr rfl)))

/-- Two second Reidemeister moves in the same disc, between the same arcs: a homeomorphism of the
surface that fixes the points outside of the disc carries the two arcs of the first diagram onto
those of the second one. -/
theorem exists_homeomorph_image_arcs (hD : Virtual.IsSmoothDisc P.model D)
    (hP : SurfaceLink.MeetsInTwoArcs P D i j a b c d)
    (h0 : SurfaceLink.arcCrossings P i j a b c d = ∅)
    {L L' : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n}
    (h : IsSecondMove P D i j a b c d L) (h' : IsSecondMove P D i j a b c d L') :
    ∃ φ : P.S ≃ₜ P.S, (∀ x ∉ interior D, φ x = x) ∧
      φ '' ((fun u => (L i u).1) '' Icc a b) = (fun u => (L' i u).1) '' Icc a b ∧
      φ '' ((fun u => (L j u).1) '' Icc c d) = (fun u => (L' j u).1) '' Icc c d := by
  obtain ⟨hab, hcd⟩ := lt_of_ncard_crossings h.ncard_crossings
  obtain ⟨e, he, hei, -, rfl⟩ :=
    FurtherNotions.StableSurfaceLink.exists_disc_preserves P.finrank_eq hD P.orientation
  obtain ⟨Φ, hΦ, -, hΦe⟩ := exists_complex_chart he hei
  rw [← hΦe] at hD hP h h' ⊢
  have hint : interior (Φ '' closedBall 0 1) = Φ '' ball 0 1 := by
    have := interior_image_chart Φ.toOpenPartialHomeomorph hΦ (closedBall 0 1)
    rwa [interior_closedBall _ one_ne_zero] at this
  have hinv (z : ℂ) : Φ.symm (Φ z) = z := Φ.left_inv (hΦ ▸ mem_univ z)
  -- the ends of the arcs
  have hends {k : Fin P.n} {u : ℝ} (h1 : P.proj k u ∈ Φ '' closedBall 0 1)
      (h2 : P.proj k u ∉ interior (Φ '' closedBall 0 1)) :
      ∃ z ∈ sphere (0 : ℂ) 1, Φ z = P.proj k u := by
    obtain ⟨z, hz, e⟩ := h1
    refine ⟨z, ?_, e⟩
    rw [← closedBall_sdiff_ball]
    refine ⟨hz, fun hz' => h2 ?_⟩
    rw [hint, ← e]
    exact mem_image_of_mem Φ hz'
  have hP' := meetsInTwoArcs_symm hP
  have h0' : SurfaceLink.arcCrossings P j i c d a b = ∅ := (inter_comm _ _).trans h0
  have onA {k : Fin P.n} {x y u : ℝ} (hu : u ∈ Icc x y) :
      Diagram.PlaneDiagram.OnArc k x y k u := ⟨rfl, 0, by simpa using hu⟩
  have inA {k : Fin P.n} {x y u : ℝ} (hu : u ∈ Ioo x y) :
      Diagram.PlaneDiagram.InArc k x y k u := ⟨rfl, 0, by simpa using hu⟩
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  have hc := left_mem_Icc.2 hcd.le
  have hd := right_mem_Icc.2 hcd.le
  have na := end_notMem_interior hP h0 ha left_notMem_Ioo
  have nb := end_notMem_interior hP h0 hb right_notMem_Ioo
  have nc := end_notMem_interior hP' h0' hc left_notMem_Ioo
  have nd := end_notMem_interior hP' h0' hd right_notMem_Ioo
  obtain ⟨p, hp, ep⟩ := hends ((hP.1 i a).2 (Or.inl (onA ha))) na
  obtain ⟨q, hq, eq⟩ := hends ((hP.1 i b).2 (Or.inl (onA hb))) nb
  obtain ⟨r, hr, er⟩ := hends ((hP'.1 j c).2 (Or.inl (onA hc))) nc
  obtain ⟨s, hs, es⟩ := hends ((hP'.1 j d).2 (Or.inl (onA hd))) nd
  have hne {z w : ℂ} {u t : ℝ} (hu : u ∈ Icc a b) (ht : t ∈ Icc c d) (hz : Φ z = P.proj i u)
      (hw : Φ w = P.proj j t) : w ≠ z := by
    rintro rfl
    exact h0.subset ⟨mem_image_of_mem _ hu, t, ht, hw.symm.trans hz⟩
  have hpq : p ≠ q := by
    rintro rfl
    exact hab.ne (hP.2.2.1 ha hb (ep.symm.trans eq))
  have hr' : r ∉ ({p, q} : Set ℂ) := fun h => h.elim (hne ha hc ep er) (hne hb hc eq er)
  have hs' : s ∉ ({p, q} : Set ℂ) := fun h => h.elim (hne ha hd ep es) (hne hb hd eq es)
  -- the homeomorphism, if the ends of the second arc lie on the first arc of the circle
  have key {J₁ J₂ : Set ℂ} (h₁ : IsArc J₁ p q) (h₂ : IsArc J₂ p q) (hun : J₁ ∪ J₂ = sphere 0 1)
      (hJ : J₁ ∩ J₂ = {p, q}) (hrJ : r ∈ J₁) (hsJ : s ∈ J₁) :
      ∃ φ : P.S ≃ₜ P.S, (∀ x ∉ interior (Φ '' closedBall 0 1), φ x = x) ∧
        φ '' ((fun u => (L i u).1) '' Icc a b) = (fun u => (L' i u).1) '' Icc a b ∧
        φ '' ((fun u => (L j u).1) '' Icc c d) = (fun u => (L' j u).1) '' Icc c d := by
    have ret {K : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n}
        (hK : IsSecondMove P (Φ '' closedBall 0 1) i j a b c d K) :
        IsReturn J₁ J₂ (Φ ⁻¹' ((fun u => (K i u).1) '' Icc a b))
          (Φ ⁻¹' ((fun u => (K j u).1) '' Icc c d)) p q r s := by
      refine isReturn_preimage Φ hΦ (contMDiff_fst.comp (K.contMDiff i))
        (contMDiff_fst.comp (K.contMDiff j)) hab hK.meetsInTwoArcs.2.2.1
        hK.meetsInTwoArcs.2.2.2 h₁ h₂ hun hJ (ep.trans (hK.outside i a na).1.symm)
        (eq.trans (hK.outside i b nb).1.symm) (er.trans (hK.outside j c nc).1.symm)
        (es.trans (hK.outside j d nd).1.symm) ⟨hrJ, hr'⟩ ⟨hsJ, hs'⟩
        (fun u hu => hint ▸ (hK.meetsInTwoArcs.2.1 i u).2 (Or.inl (inA hu)))
        (fun t ht => hint ▸ (hK.meetsInTwoArcs.2.1 j t).2 (Or.inr (inA ht))) hK.ncard_crossings
        fun u hu t ht e => ?_
      refine hK.isRegular.2.2 i j u t e fun hh => ?_
      obtain ⟨rfl, m, hm⟩ := K.injective (Prod.ext e (Subtype.ext hh) : K i u = K j t)
      refine h0.subset ⟨mem_image_of_mem _ (Ioo_subset_Icc_self hu), t, Ioo_subset_Icc_self ht, ?_⟩
      rw [← proj_add_int_mul i t m, ← hm, add_sub_cancel]
    obtain ⟨H, hHc, hHi, hHimg, hHfix, hHA, hHB⟩ := (ret h).exists_homeomorph_cell (ret h')
    rw [hun, cell, inside_sphere one_pos, ball_union_sphere] at hHc hHi hHimg
    rw [hun] at hHfix
    obtain ⟨φ, hφ, hφH⟩ :=
      exists_homeomorph_of_disc Φ.toOpenPartialHomeomorph hΦ hHc hHi hHimg hHfix
    have img {S S' : Set P.S} (hS : S ⊆ Φ '' closedBall 0 1) (hS' : S' ⊆ Φ '' closedBall 0 1)
        (e : H '' (Φ ⁻¹' S) = Φ ⁻¹' S') : φ '' S = S' := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hS hx
        have h1 : H z ∈ Φ ⁻¹' S' := e ▸ mem_image_of_mem H hx
        exact hφH z hz ▸ h1
      · intro hy
        obtain ⟨w, -, rfl⟩ := hS' hy
        obtain ⟨z, hz, rfl⟩ := e.symm.subset (show w ∈ Φ ⁻¹' S' from hy)
        obtain ⟨z', hz', ez⟩ := hS hz
        obtain rfl : z' = z := by
          have := congrArg Φ.symm ez
          rwa [hinv, hinv] at this
        exact ⟨Φ z', hz, hφH z' hz'⟩
    have sub₁ {K : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n}
        (hK : IsSecondMove P (Φ '' closedBall 0 1) i j a b c d K) :
        (fun u => (K i u).1) '' Icc a b ⊆ Φ '' closedBall 0 1 := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hK.meetsInTwoArcs.1 i u).2 (Or.inl (onA hu))
    have sub₂ {K : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n}
        (hK : IsSecondMove P (Φ '' closedBall 0 1) i j a b c d K) :
        (fun u => (K j u).1) '' Icc c d ⊆ Φ '' closedBall 0 1 := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hK.meetsInTwoArcs.1 j u).2 (Or.inr (onA hu))
    exact ⟨φ, fun x hx => hφ x (hint ▸ hx), img (sub₁ h) (sub₁ h') hHA, img (sub₂ h) (sub₂ h') hHB⟩
  -- the two arcs of `P` are disjoint, so the ends of the second one lie on one side of the first
  obtain ⟨J₁, J₂, h₁, h₂, hun, hJ⟩ := (isJordanCurve_sphere one_pos).exists_arcs hp hq hpq
  have hins : inside (sphere (0 : ℂ) 1) = ball 0 1 := inside_sphere one_pos
  obtain ⟨hA, hA'⟩ := isArc_preimage Φ hΦ (contMDiff_fst.comp (P.link.contMDiff i)).continuous hab
    hP.2.2.1 ep eq fun u hu => hint ▸ (hP.2.1 i u).2 (Or.inl (inA hu))
  obtain ⟨hB, hB'⟩ := isArc_preimage Φ hΦ (contMDiff_fst.comp (P.link.contMDiff j)).continuous hcd
    hP.2.2.2 er es fun u hu => hint ▸ (hP.2.1 j u).2 (Or.inr (inA hu))
  have hcut : IsCut (sphere 0 1) J₁ J₂ (Φ ⁻¹' (P.proj i '' Icc a b)) p q :=
    ⟨isJordanCurve_sphere one_pos, h₁, h₂, hun, hJ, hA, hins.symm ▸ hA'⟩
  rcases hcut.crosscut_left_or_right hB (hins.symm ▸ hB') hr hs
    (disjoint_left.2 fun z hz hz' => h0.subset ⟨hz', hz⟩) with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact key h₁ h₂ hun hJ h1 h2
  · exact key h₂ h₁ (union_comm _ _ ▸ hun) (inter_comm _ _ ▸ hJ) h1 h2

/-- **The second Reidemeister move in a given disc is unique up to a homeomorphism of the disc.**
If two diagrams arise from one diagram by second moves in the same disc, between the same arcs, then
a homeomorphism of the surface that fixes the points outside of the disc carries the first one to
the second one, that is, the directed curves up to changes of parameter, and the upper branches. -/
theorem exists_homeomorph_of_isSecondMove (hD : Virtual.IsSmoothDisc P.model D)
    (hP : SurfaceLink.MeetsInTwoArcs P D i j a b c d)
    (h0 : SurfaceLink.arcCrossings P i j a b c d = ∅)
    {L L' : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n}
    (h : IsSecondMove P D i j a b c d L) (h' : IsSecondMove P D i j a b c d L') :
    ∃ (φ : P.S ≃ₜ P.S) (r : Fin P.n → ℝ ≃o ℝ), (∀ x ∉ interior D, φ x = x) ∧
      (∀ k u, r k (u + 2 * Real.pi) = r k u + 2 * Real.pi) ∧
      ∀ k u, (L' k (r k u)).1 = φ (L k u).1 ∧
        (SurfaceLink.IsOver (P.withLink L' h'.mem_interior h'.meets) k (r k u) ↔
          SurfaceLink.IsOver (P.withLink L h.mem_interior h.meets) k u) := by
  obtain ⟨hab, hcd⟩ := lt_of_ncard_crossings h.ncard_crossings
  obtain ⟨φ, hφ, hA, hB⟩ := exists_homeomorph_image_arcs hD hP h0 h h'
  have hP' := meetsInTwoArcs_symm hP
  have h0' : SurfaceLink.arcCrossings P j i c d a b = ∅ := (inter_comm _ _).trans h0
  have cont (K : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n) (k : Fin P.n) :
      Continuous fun u => (K k u).1 := continuous_fst.comp (K.contMDiff k).continuous
  have per (K : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n) (k : Fin P.n) :
      Periodic (fun u => (K k u).1) (2 * Real.pi) := fun u => congrArg Prod.fst (K.periodic k u)
  have start {k : Fin P.n} {u : ℝ} (hu : P.proj k u ∉ interior D) : φ (L k u).1 = (L' k u).1 := by
    rw [(h.outside k u hu).1, (h'.outside k u hu).1, hφ _ hu]
  obtain ⟨r, hr, hr₁, hr₂⟩ := exists_orderIso_of_image_eq (i := i) hab.le
    (φ.continuous.comp (cont L i)) (cont L' i) ((per L i).comp φ) (per L' i)
    (φ.injective.comp_injOn h.meetsInTwoArcs.2.2.1) h'.meetsInTwoArcs.2.2.1
    ((image_comp _ _ _).trans hA)
    (start (end_notMem_interior hP h0 (left_mem_Icc.2 hab.le) left_notMem_Ioo))
  obtain ⟨s, hs, hs₁, hs₂⟩ := exists_orderIso_of_image_eq (i := j) hcd.le
    (φ.continuous.comp (cont L j)) (cont L' j) ((per L j).comp φ) (per L' j)
    (φ.injective.comp_injOn h.meetsInTwoArcs.2.2.2) h'.meetsInTwoArcs.2.2.2
    ((image_comp _ _ _).trans hB)
    (start (end_notMem_interior hP' h0' (left_mem_Icc.2 hcd.le) left_notMem_Ioo))
  refine ⟨φ, fun k => (r k).trans (s k), hφ, fun k u => ?_, fun k u => ?_⟩
  · simp only [OrderIso.trans_apply, hr, hs]
  · rw [OrderIso.trans_apply]
    by_cases hu : InArc i a b k u
    · obtain rfl := hu.1
      obtain ⟨h1, h2⟩ := hr₁ k u hu
      have h3 : ¬InArc j c d k (r k u) := fun ⟨e, m, hm⟩ => by
        obtain ⟨-, m', hm'⟩ := h1
        exact h0.subset ⟨⟨_, Ioo_subset_Icc_self hm', proj_add_int_mul k _ m'⟩, _,
          Ioo_subset_Icc_self hm, e ▸ proj_add_int_mul k _ m⟩
      rw [hs₂ k _ h3]
      refine ⟨h2, ((isOver_iff_of_inArc h'.meetsInTwoArcs h'.isOver k _).1 h1).trans
        (Iff.trans ?_ ((isOver_iff_of_inArc h.meetsInTwoArcs h.isOver k u).1 hu).symm)⟩
      have h4 : φ '' SurfaceLink.arcCrossings (P.withLink L h.mem_interior h.meets) k j a b c d =
          SurfaceLink.arcCrossings (P.withLink L' h'.mem_interior h'.meets) k j a b c d :=
        (image_inter φ.injective).trans (congrArg₂ (· ∩ ·) hA hB)
      rw [← h4]
      exact (iff_of_eq (congrArg (· ∈ _) h2)).trans φ.injective.mem_set_image
    · rw [hr₂ k u hu]
      by_cases hu' : InArc j c d k u
      · obtain rfl := hu'.1
        obtain ⟨h1, h2⟩ := hs₁ k u hu'
        exact ⟨h2, iff_of_false ((isOver_iff_of_inArc h'.meetsInTwoArcs h'.isOver k _).2 h1)
          ((isOver_iff_of_inArc h.meetsInTwoArcs h.isOver k u).2 hu')⟩
      · rw [hs₂ k u hu']
        have h1 : P.proj k u ∉ interior D := fun h => ((hP.2.1 k u).1 h).elim hu hu'
        exact ⟨(start h1).symm, (h'.outside k u h1).2.trans (h.outside k u h1).2.symm⟩

end Link

end Published3.Links.FingerMoves
