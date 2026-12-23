/-
The linearised equation along the whole surface of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvablePages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvablePunctures
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableRays
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceParts
import Canon.Lemmas.SymmetricProduct.CompactFamily

/-!
# The linearised equation along the surface of a disc

The surface of a holomorphic disc in a plug is covered by its two ends, the edges of the pages for
bounded times, the rays of the handles, neighbourhoods of the punctures, and a compact part of the
pages. On each part the linearised equation can be solved up to a small error, and so can its
adjoint. We put the parts together.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isSolvable_surface`: the equation along the surface of a disc.
-/

open Complex HeegaardFloer Manifold Metric Set SeibergWitten.VortexSurface SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open FurtherProofs.MonopoleKnot Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ} {m : ℕ} {G : Fin m → ℂ × ℂ → ℂ × S} {f : Fin m → ℂ → ℂ}

namespace DiscSetting

omit [RiemannSurface S] [Nonempty S] in
/-- Finitely many parts of the surface. -/
private theorem isInvertibleOn_iUnion {t : ℝ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t}
    {I : Type*} [Fintype I] {t' : I → ℝ} (ht : ∀ i, t ≤ t' i) {E : I → Set (ℝ × M)} {K' : I → ℝ}
    {δ' δ'' : ℝ} (h0 : 0 ≤ δ'') (h : ∀ i, (D.ofLE (ht i)).IsInvertibleOn G f (E i) (K' i) δ'')
    (hδ : Fintype.card I * δ'' ≤ δ') : D.IsInvertibleOn G f (⋃ i, E i) (∑ i, |K' i|) δ' := by
  have h1 := IsInvertibleOn.iUnion (fun i => ⟨abs_nonneg (K' i), h0⟩) fun i =>
    (h i).of_ofLE (ht i) le_rfl (abs_of_nonneg h0).le
  refine IsInvertibleOn.of_ofLE (D := D) le_rfl h1
    (abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).le ?_
  simpa [abs_of_nonneg h0] using hδ

omit [RiemannSurface S] [Nonempty S] in
/-- Two parts of the surface. -/
private theorem isInvertibleOn_union {t t₁ t₂ : ℝ}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} (ht₁ : t ≤ t₁) (ht₂ : t ≤ t₂)
    {E₁ E₂ : Set (ℝ × M)} {K₁ K₂ δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : (D.ofLE ht₁).IsInvertibleOn G f E₁ K₁ δ₁)
    (h₂ : (D.ofLE ht₂).IsInvertibleOn G f E₂ K₂ δ₂) :
    D.IsInvertibleOn G f (E₁ ∪ E₂) (|K₁| + |K₂|) (δ₁ + δ₂) := by
  have h3 := IsInvertibleOn.iUnion (D := D) (G := G) (f := f) (ι' := Bool)
    (E := fun i => cond i E₁ E₂) (K' := fun i => cond i |K₁| |K₂|) (δ' := fun i => cond i δ₁ δ₂)
    (fun i => by cases i; exacts [⟨abs_nonneg _, hδ₂⟩, ⟨abs_nonneg _, hδ₁⟩]) fun i => by
      cases i
      exacts [h₂.of_ofLE ht₂ le_rfl (abs_of_nonneg hδ₂).le,
        h₁.of_ofLE ht₁ le_rfl (abs_of_nonneg hδ₁).le]
  simpa [union_eq_iUnion] using h3

end DiscSetting

/-- A number that is less than finitely many positive ones. -/
private theorem exists_pos_forall_le {I : Type*} [Finite I] {f : I → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ t, 0 < t ∧ ∀ i, t ≤ f i :=
  ((Filter.eventually_all.2 fun i => Ioc_mem_nhdsGT (hf i)).and
    self_mem_nhdsWithin).exists.imp fun _ h => ⟨h.2, fun i => (h.1 i).2⟩

variable (G f)

/-- **The ends** of a disc. -/
private theorem exists_isInvertibleOn_ends (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    {δ' : ℝ} (hδ' : 0 < δ') : ∃ K' R₁ t : ℝ, 0 < t ∧
      ∀ D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t, ∃ E : Set (ℝ × M),
        D.IsInvertibleOn G f E K' δ' ∧ ∀ p ∈ D.surface, R₁ < |p.1| → ‖F.winding p.2‖ = 1 →
          (∀ i, p.2 ∉ D.field.handle i '' closedBall 0 b₁) → p ∈ E := by
  obtain ⟨K₁, R₁, t₁, ht₁, h₁⟩ := h.exists_isSolvableOn_end G f (.inl rfl) (half_pos hδ')
  obtain ⟨K₂, R₂, t₂, ht₂, h₂⟩ := h.exists_isSolvableOn_end G f (.inr rfl) (half_pos hδ')
  refine ⟨|K₁| + |K₂|, max R₁ R₂, min t₁ t₂, lt_min ht₁ ht₂, fun D => ?_⟩
  obtain ⟨E₁, hE₁, h₁⟩ := h₁ (D.ofLE (min_le_left _ _))
  obtain ⟨E₂, hE₂, h₂⟩ := h₂ (D.ofLE (min_le_right _ _))
  refine ⟨E₁ ∪ E₂, add_halves δ' ▸ DiscSetting.isInvertibleOn_union (min_le_left _ _)
    (min_le_right _ _) (half_pos hδ').le (half_pos hδ').le hE₁ hE₂, fun p hp hR hw hi => ?_⟩
  obtain h3 | h3 := abs_cases p.1 <;> rw [h3.1] at hR
  · exact .inl (h₁ p hp (by linarith [le_max_left R₁ R₂]) hw.ge hi)
  · exact .inr (h₂ p hp (by linarith [le_max_right R₁ R₂]) hw.ge hi)

/-- **The edges** for bounded times. -/
private theorem exists_isInvertibleOn_edges (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (hden : HasDenseValues F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X) (R₁ : ℝ) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ K' ℓ' t : ℝ, 0 < ℓ' ∧ 0 < t ∧
      ∀ D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t, ∃ E : Set (ℝ × M),
        D.IsInvertibleOn G f E K' δ' ∧ ∀ j, ∀ p : ℝ × M, |p.1| ≤ R₁ →
          (∀ t' ∈ Ioo (-ℓ') (D.field.delay j), D.field.line j (D.curve j (p.1, t'), t') = p.2 →
            p ∈ E) ∧
          ∀ r ∈ Ioc b₁ (H.radius 0), D.field.handle j (spacePoint (r, 0)) = p.2 → p ∈ E := by
  have hδ'' : 0 < δ' / (Fintype.card (Fin g ⊕ Fin g) + 1) := by positivity
  choose K' ℓ' t hℓ' ht hE using fun j => h.exists_isSolvableOn_edge G f hden j R₁ hδ''
  obtain ⟨ℓ₁, hℓ₁, hℓ₁'⟩ := exists_pos_forall_le hℓ'
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_pos_forall_le ht
  refine ⟨∑ j, |K' j|, ℓ₁, t₁, hℓ₁, ht₁, fun D => ?_⟩
  choose E hE hE' using fun j => hE j (D.ofLE (ht₁' j))
  refine ⟨⋃ j, E j, DiscSetting.isInvertibleOn_iUnion ht₁' hδ''.le hE ?_, fun j p hp =>
    ⟨fun t' ht' hp' => mem_iUnion.2 ⟨j, ?_⟩, fun r hr hp' => mem_iUnion.2 ⟨j, ?_⟩⟩⟩
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · have h1 : (p.1, D.field.line j (D.curve j (p.1, t'), t')) ∈ E j :=
      (hE' j p.1 hp).1 t' ⟨by linarith [ht'.1, hℓ₁' j], ht'.2⟩
    rwa [hp'] at h1
  · have h1 : (p.1, D.field.handle j (spacePoint (r, 0))) ∈ E j := (hE' j p.1 hp).2 r hr
    rwa [hp'] at h1

/-- **The pages** at a distance from their edges. -/
private theorem exists_isInvertibleOn_inner (hD : IsPlugDiagram a b c T)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (hden : HasDenseValues F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X) {ℓ₂ : ℝ} (hℓ₂ : 0 < ℓ₂) (R₂ : ℝ) {δ' : ℝ}
    (hδ' : 0 < δ') : ∃ K' L' t : ℝ, 0 < t ∧
      ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) (J : Set ℝ), IsOpen J → J.OrdConnected →
        (∀ p ∈ D.surface, p.2 ∈ F.short.image F.short.radius → p.1 ∈ J → p ∈ D.region) →
        ∃ E : Set (ℝ × M), D.IsInvertibleOn G f E K' δ' ∧ ∀ x : ℂ × S,
          x.1.re ∈ Icc ℓ₂ (1 - ℓ₂) → |x.1.im| ≤ R₂ →
          ε - D.μ + (1 - 2 * ε + 2 * D.μ) * x.1.re ∈ Ioo ε (1 - ε) →
          x.2 ∈ points (q x.1) → x.2 ≠ c.symm 0 →
          (let p := F.pageMap (narrowPoint ε D.μ x)
          (p.2 ∈ F.short.image F.short.radius → Icc (p.1 - L') (p.1 + L') ⊆ J) → p ∈ E) := by
  set Z : Set ℂ := {ζ ∈ verticalStrip 0 1 | c.symm 0 ∈ points (q ζ)}
  have hfin : Z.Finite := h.finite.subset fun ζ hζ => ⟨hζ.1, fun h1 => h1.2 hζ.2⟩
  have := hfin.fintype
  have hδ'' : 0 < δ' / 2 / (Fintype.card Z + 1) := by positivity
  choose K₁ L₁ t₁ ht₁ O hO hE using fun ζ : Z =>
    h.exists_isSolvableOn_puncture G f hD ζ.2.1 ζ.2.2 hδ''
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1
    (F.eventually_page_mem_short (by linarith [hD.lt]))
  set R : Set ℂ := Icc ℓ₂ (1 - ℓ₂) ×ℂ Icc (-R₂) R₂
  have hRs : R ⊆ verticalStrip 0 1 := fun ζ hζ => ⟨hℓ₂.trans_le hζ.1.1, by linarith [hζ.1.2]⟩
  -- the points at a distance from the punctures
  set Q : Set (ℂ × S) := {x | x.1 ∈ R ∧ x.2 ∈ points (q x.1)} \
    ⋃ ζ, interior (O ζ) ∩ Prod.snd ⁻¹' V
  have hQc : IsCompact Q := (isCompact_setOf_mem_points (isCompact_Icc.reProdIm isCompact_Icc)
    fun ζ hζ => (h.contMDiffAt ζ (hRs hζ)).continuousAt.continuousWithinAt).diff
      (isOpen_iUnion fun ζ => isOpen_interior.inter (hVo.preimage continuous_snd))
  have hQs (x : ℂ × S) (hx : x ∈ Q) : x.2 ≠ c.symm 0 := by
    obtain ⟨ζ, s⟩ := x
    rintro (rfl : s = c.symm 0)
    let ζ' : Z := ⟨ζ, hRs hx.1.1, hx.1.2⟩
    exact hx.2 (mem_iUnion.2 ⟨ζ', mem_interior_iff_mem_nhds.2 (hO ζ'), hV0⟩)
  obtain ⟨K₀, t₀, ht₀, h₀⟩ := h.exists_isSolvableOn_pages G f hden hQc (fun x hx =>
    ⟨hRs hx.1.1, hx.1.2, hQs x hx⟩) (half_pos hδ')
  obtain ⟨t, ht, ht'⟩ := exists_pos_forall_le ht₁
  obtain ⟨L', hL'⟩ := (finite_range L₁).bddAbove
  refine ⟨|K₀| + |(∑ ζ, |K₁ ζ|)|, L', min t₀ t, lt_min ht₀ ht, fun D J hJ hJ' hDJ => ?_⟩
  obtain ⟨E₀, hE₀, h₀⟩ := h₀ (D.ofLE (min_le_left _ _))
  have h2 := DiscSetting.isInvertibleOn_iUnion (D := D.ofLE (min_le_right t₀ t)) ht' hδ''.le
    (δ' := δ' / 2) (fun ζ => hE ζ ((D.ofLE (min_le_right t₀ t)).ofLE (ht' ζ)) J hJ hJ' hDJ) (by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith)
  refine ⟨_, add_halves δ' ▸ DiscSetting.isInvertibleOn_union (min_le_left _ _) (min_le_right _ _)
    (half_pos hδ').le (half_pos hδ').le hE₀ h2, fun x hx hx' hxμ hxq hxc hp => ?_⟩
  by_cases hxQ : x ∈ Q
  · exact .inl (h₀ x hxQ)
  obtain ⟨ζ, hζ, hζV⟩ := mem_iUnion.1 (by_contra fun h3 => hxQ ⟨⟨⟨hx, abs_le.1 hx'⟩, hxq⟩, h3⟩)
  have h3 := hp (hV _ hζV hxc _ (F.mem_source_narrowPoint h.mem_Ioc ⟨hxμ, hxc⟩).1)
  have h4 : L₁ ζ ≤ L' := hL' ⟨ζ, rfl⟩
  exact .inr (mem_iUnion.2 ⟨ζ, (Icc_subset_Icc (by linarith) (by linarith)).trans h3, x,
    interior_subset hζ, hxq, hxc, rfl⟩)

omit [RiemannSurface S] [Nonempty S] in
/-- **The short orbit**, if it belongs to the curve. -/
private theorem exists_isInvertibleOn_short {t : ℝ}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {J : Set ℝ} {K' L' δ' : ℝ} (hδ' : 0 < δ')
    (h : (∀ s, ∀ t' ∈ J, (t', F.short (s, 0)) ∈ D.region ∧ D.σ t' (F.short (s, 0)) = 0) →
      D.IsInvertibleOn G f {p | Icc (p.1 - L') (p.1 + L') ⊆ J ∧ ∃ s, F.short (s, 0) = p.2} K' δ')
    (hs : (∀ s t', (t', F.short (s, 0)) ∈ D.region → D.σ t' (F.short (s, 0)) ≠ 0) ∨
      ∀ s, ∀ t' ∈ J, (t', F.short (s, 0)) ∈ D.region ∧ D.σ t' (F.short (s, 0)) = 0) :
    ∃ E : Set (ℝ × M), D.IsInvertibleOn G f E |K'| δ' ∧ ∀ p ∈ D.region, D.σ p.1 p.2 = 0 →
      (∃ s, F.short (s, 0) = p.2) → Icc (p.1 - L') (p.1 + L') ⊆ J → p ∈ E := by
  refine hs.elim (fun hs => ⟨∅, ?_, ?_⟩) fun hs => ⟨_,
    (h hs).of_ofLE le_rfl le_rfl (abs_of_pos hδ').le, fun p _ _ hp hpJ => ⟨hpJ, hp⟩⟩
  · have h1 := DiscSetting.IsInvertibleOn.iUnion (D := D) (G := G) (f := f) (ι' := Empty)
      (E := Empty.rec) (K' := Empty.rec) (δ' := Empty.rec) (fun i => i.elim) fun i => i.elim
    have h2 : D.IsInvertibleOn G f ∅ 0 0 := by simpa using h1
    exact DiscSetting.IsInvertibleOn.of_ofLE (D := D) le_rfl h2 (by simp) (by simpa using hδ'.le)
  · rintro ⟨t', y⟩ hp h0 ⟨s, rfl⟩
    exact absurd h0 (hs s t' hp)

/-- **The cover of the surface**: the linearised equation can be solved on an open part that
contains the curve, if this holds for the rays of the handles. -/
private theorem exists_isInvertibleOn_surface (hD : IsPlugDiagram a b c T)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (hden : HasDenseValues F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X) {C δ' : ℝ} (hC : 0 ≤ C) (hδ' : 0 < δ')
    (hl : 10 * g * C / δ' ≤ l) (hray : ∀ {t : ℝ}, t ≤ 1 →
      ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) (j : Fin g ⊕ Fin g), D.IsInvertibleOn G f
        {p | ∃ r ∈ Ioo (a₀ + l) (b₁ + 1), D.field.handle j (spacePoint (r, 0)) = p.2} C (C / l)) :
    ∃ K' L' t : ℝ, 0 < t ∧
      ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) (J : Set ℝ), IsOpen J → J.OrdConnected →
      (∀ p ∈ D.surface, p.2 ∈ F.short.image F.short.radius → p.1 ∈ J → p ∈ D.region) →
      ((∀ s t', (t', F.short (s, 0)) ∈ D.region → D.σ t' (F.short (s, 0)) ≠ 0) ∨
        ∀ s, ∀ t' ∈ J, (t', F.short (s, 0)) ∈ D.region ∧ D.σ t' (F.short (s, 0)) = 0) →
      ∃ E, D.IsInvertibleOn G f E K' δ' ∧ ∀ p ∈ D.region, D.σ p.1 p.2 = 0 →
        (∀ i, p.2 ∉ D.field.handle i '' closedBall 0 (a₀ + l)) →
        (p.2 ∈ F.short.image F.short.radius → Icc (p.1 - L') (p.1 + L') ⊆ J) → p ∈ E := by
  have hη : 0 < δ' / 5 := by positivity
  have hl0 : 0 < l := by linarith [h.nine_le]
  obtain ⟨R, hR⟩ := h.exists_notMem_closedBall hD
  obtain ⟨K₁, R₁, t₁, ht₁, h₁⟩ := exists_isInvertibleOn_ends G f h hη
  obtain ⟨K₂, ℓ₂, t₂, hℓ₂, ht₂, h₂⟩ := exists_isInvertibleOn_edges G f h hden R₁ hη
  have hℓ := h.edge_mem_Ioc.1
  set ℓ₁ := min (ℓ / 4) ℓ₂
  have hℓ₁0 : 0 < ℓ₁ := lt_min (by positivity) hℓ₂
  obtain ⟨K₃, L₃, t₃, ht₃, h₃⟩ := exists_isInvertibleOn_inner G f hD h hden (half_pos hℓ₁0)
    (max R (2 * R₁)) hη
  obtain ⟨K₄, L₄, h₄⟩ := exists_isSolvableOn_core F G f (by linarith [hD.lt]) hη
  obtain ⟨t, ht, ht1, ht2, ht3, ht4, ht5⟩ :
      ∃ t, 0 < t ∧ t ≤ t₁ ∧ t ≤ t₂ ∧ t ≤ t₃ ∧ t ≤ 1 ∧ t ≤ ℓ / 4 :=
    ⟨min (min t₁ t₂) (min t₃ (min 1 (ℓ / 4))), by positivity, by simp, by simp, by simp, by simp,
      by simp⟩
  let K' : Fin 5 → ℝ := ![∑ _ : Fin g ⊕ Fin g, |C|, K₁, K₂, K₃, |K₄|]
  refine ⟨∑ i, |K' i|, max L₃ L₄, t, ht, fun D J hJ hJ' hDJ hs => ?_⟩
  obtain ⟨E₁, hE₁, h₁⟩ := h₁ (D.ofLE ht1)
  obtain ⟨E₂, hE₂, h₂⟩ := h₂ (D.ofLE ht2)
  obtain ⟨E₃, hE₃, h₃⟩ := h₃ (D.ofLE ht3) J hJ hJ' hDJ
  obtain ⟨E₄, hE₄, h₄⟩ := exists_isInvertibleOn_short G f hη (h₄ D J hJ hJ') hs
  have hE₀ := DiscSetting.isInvertibleOn_iUnion (D := D) (fun _ => le_rfl) (by positivity)
    (hray ht4 (D.ofLE le_rfl)) (δ' := δ' / 5) (by
      rw [Fintype.card_sum, Fintype.card_fin, mul_div_assoc', div_le_iff₀ hl0]
      rw [div_le_iff₀ hδ'] at hl
      push_cast
      linarith)
  have hη' := (abs_of_pos hη).le
  have hE := DiscSetting.IsInvertibleOn.iUnion (D := D) (G := G) (f := f) (δ' := fun _ => δ' / 5)
    (E := ![_, E₁, E₂, E₃, E₄]) (K' := fun i => |K' i|) (fun i => ⟨abs_nonneg _, hη.le⟩)
    (Fin.forall_fin_succ.2 ⟨hE₀.of_ofLE (D := D) le_rfl le_rfl hη', Fin.forall_fin_succ.2
      ⟨hE₁.of_ofLE ht1 le_rfl hη', Fin.forall_fin_succ.2 ⟨hE₂.of_ofLE ht2 le_rfl hη',
        Fin.forall_fin_succ.2 ⟨hE₃.of_ofLE ht3 le_rfl hη',
          Fin.forall_fin_one.2 (hE₄.of_ofLE (D := D) le_rfl le_rfl hη')⟩⟩⟩⟩)
  have h5 : ∑ _ : Fin 5, δ' / 5 = δ' := by simp [mul_div_cancel₀]
  refine ⟨_, h5 ▸ hE, fun p hp hσ hi hpJ => mem_iUnion.2 ?_⟩
  have hL {L : ℝ} (hL : L ≤ max L₃ L₄) : Icc (p.1 - L) (p.1 + L) ⊆
      Icc (p.1 - max L₃ L₄) (p.1 + max L₃ L₄) := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨s, h6⟩ | ⟨j, h6⟩ | ⟨h6, h7, h8, h9⟩ | ⟨h6, j, ⟨t', h7, h8⟩ | ⟨r, h7, h8⟩⟩ |
      ⟨x, ⟨h6, h7, h8⟩, h9, h10, rfl⟩ :=
    D.zero_cases h (by linarith [D.le]) (by linarith [min_le_left (ℓ / 4) ℓ₂]) hℓ₁0
      (le_max_right R _) (fun ζ hζ hζR => hR ζ hζ ((le_max_left _ _).trans_lt hζR)) hp hσ hi
  · exact ⟨4, h₄ p hp hσ ⟨s, h6⟩ ((hL (le_max_right _ _)).trans
      (hpJ ⟨(s, 0), by simpa using F.short.radius_pos, h6⟩))⟩
  · exact ⟨0, mem_iUnion.2 ⟨j, h6⟩⟩
  · exact ⟨1, h₁ p h6 h7 h8 h9⟩
  · exact ⟨2, (h₂ j p h6).1 t' ⟨by linarith [h7.1, min_le_right (ℓ / 4) ℓ₂], h7.2⟩ h8⟩
  · exact ⟨2, (h₂ j p h6).2 r h7 h8⟩
  · exact ⟨3, h₃ x h6 h7 h8 h9 h10 fun h11 => (hL (le_max_left _ _)).trans (hpJ h11)⟩

/-- **The linearised equation along the surface of a disc** can be solved up to a small error, with
a bound that does not depend on the scale of the handles, nor on the times `J` at which the region
contains the surface near the short orbit. -/
theorem exists_isSolvable_surface (M S : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (g : ℕ) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ l₀ : ℝ, ∀ {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
    {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
    {X : Fin g ⊕ Fin g → ℂ → ℂ}, IsPlugDiagram a b c T →
    IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X → HasDenseValues F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X →
    l₀ ≤ l → ∀ {m : ℕ} (G : Fin m → ℂ × ℂ → ℂ × S) (f : Fin m → ℂ → ℂ), ∃ K' L' t : ℝ, 0 < t ∧
      ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) (J : Set ℝ) (Z : Set (ℝ × M)),
      IsOpen J → J.OrdConnected →
      (∀ p ∈ D.surface, p.2 ∈ F.short.image F.short.radius → p.1 ∈ J → p ∈ D.region) →
      ((∀ s t', (t', F.short (s, 0)) ∈ D.region → D.σ t' (F.short (s, 0)) ≠ 0) ∨
        ∀ s, ∀ t' ∈ J, (t', F.short (s, 0)) ∈ D.region ∧ D.σ t' (F.short (s, 0)) = 0) →
      IsClosed Z → Z ⊆ D.region → (∀ p ∈ Z, D.σ p.1 p.2 = 0 →
        (∀ i, p.2 ∉ D.field.handle i '' closedBall 0 (a₀ + l)) ∧
        (p.2 ∈ F.short.image F.short.radius → Icc (p.1 - L') (p.1 + L') ⊆ J)) →
      IsSolvable D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot
          (curveRegion D.σ D.radius D.foot Z) (curveRegion D.σ D.radius D.foot D.region) K' δ' ∧
        (HasDenseDuals F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X G f → ∀ s : Fin m → ℝ → M → ℍ[ℝ],
          (∀ i, D.IsDualField (G i) (f i) t (s i)) →
            IsDualSolvable D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot s
              (curveRegion D.σ D.radius D.foot D.region) (curveRegion D.σ D.radius D.foot Z)
              (curveRegion D.σ D.radius D.foot D.region) K' δ') := by
  obtain ⟨C, hC, hray⟩ := exists_isSolvableOn_ray M S g
  refine ⟨10 * g * C / δ', fun {o ι a b c thin T L w d F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X} hD h hden
    hl m G f => ?_⟩
  obtain ⟨K', L', t, ht, hE⟩ := exists_isInvertibleOn_surface G f hD h hden hC hδ' hl (hray h G f)
  refine ⟨K', L', t, ht, fun D J Z hJ hJ' hDJ hs hZ hZ' hZJ => ?_⟩
  obtain ⟨E, hE, hE'⟩ := hE D J hJ hJ' hDJ hs
  have hZE (p : ℝ × M) (hp : p ∈ Z) (h0 : D.σ p.1 p.2 = 0) : p ∈ E :=
    hE' p (hZ' hp) h0 (hZJ p hp h0).1 (hZJ p hp h0).2
  exact ⟨hE.1.isSolvable Z hZ hZ' hZE, fun hG s hs => (hE.2 hG s hs).isDualSolvable Z hZ hZ' hZE⟩

end SeibergWitten.HeegaardPlug
