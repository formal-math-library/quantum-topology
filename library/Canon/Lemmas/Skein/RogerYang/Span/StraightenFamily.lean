/-
Straight ends along an isotopy of generalized framed links.
-/
import Canon.Lemmas.Skein.RogerYang.Span.StraightEnd

/-!
# Straight ends along an isotopy

Along a smooth family of generalized framed links all ends are made straight at once, in charts
centred at the punctures: all bands are narrowed by one factor, and then the ends are straightened
one after another, only next to the ends and keeping every link in its isotopy class.  The
velocities, centres and half-widths of the straight ends depend smoothly on the time.

## Main definitions

* `Skein.RogerYang.Straighten.narrow l`: the rectangle narrowed across by the factor `l`.
* `Skein.RogerYang.Straighten.endCentre`, `Skein.RogerYang.Straighten.endHalfWidth`: the middle
  and the half of the height interval of an end.

## Main statements

* `Skein.RogerYang.Straighten.endPoint_eq_of_finite`: along an isotopy the ends stay over their
  punctures.
* `Skein.RogerYang.Straighten.exists_straight_step`: one end is straightened along a family.
* `Skein.RogerYang.Straighten.exists_straightFamily_on`: some of the ends are straightened along a
  family; `exists_straightFamily`: all of them.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Straighten

/-- The rectangle narrowed across by the factor `l`. -/
def narrow (l : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, l * p.2)

theorem mapsTo_narrow {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (δ : ℝ) :
    MapsTo (narrow l) (endRect δ) (endRect δ) := by
  rintro p ⟨ht, hs⟩
  refine ⟨ht, ?_⟩
  simp only [narrow, mem_Icc] at hs ⊢
  constructor <;> nlinarith [hs.1, hs.2]

theorem mapsTo_narrow_bandRect {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    MapsTo (narrow l) bandRect bandRect :=
  mapsTo_narrow hl hl1 1

theorem narrow_endFlip (l : ℝ) (e : Bool) (p : ℝ × ℝ) :
    narrow l (endFlip e p) = endFlip e (narrow l p) := by
  cases e <;> rfl

/-- The differential of a map of a narrowed end rectangle. -/
theorem fderivWithin_comp_narrow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {δ l : ℝ} (hδ : 0 < δ) (hl : 0 < l) (hl1 : l ≤ 1)
    (hf : DifferentiableOn ℝ f (endRect δ)) {p : ℝ × ℝ} (hp : p ∈ endRect δ) (x : ℝ × ℝ) :
    fderivWithin ℝ (fun q => f (narrow l q)) (endRect δ) p x =
      fderivWithin ℝ f (endRect δ) (narrow l p) (narrow l x) := by
  have hν : HasFDerivAt (narrow l)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (l • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul l)
  have h := (hf _ (mapsTo_narrow hl hl1 δ hp)).hasFDerivWithinAt.comp p hν.hasFDerivWithinAt
    (mapsTo_narrow hl hl1 δ)
  change fderivWithin ℝ (f ∘ narrow l) (endRect δ) p x = _
  rw [h.fderivWithin (uniqueDiffOn_endRect hδ _ hp)]
  rfl

/-- What holds openly where a function vanishes on a compact set holds where it is small. -/
theorem eventually_mem_of_compact {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {S : Set X} (hS : IsCompact S) {f : X → Y} (hf : ContinuousOn f S)
    {W : Set Y} (hW : IsOpen W) {r : X → ℝ} (hr : Continuous r)
    (h : ∀ x ∈ S, r x = 0 → f x ∈ W) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ S, |r x| ≤ δ → f x ∈ W := by
  obtain ⟨O, hO, hOe⟩ := continuousOn_iff'.1 hf W hW
  have hB : IsCompact ((fun x => |r x|) '' (S \ O)) := (hS.diff hO).image hr.abs
  have h0 : (0 : ℝ) ∉ (fun x => |r x|) '' (S \ O) := by
    rintro ⟨x, ⟨hx, hxO⟩, hx0⟩
    exact hxO ((Set.ext_iff.1 hOe x).1 ⟨h x hx (abs_eq_zero.1 hx0), hx⟩).1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hB.isClosed.isOpen_compl.mem_nhds h0)
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ x hx hxδ
  by_contra hne
  refine hball (?_ : |r x| ∈ Metric.ball 0 ε) ⟨x, ⟨hx, fun hxO => hne ?_⟩, rfl⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_abs]
    exact hxδ.trans_lt hδ.2
  · exact ((Set.ext_iff.1 hOe x).2 ⟨hxO, hx⟩).1

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m : ℕ} {χ : Sbar → OpenPartialHomeomorph Sbar ℂ}

/-- The middle of the height interval of an end of a band. -/
def endCentre (A : ℝ × ℝ → Sbar × ℝ) (e : Bool) : ℝ :=
  ((A (endFlip e (0, 1))).2 + (A (endFlip e (0, -1))).2) / 2

/-- The half of the length of the height interval of an end of a band. -/
def endHalfWidth (A : ℝ × ℝ → Sbar × ℝ) (e : Bool) : ℝ :=
  ((A (endFlip e (0, 1))).2 - (A (endFlip e (0, -1))).2) / 2

theorem endFlip_zero_mem_bandRect (e : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    endFlip e (0, s) ∈ bandRect :=
  mapsTo_endFlip e (zero_mk_mem_endRect zero_le_one hs)

/-- An end of an arc lies over a puncture. -/
theorem endPoint_mem {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkParam V c a) (j : Fin m) (e : Bool) : endPoint (a j) e ∈ V :=
  ((h.isArcParam j).mem_iff _ (endFlip_zero_mem_bandRect e (by norm_num))).2
    (by cases e <;> simp [endFlip])

/-- The time-dependent coordinates of an end. -/
theorem contDiffOn_endCoords {b : ℝ → ℝ × ℝ → Sbar × ℝ} {χ₀ : OpenPartialHomeomorph Sbar ℂ}
    {v : Sbar} (hχ : IsEndChart V χ₀ v) (e : Bool) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => b q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ bandRect))
    (hsrc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ endRect δ, (b τ (endFlip e p)).1 ∈ χ₀.source) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => χ₀ (b q.1 (endFlip e q.2)).1)
      (Icc (0 : ℝ) 1 ×ˢ endRect δ) :=
  contMDiffOn_iff_contDiffOn.1 (hχ.contMDiffOn.comp (contMDiff_fst.comp_contMDiffOn
    (hb.comp (contDiff_fst.prodMk ((contDiff_endFlip e).comp contDiff_snd)).contMDiff.contMDiffOn
      fun _ hq => ⟨hq.1, mapsTo_endFlip e (endRect_subset_bandRect hδ1 hq.2)⟩))
    fun _ hq => hsrc _ hq.1 _ hq.2)

/-- The height of a point of a band depends smoothly on the time. -/
theorem contDiffOn_height {b : ℝ → ℝ × ℝ → Sbar × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => b q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ bandRect)) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : ContDiffOn ℝ ∞ (fun τ => (b τ p).2) (Icc 0 1) :=
  contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn
    (hb.comp (contDiff_id.prodMk (contDiff_const (c := p))).contMDiff.contMDiffOn
      fun _ hτ => ⟨hτ, hp⟩))

/-- The rest of a family of links is compact. -/
theorem isCompact_restSet_family {c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ}
    {b : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ}
    (hc : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => c q.1 i q.2)
    (hb : ∀ k, ContinuousOn (fun q : ℝ × ℝ × ℝ => b q.1 k q.2) (Icc (0 : ℝ) 1 ×ˢ bandRect))
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, IsLinkParam V (c τ) (b τ)) (j : Fin m) :
    IsCompact {q : ℝ × Sbar × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ restSet (c q.1) (b q.1) j} := by
  have hI : IsCompact (Icc (0 : ℝ) 1 ×ˢ bandRect) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have he : {q : ℝ × Sbar × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ restSet (c q.1) (b q.1) j} =
      (⋃ i, (fun q : ℝ × ℝ × ℝ => (q.1, c q.1 i q.2)) '' (Icc (0 : ℝ) 1 ×ˢ bandRect)) ∪
        ⋃ (k : Fin m) (_ : k ≠ j),
          (fun q : ℝ × ℝ × ℝ => (q.1, b q.1 k q.2)) '' (Icc (0 : ℝ) 1 ×ˢ bandRect) := by
    ext ⟨τ, x⟩
    simp only [restSet, mem_ofPred_eq, mem_union, mem_iUnion, mem_image, Prod.exists, mem_prod,
      Prod.mk.injEq, bandSet_eq_iUnion]
    constructor
    · rintro ⟨hτ, ⟨i, hi⟩ | ⟨k, hk, t, s, hp, e⟩⟩
      · rw [(h τ hτ).1.band_eq_image_Icc i] at hi
        obtain ⟨⟨t, s⟩, hp, e⟩ := hi
        exact Or.inl ⟨i, τ, t, s, ⟨hτ, hp⟩, rfl, e⟩
      · exact Or.inr ⟨k, hk, τ, t, s, ⟨hτ, hp⟩, rfl, e⟩
    · rintro (⟨i, σ, t, s, ⟨hσ, hp⟩, rfl, e⟩ | ⟨k, hk, σ, t, s, ⟨hσ, hp⟩, rfl, e⟩)
      · exact ⟨hσ, Or.inl ⟨i, (t, s), ⟨trivial, hp.2⟩, e⟩⟩
      · exact ⟨hσ, Or.inr ⟨k, hk, t, s, hp, e⟩⟩
  rw [he]
  exact (isCompact_iUnion fun i => hI.image (continuous_fst.prodMk (hc i))).union
    (isCompact_iUnion fun k => isCompact_iUnion fun _ =>
      hI.image_of_continuousOn (continuous_fst.continuousOn.prodMk (hb k)))

/-- A link with all arcs narrowed by one factor is a link. -/
theorem IsLinkParam.comp_narrow {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkParam V c a) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    IsLinkParam V c fun j => a j ∘ narrow l := by
  have hA : ∀ j, IsArcParam V (a j ∘ narrow l) := fun j => (h.isArcParam j).comp_narrow hl hl1
  obtain ⟨h1, h2, -, -, h5, -, -, -, h9⟩ := h
  refine ⟨h1, h2, fun j => (hA j).contMDiffOn, fun j => (hA j).injective_mfderivWithin,
    fun j j' p hp q hq e => ?_, fun j => (hA j).mem_iff, fun j => (hA j).vertical,
    fun j => (hA j).strictMonoOn, h9.mono_right (iUnion_mono fun j => ?_)⟩
  · obtain ⟨rfl, -⟩ := h5 j j' _ (mapsTo_narrow_bandRect hl hl1 hp) _
      (mapsTo_narrow_bandRect hl hl1 hq) e
    exact ⟨rfl, (hA j).injOn hp hq e⟩
  · rw [image_comp]
    exact image_mono (mapsTo_narrow_bandRect hl hl1).image_subset

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- Narrowing all arcs of a link by one factor is an isotopy. -/
theorem mk_comp_narrow {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkParam V c a) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    LinkClass.mk (linkOf (IsLinkParam.comp_narrow h hl hl1)) = LinkClass.mk (linkOf h) := by
  have hlu : ∀ u, 0 < 1 - Real.smoothTransition u * (1 - l) ∧
      1 - Real.smoothTransition u * (1 - l) ≤ 1 := fun u => by
    constructor <;> nlinarith [Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u]
  refine (Quot.sound ⟨n, m, fun _ => c,
    fun u j => a j ∘ narrow (1 - Real.smoothTransition u * (1 - l)),
    ⟨h.isSmoothBandDeformation_const.1, fun j => ?_⟩,
    fun u _ => IsLinkParam.comp_narrow h (hlu u).1 (hlu u).2, ?_, ?_⟩).symm
  · exact (h.2.2.1 j).comp ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        contDiff_const)).mul (contDiff_snd.comp contDiff_snd))).contMDiff.contMDiffOn
      fun p hp => mapsTo_narrow_bandRect (hlu p.1).1 (hlu p.1).2 hp.2
  · simp [linkOf, narrow, Real.smoothTransition.zero, Function.comp_def]
  · simp [linkOf, narrow, Real.smoothTransition.one, Function.comp_def]

/-- **One end is straightened along a family.**  Every link keeps its class, the other arcs and
the points of this arc away from the end are not moved, and nothing moves at the times at which
the end is straight already. -/
theorem exists_straight_step {c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ}
    {b : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ}
    (hc : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => c q.1 i q.2)
    (hb : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => b q.1 k q.2) (Icc (0 : ℝ) 1 ×ˢ bandRect))
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, IsLinkParam V (c τ) (b τ)) (j : Fin m) (e : Bool)
    {χ₀ : OpenPartialHomeomorph Sbar ℂ} {v : Sbar} (hχ : IsEndChart V χ₀ v)
    (hv : ∀ τ ∈ Icc (0 : ℝ) 1, endPoint (b τ j) e = v) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2))
    (hsrc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ endRect δ, (b τ j (endFlip e p)).1 ∈ χ₀.source)
    {ζ : ℝ → ℂ} (hζc : ContDiffOn ℝ ∞ ζ (Icc 0 1)) (hζ : ∀ τ ∈ Icc (0 : ℝ) 1, ζ τ ≠ 0)
    (hdir : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      ‖fderivWithin ℝ (fun p => χ₀ (b τ j (endFlip e p)).1) (endRect δ) (0, s) (1, 0) - ζ τ‖ ≤
        ‖ζ τ‖ / 4) :
    ∃ b' : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ,
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝ × ℝ => b' q.1 k q.2) (Icc (0 : ℝ) 1 ×ˢ bandRect)) ∧
      (∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, ∃ h' : IsLinkParam V (c τ) (b' τ),
        LinkClass.mk (linkOf h') = LinkClass.mk (linkOf (h τ hτ))) ∧
      (∀ τ k p, k ≠ j ∨ δ ≤ (endFlip e p).1 → b' τ k p = b τ k p) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, (∀ p ∈ endRect δ, straightFst (ζ τ) p ∈ χ₀.target ∧
          b τ j (endFlip e p) = (χ₀.symm (straightFst (ζ τ) p),
            straightSnd (endCentre (b τ j) e) (endHalfWidth (b τ j) e) p)) →
        ∀ k, ∀ p ∈ bandRect, b' τ k p = b τ k p) ∧
      ∃ δ' ∈ Ioc (0 : ℝ) δ, ∀ τ ∈ Icc (0 : ℝ) 1, IsStraightEnd χ₀ (b' τ j ∘ endFlip e) δ' (ζ τ)
        (endCentre (b τ j) e) (endHalfWidth (b τ j) e) := by
  have hδ1 : δ ≤ 1 := hδ.2.trans (by norm_num)
  have hA : ∀ τ ∈ Icc (0 : ℝ) 1, IsArcParam V (b τ j ∘ endFlip e) := fun τ hτ =>
    ((h τ hτ).isArcParam j).comp_endFlip e
  have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ => (q.1, endFlip e q.2)) (Icc (0 : ℝ) 1 ×ˢ bandRect)
      (Icc (0 : ℝ) 1 ×ˢ bandRect) := fun _ hq => ⟨hq.1, mapsTo_endFlip e hq.2⟩
  obtain ⟨𝒜, hsm, h0, harc, hfar, hstay, δ', hδ', hst⟩ := exists_family_straighten
    (A := fun τ => b τ j ∘ endFlip e) hA
    ((hb j).comp (contDiff_fst.prodMk ((contDiff_endFlip e).comp contDiff_snd)).contMDiff.contMDiffOn
      hmaps) hχ hv hδ hsrc
    (fun τ hτ => (IsArcParam.endCoords_deriv (hA τ hτ)
      (χ := χ₀) (by rw [show ((b τ j ∘ endFlip e) (0, 0)).1 = v from hv τ hτ]; exact hχ)
      hδ.1 hδ1 (hsrc τ hτ)).1)
    hζc hζ hdir (isCompact_restSet_family hc (fun k => (hb k).continuousOn) h j)
    (fun τ hτ => by
      rw [image_comp, image_endFlip]
      exact (h τ hτ).disjoint_image_restSet j)
  let b' : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ := fun τ =>
    Function.update (b τ) j (𝒜 (1, τ) ∘ endFlip e)
  have hj : ∀ τ, b' τ j = 𝒜 (1, τ) ∘ endFlip e := fun τ => Function.update_self ..
  have hne : ∀ τ k, k ≠ j → b' τ k = b τ k := fun τ k hk => Function.update_of_ne hk ..
  refine ⟨b', fun k => ?_, fun τ hτ => ?_, fun τ k p hp => ?_, fun τ hτ hS k p hp => ?_,
    δ', hδ', fun τ hτ => ?_⟩
  · rcases eq_or_ne k j with rfl | hk
    · simp only [hj, Function.comp_apply]
      exact hsm.comp ((contDiff_const.prodMk contDiff_fst).prodMk
        ((contDiff_endFlip e).comp contDiff_snd)).contMDiff.contMDiffOn
        fun q hq => ⟨⟨trivial, hq.1⟩, mapsTo_endFlip e hq.2⟩
    · simp only [hne _ k hk]
      exact hb k
  · have hd : ∀ u, Disjoint ((𝒜 (u, τ) ∘ endFlip e) '' bandRect) (restSet (c τ) (b τ) j) :=
      fun u => by rw [image_comp, image_endFlip]; exact (harc u τ hτ).2
    refine ⟨(h τ hτ).update_arc j ((harc 1 τ hτ).1.comp_endFlip e) (hd 1), ?_⟩
    refine mk_eq_of_family (h τ hτ) j (𝒜 := fun u => 𝒜 (u, τ) ∘ endFlip e) ?_ (fun p hp => ?_)
      (fun u => (harc u τ hτ).1.comp_endFlip e) hd
    · exact contMDiffOn_family_endFlip e (𝒜 := fun u => 𝒜 (u, τ))
        (hsm.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contMDiff.contMDiffOn
          fun q hq => ⟨⟨trivial, hτ⟩, hq.2⟩)
    · simp [h0 τ hτ _ (mapsTo_endFlip e hp), endFlip_endFlip]
  · rcases eq_or_ne k j with rfl | hk
    · rw [hj, Function.comp_apply, hfar _ _ (hp.resolve_left fun hh => hh rfl)]
      simp [endFlip_endFlip]
    · rw [hne τ k hk]
  · rcases eq_or_ne k j with rfl | hk
    · rw [hj, Function.comp_apply, hstay 1 τ hτ hS _ (mapsTo_endFlip e hp)]
      simp [endFlip_endFlip]
    · rw [hne τ k hk]
  · have he : b' τ j ∘ endFlip e = 𝒜 (1, τ) := by
      funext p
      simp [hj, endFlip_endFlip]
    rw [he]
    exact hst τ hτ

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- Along a family of links with finitely many punctures every end stays over its puncture. -/
theorem endPoint_eq_of_finite (hV : V.Finite) {c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ}
    (hd : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c a)
    (hl : ∀ τ ∈ Icc (0 : ℝ) 1, IsLinkParam V (c τ) (a τ)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (j : Fin m) (e : Bool) : endPoint (a τ j) e = endPoint (a 0 j) e := by
  exact isPreconnected_Icc.constant_of_mapsTo
    (f := fun τ => endPoint (a τ j) e) (T := V) hV.isDiscrete
    (continuous_fst.comp_continuousOn ((hd.2 j).continuousOn.comp
      (continuous_id.prodMk (continuous_const (y := endFlip e (0, 0)))).continuousOn
      fun _ _ => ⟨trivial, endFlip_zero_mem_bandRect e (by norm_num)⟩))
    (fun σ hσ => endPoint_mem (hl σ hσ) j e) hτ (left_mem_Icc.2 zero_le_one)

/-- **Some straight ends along an isotopy.**  A smooth family of links whose ends stay over their
punctures is followed, in the time reparametrised by the smooth transition, by a smooth family
with the same classes whose ends in `T₀` are straight of one length, with smoothly varying data.
Up to one narrowing it differs from the family only within `ε` of the ends, and at an extreme time
at which the ends in `T₀` are straight it is the narrowing. -/
theorem exists_straightFamily_on (T₀ : Finset (Fin m × Bool)) {c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ}
    (hd : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c a)
    (hl : ∀ τ ∈ Icc (0 : ℝ) 1, IsLinkParam V (c τ) (a τ))
    (hχ : ∀ v ∈ V, IsEndChart V (χ v) v)
    (hpt : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j e, endPoint (a τ j) e = endPoint (a 0 j) e) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (a' : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ) (δ l : ℝ) (ζ : ℝ → Fin m → Bool → ℂ)
      (μ w : ℝ → Fin m → Bool → ℝ),
      δ ∈ Ioc (0 : ℝ) (1 / 2) ∧ l ∈ Ioc (0 : ℝ) 1 ∧
      IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun u => c (Real.smoothTransition u)) a' ∧
      (∀ u, ∃ h' : IsLinkParam V (c (Real.smoothTransition u)) (a' u),
        LinkClass.mk (linkOf h') = LinkClass.mk (linkOf (hl (Real.smoothTransition u)
          ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩))) ∧
      (∀ u j e, endPoint (a' u j) e = endPoint (a 0 j) e) ∧
      (∀ j e, ContDiff ℝ ∞ (fun u => ζ u j e) ∧ ContDiff ℝ ∞ (fun u => μ u j e) ∧
        ContDiff ℝ ∞ fun u => w u j e) ∧
      (∀ u, ∀ q ∈ T₀, IsStraightEnd (χ (endPoint (a 0 q.1) q.2)) (a' u q.1 ∘ endFlip q.2) δ
        (ζ u q.1 q.2) (μ u q.1 q.2) (w u q.1 q.2)) ∧
      (∀ τ ∈ ({0, 1} : Set ℝ), (∀ q ∈ T₀, HasStraightEnd χ (a τ) q.1 q.2) →
        ∀ j, ∀ p ∈ bandRect, a' τ j p = a τ j (p.1, l * p.2)) ∧
      ∀ u j p, ε ≤ p.1 → p.1 ≤ 1 - ε →
        a' u j p = a (Real.smoothTransition u) j (p.1, l * p.2) := by
  classical
  let v : Fin m → Bool → Sbar := fun j e => endPoint (a 0 j) e
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hvχ : ∀ j e, IsEndChart V (χ (v j e)) (v j e) := fun j e =>
    hχ _ (endPoint_mem (hl 0 hI0) j e)
  have hA : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j e, IsArcParam V (a τ j ∘ endFlip e) := fun τ hτ j e =>
    ((hl τ hτ).isArcParam j).comp_endFlip e
  have ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => a q.1 j q.2) (Icc (0 : ℝ) 1 ×ˢ bandRect) := fun j =>
    (hd.2 j).mono (prod_mono (subset_univ _) le_rfl)
  have hev : ∀ j e, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ endRect δ,
      (a τ j (endFlip e p)).1 ∈ (χ (v j e)).source := fun j e => by
    filter_upwards [eventually_mem_of_compact
      (isCompact_Icc.prod (isCompact_endRect 1)) (W := (χ (v j e)).source)
      (f := fun q : ℝ × ℝ × ℝ => (a q.1 j (endFlip e q.2)).1)
      (continuous_fst.comp_continuousOn ((ha j).continuousOn.comp
        (continuous_fst.prodMk ((contDiff_endFlip e).continuous.comp continuous_snd)).continuousOn
        fun _ hq => ⟨hq.1, mapsTo_endFlip e hq.2⟩))
      (χ (v j e)).open_source (r := fun q : ℝ × ℝ × ℝ => q.2.1)
      (continuous_fst.comp continuous_snd) (fun q hq h0 => by
        obtain ⟨τ, t, s⟩ := q
        change t = 0 at h0
        subst h0
        change ((a τ j ∘ endFlip e) (0, s)).1 ∈ _
        rw [(hA τ hq.1 j e).vertical 0 (by simp) s hq.2.2,
          show ((a τ j ∘ endFlip e) (0, 0)).1 = v j e from hpt τ hq.1 j e]
        exact (hvχ j e).mem_source),
      Ioo_mem_nhdsGT zero_lt_one] with δ hδ hδ' τ hτ p hp
    exact hδ (τ, p) ⟨hτ, endRect_mono hδ'.2.le hp⟩ ((abs_of_nonneg hp.1.1).trans_le hp.1.2)
  have hstr : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j e, ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasStraightEnd χ (a τ) j e →
      ∃ ζ₀ μ₀ w₀, IsStraightEnd (χ (v j e)) (a τ j ∘ endFlip e) δ ζ₀ μ₀ w₀ := fun τ hτ j e => by
    by_cases hs : HasStraightEnd χ (a τ) j e
    · obtain ⟨δ₁, ζ₀, μ₀, w₀, -, hst⟩ := hs
      rw [hpt τ hτ j e] at hst
      filter_upwards [Ioo_mem_nhdsGT hst.1.1] with δ hδ _
      exact ⟨ζ₀, μ₀, w₀, hst.mono hδ.1 hδ.2.le⟩
    · exact Eventually.of_forall fun _ h => absurd h hs
  obtain ⟨δ₀, hsrc, hst0, hst1, hδ0, hδε⟩ :=
    ((eventually_all.2 fun j => eventually_all.2 (hev j)).and
      ((eventually_all.2 fun j => eventually_all.2 (hstr 0 hI0 j)).and
        ((eventually_all.2 fun j => eventually_all.2
          (hstr 1 (right_mem_Icc.2 zero_le_one) j)).and
          (Ioo_mem_nhdsGT (lt_min hε one_half_pos) :
            ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (min ε (1 / 2)))))).exists
  have hδ : δ₀ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hδ0, hδε.le.trans (min_le_right _ _)⟩
  have hδ1 : δ₀ ≤ 1 := hδ.2.trans (by norm_num)
  -- the velocities
  set S : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ endRect δ₀
  have hU : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_endRect hδ.1)
  let z : Fin m → Bool → ℝ → ℝ × ℝ → ℂ := fun j e τ p => χ (v j e) (a τ j (endFlip e p)).1
  have hz : ∀ j e, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => z j e q.1 q.2) S := fun j e =>
    contDiffOn_endCoords (hvχ j e) e hδ1 (ha j) (hsrc j e)
  let D : Fin m → Bool → ℝ × ℝ → ℂ := fun j e q =>
    fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => z j e q.1 q.2) S (q.1, 0, q.2) (0, 1, 0)
  have hDc : ∀ j e, ContDiffOn ℝ ∞ (D j e) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun j e =>
    (((hz j e).fderivWithin hU (m := ∞) le_rfl).comp
      (contDiff_fst.prodMk ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd)).contDiffOn
      fun q hq => ⟨hq.1, zero_mk_mem_endRect hδ.1.le hq.2⟩).clm_apply contDiffOn_const
  have hDp : ∀ j e, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      fderivWithin ℝ (z j e τ) (endRect δ₀) (0, s) (1, 0) = D j e (τ, s) := fun j e τ hτ s hs =>
    fderivWithin_partial hδ.1 (hz j e) hτ (zero_mk_mem_endRect hδ.1.le hs) _
  let ζ : ℝ → Fin m → Bool → ℂ := fun τ j e => D j e (τ, 0)
  have hζc : ∀ j e, ContDiffOn ℝ ∞ (fun τ => ζ τ j e) (Icc 0 1) := fun j e =>
    (hDc j e).comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contDiffOn
      fun τ hτ => ⟨hτ, by norm_num⟩
  have hζ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j e, ζ τ j e ≠ 0 := fun τ hτ j e => by
    have h := ((hA τ hτ j e).endCoords_deriv (χ := χ (v j e))
      (by rw [show ((a τ j ∘ endFlip e) (0, 0)).1 = v j e from hpt τ hτ j e]; exact hvχ j e)
      hδ.1 hδ1 (hsrc j e τ hτ)).2 0 (by norm_num)
    exact fun h0 => h ((hDp j e τ hτ 0 (by norm_num)).trans h0)
  -- the narrowing
  have hlev : ∀ j e, ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, |s| ≤ l →
      ‖D j e (τ, s) - ζ τ j e‖ ≤ ‖ζ τ j e‖ / 4 := fun j e => by
    filter_upwards [eventually_mem_of_compact (isCompact_Icc.prod isCompact_Icc)
      (f := fun q : ℝ × ℝ => ‖D j e q - ζ q.1 j e‖ - ‖ζ q.1 j e‖ / 4)
      (((hDc j e).continuousOn.sub ((hζc j e).continuousOn.comp continuous_fst.continuousOn
        fun q hq => hq.1)).norm.sub
        (((hζc j e).continuousOn.comp continuous_fst.continuousOn fun q hq => hq.1).norm.div_const 4))
      (isOpen_Iio (a := (0 : ℝ))) (r := fun q : ℝ × ℝ => q.2) continuous_snd (fun q hq h0 => by
        obtain ⟨τ, s⟩ := q
        change s = 0 at h0
        subst h0
        simp [ζ, norm_pos_iff, hζ τ hq.1 j e])] with l hl τ hτ s hs hsl
    have := hl (τ, s) ⟨hτ, hs⟩ hsl
    simp only [mem_Iio] at this
    linarith
  obtain ⟨l, hdirl, hl0, hl1⟩ := ((eventually_all.2 fun j => eventually_all.2 (hlev j)).and
    (Ioo_mem_nhdsGT zero_lt_one : ∀ᶠ l in 𝓝[>] (0 : ℝ), l ∈ Ioo (0 : ℝ) 1)).exists
  let a₁ : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ := fun τ j => a τ j ∘ narrow l
  have ha₁ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => a₁ q.1 j q.2) (Icc (0 : ℝ) 1 ×ˢ bandRect) := fun j =>
    (ha j).comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))).contMDiff.contMDiffOn
      fun _ hq => ⟨hq.1, mapsTo_narrow_bandRect hl0 hl1.le hq.2⟩
  let μ : ℝ → Fin m → Bool → ℝ := fun τ j e => endCentre (a₁ τ j) e
  let w : ℝ → Fin m → Bool → ℝ := fun τ j e => endHalfWidth (a₁ τ j) e
  have hflip : ∀ τ j e p, a₁ τ j (endFlip e p) = a τ j (endFlip e (narrow l p)) :=
    fun τ j e p => congrArg (a τ j) (narrow_endFlip l e p)
  have hdir₁ : ∀ j e, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      ‖fderivWithin ℝ (fun p => χ (v j e) (a₁ τ j (endFlip e p)).1) (endRect δ₀) (0, s) (1, 0) -
        ζ τ j e‖ ≤ ‖ζ τ j e‖ / 4 := fun j e τ hτ s hs => by
    have hls : l * s ∈ Icc (-1 : ℝ) 1 :=
      (mapsTo_narrow_bandRect hl0 hl1.le (zero_mk_mem_endRect zero_le_one hs)).2
    simp only [hflip]
    rw [fderivWithin_comp_narrow (f := z j e τ) hδ.1 hl0 hl1.le
      (fun p hp => (hasFDerivWithinAt_partial (hz j e) hτ hp).differentiableWithinAt)
      (zero_mk_mem_endRect hδ.1.le hs)]
    simp only [narrow, mul_zero]
    rw [hDp j e τ hτ _ hls]
    refine hdirl j e τ hτ _ hls ?_
    rw [abs_mul, abs_of_pos hl0]
    exact mul_le_of_le_one_right hl0.le (abs_le.2 hs)
  have hstraight : ∀ τ ∈ ({0, 1} : Set ℝ), ∀ j e, HasStraightEnd χ (a τ) j e →
      ∀ p ∈ endRect δ₀, straightFst (ζ τ j e) p ∈ (χ (v j e)).target ∧
        a₁ τ j (endFlip e p) = ((χ (v j e)).symm (straightFst (ζ τ j e) p),
          straightSnd (μ τ j e) (w τ j e) p) := by
    intro τ hτ j e hS p hp
    have hτI : τ ∈ Icc (0 : ℝ) 1 := by rcases hτ with rfl | rfl <;> norm_num
    obtain ⟨ζ₀, μ₀, w₀, hst⟩ : ∃ ζ₀ μ₀ w₀,
        IsStraightEnd (χ (v j e)) (a τ j ∘ endFlip e) δ₀ ζ₀ μ₀ w₀ := by
      rcases hτ with rfl | rfl
      exacts [hst0 j e hS, hst1 j e hS]
    have hval : ∀ q ∈ endRect δ₀, straightFst ζ₀ q ∈ (χ (v j e)).target ∧
        a₁ τ j (endFlip e q) = ((χ (v j e)).symm (straightFst ζ₀ q),
          straightSnd μ₀ (w₀ * l) q) := fun q hq => by
      rw [hflip]
      exact (IsStraightEnd.comp_narrow hst hl0 hl1.le).2.2.2 q hq
    have hz0 : ζ τ j e = ζ₀ := by
      have h0 := zero_mk_mem_endRect (s := (0 : ℝ)) hδ.1.le (by norm_num)
      have hzq : EqOn (z j e τ) (fun q : ℝ × ℝ => q.1 • ζ₀) (endRect δ₀) := fun q hq => by
        simp only [z]
        rw [show a τ j (endFlip e q) = _ from (hst.2.2.2 q hq).2]
        exact (χ (v j e)).right_inv (hst.2.2.2 q hq).1
      change D j e (τ, 0) = ζ₀
      rw [← hDp j e τ hτI 0 (by norm_num), fderivWithin_congr hzq (hzq h0),
        (show HasFDerivWithinAt (fun q : ℝ × ℝ => q.1 • ζ₀)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ζ₀) (endRect δ₀) (0, 0) from
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ζ₀).hasFDerivWithinAt).fderivWithin
          (uniqueDiffOn_endRect hδ.1 _ h0)]
      simp
    have hval' : ∀ s ∈ Icc (-1 : ℝ) 1, (a₁ τ j (endFlip e (0, s))).2 = μ₀ + w₀ * l * s :=
      fun s hs => congrArg Prod.snd (hval _ (zero_mk_mem_endRect hδ.1.le hs)).2
    have hμ : μ τ j e = μ₀ := by
      simp only [μ, endCentre, hval' 1 (by norm_num), hval' (-1) (by norm_num)]
      ring
    have hw : w τ j e = w₀ * l := by
      simp only [w, endHalfWidth, hval' 1 (by norm_num), hval' (-1) (by norm_num)]
      ring
    rw [hz0, hμ, hw]
    exact hval p hp
  -- the ends, one after another
  suffices H : ∀ T : Finset (Fin m × Bool), T ⊆ T₀ → ∃ b : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ,
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝ × ℝ => b q.1 j q.2) (Icc (0 : ℝ) 1 ×ˢ bandRect)) ∧
      (∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, ∃ h' : IsLinkParam V (c τ) (b τ),
        LinkClass.mk (linkOf h') = LinkClass.mk (linkOf (hl τ hτ))) ∧
      (∀ τ j e, (j, e) ∉ T → ∀ p ∈ endRect δ₀, b τ j (endFlip e p) = a₁ τ j (endFlip e p)) ∧
      (∀ τ j p, δ₀ ≤ p.1 → p.1 ≤ 1 - δ₀ → b τ j p = a₁ τ j p) ∧
      (∀ τ ∈ ({0, 1} : Set ℝ), (∀ q ∈ T₀, HasStraightEnd χ (a τ) q.1 q.2) →
        ∀ j, ∀ p ∈ bandRect, b τ j p = a₁ τ j p) ∧
      ∃ δ ∈ Ioc (0 : ℝ) δ₀, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ T, IsStraightEnd (χ (v q.1 q.2))
        (b τ q.1 ∘ endFlip q.2) δ (ζ τ q.1 q.2) (μ τ q.1 q.2) (w τ q.1 q.2) by
    obtain ⟨b, hb, hbL, hout, hmid, hkeep, δ, hδ', hbs⟩ := H T₀ subset_rfl
    let θ : ℝ → ℝ := Real.smoothTransition
    have hθ : ∀ u, θ u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    have hθc : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
    have hst' : ∀ u, ∀ q ∈ T₀, IsStraightEnd (χ (v q.1 q.2)) (b (θ u) q.1 ∘ endFlip q.2) δ
        (ζ (θ u) q.1 q.2) (μ (θ u) q.1 q.2) (w (θ u) q.1 q.2) := fun u => hbs _ (hθ u)
    have hh : ∀ j p, p ∈ bandRect → ContDiff ℝ ∞ fun u => (a₁ (θ u) j p).2 := fun j p hp =>
      contDiffOn_univ.1 ((contDiffOn_height (b := fun τ => a₁ τ j) (ha₁ j) hp).comp hθc.contDiffOn fun u _ => hθ u)
    refine ⟨fun u => b (θ u), δ, l, fun u => ζ (θ u), fun u => μ (θ u), fun u => w (θ u),
      ⟨hδ'.1, hδ'.2.trans hδ.2⟩, ⟨hl0, hl1.le⟩, ⟨fun i => ?_, fun j => ?_⟩,
      fun u => hbL _ (hθ u), fun u j e => ?_, fun j e => ⟨?_, ?_, ?_⟩, hst',
      fun τ hτ hS j p hp => ?_, fun u j p hp hp' => ?_⟩
    · exact (hd.1 i).comp ((hθc.comp contDiff_fst).prodMk contDiff_snd).contMDiff
    · exact (hb j).comp ((hθc.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
        fun q hq => ⟨hθ _, hq.2⟩
    · by_cases hje : (j, e) ∉ T₀
      · change (b (θ u) j (endFlip e (0, 0))).1 = endPoint (a 0 j) e
        rw [hout _ j e hje _ (zero_mk_mem_endRect (s := (0 : ℝ)) hδ.1.le (by norm_num)), hflip]
        simp only [narrow, mul_zero]
        exact hpt _ (hθ u) j e
      obtain ⟨-, -, -, hs⟩ := hst' u (j, e) (not_not.1 hje)
      have h := (hs _ (zero_mk_mem_endRect (s := (0 : ℝ)) hδ'.1.le (by norm_num))).2
      change ((b (θ u) j ∘ endFlip e) (0, 0)).1 = v j e
      rw [h]
      change (χ (v j e)).symm ((0 : ℝ) • ζ (θ u) j e) = v j e
      rw [zero_smul, ← (hvχ j e).map_self, (χ (v j e)).left_inv (hvχ j e).mem_source]
    · exact contDiffOn_univ.1 ((hζc j e).comp hθc.contDiffOn fun u _ => hθ u)
    · exact ((hh j _ (endFlip_zero_mem_bandRect e (by norm_num))).add
        (hh j _ (endFlip_zero_mem_bandRect e (by norm_num)))).div_const 2
    · exact ((hh j _ (endFlip_zero_mem_bandRect e (by norm_num))).sub
        (hh j _ (endFlip_zero_mem_bandRect e (by norm_num)))).div_const 2
    · have hθτ : θ τ = τ := by rcases hτ with rfl | rfl <;> simp [θ]
      change b (θ τ) j p = a₁ τ j p
      rw [hθτ]
      exact hkeep τ hτ hS j p hp
    · exact hmid _ j p ((hδε.le.trans (min_le_left _ _)).trans hp)
        (by linarith [hδε, min_le_left ε (1 / 2)])
  intro T hT
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨a₁, ha₁, fun τ hτ => ⟨_, mk_comp_narrow (hl τ hτ) hl0 hl1.le⟩, fun _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, δ₀, ⟨hδ.1, le_rfl⟩,
      fun _ _ q hq => absurd hq (Finset.notMem_empty q)⟩
  | insert q T hqT ih =>
    obtain ⟨j, e⟩ := q
    obtain ⟨b, hb, hbL, hout, hmid, hkeep, δ, hδ', hbs⟩ := ih fun x hx => hT (Finset.mem_insert_of_mem hx)
    choose hbP hbM using hbL
    have hje : ∀ τ, ∀ p ∈ endRect δ₀, b τ j (endFlip e p) = a₁ τ j (endFlip e p) := fun τ =>
      hout τ j e hqT
    have hend : ∀ τ, ∀ s ∈ Icc (-1 : ℝ) 1,
        b τ j (endFlip e (0, s)) = a₁ τ j (endFlip e (0, s)) := fun τ s hs =>
      hje τ _ (zero_mk_mem_endRect hδ.1.le hs)
    have hμw : ∀ τ, endCentre (b τ j) e = μ τ j e ∧ endHalfWidth (b τ j) e = w τ j e := fun τ => by
      simp only [μ, w, endCentre, endHalfWidth, hend τ 1 (by norm_num), hend τ (-1) (by norm_num),
        and_self]
    obtain ⟨b', hb', hbL', hfix, hstay, δ', hδ'', hst⟩ := exists_straight_step
      (fun i => (hd.1 i).continuous) hb hbP j e (hvχ j e)
      (fun τ hτ => by
        rw [endPoint, hend τ 0 (by norm_num), hflip]
        simp only [narrow, mul_zero]
        exact hpt τ hτ j e)
      hδ (fun τ hτ p hp => by
        rw [hje τ p hp, hflip]
        exact hsrc j e τ hτ _ (mapsTo_narrow hl0 hl1.le _ hp))
      (hζc j e) (fun τ hτ => hζ τ hτ j e)
      (fun τ hτ s hs => by
        have h0 := zero_mk_mem_endRect hδ.1.le hs
        rw [fderivWithin_congr (f := fun p => χ (v j e) (a₁ τ j (endFlip e p)).1)
          (fun p hp => by simp only [hje τ p hp]) (by simp only [hje τ _ h0])]
        exact hdir₁ j e τ hτ s hs)
    have hother : ∀ τ k e', (k, e') ≠ (j, e) → ∀ p : ℝ × ℝ, p.1 ≤ δ₀ →
        b' τ k (endFlip e' p) = b τ k (endFlip e' p) := fun τ k e' hne p hp => by
      refine hfix τ k _ ?_
      rcases eq_or_ne k j with rfl | hk
      · right
        have : e' ≠ e := fun h => hne (by rw [h])
        have h1 : (endFlip e (endFlip e' p)).1 = 1 - p.1 := by
          revert this
          cases e <;> cases e' <;> simp [endFlip]
        rw [h1]
        linarith [hδ.2]
      · exact Or.inl hk
    refine ⟨b', hb', fun τ hτ => ?_, fun τ k e' hne p hp => ?_, fun τ k p hp hp' => ?_,
      fun τ hτ hS k p hp => ?_, min δ δ', ⟨lt_min hδ'.1 hδ''.1, (min_le_left _ _).trans hδ'.2⟩,
      fun τ hτ q hq => ?_⟩
    · obtain ⟨h', hm⟩ := hbL' τ hτ
      exact ⟨h', hm.trans (hbM τ hτ)⟩
    · rw [Finset.mem_insert, not_or] at hne
      rw [hother τ k e' hne.1 p hp.1.2, hout τ k e' hne.2 p hp]
    · rw [hfix τ k p (Or.inr ?_), hmid τ k p hp hp']
      cases e <;> simp [endFlip] <;> linarith
    · have hτI : τ ∈ Icc (0 : ℝ) 1 := by rcases hτ with rfl | rfl <;> norm_num
      rw [hstay τ hτI (fun p' hp'' => by
        rw [hje τ p' hp'', (hμw τ).1, (hμw τ).2]
        exact hstraight τ hτ j e (hS _ (hT (Finset.mem_insert_self _ _))) p' hp'') k p hp, hkeep τ hτ hS k p hp]
    · rcases Finset.mem_insert.1 hq with rfl | hqT'
      · rw [← (hμw τ).1, ← (hμw τ).2]
        exact (hst τ hτ).mono (lt_min hδ'.1 hδ''.1) (min_le_right _ _)
      · obtain ⟨k, e'⟩ := q
        have hne : (k, e') ≠ (j, e) := fun h => hqT (h ▸ hqT')
        obtain ⟨g1, g2, g3, g4⟩ :=
          (hbs τ hτ _ hqT').mono (lt_min hδ'.1 hδ''.1) (min_le_left δ δ')
        refine ⟨g1, g2, g3, fun p hp => ⟨(g4 p hp).1, ?_⟩⟩
        rw [Function.comp_apply,
          hother τ k e' hne p (hp.1.2.trans ((min_le_left _ _).trans hδ'.2))]
        exact (g4 p hp).2

/-- **Straight ends along an isotopy.**  A smooth family of links whose ends stay over their
punctures is followed, in the time reparametrised by the smooth transition, by a smooth family
with the same classes all whose ends are straight of one length, with smoothly varying data.  Up
to one narrowing it differs from the family only within `ε` of the ends, and at an extreme time at
which all ends are straight it is the narrowing. -/
theorem exists_straightFamily {c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ}
    (hd : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c a)
    (hl : ∀ τ ∈ Icc (0 : ℝ) 1, IsLinkParam V (c τ) (a τ))
    (hχ : ∀ v ∈ V, IsEndChart V (χ v) v)
    (hpt : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j e, endPoint (a τ j) e = endPoint (a 0 j) e) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (a' : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ) (δ l : ℝ) (ζ : ℝ → Fin m → Bool → ℂ)
      (μ w : ℝ → Fin m → Bool → ℝ),
      δ ∈ Ioc (0 : ℝ) (1 / 2) ∧ l ∈ Ioc (0 : ℝ) 1 ∧
      IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun u => c (Real.smoothTransition u)) a' ∧
      (∀ u, ∃ h' : IsLinkParam V (c (Real.smoothTransition u)) (a' u),
        LinkClass.mk (linkOf h') = LinkClass.mk (linkOf (hl (Real.smoothTransition u)
          ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩))) ∧
      (∀ u j e, endPoint (a' u j) e = endPoint (a 0 j) e) ∧
      (∀ j e, ContDiff ℝ ∞ (fun u => ζ u j e) ∧ ContDiff ℝ ∞ (fun u => μ u j e) ∧
        ContDiff ℝ ∞ fun u => w u j e) ∧
      (∀ u j e, IsStraightEnd (χ (endPoint (a 0 j) e)) (a' u j ∘ endFlip e) δ (ζ u j e)
        (μ u j e) (w u j e)) ∧
      (∀ τ ∈ ({0, 1} : Set ℝ), (∀ j e, HasStraightEnd χ (a τ) j e) →
        ∀ j, ∀ p ∈ bandRect, a' τ j p = a τ j (p.1, l * p.2)) ∧
      ∀ u j p, ε ≤ p.1 → p.1 ≤ 1 - ε →
        a' u j p = a (Real.smoothTransition u) j (p.1, l * p.2) := by
  obtain ⟨a', δ, l, ζ, μ, w, h₁, h₂, h₃, h₄, h₅, h₆, hst, hkeep, hmid⟩ :=
    exists_straightFamily_on Finset.univ hd hl hχ hpt hε
  exact ⟨a', δ, l, ζ, μ, w, h₁, h₂, h₃, h₄, h₅, h₆,
    fun u j e => hst u (j, e) (Finset.mem_univ _),
    fun τ hτ hS => hkeep τ hτ fun q _ => hS q.1 q.2, hmid⟩

end Skein.RogerYang.Straighten
