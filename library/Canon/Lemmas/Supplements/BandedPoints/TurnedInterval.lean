/-
Tangles between two banded points, one of whose intervals is turned round on one side of a gluing.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.DirectedLinks
import Canon.Lemmas.Skein.Relative.EitherWay
import Canon.Lemmas.Skein.RelativeClosed
import Canon.Lemmas.WRT.PointStateSpace.Cables

/-!
# A turned interval makes a Möbius band

A banded point of a surface is a directed interval, and the bands of a tangle respect the
directions.  So two tangles which end at the same banded points from the two sides of a gluing make
a framed link.  Here two banded points of colour one carry an arc on either side of a gluing, and
one of the two intervals is turned round for the arc on one side only.  Then the two arcs make a
band with an odd number of half twists, a Möbius band, and the union is never a framed link.

## Main results

* `Supplements.exists_rectangle`: the rectangle of a relative framed link with two framed points.
* `Supplements.coe_ne_union_of_isGluing`: two links which end at two intervals from the two sides
  of a gluing, with an odd number of turned intervals, do not make a framed link.
* `Supplements.coe_ne_union_of_isTangle`: the same for tangles at two banded points.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

section Rectangle

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N : Set W} {n m : ℕ} {ξ : Fin 2 → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W}

/-- **The rectangle of a relative framed link with two framed points.**  It runs from the first
framed point, against its direction, to the second one, along its direction. -/
theorem exists_rectangle (h : IsRelLinkParam I N ξ b a) :
    ∃ r : ℝ × ℝ → W, arcSet a = r '' bandRect ∧ ContinuousOn r bandRect ∧ InjOn r bandRect ∧
      (∀ p ∈ bandRect, r p ∈ regionBoundary I N → p.1 = 0 ∨ p.1 = 1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, r (0, t) = ξ 0 (-t) ∧ r (1, t) = ξ 1 t := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have z0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨left_mem_Icc.2 zero_le_one, hz⟩
  have z1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨right_mem_Icc.2 zero_le_one, hz⟩
  have hinj := h.2.2.2.2.1
  -- the two ends of a rectangle are different framed points
  have hends : ∀ j, ∃ i i', i ≠ i' ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i (-t) ∧ a j (1, t) = ξ i' t := fun j => by
    obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
    refine ⟨i, i', ?_, hi⟩
    rintro rfl
    have h0 := hi 0 hz
    rw [neg_zero] at h0
    exact zero_ne_one (congrArg Prod.fst (hinj j j _ z0 _ z1 (h0.1.trans h0.2.symm)).2)
  have hcentre : ∀ j, a j (0, 0) = ξ 0 0 ∨ a j (1, 0) = ξ 0 0 := fun j => by
    obtain ⟨i, i', hne, hi⟩ := hends j
    have h0 := hi 0 hz
    rw [neg_zero] at h0
    rcases (by omega : i = 0 ∨ i' = 0) with rfl | rfl
    · exact Or.inl h0.1
    · exact Or.inr h0.2
  obtain ⟨j, -⟩ := h.2.2.2.2.2.2.2.2 0
  have hj : ∀ j', j' = j := fun j' => by
    rcases hcentre j with h1 | h1 <;> rcases hcentre j' with h2 | h2
    · exact (hinj _ _ _ z0 _ z0 (h2.trans h1.symm)).1
    · exact (hinj _ _ _ z1 _ z0 (h2.trans h1.symm)).1
    · exact (hinj _ _ _ z0 _ z1 (h2.trans h1.symm)).1
    · exact (hinj _ _ _ z1 _ z1 (h2.trans h1.symm)).1
  have hset : arcSet a = a j '' bandRect := by
    ext x
    constructor
    · rintro ⟨j', s, t, hs0, hs1, ht, rfl⟩
      rw [hj j']
      exact ⟨(s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, hp, rfl⟩
      exact ⟨j, s, t, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
  have hc : ContinuousOn (a j) bandRect := (h.2.2.1 j).continuousOn
  have hi : InjOn (a j) bandRect := fun p hp q hq he => (hinj j j p hp q hq he).2
  have hb : ∀ p ∈ bandRect, a j p ∈ regionBoundary I N → p.1 = 0 ∨ p.1 = 1 := fun p hp =>
    (h.2.2.2.2.2.2.1 j p hp).2.1
  obtain ⟨i, i', hne, he⟩ := hends j
  rcases (by omega : (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨a j, hset, hc, hi, hb, he⟩
  · -- the rectangle is turned by half a turn
    let ρ : ℝ × ℝ → ℝ × ℝ := fun p => (1 - p.1, -p.2)
    have hρ : MapsTo ρ bandRect bandRect := fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
    have hρρ : ∀ p, ρ (ρ p) = p := fun p => Prod.ext (sub_sub_cancel _ _) (neg_neg _)
    have hρc : Continuous ρ := by fun_prop
    refine ⟨a j ∘ ρ, ?_, hc.comp hρc.continuousOn hρ, fun p hp q hq hpq => ?_, fun p hp hpb => ?_,
      fun t ht => ?_⟩
    · rw [hset, image_comp]
      refine congrArg (a j '' ·) (Subset.antisymm (fun p hp => ⟨ρ p, hρ hp, hρρ p⟩) ?_)
      exact image_subset_iff.2 hρ
    · rw [← hρρ p, ← hρρ q, hi (hρ hp) (hρ hq) hpq]
    · rcases hb _ (hρ hp) hpb with h1 | h1
      · exact Or.inr (by linarith [show 1 - p.1 = 0 from h1])
      · exact Or.inl (by linarith [show 1 - p.1 = 1 from h1])
    · have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
      refine ⟨?_, ?_⟩
      · rw [← (he (-t) ht').2]
        exact congrArg (a j) (Prod.ext (sub_zero _) rfl)
      · rw [← neg_neg t, ← (he (-t) ht').1, neg_neg]
        exact congrArg (a j) (Prod.ext (sub_self _) rfl)

end Rectangle

section Gluing

open BordismB Skein

variable {m : ℕ} {M S R : ClosedOrientedManifold m} {W₁ : BordismB M S} {W₂ : BordismB S R}
  {X : BordismB M R} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- **Two intervals, an odd number of which is turned round on one side of a gluing.**  Let two
relative framed links end at two intervals from the two sides of a gluing, each for directions of
its own, and let these directions differ at exactly one of the two intervals.  Then the two
rectangles make a Möbius band, and the union of the links is not a framed link. -/
theorem coe_ne_union_of_isGluing (h : IsGluing W₁ W₂ X j₁ j₂) {σ : Fin 2 → ℝ → S.carrier}
    {δ ε : Fin 2 → ℝ} (hδ : ∀ i, |δ i| = 1) (hε : ∀ i, |ε i| = 1)
    (hs : δ 0 * ε 0 * (δ 1 * ε 1) = -1) {L : Set W₁.carrier} {K : Set W₂.carrier}
    (hL : Skein.Directed.IsRelLink (𝓡∂ (m + 1)) univ
      (fun i t => W₁.outCollar (halfLineMk 0, σ i (δ i * t))) L)
    (hK : Skein.Directed.IsRelLink (𝓡∂ (m + 1)) univ
      (fun i t => W₂.inCollar (halfLineMk 0, σ i (ε i * t))) K)
    (LX : Skein.FramedLink (𝓡∂ (m + 1)) X.carrier) :
    (LX : Set X.carrier) ≠ j₁ '' L ∪ j₂ '' K := by
  intro hLX
  obtain ⟨n₁, m₁, b₁, a₁, hp₁, rfl⟩ := hL
  obtain ⟨n₂, m₂, b₂, a₂, hp₂, rfl⟩ := hK
  obtain ⟨r₁, hr₁, hc₁, hi₁, hb₁, he₁⟩ := exists_rectangle hp₁
  obtain ⟨r₂, hr₂, hc₂, hi₂, hb₂, he₂⟩ := exists_rectangle hp₂
  obtain ⟨n, b, hb, hLb⟩ := LX.exists_bands
  have hp := isRelBandSystem_fin_zero_iff.1 (hb.isRelBandSystem_univ Fin.elim0)
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have z0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨left_mem_Icc.2 zero_le_one, hz⟩
  have z1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨right_mem_Icc.2 zero_le_one, hz⟩
  -- the seam lies in the boundary on both sides
  have hseam : ∀ y, j₁ (W₁.outCollar (halfLineMk 0, y)) = j₂ (W₂.inCollar (halfLineMk 0, y)) :=
    fun y => (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hbd₁ : ∀ y, W₁.outCollar (halfLineMk 0, y) ∈ (𝓡∂ (m + 1)).boundary W₁.carrier := fun y =>
    (W₁.isCollarMap_outCollar.mem_boundary_iff _).2 (by simp [halfLineMk, halfLineCoord])
  have hbd₂ : ∀ y, W₂.inCollar (halfLineMk 0, y) ∈ (𝓡∂ (m + 1)).boundary W₂.carrier := fun y =>
    (W₂.isCollarMap_inCollar.mem_boundary_iff _).2 (by simp [halfLineMk, halfLineCoord])
  -- the second rectangle, read from the far end of the first one
  let κ : ℝ := ε 1 * δ 1
  have hκ : |κ| = 1 := by rw [abs_mul, hε, hδ, one_mul]
  let ρ : ℝ × ℝ → ℝ × ℝ := fun p => (1 - p.1, κ * p.2)
  have hκt : ∀ t ∈ Icc (-1 : ℝ) 1, κ * t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    abs_le.1 (by rw [abs_mul, hκ, one_mul]; exact abs_le.2 ht)
  have hρ : MapsTo ρ bandRect bandRect := fun p hp =>
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hκt _ hp.2⟩
  have hρρ : ∀ p, ρ (ρ p) = p := fun p => Prod.ext (sub_sub_cancel _ _) (by
    change κ * (κ * p.2) = p.2
    rw [← mul_assoc, mul_self_eq_one_of_abs_eq_one hκ, one_mul])
  have hρc : Continuous ρ := by fun_prop
  have hρr : ρ '' bandRect = bandRect :=
    Subset.antisymm (image_subset_iff.2 hρ) fun p hp => ⟨ρ p, hρ hp, hρρ p⟩
  -- the two rectangles make a component of the union
  have hR : IsCompact (bandRect : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  have hRc : IsConnected (bandRect : Set (ℝ × ℝ)) :=
    (isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))
  have hc₁' : ContinuousOn (j₁ ∘ r₁) bandRect := h.continuous_left.comp_continuousOn hc₁
  have hc₂' : ContinuousOn (fun p => j₂ (r₂ (ρ p))) bandRect :=
    h.continuous_right.comp_continuousOn (hc₂.comp hρc.continuousOn hρ)
  have hjoin : ∀ t ∈ Icc (-1 : ℝ) 1, j₁ (r₁ (1, t)) = j₂ (r₂ (ρ (0, t))) := fun t ht => by
    have h1 : ρ (0, t) = (1, κ * t) := Prod.ext (sub_zero _) rfl
    have h2 : ε 1 * (κ * t) = δ 1 * t := by
      linear_combination δ 1 * t * mul_self_eq_one_of_abs_eq_one (hε 1)
    rw [h1, (he₁ t ht).2, (he₂ _ (hκt t ht)).2, hseam, h2]
  have hjoin' : ∀ t ∈ Icc (-1 : ℝ) 1, j₂ (r₂ (ρ (1, t))) = j₁ (r₁ (0, -t)) := fun t ht => by
    have h1 : ρ (1, t) = (0, κ * t) := Prod.ext (sub_self _) rfl
    have h2 : ε 0 * -(κ * t) = δ 0 * - -t := by
      linear_combination -δ 0 * t * hs + ε 0 * ε 1 * δ 1 * t * mul_self_eq_one_of_abs_eq_one (hδ 0)
    rw [h1, (he₁ (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩).1, (he₂ _ (hκt t ht)).1, hseam, h2]
  have hset : (LX : Set X.carrier) = j₁ '' (r₁ '' bandRect) ∪ j₂ '' (r₂ '' bandRect) ∪
      (j₁ '' bandSet b₁ ∪ j₂ '' bandSet b₂) := by
    rw [hLX, hr₁, hr₂, image_union, image_union]
    ac_rfl
  have hint : ∀ {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace (m + 1)) V]
      {l : ℕ} {c : Fin l → ℝ × ℝ → V}, IsBandFamily (𝓡∂ (m + 1)) c → ∀ x ∈ bandSet c,
        x ∉ (𝓡∂ (m + 1)).boundary V := by
    rintro V _ _ l c hc _ ⟨i, s, t, ht, rfl⟩
    exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hc.2.2.2.2 i s t ht)
  have hK : IsConnected (j₁ '' (r₁ '' bandRect) ∪ j₂ '' (r₂ '' bandRect)) := by
    refine IsConnected.union ⟨j₁ (r₁ (1, 0)), mem_image_of_mem _ (mem_image_of_mem _ z1), ?_⟩
      ((hRc.image _ hc₁).image _ h.continuous_left.continuousOn)
      ((hRc.image _ hc₂).image _ h.continuous_right.continuousOn)
    rw [hjoin 0 hz]
    exact mem_image_of_mem _ (mem_image_of_mem _ (hρ z0))
  have hKc : IsClosed (j₁ '' (r₁ '' bandRect) ∪ j₂ '' (r₂ '' bandRect)) :=
    ((hR.image_of_continuousOn hc₁).image h.continuous_left).isClosed.union
      ((hR.image_of_continuousOn hc₂).image h.continuous_right).isClosed
  have hK'c : IsClosed (j₁ '' bandSet b₁ ∪ j₂ '' bandSet b₂) := by
    rw [bandSet_eq_iUnion, bandSet_eq_iUnion]
    exact ((isCompact_iUnion fun i => hp₁.1.isCompact_band i).image
      h.continuous_left).isClosed.union ((isCompact_iUnion fun i => hp₂.1.isCompact_band i).image
      h.continuous_right).isClosed
  have hd₁ : Disjoint (arcSet a₁) (bandSet b₁) := disjoint_left.2 fun _ ⟨j, s, t, hs, hs', ht, he⟩
    ⟨i, s', t', ht', he'⟩ => hp₁.2.2.2.2.2.1 i j s' t' ht' (s, t) ⟨⟨hs, hs'⟩, abs_le.1 ht⟩
      (he'.trans he.symm)
  have hd₂ : Disjoint (arcSet a₂) (bandSet b₂) := disjoint_left.2 fun _ ⟨j, s, t, hs, hs', ht, he⟩
    ⟨i, s', t', ht', he'⟩ => hp₂.2.2.2.2.2.1 i j s' t' ht' (s, t) ⟨⟨hs, hs'⟩, abs_le.1 ht⟩
      (he'.trans he.symm)
  have hd : Disjoint (j₁ '' (r₁ '' bandRect) ∪ j₂ '' (r₂ '' bandRect))
      (j₁ '' bandSet b₁ ∪ j₂ '' bandSet b₂) := by
    rw [← hr₁, ← hr₂, disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨(disjoint_image_iff h.injective_left).2 hd₁, disjoint_left.2 ?_⟩, disjoint_left.2 ?_,
      (disjoint_image_iff h.injective_right).2 hd₂⟩
    · rintro _ ⟨x, -, rfl⟩ ⟨x', hx', he⟩
      obtain ⟨y, -, rfl⟩ := (h.eq_iff x x').1 he.symm
      exact hint hp₂.1 _ hx' (hbd₂ y)
    · rintro _ ⟨x, -, rfl⟩ ⟨x', hx', he⟩
      obtain ⟨y, rfl, -⟩ := (h.eq_iff x' x).1 he
      exact hint hp₁.1 _ hx' (hbd₁ y)
  obtain ⟨i, hi⟩ := hp.exists_eq_band hK hKc hK'c hd
    (by rw [arcSet_elim0, union_empty, ← hset]; exact hLb.symm) (by
      rw [regionBoundary_univ_eq_boundary, disjoint_left]
      exact fun x hx => hint hb x (hLb.subset (hset.superset (Or.inl hx))))
  refine Necklace.not_twisted (hb.annulus i) (hb.annulus_injective i) (j₁ ∘ r₁)
    (fun p => j₂ (r₂ (ρ p))) hc₁' hc₂' (h.injective_left.comp_injOn hi₁)
    (h.injective_right.comp_injOn (hi₂.comp (fun p _ q _ he => ?_) hρ)) hjoin hjoin'
    (fun u hu t ht u' hu' t' ht' he => ?_) ?_
  · rw [← hρρ p, ← hρρ q, he]
  · obtain ⟨y, hy, -⟩ := (h.eq_iff _ _).1 he
    refine hb₁ (u, t) ⟨hu, ht⟩ ?_
    rw [regionBoundary_univ_eq_boundary, hy]
    exact hbd₁ y
  · have h1 : (fun p => j₂ (r₂ (ρ p))) '' bandRect = j₂ '' (r₂ '' bandRect) := by
      conv_rhs => rw [← hρr, image_image, image_image]
    rw [hb.range_annulus, ← hi, ← h1, ← image_comp]
    rfl

end Gluing

section Points

open BordismB WRT

variable {S : ExtendedSurface} {P Q : BandedPoints S}

/-- The strand of a banded point of colour one is the middle half of its interval. -/
theorem exists_cable_eq (h : ∀ i, P.colour i = 1) :
    ∃ π : Fin P.strandCount ≃ Fin P.count, ∀ j t, P.cable j t = P.interval (π j) (t / 2) := by
  have hu : ∀ i, Nonempty (Unique (Fin (P.colour i))) := fun i => by
    rw [h i]
    exact ⟨inferInstance⟩
  have : ∀ i, Unique (Fin (P.colour i)) := fun i => (hu i).some
  refine ⟨finSigmaFinEquiv.symm.trans (Equiv.sigmaUnique _ _), fun j t =>
    congrArg (P.interval _) ?_⟩
  have key : ∀ (n : ℕ) (k : Fin n), n = 1 → Skein.cableStrand n k t = t / 2 := by
    rintro _ k rfl
    simp [Skein.cableStrand, Skein.cableCentre, Subsingleton.elim k 0]
  exact key _ _ (h _)

/-- **Two banded points, one of which is turned round on one side of a gluing.**  Let `P` be two
banded points of colour one, and `Q` the same with one of the two intervals run through backwards.
Glue a 3-manifold with a tangle for `Q` to a 3-manifold with a tangle for `P` along the surface.
Then the union of the two tangles is not a framed link: one of its components is a Möbius band. -/
theorem coe_ne_union_of_isTangle {M R : ClosedOrientedManifold 2} {W₁ : BordismB M S.surface}
    {W₂ : BordismB S.surface R} {X : BordismB M R} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) (hP : P.count = 2)
    (e : Fin P.count ≃ Fin Q.count) (hc : ∀ i, P.colour i = 1 ∧ Q.colour (e i) = 1)
    {i₀ : Fin P.count} (h₀ : ∀ t, Q.interval (e i₀) t = P.interval i₀ (-t))
    (h₁ : ∀ i, i ≠ i₀ → Q.interval (e i) = P.interval i) {L : Set W₁.carrier} {K : Set W₂.carrier}
    (hL : Q.IsTangle W₁.outCollar L) (hK : P.IsTangle W₂.inCollar K)
    (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.carrier) : (LX : Set X.carrier) ≠ j₁ '' L ∪ j₂ '' K := by
  obtain ⟨π, hπ⟩ := exists_cable_eq fun i => (hc i).1
  obtain ⟨π', hπ'⟩ := exists_cable_eq (P := Q) fun i => e.apply_symm_apply i ▸ (hc (e.symm i)).2
  let τ : Fin 2 ≃ Fin P.count := finCongr hP.symm
  let δ : Fin 2 → ℝ := fun i => if τ i = i₀ then -1 else 1
  refine coe_ne_union_of_isGluing h (σ := fun i t => P.interval (τ i) (t / 2)) (δ := δ)
    (ε := fun _ => 1) (fun i => ?_) (fun _ => abs_one) ?_
    (hL.isRelLink.reindex (τ.trans (e.trans π'.symm)) fun i t _ => ?_)
    (hK.isRelLink.reindex (τ.trans π.symm) fun i t _ => ?_) LX
  · by_cases hi : τ i = i₀ <;> simp [δ, hi]
  · have h01 : τ 0 ≠ τ 1 := τ.injective.ne zero_ne_one
    have hi₀ : τ 0 = i₀ ∨ τ 1 = i₀ := by
      rcases (by omega : τ.symm i₀ = 0 ∨ τ.symm i₀ = 1) with h2 | h2
      · exact Or.inl (τ.symm_apply_eq.1 h2).symm
      · exact Or.inr (τ.symm_apply_eq.1 h2).symm
    rcases hi₀ with h2 | h2
    · simp [δ, h2, (h2 ▸ h01).symm]
    · simp [δ, h2, h2 ▸ h01]
  · refine congrArg (fun y => W₁.outCollar (halfLineMk 0, y)) ?_
    rw [hπ', Equiv.trans_apply, Equiv.trans_apply, π'.apply_symm_apply]
    by_cases hi : τ i = i₀
    · simp only [δ, if_pos hi]
      rw [hi, h₀, neg_one_mul, neg_div]
    · simp only [δ, if_neg hi]
      rw [h₁ _ hi, one_mul]
  · refine congrArg (fun y => W₂.inCollar (halfLineMk 0, y)) ?_
    rw [hπ, Equiv.trans_apply, π.apply_symm_apply, one_mul]

end Points

end Supplements

end
