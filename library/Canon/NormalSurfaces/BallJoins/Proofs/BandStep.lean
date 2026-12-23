/-
A band removed from one side of a division of all tetrahedra.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.GluedFillings

/-!
# One band

A strip in an open face moves from one side of a division to the other.  In the two tetrahedra at
the face the balls over that side lose a ball about the strip.  When the far ball is attached to
the smaller side along one disc, or along two discs in different components, and the near ball
along discs that make one disc with the strip, a union of balls stays a union of balls.

## Main results

* `NormalSurfaces.gluedSolid_label_eq`: labels that agree across faces are constant on connected
  sets.
* `NormalSurfaces.IsBallUnion.band`: the two balls attached.
-/

open Set Topology BallCut NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ}

/-- A map that embeds a closed piece carries a ball in it to a ball. -/
theorem isBallPair_image_of_embedded {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} {A B T : Set X} {E : Type*} [NormedAddCommGroup E]
    (he : IsEmbedding fun x : B => e x) (h : IsBallPair E A T) (hAB : A ⊆ B) :
    IsBallPair E (e '' A) (e '' (A ∩ T)) := by
  obtain ⟨φ, hφ, hr, hs⟩ := exists_isEmbedding_of_isBallPair h
  have hmem : ∀ p, φ p ∈ B := fun p => hAB (hr ▸ mem_range_self p)
  refine isBallPair_of_isEmbedding (φ := fun p => e (φ p))
    (he.comp (hφ.codRestrict B hmem)) ?_ ?_
  · rw [range_comp', hr]
  · rw [← hs, image_image]

/-- **Labels that agree across faces are constant on connected parts of a side.** -/
theorem gluedSolid_label_eq [Finite τ] {side : τ → Bool → Set (stdSimplex ℝ (Fin 4))}
    (hdiv : IsDivision g side)
    (F : ∀ t, BallFilling simplexBoundary (side t)) {b : Bool} {L : Type*}
    (ℓ : ∀ t, (F t).index → L)
    (hℓ : ∀ (t : τ) (a : Fin 4) (x : (stdSimplex ℝ (Fin 4))) (i : (F t).index)
      (j : (F (g.partner (t, a)).1).index), (x : Fin 4 → ℝ) a = 0 → (F t).colour i = b →
        (F _).colour j = b → x ∈ (F t).part i →
          permPoint (g.vertexMap (t, a)) x ∈ (F _).part j → ℓ t i = ℓ _ j)
    {K : Set g.space} (hK : IsConnected K) (hKS : K ⊆ gluedSolid g F b) {t u : τ}
    {i : (F t).index} {j : (F u).index} (hi : (F t).colour i = b) (hj : (F u).colour j = b)
    {x y : (stdSimplex ℝ (Fin 4))} (hx : x ∈ (F t).block i) (hy : y ∈ (F u).block j)
    (hxK : Quot.mk _ ⟨t, x⟩ ∈ K) (hyK : Quot.mk _ ⟨u, y⟩ ∈ K) : ℓ t i = ℓ u j := by
  classical
  have := g.t2Space_space
  -- the labels of a point of a side
  let P : L → (Σ _ : τ, (stdSimplex ℝ (Fin 4))) → Prop := fun l q =>
    ∃ k, (F q.1).colour k = b ∧ q.2 ∈ (F q.1).block k ∧ ℓ q.1 k = l
  have huniq : ∀ (s : τ) (z : (stdSimplex ℝ (Fin 4))) k k', (F s).colour k = b → (F s).colour k' = b
      →
      z ∈ (F s).block k → z ∈ (F s).block k' → k = k' := fun s z k k' hk hk' h h' =>
    by_contra fun e => disjoint_left.1 ((F s).disjoint_block_of_colour e (hk.trans hk'.symm)) h h'
  -- the label is carried along the gluing
  have hstep : ∀ l, ∀ p ∈ {q | P l q}, ∀ q, g.Glued p q → q ∈ {q | P l q} := by
    rintro l ⟨s, z⟩ ⟨k, hk, hzk, hl⟩ q hq
    obtain ⟨s', z'⟩ := q
    obtain ⟨a, ha, hs', hz'⟩ := (g.glued_iff _ _).1 hq
    obtain rfl : (g.partner (s, a)).1 = s' := hs'
    obtain rfl : z' = permPoint (g.vertexMap (s, a)) z := hz'
    have hzp : z ∈ (F s).part k := ((F s).block_inter k).subset ⟨hzk, a, ha⟩
    have hside : z ∈ side s b := ((F s).iUnion_part b).subset (mem_iUnion.2 ⟨⟨k, hk⟩, hzp⟩)
    obtain ⟨⟨k', hk'⟩, hzk'⟩ := mem_iUnion.1
      (((F (g.partner (s, a)).1).iUnion_part b).superset ((hdiv.mem_iff s a b z ha).2 hside))
    exact ⟨k', hk', (F _).part_subset_block k' hzk',
      (hℓ s a z k k' ha hk hk' hzp hzk').symm.trans hl⟩
  let Z : L → Set g.space := fun l =>
    ⋃ s, ⋃ k : {k // (F s).colour k = b ∧ ℓ s k = l},
      (fun y => Quot.mk g.Glued ⟨s, y⟩) '' (F s).block k
  have hZ : ∀ l, IsClosed (Z l) := fun l => isClosed_iUnion_of_finite fun s => by
    have := (F s).finite
    exact isClosed_iUnion_of_finite fun k =>
      (((F s).isBallPair_block _).isCompact.image
        (show Continuous fun y : (stdSimplex ℝ (Fin 4)) => (Quot.mk g.Glued ⟨s, y⟩ : g.space) from
          continuous_quot_mk.comp continuous_sigmaMk)).isClosed
  have hlab : ∀ {l s z}, Quot.mk g.Glued ⟨s, z⟩ ∈ Z l → P l ⟨s, z⟩ := by
    intro l s z h
    simp only [Z, mem_iUnion] at h
    obtain ⟨s', ⟨k, hk, hl⟩, w, hw, e⟩ := h
    exact mem_of_mk_eq (hstep l) (show P l ⟨s', w⟩ from ⟨k, hk, hw, hl⟩) e
  by_contra hne
  let Z' : Set g.space := ⋃ l : {l // l ≠ ℓ t i ∧ ∃ s k, ℓ s k = l}, Z l
  have : Finite {l // l ≠ ℓ t i ∧ ∃ s k, ℓ s k = l} := by
    have := fun s => (F s).finite
    have : Finite {l // ∃ s k, ℓ s k = l} := by
      refine Finite.of_surjective (fun p : Σ s, (F s).index => ⟨ℓ p.1 p.2, p.1, p.2, rfl⟩) ?_
      rintro ⟨l, s, k, rfl⟩
      exact ⟨⟨s, k⟩, rfl⟩
    exact Finite.of_injective
      (fun l => (⟨l.1, l.2.2⟩ : {l // ∃ s k, ℓ s k = l}))
      fun l l' e => Subtype.ext (congrArg Subtype.val e :)
  obtain ⟨z, hzK, hz, hz'⟩ := isPreconnected_closed_iff.1 hK.isPreconnected (Z (ℓ t i)) Z'
    (hZ _) (isClosed_iUnion_of_finite fun l => hZ _) (fun z hz => by
      obtain ⟨s, w, hw, rfl⟩ := mem_iUnion.1 (hKS hz)
      obtain ⟨⟨k, hk⟩, hwk⟩ := mem_iUnion.1 hw
      have hmem : Quot.mk g.Glued ⟨s, w⟩ ∈ Z (ℓ s k) :=
        mem_iUnion₂.2 ⟨s, ⟨k, hk, rfl⟩, w, hwk, rfl⟩
      by_cases h : ℓ s k = ℓ t i
      · exact .inl (h ▸ hmem)
      · exact .inr (mem_iUnion.2 ⟨⟨ℓ s k, h, s, k, rfl⟩, hmem⟩))
    ⟨_, hxK, mem_iUnion₂.2 ⟨t, ⟨i, hi, rfl⟩, x, hx, rfl⟩⟩
    ⟨_, hyK, mem_iUnion.2 ⟨⟨ℓ u j, Ne.symm hne, u, j, rfl⟩,
      mem_iUnion₂.2 ⟨u, ⟨j, hj, rfl⟩, y, hy, rfl⟩⟩⟩
  induction z using Quot.ind with
  | _ p =>
    obtain ⟨⟨l, hl⟩, hzl'⟩ := mem_iUnion.1 hz'
    obtain ⟨s, w⟩ := p
    obtain ⟨k, hk, hwk, hkl⟩ := hlab hz
    obtain ⟨k', hk', hwk', hkl'⟩ := hlab hzl'
    obtain rfl := huniq s w k k' hk hk' hwk hwk'
    exact hl.1 (hkl'.symm.trans hkl)

/-- **A band keeps a union of balls.**  The ball `n'` about the strip in the far tetrahedron is
attached first, and then the ball `n` about the strip in the near one. -/
theorem IsBallUnion.band [Finite τ] (hM : TopManifold.IsClosedManifold 3 g.space)
    {side : τ → Bool → Set (stdSimplex ℝ (Fin 4))} (hdiv : IsDivision g side)
    (F : ∀ t, BallFilling simplexBoundary (side t)) {b : Bool}
    (hS : IsBallUnion (gluedSolid g F b)) {t : τ} {a : Fin 4}
        {δ n n' Rn Rn' M V C : Set (stdSimplex ℝ (Fin 4))}
    (hδ : ∀ x ∈ δ, (x : Fin 4 → ℝ) a = 0 ∧ ∀ c, c ≠ a → (x : Fin 4 → ℝ) c ≠ 0)
    (hn : IsBallPair (EuclideanSpace ℝ (Fin 3)) n Rn) (hnR : n ∩ simplexBoundary = δ)
    (hn' : IsBallPair (EuclideanSpace ℝ (Fin 3)) n' Rn')
    (hnR' : n' ∩ simplexBoundary = permPoint (g.vertexMap (t, a)) '' δ)
    (hfar : ∃ D E, IsBallPair (EuclideanSpace ℝ (Fin 2)) D E ∧ D ⊆ Rn' ∧
        ((F (g.partner (t, a)).1).solid b ∩ n' = D ∨
          ∃ D' E', IsBallPair (EuclideanSpace ℝ (Fin 2)) D' E' ∧ D' ⊆ Rn' ∧
            (F (g.partner (t, a)).1).solid b ∩ n' = D ∪ D' ∧ Disjoint D D' ∧
            ∀ K, IsConnected K → K ⊆ gluedSolid g F b →
              (K ∩ (fun y => Quot.mk g.Glued ⟨(g.partner (t, a)).1, y⟩) '' D).Nonempty →
              ¬ (K ∩ (fun y => Quot.mk g.Glued ⟨(g.partner (t, a)).1, y⟩) '' D').Nonempty))
    (hMne : (g.partner (t, a)).1 ≠ t → M = (F t).solid b)
    (hMeq : (g.partner (t, a)).1 = t → M = (F t).solid b ∪ n')
    (hV : IsBallPair (EuclideanSpace ℝ (Fin 2)) V C) (hVn : M ∩ n ∪ δ = V) (hVR : V ⊆ Rn) :
    IsBallUnion (gluedSolid g F b ∪
      (fun y => Quot.mk g.Glued ⟨(g.partner (t, a)).1, y⟩) '' n' ∪
      (fun y => Quot.mk g.Glued ⟨t, y⟩) '' n) := by
  have := g.t2Space_space
  set t' := (g.partner (t, a)).1 with ht'
  set a' := g.vertexMap (t, a) a with ha'
  have hface : ∀ x ∈ n, ∀ c, c ≠ a → (x : Fin 4 → ℝ) c ≠ 0 := fun x hx c hc h0 =>
    (hδ x (hnR.subset ⟨hx, c, h0⟩)).2 c hc h0
  have hface' : ∀ x ∈ n', ∀ c, c ≠ a' → (x : Fin 4 → ℝ) c ≠ 0 := fun x hx c hc h0 => by
    obtain ⟨y, hy, rfl⟩ := hnR'.subset ⟨hx, c, h0⟩
    obtain ⟨d, rfl⟩ := (g.vertexMap (t, a)).surjective c
    rw [permPoint_apply] at h0
    exact (hδ y hy).2 d (fun e => hc (by rw [e])) h0
  have he := isEmbedding_mk_of_face (g := g) (t := t) hn.isClosed hface
  have he' := isEmbedding_mk_of_face (g := g) (t := t') hn'.isClosed hface'
  have hball' := isBallPair_image_of_embedded (e := fun y => (Quot.mk g.Glued ⟨t', y⟩ : g.space))
      he'
        hn' subset_rfl
  -- the far ball
  have hS' : IsBallUnion (gluedSolid g F b ∪
      (fun y => Quot.mk g.Glued ⟨t', y⟩) '' n') := by
    obtain ⟨D, E, hD, hDR, h⟩ := hfar
    have hi := gluedSolid_inter_image hdiv F b (t := t') hface'
    rcases h with h | ⟨D', E', hD', hDR', h, hdd, hsep⟩
    · have hDn : D ⊆ n' := h ▸ inter_subset_right
      exact hS.union_disc hM hball'
          (isBallPair_image_of_embedded (e := fun y => (Quot.mk g.Glued ⟨t', y⟩ : g.space)) he'
        hD hDn) (by rw [hi, h])
        (image_mono fun x hx => ⟨hDn hx, hDR hx⟩)
    · have hDn : D ∪ D' ⊆ n' := h ▸ inter_subset_right
      have hDn₁ := subset_union_left.trans hDn
      have hDn₂ := subset_union_right.trans hDn
      refine hS.union_two_discs hM hball'
          (isBallPair_image_of_embedded (e := fun y => (Quot.mk g.Glued ⟨t', y⟩ : g.space)) he'
        hD hDn₁)
        (isBallPair_image_of_embedded (e := fun y => (Quot.mk g.Glued ⟨t', y⟩ : g.space)) he'
        hD' hDn₂) (by rw [hi, h, image_union]) ?_
        (image_mono fun x hx => ⟨hDn₁ hx, hDR hx⟩) (image_mono fun x hx => ⟨hDn₂ hx, hDR' hx⟩)
        hsep
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      have : (⟨x, hDn₁ hx⟩ : n') = ⟨y, hDn₂ hy⟩ := he'.injective e.symm
      obtain rfl : x = y := congrArg Subtype.val this
      exact disjoint_left.1 hdd hx hy
  -- what the near ball meets
  have hint : (gluedSolid g F b ∪ (fun y => Quot.mk g.Glued ⟨t', y⟩) '' n') ∩
      (fun y => Quot.mk g.Glued ⟨t, y⟩) '' n = (fun y => Quot.mk g.Glued ⟨t, y⟩) '' V := by
    rw [← hVn, union_inter_distrib_right, gluedSolid_inter_image hdiv F b hface, image_union]
    have hsame : ∀ {x y}, y ∈ n' → x ∈ n →
        (Quot.mk g.Glued ⟨t', y⟩ : g.space) = Quot.mk _ ⟨t, x⟩ →
        (t' = t ∧ x ∈ n') ∨ x ∈ δ := by
      intro x y hy hx e
      rcases eq_or_of_mk_eq (hface x hx) e.symm with ⟨h1, rfl⟩ | ⟨hxa, -, -⟩
      · exact .inl ⟨h1, hy⟩
      · exact .inr (hnR.subset ⟨hx, a, hxa⟩)
    refine subset_antisymm ?_ ?_
    · rintro _ (⟨x, hx, rfl⟩ | ⟨⟨y, hy, hye⟩, x, hx, rfl⟩)
      · refine .inl ⟨x, ⟨?_, hx.2⟩, rfl⟩
        by_cases h : t' = t
        · exact hMeq h ▸ .inl hx.1
        · exact hMne h ▸ hx.1
      · rcases hsame hy hx hye with ⟨h, hxn⟩ | h
        · exact .inl ⟨x, ⟨hMeq h ▸ .inr hxn, hx⟩, rfl⟩
        · exact .inr ⟨x, h, rfl⟩
    · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · by_cases h : t' = t
        · rcases hMeq h ▸ hx.1 with hxs | hxn
          · exact .inl ⟨x, ⟨hxs, hx.2⟩, rfl⟩
          · exact .inr ⟨⟨x, hxn, by rw [h]⟩, x, hx.2, rfl⟩
        · exact .inl ⟨x, ⟨hMne h ▸ hx.1, hx.2⟩, rfl⟩
      · refine .inr ⟨⟨permPoint (g.vertexMap (t, a)) x,
          (hnR'.superset ⟨x, hx, rfl⟩).1, (Quot.sound ((g.glued_iff _ _).2
            ⟨a, (hδ x hx).1, rfl, rfl⟩)).symm⟩, x, (hnR.superset hx).1, rfl⟩
  have hVsub : V ⊆ n := hVn ▸ union_subset inter_subset_right fun x hx => (hnR.superset hx).1
  exact hS'.union_disc hM
      (isBallPair_image_of_embedded (e := fun y => (Quot.mk g.Glued ⟨t, y⟩ : g.space)) he
      hn subset_rfl)
    (isBallPair_image_of_embedded (e := fun y => (Quot.mk g.Glued ⟨t, y⟩ : g.space)) he
      hV hVsub) hint
    (image_mono fun x hx => ⟨hVsub hx, hVR hx⟩)

end NormalSurfaces
