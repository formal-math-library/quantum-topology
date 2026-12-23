/-
Internal faces with few edges.
-/
import Canon.Lemmas.Skein.Spider.Drawing.DiskEdges

/-!
# Internal faces with few edges

When some consecutive pieces of a diagram are known, one sees the faces between them and the edges
around these.

## Main definitions

* `Skein.WebDrawing.Numbers.HasPieces`: some consecutive pieces are those of a list.

## Main results

* `Skein.WebDrawing.Numbers.HasPieces.exists_ncard_diskEdges_le`: a list of pieces with an internal
  face and few edges gives an internal face with few edges in the disc.
-/

open Set Metric Topology

namespace Skein.WebDrawing

namespace Numbers

variable {W : Numbers}

/-- The middle of a strand lies only in the regions on its two sides. -/
theorem eq_of_mid_mem_region {x : ℕ × ℕ} (hx : x ∈ W.strandIndex) {L i : ℕ} (hi : i ≤ W.width L)
    (h : W.mid x ∈ W.region L i) : L = x.1 ∧ (i = x.2 ∨ i = x.2 + 1) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [mid] at h₁ h₂ h₃ h₄
  have e₁ : W.height x.1 < W.height (L + 1) := by rw [height_succ]; linarith
  have e₂ : L = 0 ∨ W.height L < W.height (x.1 + 1) :=
    h₁.imp_right fun h => by rw [height_succ]; linarith
  rw [height_lt_height] at e₁ e₂
  obtain rfl : L = x.1 := by omega
  refine ⟨rfl, ?_⟩
  simp only [sub_self, strand_of_nonneg le_rfl, sub_zero, one_mul, zero_mul, add_zero,
    Nat.cast_le] at h₃ h₄
  have hw := hx.2
  have h₃ := h₃ (i - 1)
  have h₄ := h₄ i
  omega

/-- A region between two strands is compact. -/
theorem isCompact_region {L i : ℕ} (hi : i + 1 < W.width L) : IsCompact (W.region L (i + 1)) := by
  have hL : L ≠ 0 := by
    rintro rfl
    simp [W.width_zero] at hi
  have hs (j : ℕ) : Continuous (W.strand L j) := continuous_strand
  let f : ℝ × ℝ → ℂ := fun x => Complex.equivRealProdCLM.symm
    ((1 - x.1) * W.strand L i x.2 + x.1 * W.strand L (i + 1) x.2, W.height L + x.2)
  have hf : Continuous f := by fun_prop
  refine ((isCompact_Icc.prod isCompact_Icc).image hf).of_isClosed_subset
    (s := f '' Icc 0 1 ×ˢ Icc (-1) 1) (isClosed_region L (i + 1)) ?_
  rintro z ⟨h₁, h₂, h₃, h₄⟩
  have h₅ : z.re ∈ Icc (W.strand L i (z.im - W.height L))
      (W.strand L (i + 1) (z.im - W.height L)) :=
    ⟨h₃ i i.lt_succ_self, h₄ (i + 1) hi le_rfl⟩
  rw [← segment_eq_Icc (h₅.1.trans h₅.2), segment_eq_image] at h₅
  obtain ⟨t, ht, e⟩ := h₅
  refine ⟨(t, z.im - W.height L), ⟨ht, h₁.resolve_left hL, h₂⟩, Complex.ext ?_ ?_⟩
  · simpa [f] using e
  · simp [f]

/-- The colours on the left of all strands are the same everywhere. -/
theorem IsColouring.apply_zero {C : Type*} {g : ℕ → ℕ → C} (hg : W.IsColouring g) {L : ℕ}
    (hL : L ≤ W.length) : g L 0 = g 0 0 := by
  induction L with
  | zero => rfl
  | succ L ih => exact ((hg L hL).1 0 (Nat.zero_le _)).trans (ih (by omega))

/-- The closure of the face of a coloured gap lies in the coloured regions. When the outer gaps are
not coloured, these are compact and do not touch the real line. -/
theorem IsColouring.closure_face_subset {g : ℕ → ℕ → Bool} (hg : W.IsColouring g)
    (h₀ : ∀ i, g 0 i = false) (h₁ : ∀ i, g W.length i = false) {L i : ℕ} (hL : L ≤ W.length)
    (h : g L i = true) : closure (W.face (W.gap L i)) ⊆ W.regions (fun L i => g L i = true) ∧
      IsCompact (W.regions fun L i => g L i = true) ∧
      W.regions (fun L i => g L i = true) ⊆ {z | z.im < 0} := by
  have key {L i : ℕ} (hL : L ≤ W.length) (h : g L i = true) : 0 < i ∧ i < W.width L := by
    constructor
    · refine Nat.pos_of_ne_zero ?_
      rintro rfl
      rw [hg.apply_zero hL, h₀] at h
      exact absurd h (by simp)
    · by_contra hi
      have := hg.apply_width_add hL (i - W.width L)
      rw [Nat.add_sub_cancel' (by omega), h, h₀] at this
      exact absurd this (by simp)
  refine ⟨?_, ?_, ?_⟩
  · refine closure_minimal (hg.subset_regions isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn (gap_mem hL i))
      (mem_regions_iff.2 ⟨L, hL, i, (key hL h).2.le, h, gap_mem_region L i⟩)).1 (isClosed_regions _)
  · refine (finite_Iic _).isCompact_biUnion fun L hL =>
      ((finite_Iic (W.width L)).subset fun _ h => h.1).isCompact_biUnion fun i hi => ?_
    obtain ⟨h₂, h₃⟩ := key hL hi.2
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₂.ne'
    exact isCompact_region h₃
  · intro z hz
    obtain ⟨L, hL, i, hi, h, hz⟩ := mem_regions_iff.1 hz
    have hne : L ≠ W.length := by
      rintro rfl
      simp [h₁] at h
    have := height_le_height (W := W).2 (Nat.succ_le_of_lt (lt_of_le_of_ne hL hne))
    rw [Nat.succ_eq_add_one, height_succ, height_length] at this
    have := hz.2.1
    rw [mem_ofPred_eq]
    linarith

variable (W) in
/-- The pieces number `b`, `b + 1`, … are those of the list `q`, with `a` more strands on the left.
An entry has the number of strands on the left of the piece and those of its lower and upper
ends. -/
def HasPieces (b a : ℕ) (q : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ k (h : k < q.length), b + k < W.length ∧ W.left (b + k) = a + q[k].1 ∧
    W.lower (b + k) = q[k].2.1 ∧ W.upper (b + k) = q[k].2.2

/-- The gaps `S` between the pieces of the list `q` go on beside the pieces, and the strands beside
them are on the edges of the strands `T`. Gaps and strands are given by level and number. -/
structure IsInnerFace (q : List (ℕ × ℕ × ℕ)) (S T : Finset (ℕ × ℕ)) : Prop where
  /-- There is a gap. -/
  nonempty : S.Nonempty
  /-- The gaps are between pieces, and not on the left of all strands. -/
  pos : ∀ y ∈ S, 0 < y.1 ∧ y.1 < q.length ∧ 0 < y.2
  /-- The gaps go on. -/
  mem_iff : ∀ k (h : k < q.length), (∀ i ≤ q[k].1, (k + 1, i) ∈ S ↔ (k, i) ∈ S) ∧
    ∀ i, q[k].1 ≤ i → ((k + 1, i + q[k].2.2) ∈ S ↔ (k, i + q[k].2.1) ∈ S)
  /-- The edges of the strands beside the gaps. -/
  exists_eq : ∀ E : ℕ → ℕ → Set ℂ, (∀ k (h : k < q.length), (∀ i < q[k].1, E (k + 1) i = E k i) ∧
    (∀ i, q[k].1 ≤ i → E (k + 1) (i + q[k].2.2) = E k (i + q[k].2.1)) ∧
    (q[k].2.2 = 2 → E (k + 1) (q[k].1 + 1) = E (k + 1) q[k].1) ∧
    (q[k].2.1 = 2 → E k (q[k].1 + 1) = E k q[k].1)) →
      ∀ y ∈ S, (∃ z ∈ T, E y.1 (y.2 - 1) = E z.1 z.2) ∧ ∃ z ∈ T, E y.1 y.2 = E z.1 z.2

end Numbers

variable {φ : OpenPartialHomeomorph ℂ ℂ} {p : ℂ} {W : Numbers}

/-- A coloured gap with few edges beside the coloured gaps gives an internal face in the disc with
few edges. -/
theorem exists_ncard_diskEdges_le (hW : W.IsTrivalent) (hs : {z | z.im ≤ 0} ⊆ φ.source)
    (hp : ‖p‖ = 1) (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0)) {g : ℕ → ℕ → Bool}
    (hg : W.IsColouring g) (h₀ : ∀ i, g 0 i = false) (h₁ : ∀ i, g W.length i = false) {L i : ℕ}
    (hL : L ≤ W.length) (h : g L i = true) {T : Finset (ℕ × ℕ)}
    (hT : ∀ x ∈ W.strandIndex, g x.1 x.2 = true ∨ g x.1 (x.2 + 1) = true →
      ∃ y ∈ T, W.edge x = W.edge y) :
    ∃ x ∈ ball 0 1 \ φ '' W.drawing,
      Disjoint (closure (connectedComponentIn (ball 0 1 \ φ '' W.drawing) x)) (sphere 0 1) ∧
        {C ∈ Kuperberg.diskEdges (φ '' W.drawing) |
          C ⊆ frontier (connectedComponentIn (ball 0 1 \ φ '' W.drawing) x)}.ncard ≤ T.card := by
  obtain ⟨hF, hK, hK'⟩ := hg.closure_face_subset h₀ h₁ hL h
  have hle : {z : ℂ | z.im < 0} ⊆ {z | z.im ≤ 0} := fun z (hz : z.im < 0) => hz.le
  have hs' := hle.trans hs
  have hgap := Numbers.gap_mem hL i
  have hq : W.gap L i ∈ {z | z.im < 0} \ W.drawing :=
    ⟨hK' (hF (subset_closure (mem_connectedComponentIn hgap))), hgap.2⟩
  rw [ball_sdiff_image hs hp hi hr hW.drawing_subset]
  have hcl : closure (connectedComponentIn (φ '' ({z | z.im < 0} \ W.drawing)) (φ (W.gap L i))) ⊆
      φ '' W.regions fun L i => g L i = true := by
    rw [← image_connectedComponentIn (sdiff_subset.trans hs') hq]
    refine closure_minimal (image_mono (((connectedComponentIn_mono _
      (sdiff_subset_sdiff_left hle)).trans subset_closure).trans hF)) ?_
    exact (hK.image_of_continuousOn (φ.continuousOn.mono (hK'.trans hs'))).isClosed
  refine ⟨φ (W.gap L i), mem_image_of_mem φ hq, ?_, ?_⟩
  · rw [disjoint_left]
    intro u hu hu'
    have hu := image_mono hK' (hcl hu)
    rw [image_im_neg hp hi hr] at hu
    exact (mem_ball_zero_iff.1 hu).ne (mem_sphere_zero_iff_norm.1 hu')
  · refine (ncard_le_ncard (t := (fun y => φ '' W.edge y) '' T) ?_ (T.finite_toSet.image _)).trans
      ((ncard_image_le T.finite_toSet).trans (ncard_coe_finset T).le)
    rw [diskEdges_image hW hs hi hr]
    rintro _ ⟨⟨E, ⟨z, hz, rfl⟩, rfl⟩, hE⟩
    obtain ⟨x, hx, -, e⟩ := hW.exists_edge_eq hz
    rw [e] at hE ⊢
    obtain ⟨w, hw, e'⟩ := hcl (hE ⟨W.mid x, mem_connectedComponentIn (Numbers.mid_mem hx), rfl⟩).1
    have hm := hs (hW.drawing_subset (Numbers.mid_mem hx).1)
    obtain rfl := φ.injOn (hs' (hK' hw)) hm e'
    obtain ⟨L', hL', i', hi', hg', hm'⟩ := Numbers.mem_regions_iff.1 hw
    obtain ⟨rfl, rfl | rfl⟩ := Numbers.eq_of_mid_mem_region hx hi' hm'
    · obtain ⟨y, hy, e⟩ := hT x hx (.inl hg')
      exact ⟨y, hy, by rw [e]⟩
    · obtain ⟨y, hy, e⟩ := hT x hx (.inr hg')
      exact ⟨y, hy, by rw [e]⟩

/-- An inner face of some consecutive pieces gives an internal face in the disc. -/
theorem Numbers.HasPieces.exists_ncard_diskEdges_le (hW : W.IsTrivalent)
    (hs : {z | z.im ≤ 0} ⊆ φ.source) (hp : ‖p‖ = 1)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0)) {b a : ℕ}
    {q : List (ℕ × ℕ × ℕ)} (hq : W.HasPieces b a q) {S T : Finset (ℕ × ℕ)}
    (hS : IsInnerFace q S T) :
    ∃ x ∈ ball 0 1 \ φ '' W.drawing,
      Disjoint (closure (connectedComponentIn (ball 0 1 \ φ '' W.drawing) x)) (sphere 0 1) ∧
        {C ∈ Kuperberg.diskEdges (φ '' W.drawing) |
          C ⊆ frontier (connectedComponentIn (ball 0 1 \ φ '' W.drawing) x)}.ncard ≤ T.card := by
  classical
  let g (L i : ℕ) : Bool := decide (b ≤ L ∧ a ≤ i ∧ (L - b, i - a) ∈ S)
  have hg (k r : ℕ) : g (b + k) (a + r) = true ↔ (k, r) ∈ S := by simp [g]
  have hg' {L i : ℕ} (h : g L i = true) : ∃ k r, L = b + k ∧ i = a + r ∧ (k, r) ∈ S ∧ 0 < k ∧
      k < q.length ∧ 0 < r := by
    obtain ⟨h₁, h₂, h₃⟩ := of_decide_eq_true h
    exact ⟨L - b, i - a, by omega, by omega, h₃, hS.pos _ h₃⟩
  obtain ⟨⟨k, r⟩, hkr⟩ := hS.nonempty
  refine (WebDrawing.exists_ncard_diskEdges_le hW hs hp hi hr (g := g)
    (T := T.image fun y => (b + y.1, a + y.2)) (fun j hj => ?_) (fun i => ?_) (fun i => ?_)
    (hq k (hS.pos _ hkr).2.1).1.le ((hg k r).2 hkr) fun x hx h => ?_).imp fun x hx =>
      ⟨hx.1, hx.2.1, hx.2.2.trans Finset.card_image_le⟩
  · by_cases h : ∃ k < q.length, j = b + k
    · obtain ⟨k, hk, rfl⟩ := h
      obtain ⟨-, h₂, h₃, h₄⟩ := hq k hk
      obtain ⟨h₅, h₆⟩ := hS.mem_iff k hk
      rw [h₂, h₃, h₄]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [Bool.eq_iff_iff]
        rcases lt_or_ge i a with h | h
        · constructor <;> intro h' <;> obtain ⟨k, r, -, h', -⟩ := hg' h' <;> omega
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [Nat.add_assoc, hg, hg]
          exact h₅ i (by omega)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans hi)
        rw [Bool.eq_iff_iff, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, hg, hg]
        exact h₆ i (by omega)
    · have h₁ {i : ℕ} : g j i = false := Bool.eq_false_iff.2 fun h' => by
        obtain ⟨k, r, rfl, -, -, -, hk, -⟩ := hg' h'
        exact h ⟨k, hk, rfl⟩
      have h₂ {i : ℕ} : g (j + 1) i = false := Bool.eq_false_iff.2 fun h' => by
        obtain ⟨k, r, e, -, -, h₃, hk, -⟩ := hg' h'
        exact h ⟨k - 1, by omega, by omega⟩
      exact ⟨fun i _ => h₂.trans h₁.symm, fun i _ => h₂.trans h₁.symm⟩
  · refine Bool.eq_false_iff.2 fun h => ?_
    obtain ⟨k, r, h, -, -, hk, -⟩ := hg' h
    omega
  · refine Bool.eq_false_iff.2 fun h => ?_
    obtain ⟨k, r, h, -, -, -, hk, -⟩ := hg' h
    have := (hq k hk).1
    omega
  · have hT := hS.exists_eq (fun k i => W.edge (b + k, a + i)) fun k hk => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hq k hk
      have h := isEdgeColouring_edge hW (b + k) h₁
      rw [h₂, h₃, h₄] at h
      refine ⟨fun i hi => h.1 (a + i) (by omega), fun i hi => ?_, h.2.2.1, h.2.2.2⟩
      have := h.2.1 (a + i) (by omega)
      simpa only [Nat.add_assoc] using this
    obtain ⟨L, i⟩ := x
    rcases h with h | h <;> obtain ⟨k, r, h₁, h₂, h₃, -, -, h₄⟩ := hg' h <;> dsimp only at h₁ h₂
    · obtain ⟨y, hy, e⟩ := (hT _ h₃).2
      exact ⟨_, Finset.mem_image_of_mem _ hy, by rw [h₁, h₂, ← e]⟩
    · obtain ⟨y, hy, e⟩ := (hT _ h₃).1
      obtain rfl : i = a + (r - 1) := by omega
      exact ⟨_, Finset.mem_image_of_mem _ hy, by rw [h₁, ← e]⟩

end Skein.WebDrawing
