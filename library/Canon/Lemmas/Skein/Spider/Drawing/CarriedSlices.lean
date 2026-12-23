/-
Colourings of diagrams carried along by a homeomorphism of the plane.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Slices

/-!
# Colourings carried along by a homeomorphism

A homeomorphism of the plane that fixes the upper half plane and carries one diagram in the lower
half plane onto another carries the colours of the strands and of the gaps. The diagrams are read as
lists of slices.

## Main results

* `Skein.WebDrawing.Numbers.IsGraph.isStrandColouring_slices`,
  `Skein.WebDrawing.Numbers.IsGraph.isGapColouring_slices`: colourings of the list of slices.
* `Skein.WebDrawing.Numbers.GoesOn.exists_carried`,
  `Skein.WebDrawing.Numbers.IsColouring.exists_carried`: colours of the strands and of the gaps are
  carried along.
* `Skein.WebDrawing.Numbers.carries_slices`: colourings of the list of slices are carried along.
-/

open Set Topology ShadedPlanar PlanarSlices

namespace Skein.WebDrawing.Numbers

variable {ι K : Type} {W W' : Numbers} {V V' : Set ℕ} {f : ℂ → ι} {ν : ι → ℕ} {ψ : ℂ ≃ₜ ℂ}

/-- Every piece is a slice. -/
theorem length_slices : (W.slices V f).length = W.length := by simp [slices]

/-- The slice of a vertex. -/
theorem getElem_slices_of_mem {j : ℕ} (hj : j < (W.slices V f).length) (h : j ∈ V) :
    (W.slices V f)[j] = .disc (W.left j) (f (W.point j)) := by
  simp [slices, h]

/-- The slice of a cup or a cap. -/
theorem getElem_slices_of_notMem {j : ℕ} (hj : j < (W.slices V f).length) (h : j ∉ V) :
    (W.slices V f)[j] = if W.upper j = 2 then .min (W.left j) else .max (W.left j) := by
  simp [slices, h]

/-- The numbers of strands at a slice. -/
theorem IsGraph.numbers_slices (hW : W.IsGraph V)
    (hν : ∀ j < W.length, j ∈ V → ν (f (W.point j)) = W.upper j) {j : ℕ}
    (hj : j < (W.slices V f).length) : (W.slices V f)[j].pos = W.left j ∧
      (W.slices V f)[j].inp = W.lower j ∧ (W.slices V f)[j].legs ν = W.upper j := by
  have hj' : j < W.length := by rwa [length_slices] at hj
  obtain ⟨h, h'⟩ | ⟨h, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hW j hj'
  · rw [getElem_slices_of_mem hj h]
    exact ⟨rfl, h'.symm, hν j hj' h⟩
  · rw [getElem_slices_of_notMem hj h, if_pos h₂]
    exact ⟨rfl, h₁.symm, h₂.symm⟩
  · rw [getElem_slices_of_notMem hj h, if_neg (by omega)]
    exact ⟨rfl, h₁.symm, h₂.symm⟩

/-- The rows of the slices are those of the diagram. -/
theorem IsGraph.runs_slices (hW : W.IsGraph V)
    (hν : ∀ j < W.length, j ∈ V → ν (f (W.point j)) = W.upper j) {L : ℕ} (hL : L ≤ W.length) :
    Runs ν 0 ((W.slices V f).take L) (W.width L) := by
  induction L with
  | zero => exact W.width_zero.symm
  | succ L ih =>
    have hj : L < (W.slices V f).length := by rwa [length_slices]
    obtain ⟨h₁, h₂, h₃⟩ := hW.numbers_slices hν hj
    have hw := W.width_eq L hL
    have hw' := W.width_succ L hL
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    refine (ih (by omega)).append ⟨by omega, ?_⟩
    change _ = _
    omega

/-- The places of the slices are the strands of the diagram. -/
theorem IsGraph.isPlace_slices (hW : W.IsGraph V)
    (hν : ∀ j < W.length, j ∈ V → ν (f (W.point j)) = W.upper j) {x : ℕ × ℕ} :
    IsPlace ν (W.slices V f) x ↔ x ∈ W.strandIndex := by
  rw [IsPlace, length_slices]
  refine and_congr_right fun h => ⟨?_, fun h' => ⟨_, hW.runs_slices hν h, h'⟩⟩
  rintro ⟨a, ha, h'⟩
  rwa [ha.eq (hW.runs_slices hν h)] at h'

/-- Colourings of the strands of the slices. -/
theorem IsGraph.isStrandColouring_slices (hW : W.IsGraph V)
    (hν : ∀ j < W.length, j ∈ V → ν (f (W.point j)) = W.upper j) {e : ι → ℕ → K} {T : ℕ → ℕ → K} :
    IsStrandColouring ν (W.slices V f) e T ↔ W.GoesOn V T ∧ ∀ j < W.length, j ∈ V →
      ∀ m < W.upper j, e (f (W.point j)) m = T (j + 1) (W.left j + m) := by
  rw [IsStrandColouring, GoesOn]
  simp only [← forall_and, length_slices]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hj' : j < (W.slices V f).length := by rwa [length_slices]
  obtain ⟨h, h'⟩ | ⟨h, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hW j hj
  · rw [getElem_slices_of_mem hj' h]
    simp [StrandRule, Slice.pos, Slice.inp, Slice.legs, h, h', hν j hj h, and_assoc]
  · rw [getElem_slices_of_notMem hj' h, if_pos h₂]
    simp [StrandRule, Slice.pos, Slice.inp, Slice.legs, h, h₁, h₂, eq_comm]
  · rw [getElem_slices_of_notMem hj' h, if_neg (by omega)]
    simp [StrandRule, Slice.pos, Slice.inp, Slice.legs, h, h₁, h₂, eq_comm]

/-- Colourings of the gaps of the slices. -/
theorem IsGraph.isGapColouring_slices (hW : W.IsGraph V)
    (hν : ∀ j < W.length, j ∈ V → ν (f (W.point j)) = W.upper j) {d : ι → ℕ → K} {G : ℕ → ℕ → K} :
    IsGapColouring ν (W.slices V f) d G ↔ W.IsColouring G ∧ ∀ j < W.length, j ∈ V →
      d (f (W.point j)) 0 = G j (W.left j) ∧
        ∀ m < W.upper j, d (f (W.point j)) m = G (j + 1) (W.left j + m) := by
  rw [IsGapColouring, IsColouring]
  simp only [← forall_and, length_slices]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hj' : j < (W.slices V f).length := by rwa [length_slices]
  obtain ⟨h, h'⟩ | ⟨h, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hW j hj
  · rw [getElem_slices_of_mem hj' h]
    simp [GapRule, Continues, Slice.pos, Slice.inp, Slice.legs, h, h', hν j hj h, and_assoc]
  · rw [getElem_slices_of_notMem hj' h, if_pos h₂]
    simp [GapRule, Continues, Slice.pos, Slice.inp, Slice.legs, h, h₁, h₂]
  · rw [getElem_slices_of_notMem hj' h, if_neg (by omega)]
    simp [GapRule, Continues, Slice.pos, Slice.inp, Slice.legs, h, h₁, h₂]

/-! ### Colours of corresponding strands and gaps -/

/-- Colours of the strands on the right of all others. -/
theorem GoesOn.apply_width_add {g : ℕ → ℕ → K} (hg : W.GoesOn V g) {L : ℕ} (hL : L ≤ W.length)
    (i : ℕ) : g L (W.width L + i) = g 0 i := by
  induction L with
  | zero => rw [W.width_zero, Nat.zero_add]
  | succ L ih =>
    rw [← ih (by omega), W.width_eq L hL, W.width_succ L hL]
    have h := (hg L hL).2.1 (W.left L + W.right L + i) (by omega)
    convert h using 2 <;> omega

/-- Gaps of one face have one colour. -/
theorem IsColouring.eq_of_face_eq {g : ℕ → ℕ → K} (hg : W.IsColouring g) {L L' i i' : ℕ}
    (hL : L ≤ W.length) (hL' : L' ≤ W.length) (hi : i ≤ W.width L) (hi' : i' ≤ W.width L')
    (h : W.face (W.gap L i) = W.face (W.gap L' i')) : g L i = g L' i' := by
  by_contra hne
  refine disjoint_left.1 (hg.subset_regions isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn (gap_mem hL i))
    (mem_regions_iff.2 ⟨L, hL, i, hi, rfl, gap_mem_region L i⟩)).2
    (h.symm ▸ mem_connectedComponentIn (gap_mem hL' i') : _ ∈ W.face (W.gap L i))
    (mem_regions_iff.2 ⟨L', hL', i', hi', Ne.symm hne, gap_mem_region L' i'⟩)

/-- The faces of the gaps go on. -/
theorem isColouring_face_gap :
    W.IsColouring fun L i => W.face (W.gap L (min i (W.width L))) := by
  have key {L L' i i' : ℕ} (hL : L ≤ W.length)
      (h : ∀ p, W.colour (W.face p) L' i' = W.colour (W.face p) L i) :
      W.face (W.gap L' (min i' (W.width L'))) = W.face (W.gap L (min i (W.width L))) := by
    refine (face_eq ?_).symm
    rw [← colour_eq_true_iff, h, colour_eq_true_iff]
    exact mem_connectedComponentIn (gap_mem hL _)
  intro j hj
  have := fun p => isColouring_face (p := p) j hj
  exact ⟨fun i hi => key hj.le fun p => (this p).1 i hi,
    fun i hi => key hj.le fun p => (this p).2 i hi⟩

/-- Colours `c` of the elements of `P` are carried to the elements of `Q` with the same label, and
the others have the colours `c'`. -/
theorem exists_carried {A : Type} {a b : ℕ × ℕ → A} {P Q : Set (ℕ × ℕ)} {c c' : ℕ × ℕ → K}
    (h : ∀ y ∈ Q, ∃ x ∈ P, a x = b y) (hc : ∀ x ∈ P, ∀ x' ∈ P, a x = a x' → c x = c x') :
    ∃ d : ℕ × ℕ → K, (∀ x ∈ P, ∀ y ∈ Q, a x = b y → d y = c x) ∧ ∀ y ∉ Q, d y = c' y := by
  classical
  choose! g hg hg' using h
  exact ⟨fun y => if y ∈ Q then c (g y) else c' y,
    fun x hx y hy e => (if_pos hy).trans (hc _ (hg y hy) x hx ((hg' y hy).trans e.symm)),
    fun y hy => if_neg hy⟩

/-- Colours of the strands are carried along by a homeomorphism. -/
theorem GoesOn.exists_carried (hW : W.IsGraph V) (hW' : W'.IsGraph V')
    (hψ : ∀ z, 0 ≤ z.im → ψ z = z) (hD : ψ '' W.drawing = W'.drawing)
    (hN : ψ '' W.nodes V = W'.nodes V') (hw : W.width W.length = W'.width W'.length)
    {T : ℕ → ℕ → K} (hT : W.GoesOn V T) : ∃ T', W'.GoesOn V' T' ∧ T' W'.length = T W.length ∧
      ∀ x ∈ W.strandIndex, ∀ x' ∈ W'.strandIndex, ψ '' W.component V x = W'.component V' x' →
        T' x'.1 x'.2 = T x.1 x.2 := by
  have hG : ψ '' (W.drawing \ W.nodes V) = W'.drawing \ W'.nodes V' := by
    rw [image_sdiff ψ.injective, hD, hN]
  have himage {z : ℂ} (hz : z ∈ W.drawing \ W.nodes V) :
      ψ '' connectedComponentIn (W.drawing \ W.nodes V) z =
        connectedComponentIn (W'.drawing \ W'.nodes V') (ψ z) :=
    hG ▸ ψ.image_connectedComponentIn hz
  have hex : ∀ x' ∈ W'.strandIndex, ∃ x ∈ W.strandIndex,
      ψ '' W.component V x = W'.component V' x' := by
    intro x' hx'
    obtain ⟨z, hz, hzx⟩ : W'.mid x' ∈ ψ '' (W.drawing \ W.nodes V) := hG ▸ mid_mem_diff hx'
    obtain ⟨x, hx, h⟩ := hW.exists_strandSet hz
    refine ⟨x, hx, ?_⟩
    rw [component, connectedComponentIn_eq (hW.mem_component hx h hz.2), himage hz, hzx, component]
  obtain ⟨T', h₁, h₂⟩ := WebDrawing.Numbers.exists_carried (c := fun x => T x.1 x.2)
    (c' := fun x => T 0 (x.2 - W'.width x.1)) hex fun x hx y hy h =>
      hT.eq_of_component_eq hW hx hy (ψ.injective.image_injective h)
  have same {x' y' : ℕ × ℕ} (hx' : x' ∈ W'.strandIndex) (hy' : y' ∈ W'.strandIndex)
      (h : W'.component V' x' = W'.component V' y') : T' x' = T' y' := by
    obtain ⟨x, hx, e⟩ := hex x' hx'
    exact (h₁ x hx x' hx' e).trans (h₁ x hx y' hy' (e.trans h)).symm
  refine ⟨fun L i => T' (L, i), fun j hj => ?_, funext fun i => ?_, h₁⟩
  · obtain ⟨h₃, h₄, h₅⟩ := goesOn_component hW' j hj
    have hl := W'.width_eq j hj
    have hu := W'.width_succ j hj
    have lower {i : ℕ} (hi : i < W'.width j) : (j, i) ∈ W'.strandIndex := ⟨hj.le, hi⟩
    have upper {i : ℕ} (hi : i < W'.width (j + 1)) : (j + 1, i) ∈ W'.strandIndex := ⟨hj, hi⟩
    refine ⟨fun i hi => same (upper (by omega)) (lower (by omega)) (h₃ i hi), fun i hi => ?_,
      fun hV => ⟨fun h => same (upper (by omega)) (upper (by omega)) ((h₅ hV).1 h),
        fun h => same (lower (by omega)) (lower (by omega)) ((h₅ hV).2 h)⟩⟩
    rcases lt_or_ge i (W'.left j + W'.right j) with h | h
    · exact same (upper (by omega)) (lower (by omega)) (h₄ i hi)
    · have hn {L k : ℕ} (h' : W'.width L ≤ k) : T' (L, k) = T 0 (k - W'.width L) :=
        h₂ _ fun hk => h'.not_gt hk.2
      exact (hn (by omega)).trans ((congrArg (T 0) (by omega)).trans (hn (by omega)).symm)
  · rcases lt_or_ge i (W'.width W'.length) with h | h
    · have hi : (W.length, i) ∈ W.strandIndex := ⟨le_rfl, hw ▸ h⟩
      refine h₁ (W.length, i) hi (W'.length, i) ⟨le_rfl, h⟩ ((himage (mid_mem_diff hi)).trans ?_)
      rw [hψ _ height_length.ge, component, mid, mid, height_length, height_length]
    · refine (h₂ _ fun hi => h.not_gt hi.2).trans ?_
      rw [← hT.apply_width_add le_rfl, hw, Nat.add_sub_cancel' h]

/-- Colours of the gaps are carried along by a homeomorphism. -/
theorem IsColouring.exists_carried (hψ : ∀ z, 0 ≤ z.im → ψ z = z) (hD : ψ '' W.drawing = W'.drawing)
    (hw : W.width W.length = W'.width W'.length) {G : ℕ → ℕ → K} (hG : W.IsColouring G) :
    ∃ G', W'.IsColouring G' ∧ G' W'.length = G W.length ∧
      ∀ L ≤ W.length, ∀ i ≤ W.width L, ∀ L' ≤ W'.length, ∀ i' ≤ W'.width L',
        ψ '' W.face (W.gap L i) = W'.face (W'.gap L' i') → G' L' i' = G L i := by
  have hsymm (z : ℂ) (hz : 0 ≤ z.im) : ψ.symm z = z := ψ.symm_apply_eq.2 (hψ z hz).symm
  have him {φ : ℂ ≃ₜ ℂ} (hφ : ∀ z, 0 ≤ z.im → φ z = z) {z : ℂ} (hz : z.im ≤ 0) : (φ z).im ≤ 0 := by
    by_contra! h
    rw [φ.injective (hφ (φ z) h.le)] at h
    exact h.not_ge hz
  have hO : ψ '' W.outside = W'.outside := by
    rw [outside, image_sdiff ψ.injective, hD]
    refine congrArg (· \ _) (Subset.antisymm (image_subset_iff.2 fun z => him hψ) fun z hz => ?_)
    exact ⟨ψ.symm z, him hsymm hz, ψ.apply_symm_apply z⟩
  have himage {z : ℂ} (hz : z ∈ W.outside) : ψ '' W.face z = W'.face (ψ z) :=
    (ψ.image_connectedComponentIn hz).trans (congrArg (connectedComponentIn · (ψ z)) hO)
  have hex : ∀ x' ∈ {x' : ℕ × ℕ | x'.1 ≤ W'.length ∧ x'.2 ≤ W'.width x'.1},
      ∃ x ∈ {x : ℕ × ℕ | x.1 ≤ W.length ∧ x.2 ≤ W.width x.1},
        ψ '' W.face (W.gap x.1 x.2) = W'.face (W'.gap x'.1 x'.2) := by
    rintro ⟨L', i'⟩ ⟨hL', -⟩
    obtain ⟨z, hz, hzx⟩ : W'.gap L' i' ∈ ψ '' W.outside := hO ▸ gap_mem hL' i'
    obtain ⟨L, hL, i, hi, h⟩ := exists_region hz.1
    refine ⟨(L, i), ⟨hL, hi⟩, ?_⟩
    rw [← face_eq ((gap_mem_face_iff hL hz h).2 (mem_connectedComponentIn hz)), himage hz, hzx]
  obtain ⟨G', h₁, h₂⟩ := WebDrawing.Numbers.exists_carried (c := fun x => G x.1 x.2)
    (c' := fun x => G 0 (x.2 - W'.width x.1)) hex fun x hx y hy h =>
      hG.eq_of_face_eq hx.1 hy.1 hx.2 hy.2 (ψ.injective.image_injective h)
  have same {x' y' : ℕ × ℕ} (hx' : x'.1 ≤ W'.length ∧ x'.2 ≤ W'.width x'.1)
      (hy' : y'.1 ≤ W'.length ∧ y'.2 ≤ W'.width y'.1)
      (h : W'.face (W'.gap x'.1 x'.2) = W'.face (W'.gap y'.1 y'.2)) : G' x' = G' y' := by
    obtain ⟨x, hx, e⟩ := hex x' hx'
    exact (h₁ x hx x' hx' e).trans (h₁ x hx y' hy' (e.trans h)).symm
  refine ⟨fun L i => G' (L, i), fun j hj => ?_, funext fun i => ?_,
    fun L hL i hi L' hL' i' hi' => h₁ (L, i) ⟨hL, hi⟩ (L', i') ⟨hL', hi'⟩⟩
  · obtain ⟨h₃, h₄⟩ := isColouring_face_gap (W := W') j hj
    have hl := W'.width_eq j hj
    have hu := W'.width_succ j hj
    have key {i i' : ℕ} (hi : i ≤ W'.width (j + 1)) (hi' : i' ≤ W'.width j)
        (h : W'.face (W'.gap (j + 1) (min i (W'.width (j + 1)))) =
          W'.face (W'.gap j (min i' (W'.width j)))) : G' (j + 1, i) = G' (j, i') := by
      rw [min_eq_left hi, min_eq_left hi'] at h
      exact same ⟨hj, hi⟩ ⟨hj.le, hi'⟩ h
    refine ⟨fun i hi => key (by omega) (by omega) (h₃ i hi), fun i hi => ?_⟩
    rcases le_or_gt i (W'.left j + W'.right j) with h | h
    · exact key (by omega) (by omega) (h₄ i hi)
    · have hn {L k : ℕ} (h' : W'.width L < k) : G' (L, k) = G 0 (k - W'.width L) :=
        h₂ _ fun hk => h'.not_ge hk.2
      exact (hn (by omega)).trans ((congrArg (G 0) (by omega)).trans (hn (by omega)).symm)
  · rcases le_or_gt i (W'.width W'.length) with h | h
    · refine h₁ (W.length, i) ⟨le_rfl, hw ▸ h⟩ (W'.length, i) ⟨le_rfl, h⟩ ?_
      rw [himage (gap_mem le_rfl i), hψ _ height_length.ge, gap, gap, height_length, height_length]
    · refine (h₂ _ fun hi => h.not_ge hi.2).trans ?_
      rw [← hG.apply_width_add le_rfl, hw, Nat.add_sub_cancel' h.le]

/-- **A homeomorphism carries colourings.** A homeomorphism of the plane that fixes the upper half
plane and carries one diagram onto another, with the corners at the vertices in order, carries the
colourings of the slices. -/
theorem carries_slices {ρ ρ' : ι → ℕ} (hW : W.IsGraph V) (hW' : W'.IsGraph V')
    (hψ : ∀ z, 0 ≤ z.im → ψ z = z) (hD : ψ '' W.drawing = W'.drawing)
    (hN : ψ '' W.nodes V = W'.nodes V') (hw : W.width W.length = W'.width W'.length)
    (hν : ∀ j < W.length, j ∈ V → ν (f (W.point j)) = W.upper j) (hρ : ∀ i, ρ i ≤ ν i)
    (hρ' : ∀ i, ρ' i ≤ ν i)
    (hV : ∀ j' < W'.length, j' ∈ V' → ∃ j < W.length, j ∈ V ∧ ψ (W.point j) = W'.point j' ∧
      W.CornersCorrespond W' V V' ψ (ρ (f (W.point j))) (ρ' (f (W.point j))) j j')
    {R : Bool → ℕ × ℕ → ℕ × ℕ → Prop} (hR : ∀ s x x', R s x x' → W.Corresponds W' V V' ψ s x x')
    (hex : ∀ x' ∈ W'.strandIndex, ∃ s x, R s x x') :
    Carries ν ρ ρ' (W.slices V f) (W'.slices V' (f ∘ ψ.symm)) R := by
  have hf {j j' : ℕ} (h : ψ (W.point j) = W'.point j') :
      (f ∘ ψ.symm) (W'.point j') = f (W.point j) :=
    congrArg f (ψ.symm_apply_eq.2 h.symm)
  have hν' : ∀ j' < W'.length, j' ∈ V' → ν ((f ∘ ψ.symm) (W'.point j')) = W'.upper j' := by
    intro j' hj' h'
    obtain ⟨j, hj, h, e, hc, -⟩ := hV j' hj' h'
    rw [hf e, hν j hj h, hc]
  have turn {i : ι} {u m' : ℕ} (hu : ν i = u) (hm' : m' < u) :
      ∃ m < u, (ρ i + m) % u = (ρ' i + m') % u := by
    refine ⟨(ρ' i + m' + (u - ρ i)) % u, Nat.mod_lt _ (by omega), ?_⟩
    have := hρ i
    rw [Nat.add_mod_mod, (by omega : ρ i + (ρ' i + m' + (u - ρ i)) = ρ' i + m' + u),
      Nat.add_mod_right]
  refine ⟨fun x' hx' => ?_, fun {K e T} h => ?_, fun {K d G} h => ?_⟩
  · obtain ⟨s, x, h⟩ := hex x' ((hW'.isPlace_slices hν').1 hx')
    exact ⟨s, x, (hW.isPlace_slices hν).2 (hR s x x' h).1, h⟩
  · obtain ⟨hT, he⟩ := (hW.isStrandColouring_slices hν).1 h
    obtain ⟨T', hT', h₁, h₂⟩ := hT.exists_carried hW hW' hψ hD hN hw
    refine ⟨T', (hW'.isStrandColouring_slices hν').2 ⟨hT', fun j' hj' h' m' hm' => ?_⟩,
      by rw [length_slices, length_slices, h₁], fun s x x' h => ?_⟩
    · obtain ⟨j, hj, h, e, hc, hc', -⟩ := hV j' hj' h'
      obtain ⟨m, hm, h₃⟩ := turn (hν j hj h) (hc ▸ hm')
      have hl := W.width_succ j hj
      have hl' := W'.width_succ j' hj'
      rw [h₂ (j + 1, W.left j + m) ⟨hj, by simp only; omega⟩ (j' + 1, W'.left j' + m')
        ⟨hj', by simp only; omega⟩ (hc' m hm m' (hc ▸ hm') h₃).1, ← he j hj h m hm, hf e, rotated,
        rotated, hν j hj h, h₃]
    · exact h₂ x (hR s x x' h).1 x' (hR s x x' h).2.1 (hR s x x' h).2.2.1
  · obtain ⟨hG, hd⟩ := (hW.isGapColouring_slices hν).1 h
    obtain ⟨G', hG', h₁, h₂⟩ := hG.exists_carried hψ hD hw
    have upper : ∀ j' < W'.length, j' ∈ V' → ∀ m' < W'.upper j',
        rotated ν ρ' d ((f ∘ ψ.symm) (W'.point j')) m' = G' (j' + 1) (W'.left j' + m') := by
      intro j' hj' h' m' hm'
      obtain ⟨j, hj, h, e, hc, hc', -⟩ := hV j' hj' h'
      obtain ⟨m, hm, h₃⟩ := turn (hν j hj h) (hc ▸ hm')
      have hl := W.width_succ j hj
      have hl' := W'.width_succ j' hj'
      rw [h₂ (j + 1) hj (W.left j + m) (by omega) (j' + 1) hj' (W'.left j' + m') (by omega)
        (hc' m hm m' (hc ▸ hm') h₃).2, ← (hd j hj h).2 m hm, hf e, rotated, rotated, hν j hj h, h₃]
    refine ⟨G', (hW'.isGapColouring_slices hν').2 ⟨hG', fun j' hj' h' => ⟨?_, upper j' hj' h'⟩⟩,
      by rw [length_slices, length_slices, h₁], fun s x x' h => ?_⟩
    · rcases (W'.upper j').eq_zero_or_pos with hu | hu
      · obtain ⟨j, hj, h, e, hc, -, hc'⟩ := hV j' hj' h'
        have hl := W.width_eq j hj
        have hl' := W'.width_eq j' hj'
        have h₃ := hρ (f (W.point j))
        have h₄ := hρ' (f (W.point j))
        rw [hν j hj h, hc, hu, Nat.le_zero] at h₃ h₄
        rw [h₂ j hj.le (W.left j) (by omega) j' hj'.le (W'.left j') (by omega) (hc' (hc.trans hu)),
          ← (hd j hj h).1, hf e, rotated, rotated, h₃, h₄]
      · exact (upper j' hj' h' 0 hu).trans ((hG' j' hj').1 _ le_rfl)
    · obtain ⟨⟨hx₁, hx₂⟩, ⟨hx₁', hx₂'⟩, -, h₃, h₄⟩ := hR s x x' h
      refine ⟨h₂ _ hx₁ _ ?_ _ hx₁' _ hx₂'.le h₃, h₂ _ hx₁ _ ?_ _ hx₁' _ hx₂' h₄⟩ <;>
        cases s <;> simp only [cond_true, cond_false] <;> omega

end Skein.WebDrawing.Numbers
