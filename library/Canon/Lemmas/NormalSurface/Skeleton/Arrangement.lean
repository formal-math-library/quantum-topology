/-
Disjoint corner arcs in a face are determined by their numbers at the three corners.
-/
import Canon.Lemmas.NormalSurface.Skeleton.Face
import Canon.Lemmas.NormalSurface.Skeleton.EdgeMap

/-!
# Layouts of arcs in a face

Disjoint corner arcs in a face are numbered at each corner from the corner outwards, and the
number is read off either edge at the corner.  So two families with equally many arcs at each
corner are carried onto one another by a homeomorphism of the face with any monotone values on
the sides that carry the one set of end points onto the other.

## Main definitions

* `NormalSurface.IsArcLayout`: disjoint corner arcs numbered from their corners.
* `NormalSurface.layoutUnion`: their union.

## Main results

* `NormalSurface.exists_isArcLayout`: a disjoint family can be numbered.
* `NormalSurface.IsArcLayout.image_eq_of_boundary`: monotone maps of the sides respect numbers.
* `NormalSurface.IsArcLayout.exists_isFaceMap`: the homeomorphism of the face.
-/

open Set

namespace NormalSurface

variable {a b c : Fin 4} {A A' : Set (stdSimplex ℝ (Fin 4))}

/-- The points of an edge of a face lie in the face. -/
theorem edgeOf_subset_faceSet (hba : b ≠ a) (hca : c ≠ a) : edgeOf b c ⊆ faceSet a :=
  fun _ hx => hx a hba.symm hca.symm

/-- A face map keeps the edges of its face. -/
theorem IsFaceMap.mem_edgeOf_iff {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (h : IsFaceMap a ψ) {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet a) (b c : Fin 4) :
    ψ x ∈ edgeOf b c ↔ x ∈ edgeOf b c :=
  forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => h.apply_eq_zero_iff x hx i

/-- A face map fixes the corners of its face. -/
theorem IsFaceMap.apply_cornerPoint {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (h : IsFaceMap a ψ) (hb : b ≠ a) : ψ (cornerPoint b) = cornerPoint b := by
  rw [eq_cornerPoint_iff]
  intro i hi
  rw [h.apply_eq_zero_iff _ (cornerPoint_mem_faceSet hb), cornerPoint_apply,
    Pi.single_eq_of_ne hi]

/-- **The two sides of a corner arc.** -/
theorem IsCornerArc.exists_side (h : IsCornerArc a b A) :
    ∃ F : stdSimplex ℝ (Fin 4) → ℝ, ContinuousOn F (faceSet a) ∧
      (∀ x ∈ faceSet a, F x = 0 ↔ x ∈ A) ∧ F (cornerPoint b) < 0 ∧
      ∀ x ∈ faceSet a, (x : Fin 4 → ℝ) b = 0 → 0 < F x := by
  obtain ⟨hba, ψ, k, hψ, hkb, hki, rfl⟩ := h
  obtain ⟨e, he, -⟩ := hψ.exists_homeomorph
  classical
  let F : stdSimplex ℝ (Fin 4) → ℝ := fun x =>
    if hx : x ∈ faceSet a then affineValue k (e.symm ⟨x, hx⟩) else 0
  have hF : ∀ y ∈ faceSet a, F (ψ y) = affineValue k y := fun y hy => by
    have hψy : e ⟨y, hy⟩ = ⟨ψ y, hψ.bijOn.mapsTo hy⟩ := Subtype.ext (he _)
    simp only [F, dif_pos (hψ.bijOn.mapsTo hy), ← hψy, e.symm_apply_apply]
  refine ⟨F, ?_, fun x hx => ?_, ?_, fun x hx hxb => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_affineValue k).comp (continuous_subtype_val.comp e.symm.continuous)).congr
      fun x => by simp [F]
  · obtain ⟨y, hy, rfl⟩ := hψ.bijOn.surjOn hx
    rw [hF y hy]
    refine ⟨fun h0 => ⟨y, ⟨hy, h0⟩, rfl⟩, fun ⟨z, hz, hzy⟩ => ?_⟩
    rw [← hψ.bijOn.injOn hz.1 hy hzy]
    exact hz.2
  · rw [← hψ.apply_cornerPoint hba, hF _ (cornerPoint_mem_faceSet hba), affineValue_cornerPoint]
    exact hkb
  · obtain ⟨y, hy, rfl⟩ := hψ.bijOn.surjOn hx
    rw [hF y hy]
    rw [hψ.apply_eq_zero_iff y hy] at hxb
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < (y : Fin 4 → ℝ) i :=
      Finset.exists_lt_of_sum_lt (by simp [coord_sum y])
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, mul_pos (hki i ?_ ?_) hi⟩
    · by_cases hja : j = a
      · rw [hja, show (y : Fin 4 → ℝ) a = 0 from hy, mul_zero]
      by_cases hjb : j = b
      · rw [hjb, hxb, mul_zero]
      exact mul_nonneg (hki j hja hjb).le (coord_nonneg y j)
    · rintro rfl
      exact hi.ne' hy
    · rintro rfl
      exact hi.ne' hxb

/-- **A corner arc has one end on each side at its corner.** -/
theorem IsCornerArc.existsUnique_end (h : IsCornerArc a b A) (hca : c ≠ a) (hcb : c ≠ b) :
    ∃! u, u ∈ A ∩ edgeOf b c := by
  obtain ⟨hba, ψ, k, hψ, hkb, hki, rfl⟩ := h
  have hkc := hki c hca hcb
  have hkey : ∀ x ∈ edgeOf b c, (affineValue k x = 0 ↔
      (x : Fin 4 → ℝ) c = k b / (k b - k c)) := fun x hx => by
    rw [edgeOf_comm] at hx
    rw [eq_edgePoint_of_mem hcb hx, affineValue_edgePoint, edgePoint_apply_left hcb,
      eq_div_iff (by linarith)]
    constructor <;> intro h <;> linarith
  refine ⟨ψ (edgePoint c b (k b / (k b - k c)) (div_nonneg_of_nonpos hkb.le (by linarith)) ?_),
    ⟨⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩, ?_⟩
  · rw [div_le_one_of_neg (by linarith)]
    linarith
  · exact edgeOf_subset_faceSet hca hba (edgePoint_mem _ _ _ _ _)
  · refine (hkey _ ?_).2 (edgePoint_apply_left hcb _ _ _)
    rw [edgeOf_comm]
    exact edgePoint_mem _ _ _ _ _
  · rw [hψ.mem_edgeOf_iff (edgeOf_subset_faceSet hca hba (edgePoint_mem _ _ _ _ _)), edgeOf_comm]
    exact edgePoint_mem _ _ _ _ _
  · rintro _ ⟨⟨y, hy, rfl⟩, hye⟩
    rw [hψ.mem_edgeOf_iff hy.1] at hye
    refine congrArg ψ (injOn_edge hcb.symm hye ?_ ?_)
    · rw [edgeOf_comm]
      exact edgePoint_mem _ _ _ _ _
    · show (y : Fin 4 → ℝ) c = _
      rw [(hkey y hye).1 hy.2]
      exact (edgePoint_apply_left hcb _ _ _).symm

/-- A corner arc meets the sides of its face only on the two edges at its corner. -/
theorem IsCornerArc.exists_edge_of_mem (h : IsCornerArc a b A) {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ A) (hxb : x ∈ faceBoundary a) : ∃ c, c ≠ a ∧ c ≠ b ∧ x ∈ edgeOf b c := by
  obtain ⟨F, -, hF0, -, hFpos⟩ := h.exists_side
  obtain ⟨hxa, i, hia, hi⟩ := hxb
  have hib : i ≠ b := by
    rintro rfl
    exact (hFpos x hxa hi).ne' ((hF0 x hxa).2 hx)
  have hba := h.1
  obtain ⟨j, hja, hjb, hji⟩ :=
    (by decide : ∀ a b i : Fin 4, ∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ i) a b i
  have huniv : ∀ l, l = a ∨ l = b ∨ l = i ∨ l = j := fun l => by
    simp only [ne_eq, Fin.ext_iff] at *
    omega
  refine ⟨j, hja, hjb, fun l hlb hlj => ?_⟩
  rcases huniv l with rfl | rfl | rfl | rfl
  exacts [hxa, absurd rfl hlb, hi, absurd rfl hlj]

/-- A corner arc meets an edge at its corner in one point and misses the other side. -/
theorem IsCornerArc.notMem_edgeOf (h : IsCornerArc a b A) (hcb : c ≠ b)
    {d : Fin 4} (hdb : d ≠ b) {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ A) :
    x ∉ edgeOf c d := fun hxe => by
  obtain ⟨F, -, hF0, -, hFpos⟩ := h.exists_side
  exact (hFpos x (h.subset_faceSet hx) (hxe b hcb.symm hdb.symm)).ne'
    ((hF0 x (h.subset_faceSet hx)).2 hx)

/-- The side of a point of an edge is decided by its position. -/
theorem IsCornerArc.side_neg_iff (h : IsCornerArc a b A) (hca : c ≠ a) (hcb : c ≠ b)
    {F : stdSimplex ℝ (Fin 4) → ℝ} (hFc : ContinuousOn F (faceSet a))
    (hF0 : ∀ x ∈ faceSet a, F x = 0 ↔ x ∈ A) (hFb : F (cornerPoint b) < 0)
    (hFpos : ∀ x ∈ faceSet a, (x : Fin 4 → ℝ) b = 0 → 0 < F x)
    {u x : stdSimplex ℝ (Fin 4)} (hu : u ∈ A ∩ edgeOf b c) (hx : x ∈ edgeOf b c) :
    F x < 0 ↔ (x : Fin 4 → ℝ) c < (u : Fin 4 → ℝ) c := by
  let P : Icc (0 : ℝ) 1 → stdSimplex ℝ (Fin 4) := fun s => edgePoint c b s s.2.1 s.2.2
  have hPc : Continuous P := Continuous.subtype_mk (continuous_pi fun i => by fun_prop) _
  have hPe : ∀ s, P s ∈ edgeOf b c := fun s => edgeOf_comm c b ▸ edgePoint_mem _ _ _ _ _
  have hPs : ∀ s, (P s : Fin 4 → ℝ) c = s := fun s => edgePoint_apply_left hcb _ _ _
  have hP : ∀ y ∈ edgeOf b c, ∀ hy, P ⟨(y : Fin 4 → ℝ) c, hy⟩ = y := fun y hy _ =>
    injOn_edge hcb.symm (hPe _) hy (hPs _)
  have hcont : Continuous fun s => F (P s) :=
    hFc.comp_continuous hPc fun s => edgeOf_subset_faceSet h.1 hca (hPe s)
  have hzero : ∀ s, F (P s) = 0 → P s = u := fun s hs =>
    (h.existsUnique_end hca hcb).unique
      ⟨(hF0 _ (edgeOf_subset_faceSet h.1 hca (hPe s))).1 hs, hPe s⟩ hu
  have hend : ∀ y ∈ edgeOf b c, F y = 0 ↔ (y : Fin 4 → ℝ) c = (u : Fin 4 → ℝ) c := fun y hy => by
    rw [hF0 y (edgeOf_subset_faceSet h.1 hca hy)]
    exact ⟨fun hyA => by rw [(h.existsUnique_end hca hcb).unique ⟨hyA, hy⟩ hu],
      fun e => injOn_edge hcb.symm hy hu.2 e ▸ hu.1⟩
  set s₀ : Icc (0 : ℝ) 1 := ⟨(x : Fin 4 → ℝ) c, coord_nonneg x c, coord_le_one x c⟩ with hs₀
  constructor
  · intro hneg
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with e | hlt
    · exact hneg.ne ((hend x hx).2 e.symm)
    have hI : Set.Ici s₀ ⊆ {s | F (P s) ≠ 0} := fun s hs h0 => by
      have hh : (u : Fin 4 → ℝ) c = s := by rw [← hPs s, hzero s h0]
      exact (hlt.trans_le (show (x : Fin 4 → ℝ) c ≤ s from hs)).ne hh
    have h1 : 0 < F (P ⟨1, zero_le_one, le_rfl⟩) :=
      hFpos _ (edgeOf_subset_faceSet h.1 hca (hPe _)) (by
        show (edgePoint c b 1 _ _ : Fin 4 → ℝ) b = 0
        rw [edgePoint_apply_right hcb, sub_self])
    obtain ⟨s, hs, h0⟩ := isPreconnected_Ici.intermediate_value (self_mem_Ici (a := s₀))
      (show (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) ∈ Ici s₀ from coord_le_one x c)
      hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (F (P s₀)) _ from
        ⟨by rw [hs₀, hP x hx ⟨coord_nonneg x c, coord_le_one x c⟩]; exact hneg.le, h1.le⟩)
    exact hI hs h0
  · intro hlt
    by_contra hnn
    push Not at hnn
    have h0 : F (P ⟨0, le_rfl, zero_le_one⟩) < 0 := by
      rwa [show P ⟨0, le_rfl, zero_le_one⟩ = cornerPoint b from (eq_cornerPoint_iff _ _).2
        fun i hi => by
          show (edgePoint c b 0 _ _ : Fin 4 → ℝ) i = 0
          by_cases hic : i = c
          · rw [hic, edgePoint_apply_left hcb]
          · exact edgePoint_mem c b _ _ _ i hic hi]
    obtain ⟨s, hs, hs0⟩ := isPreconnected_Iic.intermediate_value
      (show (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ Iic s₀ from coord_nonneg x c)
      (self_mem_Iic (a := s₀)) hcont.continuousOn
      (show (0 : ℝ) ∈ Icc _ (F (P s₀)) from
        ⟨h0.le, by rw [hs₀, hP x hx ⟨coord_nonneg x c, coord_le_one x c⟩]; exact hnn⟩)
    have hh : (u : Fin 4 → ℝ) c = s := by rw [← hPs s, hzero s hs0]
    exact ((show (s : ℝ) ≤ (x : Fin 4 → ℝ) c from hs).trans_lt hlt).ne hh.symm

/-- A corner arc is connected. -/
theorem IsCornerArc.isPreconnected (h : IsCornerArc a b A) : IsPreconnected A := by
  obtain ⟨_, _, hcut, -, -⟩ := h.isGoodCut
  have := hcut.disc.isConnected.image Subtype.val continuous_subtype_val.continuousOn
  rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right h.subset_faceSet] at this
  exact this.isPreconnected

/-- A disjoint arc lies on one side. -/
theorem IsCornerArc.side_neg_congr (h' : IsPreconnected A') (hsub : A' ⊆ faceSet a)
    (hdisj : Disjoint A A') {F : stdSimplex ℝ (Fin 4) → ℝ} (hFc : ContinuousOn F (faceSet a))
    (hF0 : ∀ x ∈ faceSet a, F x = 0 ↔ x ∈ A) {x y : stdSimplex ℝ (Fin 4)} (hx : x ∈ A')
    (hy : y ∈ A') : F x < 0 ↔ F y < 0 := by
  have key : ∀ {p q}, p ∈ A' → q ∈ A' → F p < 0 → F q < 0 := fun {p q} hp hq hneg => by
    by_contra hnn
    obtain ⟨z, hz, hz0⟩ := h'.intermediate_value hp hq (hFc.mono hsub)
      (show (0 : ℝ) ∈ Icc (F p) (F q) from ⟨hneg.le, not_lt.1 hnn⟩)
    exact Set.disjoint_left.1 hdisj ((hF0 z (hsub hz)).1 hz0) hz
  exact ⟨key hx hy, key hy hx⟩

/-- **Disjoint arcs at one corner come in the same order on both sides.** -/
theorem IsCornerArc.end_lt_congr {d : Fin 4} (h : IsCornerArc a b A) (h' : IsCornerArc a b A')
    (hdisj : Disjoint A A') (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    {u u' v v' : stdSimplex ℝ (Fin 4)} (hu : u ∈ A ∩ edgeOf b c) (hu' : u' ∈ A' ∩ edgeOf b c)
    (hv : v ∈ A ∩ edgeOf b d) (hv' : v' ∈ A' ∩ edgeOf b d) :
    (u' : Fin 4 → ℝ) c < (u : Fin 4 → ℝ) c ↔ (v' : Fin 4 → ℝ) d < (v : Fin 4 → ℝ) d := by
  obtain ⟨F, hFc, hF0, hFb, hFpos⟩ := h.exists_side
  rw [← h.side_neg_iff hca hcb hFc hF0 hFb hFpos hu hu'.2,
    ← h.side_neg_iff hda hdb hFc hF0 hFb hFpos hv hv'.2]
  exact side_neg_congr h'.isPreconnected h'.subset_faceSet hdisj hFc hF0 hu'.1 hv'.1

/-- **An arc at another corner ends beyond a given one.** -/
theorem IsCornerArc.end_lt_of_ne (h : IsCornerArc a b A) (h' : IsCornerArc a c A')
    (hdisj : Disjoint A A') (hcb : c ≠ b)
    {u u' : stdSimplex ℝ (Fin 4)} (hu : u ∈ A ∩ edgeOf b c) (hu' : u' ∈ A' ∩ edgeOf b c) :
    (u : Fin 4 → ℝ) c < (u' : Fin 4 → ℝ) c := by
  obtain ⟨F, hFc, hF0, hFb, hFpos⟩ := h.exists_side
  obtain ⟨d, hda, hdb, hdc⟩ := (by decide : ∀ a b c : Fin 4, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c) a b c
  obtain ⟨w, hw, -⟩ := h'.existsUnique_end hda hdc
  rcases lt_trichotomy ((u' : Fin 4 → ℝ) c) ((u : Fin 4 → ℝ) c) with hlt | heq | hgt
  · rw [← h.side_neg_iff h'.1 hcb hFc hF0 hFb hFpos hu hu'.2,
      side_neg_congr h'.isPreconnected h'.subset_faceSet hdisj hFc hF0 hu'.1 hw.1] at hlt
    exact absurd hlt (hFpos w (h'.subset_faceSet hw.1) (hw.2 b hcb.symm hdb.symm)).not_gt
  · exact absurd (injOn_edge hcb.symm hu'.2 hu.2 heq ▸ hu'.1)
      (Set.disjoint_left.1 hdisj hu.1)
  · exact hgt

/-- The union of the arcs numbered below `n`. -/
def layoutUnion (n : Fin 4 → ℕ) (L : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))) :
    Set (stdSimplex ℝ (Fin 4)) :=
  ⋃ b, ⋃ i < n b, L b i

/-- Disjoint corner arcs, `n b` of them at the corner `b`, numbered from the corner. -/
structure IsArcLayout (a : Fin 4) (n : Fin 4 → ℕ)
    (L : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))) : Prop where
  /-- They are corner arcs. -/
  isCornerArc : ∀ b, ∀ i < n b, IsCornerArc a b (L b i)
  /-- They are disjoint. -/
  disjoint : ∀ b, ∀ i < n b, ∀ b', ∀ i' < n b', (b, i) ≠ (b', i') → Disjoint (L b i) (L b' i')
  /-- They are numbered from the corner, on both edges. -/
  ordered : ∀ b c, c ≠ a → c ≠ b → ∀ i j, i < j → j < n b → ∀ u ∈ L b i ∩ edgeOf b c,
    ∀ v ∈ L b j ∩ edgeOf b c, (u : Fin 4 → ℝ) c < (v : Fin 4 → ℝ) c

variable {n : Fin 4 → ℕ} {L L' : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}

/-- Membership in the union. -/
theorem mem_layoutUnion {x : stdSimplex ℝ (Fin 4)} :
    x ∈ layoutUnion n L ↔ ∃ b, ∃ i < n b, x ∈ L b i := by
  simp [layoutUnion]

/-- The arcs that meet an edge are those at its ends. -/
theorem IsArcLayout.corner_of_mem_edgeOf (h : IsArcLayout a n L)
    {b' : Fin 4} {i : ℕ} (hi : i < n b') {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ L b' i)
    (hxe : x ∈ edgeOf b c) : b' = b ∨ b' = c := by
  by_contra hne
  push Not at hne
  exact (h.isCornerArc b' i hi).notMem_edgeOf hne.1.symm hne.2.symm hx hxe

/-- The points nearer to `b` than the end of an arc at `b` are counted by its number. -/
theorem IsArcLayout.ncard_nearer (h : IsArcLayout a n L) (hcb : c ≠ b) (hca : c ≠ a) {i : ℕ}
    (hi : i < n b) {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ L b i ∩ edgeOf b c) :
    {y ∈ layoutUnion n L ∩ edgeOf b c | (y : Fin 4 → ℝ) c < (x : Fin 4 → ℝ) c}.ncard = i := by
  have hba := (h.isCornerArc b i hi).1
  have hex : ∀ j, j < n b → ∃! u, u ∈ L b j ∩ edgeOf b c := fun j hj =>
    (h.isCornerArc b j hj).existsUnique_end hca hcb
  choose u hu huniq using hex
  have hset : {y ∈ layoutUnion n L ∩ edgeOf b c | (y : Fin 4 → ℝ) c < (x : Fin 4 → ℝ) c} =
      range fun j : Fin i => u j (j.2.trans hi) := by
    ext y
    constructor
    · rintro ⟨⟨hy, hye⟩, hlt⟩
      obtain ⟨b', j, hj, hyj⟩ := mem_layoutUnion.1 hy
      rcases h.corner_of_mem_edgeOf hj hyj hye with rfl | rfl
      · refine ⟨⟨j, ?_⟩, ((huniq j hj) y ⟨hyj, hye⟩).symm⟩
        rcases lt_trichotomy j i with hji | rfl | hij
        · exact hji
        · rw [(huniq j hj) y ⟨hyj, hye⟩, ← (huniq j hj) x hx] at hlt
          exact absurd hlt (lt_irrefl _)
        · exact absurd (h.ordered b' c hca hcb i j hij hj x hx y ⟨hyj, hye⟩) hlt.not_gt
      · exact absurd ((h.isCornerArc b i hi).end_lt_of_ne (h.isCornerArc b' j hj)
          (h.disjoint b i hi b' j hj (by simp [hcb.symm])) hcb hx ⟨hyj, hye⟩) hlt.not_gt
    · rintro ⟨j, rfl⟩
      exact ⟨⟨mem_layoutUnion.2 ⟨b, j, j.2.trans hi, (hu _ _).1⟩, (hu _ _).2⟩,
        h.ordered b c hca hcb j i j.2 hi _ (hu _ _) x hx⟩
  rw [hset, ncard_range_of_injective, Nat.card_fin]
  intro j k hjk
  by_contra hne
  have hk := (hu k (k.2.trans hi)).1
  rw [← show u j (j.2.trans hi) = u k (k.2.trans hi) from hjk] at hk
  exact Set.disjoint_left.1 (h.disjoint b j (j.2.trans hi) b k (k.2.trans hi)
    (by simpa [Fin.val_inj] using hne)) (hu _ _).1 hk

/-- Beyond the end of an arc at `c` lie all arcs at `b`. -/
theorem IsArcLayout.le_ncard_nearer (h : IsArcLayout a n L) (hcb : c ≠ b) {i : ℕ} (hi : i < n c)
    (hfin : (layoutUnion n L ∩ edgeOf b c).Finite) {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ L c i ∩ edgeOf b c) :
    n b ≤ {y ∈ layoutUnion n L ∩ edgeOf b c | (y : Fin 4 → ℝ) c < (x : Fin 4 → ℝ) c}.ncard := by
  have hex : ∀ j, j < n b → ∃ u, u ∈ L b j ∩ edgeOf b c := fun j hj =>
    ((h.isCornerArc b j hj).existsUnique_end (h.isCornerArc c i hi).1 hcb).exists
  choose u hu using hex
  calc n b = (range fun j : Fin (n b) => u j j.2).ncard := by
        rw [ncard_range_of_injective, Nat.card_fin]
        intro j k hjk
        by_contra hne
        have hk := (hu k k.2).1
        rw [← show u j j.2 = u k k.2 from hjk] at hk
        exact Set.disjoint_left.1 (h.disjoint b j j.2 b k k.2 (by simpa [Fin.val_inj] using hne))
          (hu _ _).1 hk
    _ ≤ _ := by
        refine ncard_le_ncard ?_ (hfin.subset fun y hy => hy.1)
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨mem_layoutUnion.2 ⟨b, j, j.2, (hu _ _).1⟩, (hu _ _).2⟩,
          (h.isCornerArc b j j.2).end_lt_of_ne (h.isCornerArc c i hi)
            (h.disjoint b j j.2 c i hi (by simp [hcb.symm])) hcb (hu _ _) hx⟩

/-- A layout meets each edge in finitely many points. -/
theorem IsArcLayout.finite_inter_edgeOf (h : IsArcLayout a n L) (hba : b ≠ a) (hca : c ≠ a)
    (hcb : c ≠ b) : (layoutUnion n L ∩ edgeOf b c).Finite := by
  rw [layoutUnion, iUnion_inter]
  refine finite_iUnion fun b' => ?_
  rw [iUnion₂_inter]
  refine Set.Finite.biUnion (Set.finite_Iio (n b')) fun i hi => ?_
  refine Set.Subsingleton.finite fun x hx y hy => ?_
  rcases h.corner_of_mem_edgeOf hi hx.1 hx.2 with rfl | rfl
  · exact ((h.isCornerArc _ i hi).existsUnique_end hca hcb).unique hx hy
  · rw [edgeOf_comm] at hx hy
    exact ((h.isCornerArc _ i hi).existsUnique_end hba hcb.symm).unique hx hy

/-- **Monotone maps of the sides respect the numbers of the arcs.** -/
theorem IsArcLayout.image_eq_of_boundary (h : IsArcLayout a n L) (h' : IsArcLayout a n L')
    {e : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (he : ∀ b c, b ≠ a → c ≠ a → c ≠ b →
      e '' (layoutUnion n L ∩ edgeOf b c) = layoutUnion n L' ∩ edgeOf b c)
    (hmono : ∀ b c, b ≠ a → c ≠ a → c ≠ b → ∀ x ∈ edgeOf b c, ∀ y ∈ edgeOf b c,
      (x : Fin 4 → ℝ) c < (y : Fin 4 → ℝ) c → (e x : Fin 4 → ℝ) c < (e y : Fin 4 → ℝ) c)
    {i : ℕ} (hi : i < n b) : e '' (L b i ∩ faceBoundary a) = L' b i ∩ faceBoundary a := by
  have hba := (h.isCornerArc b i hi).1
  have key : ∀ c, c ≠ a → c ≠ b → e '' (L b i ∩ edgeOf b c) = L' b i ∩ edgeOf b c := by
    intro c hca hcb
    obtain ⟨x, hx, hxu⟩ := (h.isCornerArc b i hi).existsUnique_end hca hcb
    obtain ⟨x', hx', hxu'⟩ := (h'.isCornerArc b i hi).existsUnique_end hca hcb
    rw [eq_singleton_iff_unique_mem.2 ⟨hx, hxu⟩, eq_singleton_iff_unique_mem.2 ⟨hx', hxu'⟩,
      image_singleton, singleton_eq_singleton_iff]
    have hxU : x ∈ layoutUnion n L ∩ edgeOf b c := ⟨mem_layoutUnion.2 ⟨b, i, hi, hx.1⟩, hx.2⟩
    obtain ⟨hexU, hexe⟩ := (he b c hba hca hcb).subset ⟨x, hxU, rfl⟩
    obtain ⟨b', j, hj, hexj⟩ := mem_layoutUnion.1 hexU
    have hcard : {y ∈ layoutUnion n L' ∩ edgeOf b c |
        (y : Fin 4 → ℝ) c < (e x : Fin 4 → ℝ) c}.ncard = i := by
      have hm := hmono b c hba hca hcb
      have himg : {y ∈ layoutUnion n L' ∩ edgeOf b c |
          (y : Fin 4 → ℝ) c < (e x : Fin 4 → ℝ) c} = e ''
          {y ∈ layoutUnion n L ∩ edgeOf b c | (y : Fin 4 → ℝ) c < (x : Fin 4 → ℝ) c} := by
        ext z
        constructor
        · rintro ⟨hz, hlt⟩
          obtain ⟨y, hy, rfl⟩ := (he b c hba hca hcb).superset hz
          refine ⟨y, ⟨hy, ?_⟩, rfl⟩
          rcases lt_trichotomy ((y : Fin 4 → ℝ) c) ((x : Fin 4 → ℝ) c) with h1 | h1 | h1
          · exact h1
          · rw [injOn_edge hcb.symm hy.2 hx.2 h1] at hlt
            exact absurd hlt (lt_irrefl _)
          · exact absurd (hm x hx.2 y hy.2 h1) hlt.not_gt
        · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
          exact ⟨(he b c hba hca hcb).subset ⟨y, hy, rfl⟩, hm y hy.2 x hx.2 hlt⟩
      rw [himg, InjOn.ncard_image, h.ncard_nearer hcb hca hi hx]
      intro y hy z hz hyz
      rcases lt_trichotomy ((y : Fin 4 → ℝ) c) ((z : Fin 4 → ℝ) c) with h1 | h1 | h1
      · exact absurd (congrArg (fun w : stdSimplex ℝ (Fin 4) => (w : Fin 4 → ℝ) c) hyz)
          (hm y hy.1.2 z hz.1.2 h1).ne
      · exact injOn_edge hcb.symm hy.1.2 hz.1.2 h1
      · exact absurd (congrArg (fun w : stdSimplex ℝ (Fin 4) => (w : Fin 4 → ℝ) c) hyz)
          (hm z hz.1.2 y hy.1.2 h1).ne'
    rcases h'.corner_of_mem_edgeOf hj hexj hexe with rfl | rfl
    · rw [h'.ncard_nearer hcb hca hj ⟨hexj, hexe⟩] at hcard
      subst hcard
      exact hxu' _ ⟨hexj, hexe⟩
    · have := h'.le_ncard_nearer hcb hj (h'.finite_inter_edgeOf hba hca hcb) ⟨hexj, hexe⟩
      omega
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩
    obtain ⟨c, hca, hcb, hxe⟩ := (h.isCornerArc b i hi).exists_edge_of_mem hx hxb
    obtain ⟨hz, hze⟩ := (key c hca hcb).subset ⟨x, ⟨hx, hxe⟩, rfl⟩
    obtain ⟨d, hda, hdb, hdc⟩ := (by decide : ∀ a b c : Fin 4, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c) a b c
    exact ⟨hz, edgeOf_subset_faceSet hba hca hze, d, hda, hze d hdb hdc⟩
  · rintro ⟨hz, hzb⟩
    obtain ⟨c, hca, hcb, hze⟩ := (h'.isCornerArc b i hi).exists_edge_of_mem hz hzb
    obtain ⟨x, ⟨hx, hxe⟩, rfl⟩ := (key c hca hcb).superset ⟨hz, hze⟩
    obtain ⟨d, hda, hdb, hdc⟩ := (by decide : ∀ a b c : Fin 4, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c) a b c
    exact ⟨x, ⟨hx, edgeOf_subset_faceSet hba hca hxe, d, hda, hxe d hdb hdc⟩, rfl⟩

/-- **Two layouts are carried onto one another with given values on the sides.** -/
theorem IsArcLayout.exists_isFaceMap (h : IsArcLayout a n L) (h' : IsArcLayout a n L')
    {e : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} (hec : ContinuousOn e (faceBoundary a))
    (heb : BijOn e (faceBoundary a) (faceBoundary a))
    (hez : ∀ x ∈ faceBoundary a, ∀ i, (e x : Fin 4 → ℝ) i = 0 ↔ (x : Fin 4 → ℝ) i = 0)
    (heL : ∀ b, ∀ i < n b, e '' (L b i ∩ faceBoundary a) = L' b i ∩ faceBoundary a) :
    ∃ ψ, IsFaceMap a ψ ∧ EqOn ψ e (faceBoundary a) ∧ ∀ b, ∀ i < n b, ψ '' L b i = L' b i := by
  classical
  obtain ⟨N, ⟨ε⟩⟩ := Finite.exists_equiv_fin ((b : Fin 4) × Fin (n b))
  let pre (L₀ : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))) (p : Fin N) : Set (faceSet a) :=
    Subtype.val ⁻¹' L₀ (ε.symm p).1 (ε.symm p).2
  have hsub : ∀ x ∈ faceBoundary a, x ∈ faceSet a := fun x hx => hx.1
  let g : faceSet a → faceSet a := fun x =>
    if hx : (x : stdSimplex ℝ (Fin 4)) ∈ faceBoundary a then ⟨e x, hsub _ (heb.mapsTo hx)⟩ else x
  have hgval : ∀ x : faceSet a, x.1 ∈ faceBoundary a → (g x).1 = e x := fun x hx => by simp [g, hx]
  have hgc : ContinuousOn g (Subtype.val ⁻¹' faceBoundary a) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (hec.comp continuous_subtype_val.continuousOn fun x hx => hx).congr hgval
  have hgb : BijOn g (Subtype.val ⁻¹' faceBoundary a) (Subtype.val ⁻¹' faceBoundary a) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · show (g x).1 ∈ faceBoundary a
      rw [hgval x hx]
      exact heb.mapsTo hx
    · exact Subtype.ext (heb.injOn hx hy (by rw [← hgval x hx, ← hgval y hy, hxy]))
    · obtain ⟨x, hx, hxy⟩ := heb.surjOn hy
      exact ⟨⟨x, hsub x hx⟩, hx, Subtype.ext ((hgval ⟨x, hsub x hx⟩ hx).trans hxy)⟩
  have hd : ∀ L₀, IsArcLayout a n L₀ → Pairwise fun p q => Disjoint (pre L₀ p) (pre L₀ q) :=
    fun L₀ h₀ p q hpq => (h₀.disjoint _ _ (ε.symm p).2.2 _ _ (ε.symm q).2.2 (by
      intro e₀
      obtain ⟨h1, h2⟩ := Prod.mk.inj e₀
      exact hpq (ε.symm.injective (Sigma.ext h1 ((Fin.heq_ext_iff (by rw [h1])).2 h2))))).preimage _
  have hgood : ∀ L₀, IsArcLayout a n L₀ → ∀ p, BallCut.IsGoodCut ℂ ℝ
      (Subtype.val ⁻¹' faceBoundary a) (pre L₀ p) := fun L₀ h₀ p =>
    (h₀.isCornerArc _ _ (ε.symm p).2.2).isGoodCut
  obtain ⟨k, hk, hkD⟩ := BallCut.exists_homeomorph_image_eq (isBallPair_face a) (hd L h)
    (hd L' h') (fun p => (hgood L h p).imp fun A => Exists.imp fun B hB => hB.1)
    (fun p => (hgood L' h' p).imp fun A => Exists.imp fun B hB => hB.1)
    (fun p q _ => Or.inl ⟨hgood L h p, hgood L' h' p⟩) hgc hgb fun p => by
      have hp := heL _ _ (ε.symm p).2.2
      ext y
      constructor
      · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩
        have := hp.subset ⟨x, ⟨hx, hxb⟩, rfl⟩
        rw [← hgval x hxb] at this
        exact ⟨this.1, this.2⟩
      · intro hy
        obtain ⟨x, ⟨hx, hxb⟩, hxy⟩ := hp.superset hy
        exact ⟨⟨x, hsub x hxb⟩, ⟨hx, hxb⟩, Subtype.ext ((hgval _ hxb).trans hxy)⟩
  let ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun x =>
    if hx : x ∈ faceSet a then k ⟨x, hx⟩ else x
  have hψ : ∀ x : faceSet a, ψ x = (k x).1 := fun x => dif_pos x.2
  have hψe : EqOn ψ e (faceBoundary a) := fun x hx => by
    rw [← hgval ⟨x, hsub x hx⟩ hx, ← hk (show (⟨x, hsub x hx⟩ : faceSet a) ∈ _ from hx)]
    exact hψ ⟨x, _⟩
  refine ⟨ψ,
    ⟨?_, ⟨fun x hx => (hψ ⟨x, hx⟩).symm ▸ (k _).2, fun x hx y hy hxy => ?_, fun y hy => ?_⟩,
    fun x hx i => ?_⟩, hψe, fun b i hi => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp k.continuous).congr fun x => (hψ x).symm
  · rw [hψ ⟨x, hx⟩, hψ ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (k.injective (Subtype.ext hxy))
  · exact ⟨k.symm ⟨y, hy⟩, (k.symm _).2, by rw [hψ, k.apply_symm_apply]⟩
  · by_cases hxb : x ∈ faceBoundary a
    · rw [hψe hxb]
      exact hez x hxb i
    · rw [hψ ⟨x, hx⟩]
      by_cases hia : i = a
      · subst hia
        exact iff_of_true (k _).2 hx
      refine ⟨fun h0 => absurd ?_ hxb, fun h0 => absurd ⟨hx, i, hia, h0⟩ hxb⟩
      obtain ⟨z, hz, hzx⟩ := hgb.surjOn (show k ⟨x, hx⟩ ∈ Subtype.val ⁻¹' faceBoundary a from
        ⟨(k _).2, i, hia, h0⟩)
      rw [← hk hz] at hzx
      rw [k.injective hzx] at hz
      exact hz
  · have key : ∀ q : (b : Fin 4) × Fin (n b),
        k '' (Subtype.val ⁻¹' L q.1 q.2) = Subtype.val ⁻¹' L' q.1 q.2 := fun q => by
      have := hkD (ε q)
      simp only [pre] at this
      rwa [ε.symm_apply_apply] at this
    have hp := key ⟨b, i, hi⟩
    rw [← inter_eq_self_of_subset_right (h.isCornerArc b i hi).subset_faceSet,
      ← inter_eq_self_of_subset_right (h'.isCornerArc b i hi).subset_faceSet,
      ← Subtype.image_preimage_coe, ← Subtype.image_preimage_coe, ← hp, image_image, image_image]
    exact image_congr fun x _ => hψ x

/-- **A disjoint family of corner arcs can be numbered from the corners.** -/
theorem exists_isArcLayout {ι : Type*} [Finite ι] (β : ι → Fin 4)
    (A : ι → Set (stdSimplex ℝ (Fin 4))) (hA : ∀ p, IsCornerArc a (β p) (A p))
    (hd : Pairwise fun p q => Disjoint (A p) (A q))
    (hn : ∀ b, {p | β p = b}.ncard = n b) :
    ∃ L, IsArcLayout a n L ∧ layoutUnion n L = ⋃ p, A p ∧
      ∀ p, ∃ i < n (β p), L (β p) i = A p := by
  classical
  have := Fintype.ofFinite ι
  choose side hsa hsb using (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a
  choose u hu huniq using fun p => (hA p).existsUnique_end (hsa (β p)) (hsb (β p))
  let pos : ι → ℝ := fun p => (u p : Fin 4 → ℝ) (side (β p))
  have hinj : ∀ b, InjOn pos {p | β p = b} := fun b p hp q hq hpq => by
    by_contra hne
    obtain rfl : β p = b := hp
    have hup : u q ∈ edgeOf (β p) (side (β p)) := hq ▸ (hu q).2
    have : u p = u q := injOn_edge (hsb _).symm (hu p).2 hup (by
      simpa only [pos, show β q = β p from hq] using hpq)
    exact Set.disjoint_left.1 (hd hne) (hu p).1 (this ▸ (hu q).1)
  let S : Fin 4 → Finset ℝ := fun b => (Finset.univ.filter fun p => β p = b).image pos
  have hS : ∀ b, (S b).card = n b := fun b => by
    rw [Finset.card_image_of_injOn (by simpa using hinj b), ← hn b, ← ncard_coe_finset]
    simp
  let f : ∀ b, Fin (n b) ↪o ℝ := fun b => (S b).orderEmbOfFin (hS b)
  have hf : ∀ b j, ∃ p, β p = b ∧ pos p = f b j := fun b j => by
    obtain ⟨p, hp, e⟩ := Finset.mem_image.1 ((S b).orderEmbOfFin_mem (hS b) j)
    exact ⟨p, (Finset.mem_filter.1 hp).2, e⟩
  choose q hqβ hqpos using hf
  let L : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4)) := fun b i =>
    if hi : i < n b then A (q b ⟨i, hi⟩) else ∅
  have hL : ∀ b i (hi : i < n b), L b i = A (q b ⟨i, hi⟩) := fun b i hi => dif_pos hi
  have hmem : ∀ p, ∃ i < n (β p), L (β p) i = A p := fun p => by
    obtain ⟨j, hj⟩ : ∃ j, f (β p) j = pos p := by
      have hp : pos p ∈ S (β p) :=
        Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩, rfl⟩
      rw [← Finset.image_orderEmbOfFin_univ (S (β p)) (hS (β p))] at hp
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hp
      exact ⟨j, hj⟩
    refine ⟨j, j.2, ?_⟩
    rw [hL _ _ j.2, hinj (β p) (hqβ _ _) rfl ((hqpos _ _).trans hj)]
  refine ⟨L, ⟨fun b i hi => ?_, fun b i hi b' i' hi' hne => ?_, fun b c hca hcb i j hij hj x hx y
    hy => ?_⟩, ?_, hmem⟩
  · rw [hL b i hi]
    have := hA (q b ⟨i, hi⟩)
    rwa [hqβ] at this
  · rw [hL b i hi, hL b' i' hi']
    refine hd fun e₀ => hne ?_
    obtain rfl : b = b' := (hqβ b ⟨i, hi⟩).symm.trans ((congrArg β e₀).trans (hqβ b' ⟨i', hi'⟩))
    have := congrArg pos e₀
    rw [hqpos, hqpos, (f b).injective.eq_iff, Fin.mk.injEq] at this
    rw [this]
  · rw [hL b i (hij.trans hj)] at hx
    rw [hL b j hj] at hy
    have hi' := hqβ b ⟨i, hij.trans hj⟩
    have hj' := hqβ b ⟨j, hj⟩
    have hne : q b ⟨j, hj⟩ ≠ q b ⟨i, hij.trans hj⟩ := fun e₀ => by
      have := congrArg pos e₀
      rw [hqpos, hqpos, (f b).injective.eq_iff, Fin.mk.injEq] at this
      omega
    have hAi := hA (q b ⟨i, hij.trans hj⟩)
    have hAj := hA (q b ⟨j, hj⟩)
    have hui := hu (q b ⟨i, hij.trans hj⟩)
    have huj := hu (q b ⟨j, hj⟩)
    rw [hi'] at hAi hui
    rw [hj'] at hAj huj
    rw [hAj.end_lt_congr hAi (hd hne) hca hcb (hsa b) (hsb b) hy hx huj hui]
    have hlt : f b ⟨i, hij.trans hj⟩ < f b ⟨j, hj⟩ := (f b).strictMono hij
    simp only [← hqpos, pos, hi', hj'] at hlt
    exact hlt
  · refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun p x hx => ?_)
    · obtain ⟨b, i, hi, hxi⟩ := mem_layoutUnion.1 hx
      rw [hL b i hi] at hxi
      exact mem_iUnion.2 ⟨_, hxi⟩
    · obtain ⟨i, hi, he⟩ := hmem p
      exact mem_layoutUnion.2 ⟨β p, i, hi, he ▸ hx⟩

end NormalSurface
