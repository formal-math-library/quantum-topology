import Canon.Other.Proofs.Lemmas.Knot.Alexander.Graph
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Induction

/-!
# Pieces within one slab

A piece without circles lies in one slab, and a shear of that slab maps it one to one onto an open
connected region of the plane, whose frontier consists of the images of the circles bordering it.

## Main definitions

* `Canon.Alexander.Slicing.Borders`, `Canon.Alexander.Slicing.SlabShear`

## Main results

* `Canon.Alexander.Slicing.Piece.exists_slabShear`
* `Canon.Alexander.Slicing.SlabShear.isOpen_region`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander.Slicing

variable {S : Set (ℂ × ℝ)} (D : Slicing S)

/-- A piece reaches a circle from one of its sides. -/
def Borders (T : Set (ℂ × ℝ)) (j : Fin D.numCircles) : Prop := D.upper j ⊆ T ∨ D.lower j ⊆ T

/-- The vertical direction from a circle into a piece bordering it. -/
def side (T : Set (ℂ × ℝ)) (j : Fin D.numCircles) : ℝ :=
  open scoped Classical in if D.upper j ⊆ T then 1 else -1

/-- A piece without circles with its slab and a shear making it a graph. -/
structure SlabShear (T : Set (ℂ × ℝ)) where
  piece : D.Piece T
  not_circle : ∀ j, ¬ D.circle j ⊆ T
  /-- The number of the slab. -/
  index : ℕ
  index_lt : index < D.numSlabs
  mem_slab : ∀ p ∈ T, p.2 ∈ Ioo (D.level index) (D.level (index + 1))
  /-- The shear. -/
  shear : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)
  shear_snd : ∀ p, (shear p).2 = p.2
  injOn : InjOn (fun p => (shear p).1)
    (S ∩ Prod.snd ⁻¹' Icc (D.level index) (D.level (index + 1)))
  tangent : ∀ x ∈ S, x.2 ∈ Icc (D.level index) (D.level (index + 1)) →
    ∀ v, fderiv ℝ D.defFun.toFun x v = 0 → fderiv ℝ (fun p => (shear p).1) x v = 0 → v = 0

variable {D} {T : Set (ℂ × ℝ)}

/-- A piece without circles lies in one slab. -/
theorem Piece.exists_slabShear (hT : D.Piece T) (h : ∀ j, ¬ D.circle j ⊆ T) :
    Nonempty (D.SlabShear T) := by
  have hlev : ∀ p ∈ T, ∀ i ≤ D.numSlabs, p.2 ≠ D.level i := fun p hp i hi e => by
    obtain ⟨j, hj, hpj⟩ := D.exists_collar hi (hT.subset hp) (by simp [e, D.width_pos.le])
    refine h j ((hT.circle_or j).resolve_right fun hd => disjoint_left.1 hd ?_ hp)
    exact ⟨hpj.1, by rw [height, hj, e]; exact sub_self _⟩
  have hmono : StrictMono D.level := strictMono_nat_of_lt_succ fun i => by
    linarith [D.gap i, D.width_pos]
  obtain ⟨p₀, hp₀⟩ := hT.isConnected.nonempty
  have hex : ∃ k, p₀.2 < D.level k := ⟨_, (D.mem_slabs p₀ (hT.subset hp₀)).2⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have := Nat.find_spec hex
    rw [h0] at this
    linarith [(D.mem_slabs p₀ (hT.subset hp₀)).1]
  have hlt : p₀.2 < D.level (i + 1) := hi ▸ Nat.find_spec hex
  have hle : D.level i ≤ p₀.2 := not_lt.1 (Nat.find_min hex (by omega))
  have hN : i < D.numSlabs := by
    by_contra hn
    linarith [(D.mem_slabs p₀ (hT.subset hp₀)).2, hmono.monotone (not_lt.1 hn)]
  have hsub : ∀ p ∈ T, p.2 ∈ Ioo (D.level i) (D.level (i + 1)) := by
    have hpre := hT.isConnected.isPreconnected.image Prod.snd continuous_snd.continuousOn
    intro p hp
    constructor
    · by_contra hn
      obtain ⟨q, hq, e⟩ := hpre.Icc_subset ⟨p, hp, rfl⟩ ⟨p₀, hp₀, rfl⟩ ⟨not_lt.1 hn, hle⟩
      exact hlev q hq i hN.le e
    · by_contra hn
      obtain ⟨q, hq, e⟩ := hpre.Icc_subset ⟨p₀, hp₀, rfl⟩ ⟨p, hp, rfl⟩ ⟨hlt.le, not_lt.1 hn⟩
      exact hlev q hq (i + 1) hN e
  obtain ⟨G, hG2, hGi, hGd⟩ := D.exists_shear i hN
  exact ⟨⟨hT, h, i, hN, hsub, G, hG2, hGi, hGd⟩⟩

namespace SlabShear

variable (P : D.SlabShear T) {j k : Fin D.numCircles}

/-- The lower end of the slab. -/
def bottom : ℝ := D.level P.index

/-- The upper end of the slab. -/
def top : ℝ := D.level (P.index + 1)

/-- The part of the surface in the closed slab. -/
def inSlab : Set (ℂ × ℝ) := S ∩ Prod.snd ⁻¹' Icc P.bottom P.top

/-- The map of the plane at one height of the shear. -/
def plane (c : ℝ) : ℂ ≃ₘ[ℝ] ℂ where
  toEquiv :=
    { toFun := fun x => (P.shear (x, c)).1
      invFun := fun x => (P.shear.symm (x, c)).1
      left_inv := fun x => by
        show (P.shear.symm ((P.shear (x, c)).1, c)).1 = x
        rw [show ((P.shear (x, c)).1, c) = P.shear (x, c) from Prod.ext rfl (P.shear_snd (x, c)).symm,
          P.shear.symm_apply_apply]
      right_inv := fun x => by
        show (P.shear ((P.shear.symm (x, c)).1, c)).1 = x
        have e : ((P.shear.symm (x, c)).1, c) = P.shear.symm (x, c) := Prod.ext rfl (by
          conv_lhs => rw [show c = (x, c).2 from rfl, ← P.shear.apply_symm_apply (x, c), P.shear_snd])
        rw [e, P.shear.apply_symm_apply] }
  contMDiff_toFun :=
    (contDiff_fst.comp (P.shear.contDiff.comp (contDiff_id.prodMk contDiff_const))).contMDiff
  contMDiff_invFun :=
    (contDiff_fst.comp (P.shear.symm.contDiff.comp (contDiff_id.prodMk contDiff_const))).contMDiff

/-- The shear at a point in coordinates. -/
lemma shear_apply (p : ℂ × ℝ) : P.shear p = (P.plane p.2 p.1, p.2) :=
  Prod.ext rfl (P.shear_snd p)

/-- The image of a circle in the plane. -/
def image (j : Fin D.numCircles) : ℂ ≃ₘ[ℝ] ℂ := (D.chart j).trans (P.plane (D.height j))

/-- The image of the piece in the plane. -/
def region : Set ℂ := (fun p => (P.shear p).1) '' T

/-- The defining function of the sheared surface. -/
def sheared : DefiningFunction (P.shear '' S) := D.defFun.map P.shear

/-- The lower end is below the upper end by more than two widths. -/
lemma gap : P.bottom + 2 * D.width < P.top := D.gap P.index

/-- The piece lies in the closed slab. -/
lemma subset_inSlab : T ⊆ P.inSlab := fun p hp =>
  ⟨P.piece.subset hp, Ioo_subset_Icc_self (P.mem_slab p hp)⟩

/-- The sheared surface has no vertical tangents in the slab. -/
lemma vertical_ne_zero {p : ℂ × ℝ} (hp : p ∈ P.inSlab) :
    fderiv ℝ P.sheared.toFun (P.shear p) (0, 1) ≠ 0 := fun h0 => by
  have hsd : HasFDerivAt P.shear.symm (fderiv ℝ P.shear.symm (P.shear p)) (P.shear p) :=
    (P.shear.symm.contDiff.differentiable (by simp) _).hasFDerivAt
  have hu : HasFDerivAt D.defFun.toFun (fderiv ℝ D.defFun.toFun p) (P.shear.symm (P.shear p)) := by
    rw [P.shear.symm_apply_apply]
    exact ((D.defFun.contDiffAt (D.defFun.subset_dom hp.1)).differentiableAt (by simp)).hasFDerivAt
  have h1 : fderiv ℝ P.sheared.toFun (P.shear p) =
      (fderiv ℝ D.defFun.toFun p).comp (fderiv ℝ P.shear.symm (P.shear p)) :=
    (hu.comp (P.shear p) hsd).fderiv
  rw [h1] at h0
  set e := fderiv ℝ P.shear.symm (P.shear p) (0, 1) with he
  have h3 : (fderiv ℝ P.shear (P.shear.symm (P.shear p))).comp
      (fderiv ℝ P.shear.symm (P.shear p)) = ContinuousLinearMap.id ℝ _ :=
    ((P.shear.contDiff.differentiable (by simp) _).hasFDerivAt.comp _ hsd).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (Eventually.of_forall P.shear.apply_symm_apply))
  have h4 : fderiv ℝ P.shear p e = ((0 : ℂ), (1 : ℝ)) := by
    have h5 := DFunLike.congr_fun h3 (0, 1)
    rw [P.shear.symm_apply_apply] at h5
    exact h5
  have h6 : fderiv ℝ (fun q => (P.shear q).1) p e = 0 := by
    have hd : HasFDerivAt (fun q => (P.shear q).1)
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (fderiv ℝ P.shear p)) p :=
      hasFDerivAt_fst.comp p (P.shear.contDiff.differentiable (by simp) p).hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, h4]
    rfl
  rw [P.tangent p hp.1 hp.2 e h0 h6, map_zero] at h4
  simpa using congrArg Prod.snd h4

/-- The piece lies in the slab and borders circles only at the two ends. -/
lemma height_of_borders (hj : D.Borders T j) :
    (D.upper j ⊆ T ∧ D.height j = P.bottom) ∨
      (¬ D.upper j ⊆ T ∧ D.lower j ⊆ T ∧ D.height j = P.top) := by
  classical
  have hw := D.width_pos
  have hn : ∀ {i k : ℕ}, i ≠ k → D.width < |D.level i - D.level k| := fun {i k} hne => by
    have hmono : Monotone D.level := monotone_nat_of_le_succ fun i => by linarith [D.gap i]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono h.le))]
      linarith [D.gap i, hmono (show i + 1 ≤ k by omega)]
    · rw [abs_of_nonneg (sub_nonneg.2 (hmono h.le))]
      linarith [D.gap k, hmono (show k + 1 ≤ i by omega)]
  have hmono : StrictMono D.level := strictMono_nat_of_lt_succ fun i => by linarith [D.gap i]
  have hpos : ∀ t, 0 < |t| → |t| ≤ D.width →
      (D.height j + t ∈ Ioo P.bottom P.top) →
      (0 < t → D.height j = P.bottom) ∧ (t < 0 → D.height j = P.top) := by
    intro t _ htw ⟨h1, h2⟩
    constructor <;> intro ht <;> rw [abs_le] at htw <;> by_contra hne
    · have hlt : D.circleLevel j ≠ P.index := fun e => hne (by rw [height, e]; rfl)
      rcases lt_or_gt_of_ne hlt with h | h
      · have := hmono.monotone (show D.circleLevel j + 1 ≤ P.index by omega)
        linarith [D.gap (D.circleLevel j), show D.height j = D.level (D.circleLevel j) from rfl,
          show P.bottom = D.level P.index from rfl]
      · have := hmono.monotone (show P.index + 1 ≤ D.circleLevel j by omega)
        linarith [show D.height j = D.level (D.circleLevel j) from rfl,
          show P.top = D.level (P.index + 1) from rfl]
    · have hlt : D.circleLevel j ≠ P.index + 1 := fun e => hne (by rw [height, e]; rfl)
      rcases lt_or_gt_of_ne hlt with h | h
      · have := hmono.monotone (show D.circleLevel j ≤ P.index by omega)
        linarith [show D.height j = D.level (D.circleLevel j) from rfl,
          show P.bottom = D.level P.index from rfl]
      · have := hmono.monotone (show P.index + 1 + 1 ≤ D.circleLevel j by omega)
        linarith [D.gap (P.index + 1), show D.height j = D.level (D.circleLevel j) from rfl,
          show P.top = D.level (P.index + 1) from rfl]
  by_cases hu : D.upper j ⊆ T
  · have hq : (D.chart j 1, D.height j + D.width) ∈ D.upper j := ⟨⟨1, by simp, rfl⟩, by simp [hw]⟩
    exact Or.inl ⟨hu, (hpos D.width (by simp [hw.ne']) (by rw [abs_of_pos hw])
      (P.mem_slab _ (hu hq))).1 hw⟩
  · have hl := hj.resolve_left hu
    have hq : (D.chart j 1, D.height j - D.width) ∈ D.lower j := ⟨⟨1, by simp, rfl⟩, by simp [hw]⟩
    refine Or.inr ⟨hu, hl, (hpos (-D.width) (by simp [hw.ne']) (by rw [abs_neg, abs_of_pos hw])
      ?_).2 (neg_neg_of_pos hw)⟩
    rw [← sub_eq_add_neg]
    exact P.mem_slab _ (hl hq)

/-- The side is one at the bottom, minus one at the top. -/
lemma side_of_borders (hj : D.Borders T j) :
    (D.side T j = 1 ∧ D.height j = P.bottom ∧ D.upper j ⊆ T) ∨
      (D.side T j = -1 ∧ D.height j = P.top ∧ D.lower j ⊆ T) := by
  rcases P.height_of_borders hj with ⟨h, e⟩ | ⟨h, h', e⟩
  · exact Or.inl ⟨by simp [side, h], e, h⟩
  · exact Or.inr ⟨by simp [side, h], e, h'⟩

/-- A bordering circle lies in the closed slab, on the surface. -/
lemma circle_subset_inSlab (hj : D.Borders T j) : D.circle j ⊆ P.inSlab := fun p hp => by
  refine ⟨D.collar_subset (by simp [D.width_pos.le]) j hp, ?_⟩
  have e : p.2 = D.height j := sub_eq_zero.1 hp.2
  rw [mem_preimage, e]
  rcases P.side_of_borders hj with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;>
    exact ⟨by linarith [P.gap, D.width_pos], by linarith [P.gap, D.width_pos]⟩

/-- The region misses the images of the bordering circles. -/
lemma disjoint_region (hj : D.Borders T j) : Disjoint P.region (P.image j '' sphere 0 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨y, hy, e⟩
  have hq : (D.chart j y, D.height j) ∈ D.circle j := ⟨⟨y, hy, rfl⟩, sub_self _⟩
  have := P.injOn (P.subset_inSlab hp) (P.circle_subset_inSlab hj hq) e.symm
  exact disjoint_left.1 ((P.piece.circle_or j).resolve_left (P.not_circle j)) (this ▸ hq) hp

/-- The images of different bordering circles are disjoint. -/
lemma disjoint_image (hj : D.Borders T j) (hk : D.Borders T k) (hne : j ≠ k) :
    Disjoint (P.image j '' sphere 0 1) (P.image k '' sphere 0 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
  have hq : (D.chart j y, D.height j) ∈ D.circle j := ⟨⟨y, hy, rfl⟩, sub_self _⟩
  have hq' : (D.chart k y', D.height k) ∈ D.circle k := ⟨⟨y', hy', rfl⟩, sub_self _⟩
  have := P.injOn (P.circle_subset_inSlab hk hq') (P.circle_subset_inSlab hj hq) e
  exact disjoint_left.1 (D.collar_disjoint (by simp [D.width_pos.le]) (by simp [D.width_pos.le])
    hne) hq (this ▸ hq')

/-- The closure of the piece adds only bordering circles. -/
lemma mem_or_borders (P : D.SlabShear T) {p : ℂ × ℝ} (hp : p ∈ closure T) :
    p ∈ T ∨ ∃ j, D.Borders T j ∧ p ∈ D.circle j := by
  rcases P.piece.closure_subset hp with h | h
  · exact Or.inl h
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    refine Or.inr ⟨j, ?_, hj⟩
    have hw := D.width_pos
    obtain ⟨N, hN, hNS⟩ := D.exists_open_collar (I := Ioo (-D.width) D.width) isOpen_Ioo
      Ioo_subset_Icc_self j
    obtain ⟨q, hqN, hqT⟩ := mem_closure_iff.1 hp N hN (hNS.symm.subset ⟨hj.1, by
      rw [show p.2 - D.height j = 0 from hj.2]; exact ⟨by linarith, hw⟩⟩).2
    obtain ⟨h1, h2⟩ := hNS.subset ⟨P.piece.subset hqT, hqN⟩
    rcases lt_trichotomy (q.2 - D.height j) 0 with h | h | h
    · exact Or.inr ((P.piece.lower_or j).resolve_right fun hd =>
        disjoint_left.1 hd ⟨h1, h2.1.le, h⟩ hqT)
    · exact absurd ((P.piece.circle_or j).resolve_right fun hd =>
        disjoint_left.1 hd ⟨h1, h⟩ hqT) (P.not_circle j)
    · exact Or.inl ((P.piece.upper_or j).resolve_right fun hd =>
        disjoint_left.1 hd ⟨h1, h, h2.2.le⟩ hqT)

/-- The region is open. -/
theorem isOpen_region : IsOpen P.region := by
  obtain ⟨U, hU, hUT⟩ := P.piece.exists_open
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨V, O, g, -, -, hO, hpO, -, -, hgE, -⟩ := exists_section (E := P.shear '' T)
    (N := P.sheared.dom ∩ P.shear '' U) (v := P.sheared.toFun)
    (P.sheared.isOpen_dom.inter (P.shear.toHomeomorph.isOpenMap _ hU))
    ⟨P.sheared.subset_dom ⟨p, P.piece.subset hp, rfl⟩, p, (hUT.symm.subset hp).2, rfl⟩
    (P.sheared.contDiffOn.mono inter_subset_left) (P.vertical_ne_zero (P.subset_inSlab hp))
    (by
      rintro q ⟨hq, x, hx, rfl⟩
      rw [← P.sheared.mem_iff _ hq]
      constructor
      · rintro ⟨y, hy, e⟩
        exact ⟨y, P.piece.subset hy, e⟩
      · rintro ⟨y, hy, e⟩
        exact ⟨x, hUT.subset ⟨P.shear.injective e ▸ hy, hx⟩, rfl⟩)
    ⟨p, hp, rfl⟩
  refine mem_of_superset (hO.mem_nhds hpO) fun x hx => ?_
  obtain ⟨⟨q, hq, e⟩, -⟩ := hgE x hx
  exact ⟨q, hq, congrArg Prod.fst e⟩

/-- The region is connected. -/
theorem isConnected_region : IsConnected P.region :=
  P.piece.isConnected.image _ (continuous_fst.comp P.shear.continuous).continuousOn

/-- The closure of the region adds only images of bordering circles, and is compact. -/
theorem closure_region : IsCompact (closure P.region) ∧ ∀ x ∈ closure P.region,
    x ∈ P.region ∨ ∃ j, D.Borders T j ∧ x ∈ P.image j '' sphere 0 1 := by
  have hK : IsCompact ((fun p => (P.shear p).1) '' closure T) :=
    (D.isCompact.of_isClosed_subset isClosed_closure
      (closure_minimal P.piece.subset D.isCompact.isClosed)).image
        (continuous_fst.comp P.shear.continuous)
  have hsub : closure P.region ⊆ (fun p => (P.shear p).1) '' closure T :=
    closure_minimal (image_mono subset_closure) hK.isClosed
  refine ⟨hK.of_isClosed_subset isClosed_closure hsub, fun x hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hsub hx
  rcases P.mem_or_borders hp with h | ⟨j, hj, ⟨y, hy, e⟩, hz⟩
  · exact Or.inl ⟨p, h, rfl⟩
  · refine Or.inr ⟨j, hj, y, hy, ?_⟩
    show (P.shear (D.chart j y, D.height j)).1 = (P.shear p).1
    rw [e, ← sub_eq_zero.1 (show p.2 - D.height j = 0 from hz)]

end SlabShear

end Canon.Alexander.Slicing

end
