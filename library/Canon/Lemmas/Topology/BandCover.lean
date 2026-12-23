/-
A space that is a closed set with a band attached.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-!
# A closed set with a band attached

A space is the union of a closed set `R` and a band `I × T` that meets `R` in its two ends.  Two
open sets cover it: one retracts on `R`, the other is the open band.  They meet in two pieces that
are contractible if `T` is.  So a band attached to a surface lowers its Euler characteristic by
one.

* `BandCover.exists_cover`: the two open sets.
-/

open Set Topology unitInterval ContinuousMap

namespace BandCover

/-- The map of the interval to itself that stretches the middle third over the whole. -/
noncomputable def stretch (s : I) : I := projIcc 0 1 zero_le_one (3 * (s : ℝ) - 1)

/-- The straight homotopy from the identity to `stretch`. -/
noncomputable def slide (u s : I) : I :=
  ⟨(1 - u : ℝ) • (s : ℝ) + (u : ℝ) • (stretch s : ℝ), convex_Icc 0 1 s.2 (stretch s).2
    (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)⟩

/-- The first third goes to zero. -/
theorem stretch_of_le {s : I} (h : (s : ℝ) ≤ 1 / 3) : stretch s = 0 :=
  projIcc_of_le_left _ (by linarith)

/-- The last third goes to one. -/
theorem stretch_of_ge {s : I} (h : 2 / 3 ≤ (s : ℝ)) : stretch s = 1 :=
  projIcc_of_right_le _ (by linarith)

/-- The homotopy is continuous. -/
theorem continuous_slide : Continuous fun p : I × I => slide p.1 p.2 := by
  have h : Continuous fun p : I × I => (stretch p.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  exact Continuous.subtype_mk (by fun_prop) _

/-- The homotopy begins with the identity. -/
theorem slide_zero_left (s : I) : slide 0 s = s := by
  ext; simp [slide]

/-- The homotopy ends with `stretch`. -/
theorem slide_one_left (s : I) : slide 1 s = stretch s := by
  ext; simp [slide]

/-- The homotopy keeps zero. -/
theorem slide_zero (u : I) : slide u 0 = 0 := by
  ext; simp [slide, stretch_of_le]

/-- The homotopy keeps one. -/
theorem slide_one (u : I) : slide u 1 = 1 := by
  ext; simp [slide, stretch_of_ge (s := 1) (by norm_num)]

/-- The homotopy keeps the first third. -/
theorem slide_lt {s : I} (u : I) (h : (s : ℝ) < 1 / 3) : (slide u s : ℝ) < 1 / 3 := by
  have hu := u.2
  have hs := s.2
  simp only [slide, stretch_of_le h.le, Icc.coe_zero, smul_eq_mul, mul_zero, add_zero]
  nlinarith [hu.1, hu.2, hs.1]

/-- The homotopy keeps the last third. -/
theorem lt_slide {s : I} (u : I) (h : 2 / 3 < (s : ℝ)) : 2 / 3 < (slide u s : ℝ) := by
  have hu := u.2
  have hs := s.2
  simp only [slide, stretch_of_ge h.le, Icc.coe_one, smul_eq_mul, mul_one]
  nlinarith [hu.1, hu.2, hs.2]

variable {P T : Type*} {R : Set P} {j : I × T → P}

open Classical in
/-- Slides the points of the band along it, and keeps those of `R`. -/
noncomputable def push (R : Set P) (j : I × T → P) (u : I) (x : P) : P :=
  if h : x ∉ R ∧ x ∈ range j then j (slide u h.2.choose.1, h.2.choose.2) else x

/-- The points of `R` do not move. -/
theorem push_of_mem (u : I) {x : P} (h : x ∈ R) : push R j u x = x :=
  dif_neg fun h' => h'.1 h

/-- On the band the map slides the first coordinate. -/
theorem push_apply (hj : Function.Injective j) (hm : ∀ p, j p ∈ R ↔ p.1 = 0 ∨ p.1 = 1) (u : I)
    (p : I × T) : push R j u (j p) = j (slide u p.1, p.2) := by
  by_cases h : j p ∈ R
  · rw [push_of_mem u h]
    congr 1
    rcases (hm p).1 h with h | h
    · rw [h, slide_zero, ← h]
    · rw [h, slide_one, ← h]
  · have h' : j p ∉ R ∧ j p ∈ range j := ⟨h, p, rfl⟩
    rw [push, dif_pos h', hj h'.2.choose_spec]

/-- The points that do not lie in the middle third of the band. -/
def collar (j : I × T → P) : Set P := (j '' {p | (p.1 : ℝ) ∈ Icc (1 / 3) (2 / 3)})ᶜ

/-- The points of the band in the collar are those of the outer thirds. -/
theorem apply_mem_collar (hj : Function.Injective j) {p : I × T} :
    j p ∈ collar j ↔ (p.1 : ℝ) < 1 / 3 ∨ 2 / 3 < (p.1 : ℝ) := by
  rw [collar, mem_compl_iff, hj.mem_set_image, mem_ofPred_eq, mem_Icc, not_and_or, not_le, not_le]

/-- The set `R` lies in the collar. -/
theorem subset_collar (hm : ∀ p, j p ∈ R ↔ p.1 = 0 ∨ p.1 = 1) :
    R ⊆ collar j := by
  rintro _ hx ⟨p, hp, rfl⟩
  rcases (hm p).1 hx with h | h <;> rw [mem_ofPred_eq, h] at hp <;> norm_num at hp

/-- The slide keeps the collar. -/
theorem push_mem_collar (hj : Function.Injective j) (hU : R ∪ range j = univ)
    (hm : ∀ p, j p ∈ R ↔ p.1 = 0 ∨ p.1 = 1) (u : I) {x : P} (hx : x ∈ collar j) :
    push R j u x ∈ collar j := by
  rcases hU.ge (mem_univ x) with h | ⟨p, rfl⟩
  · rwa [push_of_mem u h]
  · rw [push_apply hj hm, apply_mem_collar hj]
    exact ((apply_mem_collar hj).1 hx).imp (slide_lt u) (lt_slide u)

/-- The slide ends in `R`. -/
theorem push_one_mem (hj : Function.Injective j) (hU : R ∪ range j = univ)
    (hm : ∀ p, j p ∈ R ↔ p.1 = 0 ∨ p.1 = 1) {x : P} (hx : x ∈ collar j) :
    push R j 1 x ∈ R := by
  rcases hU.ge (mem_univ x) with h | ⟨p, rfl⟩
  · rwa [push_of_mem 1 h]
  · rw [push_apply hj hm, hm, slide_one_left]
    exact ((apply_mem_collar hj).1 hx).imp (fun h => stretch_of_le h.le) fun h => stretch_of_ge h.le

/-- The slide begins with the identity. -/
theorem push_zero (hj : Function.Injective j) (hU : R ∪ range j = univ)
    (hm : ∀ p, j p ∈ R ↔ p.1 = 0 ∨ p.1 = 1) (x : P) : push R j 0 x = x := by
  rcases hU.ge (mem_univ x) with h | ⟨p, rfl⟩
  · exact push_of_mem 0 h
  · rw [push_apply hj hm, slide_zero_left]

/-- The complement of `R` is the open band. -/
theorem compl_eq_image (hU : R ∪ range j = univ)
    (hm : ∀ p, j p ∈ R ↔ p.1 = 0 ∨ p.1 = 1) :
    Rᶜ = j '' ({s | s ≠ 0 ∧ s ≠ 1} ×ˢ univ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := (hU.ge (mem_univ x)).resolve_left hx
    exact ⟨p, ⟨not_or.1 fun h => hx ((hm p).2 h), mem_univ _⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩ hx
    exact not_or.2 hp.1 ((hm p).1 hx)

variable [TopologicalSpace P] [TopologicalSpace T]

/-- The slide is continuous. -/
theorem continuous_push (hR : IsClosed R) (hj : IsClosedEmbedding j) (hU : R ∪ range j = univ)
    (hm : ∀ p, j p ∈ R ↔ p.1 = 0 ∨ p.1 = 1) :
    Continuous fun q : I × P => push R j q.1 q.2 := by
  have hemb : IsClosedEmbedding (Prod.map id j : I × (I × T) → I × P) :=
    IsClosedEmbedding.id.prodMap hj
  rw [← continuousOn_univ, ← preimage_univ (f := Prod.snd), ← hU, preimage_union]
  refine ContinuousOn.union_of_isClosed (continuous_snd.continuousOn.congr fun q hq =>
    push_of_mem q.1 hq) ?_ (hR.preimage continuous_snd)
    (hj.isClosed_range.preimage continuous_snd)
  have hr : (Prod.snd ⁻¹' range j : Set (I × P)) =
      (Prod.map id j : I × (I × T) → I × P) '' univ := by
    rw [image_univ, range_prodMap, range_id]
    ext; simp
  rw [hr, hemb.isInducing.continuousOn_image_iff, continuousOn_univ]
  have : (fun q : I × P => push R j q.1 q.2) ∘ (Prod.map id j : I × (I × T) → I × P) =
      fun q => j (slide q.1 q.2.1, q.2.2) :=
    funext fun q => push_apply hj.injective hm q.1 q.2
  rw [this]
  exact hj.continuous.comp
    ((continuous_slide.comp (by fun_prop : Continuous fun q : I × (I × T) => (q.1, q.2.1))).prodMk
      (by fun_prop))

/-- The collar is open. -/
theorem isOpen_collar (hj : IsClosedEmbedding j) : IsOpen (collar j) :=
  (hj.isClosedMap _ (isClosed_Icc.preimage (by fun_prop))).isOpen_compl

/-- The collar retracts on `R`. -/
theorem nonempty_collar_homotopyEquiv (hR : IsClosed R) (hj : IsClosedEmbedding j)
    (hU : R ∪ range j = univ) (hm : ∀ p, j p ∈ R ↔ p.1 = 0 ∨ p.1 = 1) :
    Nonempty (collar j ≃ₕ R) := by
  have hc := continuous_push hR hj hU hm
  let f : C(collar j, R) := ⟨fun x => ⟨push R j 1 x, push_one_mem hj.injective hU hm x.2⟩,
    (hc.comp (by fun_prop : Continuous fun x : collar j => ((1 : I), (x : P)))).subtype_mk _⟩
  let g : C(R, collar j) := ⟨fun x => ⟨x, subset_collar hm x.2⟩, by fun_prop⟩
  have hfg : f.comp g = ContinuousMap.id R :=
    ContinuousMap.ext fun x => Subtype.ext (push_of_mem 1 x.2)
  let H : ContinuousMap.Homotopy (ContinuousMap.id (collar j)) (g.comp f) :=
    { toFun q := ⟨push R j q.1 q.2, push_mem_collar hj.injective hU hm q.1 q.2.2⟩
      continuous_toFun := (hc.comp
        (by fun_prop : Continuous fun q : I × collar j => (q.1, (q.2 : P)))).subtype_mk _
      map_zero_left x := Subtype.ext (push_zero hj.injective hU hm x)
      map_one_left x := rfl }
  exact ⟨⟨f, g, ContinuousMap.Homotopic.symm ⟨H⟩, hfg ▸ ContinuousMap.Homotopic.refl _⟩⟩

/-- The part of a band over a set of the interval. -/
theorem nonempty_image_homeomorph (hj : IsEmbedding j) (S : Set I) {D : Set P}
    (hD : D = j '' (S ×ˢ univ)) : Nonempty (D ≃ₜ S × T) :=
  ⟨(Homeomorph.setCongr hD).trans ((hj.homeomorphImage _).symm.trans
    ((Homeomorph.Set.prod S univ).trans
      ((Homeomorph.refl S).prodCongr (Homeomorph.Set.univ T))))⟩

/-- The interval without its ends is contractible. -/
theorem contractibleSpace_interior : ContractibleSpace ({s | s ≠ 0 ∧ s ≠ 1} : Set I) := by
  have h : Subtype.val '' ({s | s ≠ 0 ∧ s ≠ 1} : Set I) = Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
      exact ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
    · intro h
      exact ⟨⟨x, h.1.le, h.2.le⟩, ⟨unitInterval.pos_iff_ne_zero.1 h.1,
        unitInterval.lt_one_iff_ne_one.1 h.2⟩, rfl⟩
  have := (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 zero_lt_one)
  exact ((IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr h)).contractibleSpace

/-- The two outer thirds of the interval. -/
def ends : Set I := {s | s ≠ 0 ∧ s ≠ 1 ∧ ((s : ℝ) < 1 / 3 ∨ 2 / 3 < (s : ℝ))}

/-- A point of the end of the given side. -/
noncomputable def endPoint (b : Bool) : ends :=
  if b then ⟨⟨5 / 6, by norm_num, by norm_num⟩, by
    refine ⟨fun h => ?_, fun h => ?_, Or.inr (by norm_num)⟩ <;>
    · have := congrArg Subtype.val h
      norm_num at this⟩
  else ⟨⟨1 / 6, by norm_num, by norm_num⟩, by
    refine ⟨fun h => ?_, fun h => ?_, Or.inl (by norm_num)⟩ <;>
    · have := congrArg Subtype.val h
      norm_num at this⟩

/-- The outer thirds as open intervals. -/
theorem mem_ends_iff {s : I} :
    s ∈ ends ↔ (s : ℝ) ∈ Ioo 0 (1 / 3) ∨ (s : ℝ) ∈ Ioo (2 / 3) 1 := by
  have h0 : s ≠ 0 ↔ (0 : ℝ) < s := unitInterval.pos_iff_ne_zero.symm
  have h1 : s ≠ 1 ↔ (s : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.symm
  rw [ends, mem_ofPred_eq, h0, h1]
  constructor
  · rintro ⟨a, b, h | h⟩
    exacts [Or.inl ⟨a, h⟩, Or.inr ⟨h, b⟩]
  · rintro (⟨a, h⟩ | ⟨h, b⟩)
    exacts [⟨a, by linarith, Or.inl h⟩, ⟨by linarith, b, Or.inr h⟩]

/-- The two outer thirds shrink to two points. -/
theorem nonempty_ends_homotopyEquiv : Nonempty (ends ≃ₕ Bool) := by
  have hs : ∀ s : ends, (1 / 2 < ((s : I) : ℝ) ↔ 1 / 2 ≤ ((s : I) : ℝ)) := fun s =>
    ⟨le_of_lt, fun h => by rcases mem_ends_iff.1 s.2 with h' | h' <;> linarith [h'.1, h'.2]⟩
  have hc : Continuous fun s : ends => decide (1 / 2 < ((s : I) : ℝ)) := by
    refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
    · have : (fun s : ends => decide (1 / 2 < ((s : I) : ℝ))) ⁻¹' {true} =
          {s : ends | 1 / 2 ≤ ((s : I) : ℝ)} := by ext s; simpa using hs s
      rw [this]
      exact isClosed_le (by fun_prop) (by fun_prop)
    · have : (fun s : ends => decide (1 / 2 < ((s : I) : ℝ))) ⁻¹' {true} =
          {s : ends | 1 / 2 < ((s : I) : ℝ)} := by ext s; simp
      rw [this]
      exact isOpen_lt (by fun_prop) (by fun_prop)
  let f : C(ends, Bool) := ⟨_, hc⟩
  let g : C(Bool, ends) := ⟨endPoint, continuous_of_discreteTopology⟩
  have hfg : f.comp g = ContinuousMap.id Bool := by
    ext b
    rcases b <;> simp [f, g, endPoint] <;> norm_num
  have hmem : ∀ (u : I) (s : ends), ∃ h, (⟨(1 - u : ℝ) • ((g (f s) : I) : ℝ) +
      (u : ℝ) • ((s : I) : ℝ), h⟩ : I) ∈ ends := fun u s =>
    ⟨convex_Icc 0 1 (g (f s)).1.2 s.1.2 (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _), by
      rw [mem_ends_iff]
      rcases mem_ends_iff.1 s.2 with h | h
      · refine Or.inl (convex_Ioo 0 (1 / 3) ?_ h (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _))
        have : f s = false := decide_eq_false (by linarith [h.2])
        rw [this]
        norm_num [g, endPoint]
      · refine Or.inr (convex_Ioo (2 / 3) 1 ?_ h (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _))
        have : f s = true := decide_eq_true (by linarith [h.1])
        rw [this]
        norm_num [g, endPoint]⟩
  let H : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id ends) :=
    { toFun q := ⟨_, (hmem q.1 q.2).choose_spec⟩
      continuous_toFun := (Continuous.subtype_mk (by fun_prop) _).subtype_mk _
      map_zero_left s := by ext; simp
      map_one_left s := by ext; simp }
  exact ⟨⟨f, g, ⟨H⟩, hfg ▸ ContinuousMap.Homotopic.refl _⟩⟩

/-- A closed set with a band attached is covered by an open set that retracts on the closed set
and a contractible open set, which meet in two contractible pieces. -/
theorem exists_cover [ContractibleSpace T] (hR : IsClosed R) (hj : IsClosedEmbedding j)
    (hU : R ∪ range j = univ) (hm : ∀ p, j p ∈ R ↔ p.1 = 0 ∨ p.1 = 1) :
    ∃ A C : Set P, IsOpen A ∧ IsOpen C ∧ A ∪ C = univ ∧ Nonempty (A ≃ₕ R) ∧
      ContractibleSpace C ∧ Nonempty (↥(A ∩ C) ≃ₕ Bool) := by
  have hC := compl_eq_image hU hm
  obtain ⟨e⟩ := nonempty_image_homeomorph hj.isEmbedding _ hC
  have hAC : collar j ∩ Rᶜ = j '' (ends ×ˢ univ) := by
    rw [hC]
    ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      exact ⟨p, ⟨⟨hp.1.1, hp.1.2, (apply_mem_collar hj.injective).1 hx⟩, mem_univ _⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(apply_mem_collar hj.injective).2 hp.1.2.2, p, ⟨⟨hp.1.1, hp.1.2.1⟩, mem_univ _⟩, rfl⟩
  obtain ⟨e'⟩ := nonempty_image_homeomorph hj.isEmbedding _ hAC
  obtain ⟨e₂⟩ := nonempty_ends_homotopyEquiv
  obtain ⟨e₃⟩ := ContractibleSpace.hequiv_unit T
  have := contractibleSpace_interior
  refine ⟨collar j, Rᶜ, isOpen_collar hj, hR.isOpen_compl, ?_,
    nonempty_collar_homotopyEquiv hR hj hU hm, e.contractibleSpace,
    ⟨e'.toHomotopyEquiv.trans ((e₂.prodCongr e₃).trans
      (Homeomorph.prodPUnit Bool).toHomotopyEquiv)⟩⟩
  rw [union_comm, ← compl_subset_iff_union, compl_compl]
  exact subset_collar hm

end BandCover
