import Canon.Lemmas.Links3.Proofs.Tangle.RegionStrands
import Canon.Lemmas.Links3.Proofs.Tangle.SlabToBox
import Canon.Other.Proofs.Knot.Tangle.Reidemeister

/-!
# Strands of tangles in the slab over round discs

`Canon.Tangle.IsStrandSystem` describes the part of a tangle in the slab over a round disc by pieces
of its components. These are the strands over the disc of the tangle in the box.

## Main results

* `Published3.Links.Disc.exists_replaces`, `Published3.Links.Disc.agreeOutsideDisc_of_follows`:
  tangles that agree outside a round disc.
* `Published3.Links.Disc.strandCrossings_eq`, `Published3.Links.Disc.strandOver_iff`: the crossings
  of the strands.
-/

open Set TangleB

namespace Published3.Links.Disc

open Slab Region
open Canon.Tangle (discSq)

variable {n m k : ℕ} {T T' : Canon.Tangle n m} {R r : ℝ} {z : ℝ × ℝ}

/-- The closed round disc with centre `z` and radius `r`. -/
def disc (z : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {p | discSq z p ≤ r ^ 2}

/-- The open round disc with centre `z` and radius `r`. -/
def openDisc (z : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {p | discSq z p < r ^ 2}

theorem isOpen_openDisc : IsOpen (openDisc z r) := by
  refine isOpen_lt ?_ continuous_const
  unfold discSq
  fun_prop

theorem openDisc_subset : openDisc z r ⊆ disc z r := fun _ hp => le_of_lt (α := ℝ) hp

theorem convex_disc : Convex ℝ (disc z r) := by
  intro p hp q hq a b ha hb hab
  have h1 : discSq z p ≤ r ^ 2 := hp
  have h2 : discSq z q ≤ r ^ 2 := hq
  obtain rfl : b = 1 - a := by linarith
  have e : discSq z (a • p + (1 - a) • q) = a * discSq z p + (1 - a) * discSq z q -
      a * (1 - a) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
    simp only [discSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  show discSq z (a • p + (1 - a) • q) ≤ r ^ 2
  have h3 : 0 ≤ a * (1 - a) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by positivity
  rw [e]
  nlinarith

theorem discSq_boxMap (p : EuclideanSpace ℝ (Fin 3)) :
    discSq (z.1 + R, z.2) (proj (boxMap R p)) = discSq z (p 0, p 2) := by
  simp only [discSq, proj, boxMap]
  ring

theorem disc_subset (hr : 0 < r) (hx : |z.1| + r < R) (h0 : 0 < z.2 - r) (h1 : z.2 + r < 1) :
    disc (z.1 + R, z.2) r ⊆ Ioo 0 (2 * R) ×ˢ Ioo 0 1 := by
  intro p hp
  have hp' : (p.1 - (z.1 + R)) ^ 2 + (p.2 - z.2) ^ 2 ≤ r ^ 2 := hp
  have h2 := abs_le_of_sq_le_sq' (show (p.1 - (z.1 + R)) ^ 2 ≤ r ^ 2 by nlinarith) hr.le
  have h3 := abs_le_of_sq_le_sq' (show (p.2 - z.2) ^ 2 ≤ r ^ 2 by nlinarith) hr.le
  have h4 := abs_lt.1 (lt_sub_iff_add_lt.2 hx)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A piece of a component, shorter than a period of a circle, has no double points. -/
theorem injOn_piece (h : IsBound T R) {c : T.Component} {lo hi : ℝ} (hlt : hi < lo + 1)
    (harc : ∀ i, c = Sum.inl i → 0 ≤ lo ∧ hi ≤ 1) : InjOn ((toBox h).comp c) (Icc lo hi) := by
  have hpar {t : ℝ} (ht : t ∈ Icc lo hi) : IsParam (T := T) (c, t) := fun i hi =>
    ⟨(harc i hi).1.trans ht.1, ht.2.trans (harc i hi).2⟩
  intro s hs t ht e
  obtain ⟨-, l, hl⟩ := eq_of_curve_eq (hpar hs) (hpar ht)
    (boxMap_injective h.1 (((toBox_curve h c t).symm.trans e.symm).trans (toBox_curve h c s)))
  replace hl : s = t + l := hl
  have h1 : (l : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < l := by linarith [hs.1, ht.2]
  obtain rfl : l = 0 := by
    have h1' : l < 1 := by exact_mod_cast h1
    have h2' : -1 < l := by exact_mod_cast h2
    omega
  simpa using hl

/-- The pieces of the components in the box. -/
theorem image_comp_toBox (h : IsBound T R) (c : T.Component) (I : Set ℝ) :
    (toBox h).comp c '' I = boxMap R '' (T.curve c '' I) := by
  rw [image_image]
  exact image_congr fun t _ => toBox_curve h c t

/-- **A system of strands over a round disc** consists of strands of the tangle in the box. -/
theorem isStrands_of_isStrandSystem (h : IsBound T R) (hr : 0 < r) (hx : |z.1| + r < R)
    (h0 : 0 < z.2 - r) (h1 : z.2 + r < 1) {σ : Fin k → T.Strand} (hσ : T.IsStrandSystem z r σ)
    {f : Fin k → ℝ → ℝ} {α : Fin k → ℝ → ℝ × ℝ × ℝ} (hf : ∀ j, ContinuousOn (f j) (Icc 0 1))
    (hα : ∀ j, Follows ((toBox h).comp (σ j).1) (σ j).2.1 (σ j).2.2 (f j) (α j)) :
    IsStrands (disc (z.1 + R, z.2) r) (openDisc (z.1 + R, z.2) r) (toBox h) α := by
  obtain ⟨hσ1, -, hσ3, hσ4⟩ := hσ
  have e (c : T.Component) (t : ℝ) : discSq (z.1 + R, z.2) (proj ((toBox h).comp c t)) =
      discSq z (T.shadow c t) :=
    (congrArg (fun p => discSq _ (proj p)) (toBox_curve h c t)).trans (discSq_boxMap _)
  have hi0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hi1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmaps (j : Fin k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      f j t ∈ Icc (σ j).2.1 (σ j).2.2 := (hα j).image_eq.subset ⟨t, ht, rfl⟩
  have hrim (j : Fin k) {t : ℝ} (ht : t = (σ j).2.1 ∨ t = (σ j).2.2) :
      proj ((toBox h).comp (σ j).1 t) ∈ disc (z.1 + R, z.2) r \ openDisc (z.1 + R, z.2) r := by
    have : discSq z (T.shadow (σ j).1 t) = r ^ 2 := by
      rcases ht with rfl | rfl
      exacts [(hσ1 j).2.2.2.1, (hσ1 j).2.2.2.2.1]
    exact ⟨((e _ _).trans this).le, fun h => h.ne ((e _ _).trans this)⟩
  refine ⟨isOpen_openDisc, openDisc_subset, disc_subset hr hx h0 h1, fun j => ?_,
    fun j => ?_, fun j t ht => ?_, fun j => ?_, fun j => ?_, fun i j hij => ?_, ?_⟩
  · exact ((((toBox h).comp_contDiff _).continuous.comp_continuousOn (hf j))).congr
      fun t ht => ((hα j).apply_eq t ht).symm
  · intro s hs t ht he
    rw [← (hα j).apply_eq s hs, ← (hα j).apply_eq t ht] at he
    have h2 := injOn_piece h (hσ1 j).2.1 (hσ1 j).2.2.1 (hmaps j hs) (hmaps j ht) he
    exact (hα j).injOn hs ht h2
  · rw [← (hα j).apply_eq t (Ioo_subset_Icc_self ht)]
    exact (e _ _).trans_lt ((hσ1 j).2.2.2.2.2 _ ((hα j).mapsTo ht))
  · rw [← (hα j).apply_eq 0 hi0]
    exact hrim j ((hα j).mono.imp (fun h => h.2.1) fun h => h.2.1)
  · rw [← (hα j).apply_eq 1 hi1]
    exact hrim j ((hα j).mono.symm.imp (fun h => h.2.2) fun h => h.2.2)
  · rw [← (hα i).image, ← (hα j).image, image_comp_toBox h, image_comp_toBox h,
      disjoint_image_iff (boxMap_injective h.1)]
    exact hσ3 hij
  · ext p
    simp only [mem_inter_iff, mem_iUnion, ← (hα _).image]
    constructor
    · rintro ⟨hp, hpV⟩
      rw [toBox_carrier] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hq
      obtain ⟨j, hj⟩ := hσ4 c t ht ((discSq_boxMap _).symm.trans_le hpV)
      exact ⟨j, (image_comp_toBox h _ _).superset ⟨_, hj, rfl⟩⟩
    · rintro ⟨j, u, hu, rfl⟩
      have hu' : IsParam (T := T) ((σ j).1, u) := fun i hi =>
        ⟨((hσ1 j).2.2.1 i hi).1.trans hu.1, hu.2.trans ((hσ1 j).2.2.1 i hi).2⟩
      refine ⟨toBox_carrier h ▸ ⟨_, mem_iUnion.2 ⟨(σ j).1, reduce (σ j).1 u, reduce_mem_domain hu',
        curve_reduce _ _⟩, (toBox_curve h _ _).symm⟩, ?_⟩
      rcases eq_or_lt_of_le hu.1 with h2 | h2
      · exact (hrim j (Or.inl h2.symm)).1
      · rcases eq_or_lt_of_le hu.2 with h3 | h3
        · exact (hrim j (Or.inr h3)).1
        · exact openDisc_subset ((e _ _).trans_lt ((hσ1 j).2.2.2.2.2 u ⟨h2, h3⟩))

/-- **Strands over a round disc** come from a system of strands of the tangle in the slab, if the
ends of the strands have different projections. -/
theorem isStrandSystem_of_follows (h : IsBound T R) {α : Fin k → ℝ → ℝ × ℝ × ℝ}
    (hα : IsStrands (disc z r) (openDisc z r) (toBox h) α)
    (hinj : Function.Injective fun p : Fin k × Bool => proj (α p.1 (if p.2 then 1 else 0)))
    {σ : Fin k → T.Strand} {f : Fin k → ℝ → ℝ} (hσ : ∀ j, (σ j).2.1 < (σ j).2.2 ∧
      (σ j).2.2 < (σ j).2.1 + 1 ∧ ∀ i, (σ j).1 = Sum.inl i → 0 ≤ (σ j).2.1 ∧ (σ j).2.2 ≤ 1)
    (hf : ∀ j, Follows ((toBox h).comp (σ j).1) (σ j).2.1 (σ j).2.2 (f j) (α j)) :
    T.IsStrandSystem (z.1 - R, z.2) r σ := by
  have e (c : T.Component) (t : ℝ) : discSq (z.1 - R, z.2) (T.shadow c t) =
      discSq z (proj ((toBox h).comp c t)) := by
    have := discSq_boxMap (z := (z.1 - R, z.2)) (R := R) (T.curve c t)
    rw [sub_add_cancel] at this
    exact this.symm.trans (congrArg (fun p => discSq _ (proj p)) (toBox_curve h c t).symm)
  have hrim (j : Fin k) (t : ℝ) (ht : t = (σ j).2.1 ∨ t = (σ j).2.2) :
      discSq (z.1 - R, z.2) (T.shadow (σ j).1 t) = r ^ 2 := by
    have key {p : ℝ × ℝ} (hp : p ∈ disc z r \ openDisc z r) : discSq z p = r ^ 2 :=
      le_antisymm hp.1 (not_lt.1 hp.2)
    rw [e]
    rcases ht with rfl | rfl <;> rcases (hf j).ends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    exacts [h0 ▸ key (hα.start_mem j), h0 ▸ key (hα.end_mem j), h1 ▸ key (hα.end_mem j),
      h1 ▸ key (hα.start_mem j)]
  refine ⟨fun j => ⟨(hσ j).1, (hσ j).2.1, (hσ j).2.2, hrim j _ (Or.inl rfl), hrim j _ (Or.inr rfl),
    fun u hu => ?_⟩, ?_, fun i j hij => ?_, fun c t ht hc => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := (hf j).surjOn hu
    refine (e _ _).trans_lt ?_
    rw [(hf j).apply_eq t (Ioo_subset_Icc_self ht)]
    exact hα.inner j t ht
  · have hd (p : Fin k × Bool) : ∃ d : Bool,
        f p.1 (if d then 1 else 0) = if p.2 then (σ p.1).2.2 else (σ p.1).2.1 := by
      obtain ⟨j, b⟩ := p
      rcases (hf j).mono with ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩
      · exact ⟨b, by cases b <;> simp [h0, h1]⟩
      · exact ⟨!b, by cases b <;> simp [h0, h1]⟩
    choose d hd using hd
    have hα' (p : Fin k × Bool) : (toBox h).comp (σ p.1).1
        (if p.2 then (σ p.1).2.2 else (σ p.1).2.1) = α p.1 (if d p then 1 else 0) := by
      rw [← hd, (hf p.1).apply_eq _ (by cases d p <;> simp)]
    intro p q hpq
    have h1 := meets_iff (R := R) (p := ((σ p.1).1, _)) (q := ((σ q.1).1, _)) |>.1 hpq
    have h2 := hinj (a₁ := (p.1, d p)) (a₂ := (q.1, d q)) (by
      show proj (α p.1 (if d p then 1 else 0)) = proj (α q.1 (if d q then 1 else 0))
      rw [← hα', ← hα']
      exact (congrArg proj (toBox_curve h _ _)).trans
        (h1.trans (congrArg proj (toBox_curve h _ _)).symm))
    obtain ⟨j, b⟩ := p
    obtain ⟨i, b'⟩ := q
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    obtain rfl : j = i := h3
    replace h4 : d (j, b) = d (j, b') := h4
    have h5 := hd (j, b)
    rw [h4, hd (j, b')] at h5
    have h6 := (hσ j).1.ne
    cases b <;> cases b'
    exacts [rfl, absurd h5.symm h6, absurd h5 h6, rfl]
  · have := hα.disjoint i j hij
    rw [← (hf i).image, ← (hf j).image, image_comp_toBox h, image_comp_toBox h,
      disjoint_image_iff (boxMap_injective h.1)] at this
    exact this
  · have hm : (toBox h).comp c t ∈ (toBox h).carrier ∩ proj ⁻¹' disc z r := by
      refine ⟨?_, (e c t).symm.trans_le hc⟩
      rw [toBox_carrier]
      exact ⟨_, mem_iUnion.2 ⟨c, t, ht, rfl⟩, (toBox_curve h c t).symm⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hα.carrier_inter.subset hm)
    rw [← (hf j).image, image_comp_toBox h] at hj
    obtain ⟨q, hq, e⟩ := hj
    exact ⟨j, boxMap_injective h.1 (e.trans (toBox_curve h c t)) ▸ hq⟩

/-- The ends of a system of strands over a round disc have different projections. -/
theorem injective_ends_of_isStrandSystem (h : IsBound T R) {σ : Fin k → T.Strand}
    (hσ : T.IsStrandSystem z r σ) {f : Fin k → ℝ → ℝ} {α : Fin k → ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ j, Follows ((toBox h).comp (σ j).1) (σ j).2.1 (σ j).2.2 (f j) (α j)) :
    Function.Injective fun p : Fin k × Bool => proj (α p.1 (if p.2 then 1 else 0)) := by
  have hd (p : Fin k × Bool) : ∃ d : Bool,
      f p.1 (if p.2 then 1 else 0) = if d then (σ p.1).2.2 else (σ p.1).2.1 := by
    rcases (hf p.1).mono with ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩
    · exact ⟨p.2, by split_ifs <;> assumption⟩
    · exact ⟨!p.2, by cases p.2 <;> simp [h0, h1]⟩
  choose d hd using hd
  intro p q hpq
  have hα (p : Fin k × Bool) : α p.1 (if p.2 then 1 else 0) =
      boxMap R (T.curve (σ p.1).1 (if d p then (σ p.1).2.2 else (σ p.1).2.1)) := by
    rw [← hd, ← toBox_curve h]
    exact ((hf p.1).apply_eq _ (by split_ifs <;> simp)).symm
  have h2 := hσ.2.1 (a₁ := (p.1, d p)) (a₂ := (q.1, d q))
    ((meets_iff (R := R) (p := ((σ p.1).1, _)) (q := ((σ q.1).1, _))).2
      ((congrArg proj (hα p)).symm.trans (Eq.trans hpq (congrArg proj (hα q)))))
  obtain ⟨j, b⟩ := p
  obtain ⟨i, b'⟩ := q
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  obtain rfl : j = i := h3
  replace h4 : d (j, b) = d (j, b') := h4
  have h5 := (hf j).injOn (by split_ifs <;> simp) (by split_ifs <;> simp)
    ((hd (j, b)).trans (h4 ▸ (hd (j, b')).symm))
  cases b <;> cases b' <;> simp at h5 ⊢

/-- Strands over a round disc are pieces of components of the tangle in the slab. -/
theorem exists_strands (h : IsBound T R) {α : Fin k → ℝ → ℝ × ℝ × ℝ}
    (hα : IsStrands (disc z r) (openDisc z r) (toBox h) α) :
    ∃ (σ : Fin k → T.Strand) (f : Fin k → ℝ → ℝ), (∀ j, (σ j).2.1 < (σ j).2.2 ∧
      (σ j).2.2 < (σ j).2.1 + 1 ∧ ∀ i, (σ j).1 = Sum.inl i → 0 ≤ (σ j).2.1 ∧ (σ j).2.2 ≤ 1) ∧
      ∀ j, Follows ((toBox h).comp (σ j).1) (σ j).2.1 (σ j).2.2 (f j) (α j) := by
  obtain ⟨β, hβ⟩ := hα.exists_base
  obtain ⟨x, f, lo, hi, hx⟩ := hα.exists_follows hβ
  refine ⟨fun j => (x j, lo j, hi j), f, fun j => ⟨(hx j).2.1, ?_, fun i hi => ?_⟩,
    fun j => (hx j).2.2.2⟩
  · linarith [(hx j).1, (hx j).2.2.1]
  · have h1 := hx j
    rw [show x j = Sum.inl i from hi, Sum.elim_inl, zero_add] at h1
    exact ⟨h1.1.le, h1.2.2.1.le⟩

/-- The parameters of the crossings of the strands `i` and `j`. -/
def crossing (α : Fin k → ℝ → ℝ × ℝ × ℝ) (i j : Fin k) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ proj (α i p.1) = proj (α j p.2)}

section Crossings

variable (h : IsBound T R) {σ : Fin k → T.Strand} {f : Fin k → ℝ → ℝ}
  {α : Fin k → ℝ → ℝ × ℝ × ℝ}
  (hα : ∀ j, Follows ((toBox h).comp (σ j).1) (σ j).2.1 (σ j).2.2 (f j) (α j))

include hα

/-- Two parameters of strands cross in the slab exactly when the strands in the box do. -/
theorem meets_follows_iff (i j : Fin k) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : T.Meets ((σ i).1, f i s) ((σ j).1, f j t) ↔
      proj (α i s) = proj (α j t) := by
  rw [meets_iff (R := R), ← toBox_curve h, ← toBox_curve h]
  exact (iff_of_eq (congrArg₂ (fun p q => proj p = proj q) ((hα i).apply_eq s hs)
    ((hα j).apply_eq t ht)))

/-- The crossings of two different strands in the slab are those in the box. -/
theorem strandCrossings_eq {i j : Fin k} (hij : i ≠ j) : T.strandCrossings σ i j =
    Prod.map (f i) (f j) '' crossing α i j := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨hu, hv, hm, -⟩
    obtain ⟨s, hs, rfl⟩ := (hα i).image_eq.superset hu
    obtain ⟨t, ht, rfl⟩ := (hα j).image_eq.superset hv
    exact ⟨(s, t), ⟨hs, ht, (meets_follows_iff h hα i j hs ht).1 hm⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨hs, ht, hm⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨(hα i).image_eq.subset ⟨s, hs, rfl⟩, (hα j).image_eq.subset ⟨t, ht, rfl⟩,
      (meets_follows_iff h hα i j hs ht).2 hm, fun h => absurd h hij⟩

/-- Two different strands cross equally often in the slab and in the box. -/
theorem ncard_strandCrossings {i j : Fin k} (hij : i ≠ j) :
    (T.strandCrossings σ i j).ncard = (crossing α i j).ncard := by
  rw [strandCrossings_eq h hα hij]
  refine InjOn.ncard_image fun p hp q hq e => ?_
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact Prod.ext ((hα i).injOn hp.1 hq.1 e1) ((hα j).injOn hp.2.1 hq.2.1 e2)

/-- A strand does not cross itself in the slab exactly when its projection has no double point. -/
theorem strandCrossings_self_eq_empty_iff (i : Fin k) :
    T.strandCrossings σ i i = ∅ ↔ InjOn (fun t => proj (α i t)) (Icc 0 1) := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro he s hs t ht hm
    by_contra hst
    have hm' := (meets_follows_iff h hα i i hs ht).2 hm
    have hi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) := (hα i).image_eq.subset ⟨s, hs, rfl⟩
    rcases lt_or_gt_of_ne fun e => hst ((hα i).injOn hs ht e) with hlt | hlt
    · exact he (f i s, f i t) ⟨hi hs, hi ht, hm', fun _ => hlt⟩
    · exact he (f i t, f i s) ⟨hi ht, hi hs, hm'.symm, fun _ => hlt⟩
  · rintro hinj ⟨u, v⟩ ⟨hu, hv, hm, hlt⟩
    obtain ⟨s, hs, rfl⟩ := (hα i).image_eq.superset hu
    obtain ⟨t, ht, rfl⟩ := (hα i).image_eq.superset hv
    have := hinj hs ht ((meets_follows_iff h hα i i hs ht).1 hm)
    exact (hlt rfl).ne (congrArg (f i) this)

/-- One strand is over another one in the slab exactly when it is in front of it in the box. -/
theorem strandOver_iff {i j : Fin k} (hij : i ≠ j) : T.StrandOver σ i j ↔
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, proj (α i s) = proj (α j t) →
      (α i s).2.1 < (α j t).2.1 := by
  have key {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      T.IsOver ((σ i).1, f i s) ((σ j).1, f j t) ↔ (α i s).2.1 < (α j t).2.1 := by
    rw [← (hα i).apply_eq s hs, ← (hα j).apply_eq t ht]
    refine (div_lt_div_iff_of_pos_right h.1).symm.trans (iff_of_eq ?_)
    exact congrArg₂ (fun p q : ℝ × ℝ × ℝ => p.2.1 < q.2.1) (toBox_curve h _ _).symm
      (toBox_curve h _ _).symm
  rw [Canon.Tangle.StrandOver, strandCrossings_eq h hα hij]
  constructor
  · exact fun ho s hs t ht hm => (key hs ht).1 (ho _ ⟨(s, t), ⟨hs, ht, hm⟩, rfl⟩)
  · rintro ho _ ⟨⟨s, t⟩, ⟨hs, ht, hm⟩, rfl⟩
    exact (key hs ht).2 (ho s hs t ht hm)

end Crossings

/-- **Tangles in the slab that agree outside a round disc** agree outside it in the box as well. -/
theorem exists_replaces (hT : T.IsGeneric) (hT' : T'.IsGeneric) {σ : Fin k → T.Strand}
    {σ' : Fin k → T'.Strand} (hA : T.AgreeOutsideDisc T' σ σ') :
    ∃ (R r : ℝ) (z : ℝ × ℝ) (h : IsBound T R) (h' : IsBound T' R) (f f' : Fin k → ℝ → ℝ)
      (α α' : Fin k → ℝ → ℝ × ℝ × ℝ), 0 < r ∧
      Replaces (disc z r) (openDisc z r) (toBox h) (toBox h') α α' ∧
      (∀ j, Follows ((toBox h).comp (σ j).1) (σ j).2.1 (σ j).2.2 (f j) (α j)) ∧
      (∀ j, Follows ((toBox h').comp (σ' j).1) (σ' j).2.1 (σ' j).2.2 (f' j) (α' j)) ∧
      ∀ j, f j 0 = (σ j).2.1 := by
  obtain ⟨z, r, hr, h0, h1, hσ, hσ', hout, hends⟩ := hA
  obtain ⟨R₁, h₁⟩ := exists_isBound T
  obtain ⟨R₂, h₂⟩ := exists_isBound T'
  obtain ⟨R, hR₁, hR₂, hx⟩ : ∃ R, R₁ ≤ R ∧ R₂ ≤ R ∧ |z.1| + r < R :=
    ⟨max (max R₁ R₂) (|z.1| + r + 1), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (lt_add_one _).trans_le (le_max_right _ _)⟩
  have h := h₁.mono hR₁
  have h' := h₂.mono hR₂
  choose f hf hfα hf0 hf1 using fun j => exists_follows_comp ((toBox h).comp (σ j).1) (hσ.1 j).1
  have hex (j : Fin k) : ∃ (f' : ℝ → ℝ) (α' : ℝ → ℝ × ℝ × ℝ), ContinuousOn f' (Icc 0 1) ∧
      Follows ((toBox h').comp (σ' j).1) (σ' j).2.1 (σ' j).2.2 f' α' ∧
      (toBox h).comp (σ j).1 (σ j).2.1 = α' 0 ∧ (toBox h).comp (σ j).1 (σ j).2.2 = α' 1 := by
    obtain ⟨f', hf', hfα', h0', h1'⟩ := exists_follows_comp ((toBox h').comp (σ' j).1) (hσ'.1 j).1
    have key {t t' : ℝ} (e : T.curve (σ j).1 t = T'.curve (σ' j).1 t') :
        (toBox h).comp (σ j).1 t = (toBox h').comp (σ' j).1 t' :=
      (toBox_curve h _ _).trans ((congrArg (boxMap R) e).trans (toBox_curve h' _ _).symm)
    rcases pair_eq_pair_iff.1 (hends j) with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact ⟨f', _, hf', hfα', by rw [key e0, ← h0']; rfl, by rw [key e1, ← h1']; rfl⟩
    · refine ⟨_, _, hf'.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        hfα'.reverse, ?_, ?_⟩
      · rw [key e0, sub_zero, ← h1']; rfl
      · rw [key e1, sub_self, ← h0']; rfl
  choose f' α' hf' hfα' h0' h1' using hex
  refine ⟨R, r, (z.1 + R, z.2), h, h', f, f', _, α', hr, ⟨rfl, rfl, (isGeneric_iff h).1 hT,
    (isGeneric_iff h').1 hT', isStrands_of_isStrandSystem h hr hx h0 h1 hσ hf hfα,
    isStrands_of_isStrandSystem h' hr hx h0 h1 hσ' hf' hfα', ?_, fun j => ?_, fun j => ?_⟩,
    hfα, hfα', hf0⟩
  · rw [toBox_carrier, toBox_carrier]
    ext q
    have key (p : EuclideanSpace ℝ (Fin 3)) (hp : proj (boxMap R p) ∉ openDisc (z.1 + R, z.2) r) :
        p ∈ T.image ↔ p ∈ T'.image :=
      hout p (not_lt.1 fun hlt => hp ((discSq_boxMap p).trans_lt hlt))
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hU⟩
      exact ⟨⟨p, (key p hU).1 hp, rfl⟩, hU⟩
    · rintro ⟨⟨p, hp, rfl⟩, hU⟩
      exact ⟨⟨p, (key p hU).2 hp, rfl⟩, hU⟩
  · rw [← h0', ← hf0]; rfl
  · rw [← h1', ← hf1]; rfl

/-- **Tangles in the box that agree outside a round disc** agree outside it in the slab as well, if
the ends of the strands have different projections. -/
theorem agreeOutsideDisc_of_follows (hr : 0 < r) {h : IsBound T R} {h' : IsBound T' R}
    {α α' : Fin k → ℝ → ℝ × ℝ × ℝ}
    (hα : Replaces (disc z r) (openDisc z r) (toBox h) (toBox h') α α')
    (hinj : Function.Injective fun p : Fin k × Bool => proj (α p.1 (if p.2 then 1 else 0)))
    {σ : Fin k → T.Strand} {σ' : Fin k → T'.Strand} {f f' : Fin k → ℝ → ℝ}
    (hσ : ∀ j, (σ j).2.1 < (σ j).2.2 ∧ (σ j).2.2 < (σ j).2.1 + 1 ∧
      ∀ i, (σ j).1 = Sum.inl i → 0 ≤ (σ j).2.1 ∧ (σ j).2.2 ≤ 1)
    (hσ' : ∀ j, (σ' j).2.1 < (σ' j).2.2 ∧ (σ' j).2.2 < (σ' j).2.1 + 1 ∧
      ∀ i, (σ' j).1 = Sum.inl i → 0 ≤ (σ' j).2.1 ∧ (σ' j).2.2 ≤ 1)
    (hf : ∀ j, Follows ((toBox h).comp (σ j).1) (σ j).2.1 (σ j).2.2 (f j) (α j))
    (hf' : ∀ j, Follows ((toBox h').comp (σ' j).1) (σ' j).2.1 (σ' j).2.2 (f' j) (α' j)) :
    T.AgreeOutsideDisc T' σ σ' := by
  have hS := isStrandSystem_of_follows h hα.strands hinj hσ hf
  have hS' := isStrandSystem_of_follows h' hα.strands' (by
    convert hinj using 4 with p
    cases p.2
    exacts [(hα.start_eq _).symm, (hα.end_eq _).symm]) hσ' hf'
  have hz (s : ℝ) (hs : s ^ 2 = r ^ 2) : z.2 + s ∈ Ioo (0 : ℝ) 1 :=
    (hα.strands.subset (show (z.1, z.2 + s) ∈ disc z r from by
      show (z.1 - z.1) ^ 2 + (z.2 + s - z.2) ^ 2 ≤ r ^ 2
      rw [← hs]
      ring_nf
      rfl)).2
  refine ⟨(z.1 - R, z.2), r, hr, ?_, (hz r rfl).2, hS, hS', fun p hp => ?_, fun j => ?_⟩
  · have := (hz (-r) (neg_sq r)).1
    simpa [sub_eq_add_neg] using this
  · have hU : proj (boxMap R p) ∉ openDisc z r := fun hlt => by
      have := discSq_boxMap (z := (z.1 - R, z.2)) (R := R) p
      rw [sub_add_cancel] at this
      exact hp.not_gt (this.symm.trans_lt hlt)
    have hmem (A : Set (EuclideanSpace ℝ (Fin 3))) :
        p ∈ A ↔ boxMap R p ∈ boxMap R '' A \ proj ⁻¹' openDisc z r :=
      ((boxMap_injective h.1).mem_set_image.symm).trans (and_iff_left hU).symm
    rw [hmem, hmem T'.image, ← toBox_carrier h, ← toBox_carrier h', hα.carrier_diff]
  · have key {γ δ : ℝ → ℝ × ℝ × ℝ} {lo hi : ℝ} {g : ℝ → ℝ} (hg : Follows γ lo hi g δ) :
        ({γ lo, γ hi} : Set (ℝ × ℝ × ℝ)) = {δ 0, δ 1} := by
      rcases hg.ends with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
      exact pair_comm _ _
    refine (boxMap_injective h.1).image_injective ?_
    have := (key (hf j)).trans (((congrArg₂ (fun p q => ({p, q} : Set (ℝ × ℝ × ℝ))) (hα.start_eq j)
      (hα.end_eq j))).trans (key (hf' j)).symm)
    rw [image_pair, image_pair, ← toBox_curve h, ← toBox_curve h, ← toBox_curve h',
      ← toBox_curve h']
    exact this

end Published3.Links.Disc
