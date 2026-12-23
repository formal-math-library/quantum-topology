/-
Runs across a chamber do not cross.
-/
import Canon.Lemmas.Surface.FlatCover.Chamber
import Canon.Lemmas.Surface.FlatCover.Parity.Rim

/-!
# Runs across a chamber do not cross

A run across a chamber closes, with parts of the sides and perhaps a segment outside, to a loop,
which has a side function on a simply connected surface. A second run does not meet the loop
inside, so the values of the function on the two outer rims it joins differ by the signs of the
passages of the loop through its ends. So runs back to one side are nested and runs to another
side keep their order.

* `Surface.FlatCover.Chamber.Exits.mem_Ioo`, `Exits.antitone`.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X] {D : FlatCover G X}

section Pieces

variable {κ : Type*} {g : κ → ℝ → X} {a : κ → ℝ} {f : X → ℤˣ}

/-- Along a connected family of points off the pieces a side function is constant. -/
theorem IsSideOn.apply_eq_of_isPreconnected (hf : D.IsSideOn g a f univ) {Y : Type*}
    [TopologicalSpace Y] {S : Set Y} (hS : IsPreconnected S) {φ : Y → X} (hφ : ContinuousOn φ S)
    (hL : ∀ z ∈ S, φ z ∉ pieceSet g a) {z w : Y} (hz : z ∈ S) (hw : w ∈ S) :
    f (φ z) = f (φ w) := by
  refine hS.constant (f := fun v => f (φ v)) (fun v hv => tendsto_nhds_of_eventually_eq ?_) hz hw
  exact (hφ v hv).eventually (hf.eventually_eq _ (mem_univ _) (hL v hv))

omit [TopologicalSpace X] in
/-- A point with one passage, inside a piece. -/
theorem multiplicity_eq_one {q : κ × ℝ} {P : X} (hq : q ∈ passages g a P)
    (hq' : q.2 ∈ Ioo 0 (a q.1)) (h : ∀ p ∈ passages g a P, p = q) :
    multiplicity g a P = 1 ∧ ends g a P = 0 := by
  obtain ⟨i, y⟩ := q
  obtain ⟨hy, rfl⟩ := hq
  refine ⟨IsPieces.multiplicity_eq_one hy fun j r hr he => Prod.ext_iff.1 (h (j, r) ⟨hr, he⟩), ?_⟩
  have h0 : ∀ c : κ → ℝ, y ≠ c i → {p ∈ passages g a (g i y) | p.2 = c p.1} = ∅ := fun c hc =>
    eq_empty_of_forall_notMem fun p hp => by
      have hp2 := hp.2
      rw [h p hp.1] at hp2
      exact hc hp2
  rw [ends, h0 (fun _ => 0) hq'.1.ne', h0 a hq'.2.ne, ncard_empty]

end Pieces

namespace Chamber

variable {C : Chamber D} {i j k k' : C.ι} {t t' y y' z T U : ℝ} {h : ℝ → X}
  {κ : Type*} {g : κ → ℝ → X} {a : κ → ℝ} {f : X → ℤˣ}

/-- The vertical segment along a side. -/
theorem isVSeg_side (k : C.ι) (c : ℝ) {s : Set ℝ}
    (hs : ∀ v ∈ s, c + v ∈ Icc 0 (C.len k)) :
    D.IsVSeg (fun v => C.side k (((c + v : ℝ) : ℂ) * I)) s := by
  refine (isVSeg_comp (C.side_natural k) 1 ((c : ℂ) * I) (s := s) fun v hv => ?_).congr fun v _ => ?_
  · convert C.mul_I_mem_strip (hs v hv) using 1
    push_cast
    ring
  · push_cast
    ring_nf

/-- A point of the outer rim of a side lies on no side. -/
theorem side_ne_of_neg {x : ℝ} (hx : x ∈ Ioo (-C.width) 0) (hy : y ∈ Ioo 0 (C.len k))
    (hy' : y' ∈ Icc 0 (C.len k')) : C.side k (x + y * I) ≠ C.side k' (y' * I) :=
  C.side_ne k k' x ⟨hx.1, hx.2.trans C.width_pos⟩ hx.2.ne y hy y' hy'

/-- The outer rim of a side is off the inside. -/
theorem notMem_inner_of_neg {x : ℝ} (hx : x ∈ Ioo (-C.width) 0) (hy : y ∈ Ioo 0 (C.len k)) :
    C.side k (x + y * I) ∉ C.inner :=
  C.notMem_inner k x ⟨hx.1, hx.2.le⟩ y hy

/-- The points of a run which ends on a side are inside, its start, or its end. -/
theorem IsRun.mem_inner_or_eq (hh : C.IsRun i t T h) (he : h T = C.side j (t' * I)) {s : ℝ}
    (hs : s ∈ Icc 0 T) :
    (h s ∈ C.inner ∧ s ∈ Ioo 0 T) ∨ h s = C.side i (t * I) ∨ h s = C.side j (t' * I) := by
  rcases hs.1.eq_or_lt with rfl | h0
  · exact Or.inr (Or.inl hh.apply_zero)
  rcases hs.2.eq_or_lt with rfl | hT
  · exact Or.inr (Or.inr he)
  · exact Or.inl ⟨hh.2.2.2 s ⟨h0, hT⟩, h0, hT⟩

variable [T2Space X]

/-- A run which ends on a side does not meet the inside of a run from another point. -/
theorem IsRun.apply_ne (hh : C.IsRun i t T h) (he : h T = C.side j (t' * I))
    (ht : t ∈ Ioo 0 (C.len i)) (ht' : t' ∈ Ioo 0 (C.len j)) {h' : ℝ → X}
    (hh' : C.IsRun k y U h') (hy : y ∈ Ioo 0 (C.len k)) (ne₁ : ¬(k = i ∧ y = t))
    (ne₂ : ¬(k = j ∧ y = t')) {s v : ℝ} (hs : s ∈ Icc 0 T) (hv : v ∈ Ioo 0 U) : h s ≠ h' v := by
  intro e
  have hin := hh'.2.2.2 v hv
  rcases hh.mem_inner_or_eq he hs with ⟨-, hs'⟩ | h0 | h1
  · rcases hh.eq_or_exits hh' ht hy hs' hv (Or.inr (he ▸ side_notMem ht')) e with
      ⟨h2, h3, -⟩ | hx
    · exact ne₁ ⟨h2.symm, h3.symm⟩
    · obtain ⟨-, h2, h3⟩ := hx.eq ⟨ht, ht', h, hh, he⟩
      exact ne₂ ⟨h2, h3⟩
  · rw [e] at h0
    exact side_notMem ht (h0 ▸ hin)
  · rw [e] at h1
    exact side_notMem ht' (h1 ▸ hin)

/-- **Crossing a side.** A side function has on a run, which avoids the pieces, the value of the
outer rim of its side, times the sign of the passages through the start of the run. -/
theorem IsRun.sideFunction_eq (hh : C.IsRun k y U h) (hy : y ∈ Ioo 0 (C.len k))
    (hP : D.IsPieces g a) (hf : D.IsSideOn g a f univ)
    (hout : ∀ x ∈ Ioo (-C.width) 0, ∀ z ∈ Ioo 0 (C.len k), C.side k (x + z * I) ∉ pieceSet g a)
    (hrun : ∀ v ∈ Ioo 0 U, h v ∉ pieceSet g a)
    (hend : C.side k (y * I) ∈ pieceSet g a → ends g a (C.side k (y * I)) = 0)
    {v x : ℝ} (hv : v ∈ Ioo 0 U) (hx : x ∈ Ioo (-C.width) 0) (hz : z ∈ Ioo 0 (C.len k)) :
    f (h v) = (-1) ^ multiplicity g a (C.side k (y * I)) * f (C.side k (x + z * I)) := by
  have hw := C.width_pos
  set P := C.side k (y * I) with hPdef
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hh.2.2.1
  obtain ⟨δ, hδ, hδη, hδU, hδw⟩ : ∃ δ, 0 < δ ∧ δ < η ∧ δ < U ∧ δ < C.width := by
    have := hh.1
    have hη' : (0 : ℝ) < η := hη
    refine ⟨min (min η U) C.width / 2, by positivity, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min η U) C.width, min_le_right (min η U) C.width, min_le_left η U,
        min_le_right η U, lt_min (lt_min hη' hh.1) hw]
  let L : ℝ → X := fun r => C.side k (r + y * I)
  have hL : D.IsHSeg L (Icc (-δ) δ) := by
    refine (isHSeg_comp (C.side_natural k) 1 ((y : ℂ) * I) (s := Icc (-δ) δ) fun r hr => ?_).congr
      fun r _ => by simp [L]
    refine ⟨?_, ?_⟩
    · simpa using abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · simp only [Units.val_one, Int.cast_one, one_mul, add_im, ofReal_im, mul_im, ofReal_re, I_re,
        I_im, mul_zero, mul_one, zero_add, add_zero]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hL0 : L 0 = P := by simp [L, hPdef]
  have hneg : ∀ r ∈ Ico (-δ) 0, L r ∉ pieceSet g a := fun r hr =>
    hout r ⟨by linarith [hr.1], hr.2⟩ y hy
  have hpos : ∀ r ∈ Ioc 0 δ, L r = h r := fun r hr =>
    (hsub ⟨hr.1.le, by linarith [hr.2]⟩).symm
  have hone : ∀ r ∈ Icc (-δ) δ, L r ∈ pieceSet g a → r = 0 := by
    intro r hr hrL
    rcases lt_trichotomy r 0 with h0 | h0 | h0
    · exact absurd hrL (hneg r ⟨hr.1, h0⟩)
    · exact h0
    · exact absurd (hpos r ⟨h0, hr.2⟩ ▸ hrL) (hrun r ⟨h0, by linarith [hr.2]⟩)
  have hfin : {r ∈ Icc (-δ) δ | L r ∈ pieceSet g a}.Finite :=
    (finite_singleton (0 : ℝ)).subset fun r hr => hone r hr.1 hr.2
  have hsum : ∑ r ∈ hfin.toFinset, multiplicity g a (L r) = multiplicity g a P := by
    by_cases hPL : P ∈ pieceSet g a
    · rw [Finset.sum_eq_single_of_mem 0 (by simp [hL0, hPL, hδ.le]) fun r hr h0 =>
        absurd (hone r (hfin.mem_toFinset.1 hr).1 (hfin.mem_toFinset.1 hr).2) h0, hL0]
    · rw [Finset.sum_eq_zero fun r hr => absurd ((hone r (hfin.mem_toFinset.1 hr).1
        (hfin.mem_toFinset.1 hr).2) ▸ (hfin.mem_toFinset.1 hr).2) (hL0.symm ▸ hPL)]
      exact (not_not.1 (mt hP.mem_pieceSet_iff.2 hPL)).symm
  have key := hf.apply_eq_mul hP (by linarith : -δ ≤ δ) (Or.inl hL) (fun _ _ => mem_univ _) hfin
    (hneg (-δ) ⟨le_rfl, by linarith⟩)
    (hpos δ ⟨hδ, le_rfl⟩ ▸ hrun δ ⟨hδ, hδU⟩)
    (fun r hr hrL => by
      obtain rfl := hone r hr hrL
      rw [hL0] at hrL ⊢
      exact hend hrL)
  rw [hsum, hpos δ ⟨hδ, le_rfl⟩] at key
  rw [hf.apply_eq_of_isPreconnected isPreconnected_Ioo (hh.2.1.continuousOn.mono Ioo_subset_Icc_self)
    hrun hv ⟨hδ, hδU⟩, key]
  congr 1
  have hrim := hf.apply_eq_of_isPreconnected (φ := fun q : ℝ × ℝ => C.side k (q.1 + q.2 * I))
    (S := Ioo (-C.width) 0 ×ˢ Ioo 0 (C.len k)) (isPreconnected_Ioo.prod isPreconnected_Ioo)
    ((C.side_natural k).continuousOn.comp (by fun_prop) fun q hq =>
      ⟨by simpa using abs_lt.2 ⟨hq.1.1, by linarith [hq.1.2]⟩,
        by simp; exact ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩)
    (fun q hq => hout q.1 hq.1 q.2 hq.2)
    (z := (-δ, y)) (w := (x, z)) ⟨⟨by linarith, by linarith⟩, hy⟩ ⟨hx, hz⟩
  simpa [L] using hrim

/-- **The values of the rims.** A run which is off the run of the loop relates the values of a
side function on the outer rims of its two sides. -/
theorem rim_mul_eq (hh : C.IsRun i t T h) (he : h T = C.side j (t' * I))
    (ht : t ∈ Ioo 0 (C.len i)) (ht' : t' ∈ Ioo 0 (C.len j))
    (hP : D.IsPieces g a) (hf : D.IsSideOn g a f univ)
    (hout : ∀ l, ∀ x ∈ Ioo (-C.width) 0, ∀ v ∈ Ioo 0 (C.len l),
      C.side l (x + v * I) ∉ pieceSet g a)
    (hin : ∀ p ∈ pieceSet g a, p ∈ C.inner → p ∈ h '' Icc 0 T)
    (H : C.Exits k y U k' y') (ne₁ : ¬(k = i ∧ y = t)) (ne₂ : ¬(k = j ∧ y = t'))
    (hend : C.side k (y * I) ∈ pieceSet g a → ends g a (C.side k (y * I)) = 0)
    (hend' : C.side k' (y' * I) ∈ pieceSet g a → ends g a (C.side k' (y' * I)) = 0)
    {x v v' : ℝ} (hx : x ∈ Ioo (-C.width) 0) (hv : v ∈ Ioo 0 (C.len k))
    (hv' : v' ∈ Ioo 0 (C.len k')) :
    (-1) ^ multiplicity g a (C.side k (y * I)) * f (C.side k (x + v * I)) =
      (-1) ^ multiplicity g a (C.side k' (y' * I)) * f (C.side k' (x + v' * I)) := by
  obtain ⟨hy, hy', h₁, hh₁, -⟩ := id H
  obtain ⟨-, -, h₂, hh₂, -⟩ := H.symm
  have ne₁' : ¬(k' = i ∧ y' = t) := by
    rintro ⟨rfl, rfl⟩
    obtain ⟨-, e₂, e₃⟩ := H.symm.eq ⟨ht, ht', h, hh, he⟩
    exact ne₂ ⟨e₂, e₃⟩
  have ne₂' : ¬(k' = j ∧ y' = t') := by
    rintro ⟨rfl, rfl⟩
    obtain ⟨-, e₂, e₃⟩ := H.symm.eq (show C.Exits k' y' T i t from
      (show C.Exits i t T k' y' from ⟨ht, ht', h, hh, he⟩).symm)
    exact ne₁ ⟨e₂, e₃⟩
  have off : ∀ {l : C.ι} {c : ℝ} {r : ℝ → X}, C.IsRun l c U r → c ∈ Ioo 0 (C.len l) →
      ¬(l = i ∧ c = t) → ¬(l = j ∧ c = t') → ∀ w ∈ Ioo 0 U, r w ∉ pieceSet g a := by
    intro l c r hr hc n₁ n₂ w hw hwL
    obtain ⟨s, hs, e⟩ := hin _ hwL (hr.2.2.2 w hw)
    exact hh.apply_ne he ht ht' hr hc n₁ n₂ hs hw e
  -- a common point near the end
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hh₂.2.2.1
  obtain ⟨η', hη', hsub'⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (H.eventuallyEq_end hh₁)
  have hU := hh₁.1
  set r := min (min η (U - η')) U / 2 with hr
  have hη0 : (0 : ℝ) < η := hη
  have hη0' : η' < U := hη'
  have hm : 0 < min (min η (U - η')) U := lt_min (lt_min hη0 (sub_pos.2 hη0')) hU
  have hr0 : 0 < r := half_pos hm
  have hr1 : r < η ∧ r < U - η' ∧ r < U := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [min_le_left (min η (U - η')) U,
      min_le_right (min η (U - η')) U, min_le_left η (U - η'), min_le_right η (U - η'), hr]
  have e : h₁ (U - r) = h₂ r := by
    rw [show h₁ (U - r) = C.side k' (((U - (U - r) : ℝ) : ℂ) + y' * I) from
      hsub' ⟨by linarith [hr1.2.1], by linarith⟩, sub_sub_cancel]
    exact (hsub ⟨hr0.le, hr1.1⟩).symm
  rw [← hh₁.sideFunction_eq hy hP hf (hout k) (off hh₁ hy ne₁ ne₂) hend
      (v := U - r) ⟨by linarith [hr1.2.2], by linarith⟩ hx hv,
    ← hh₂.sideFunction_eq hy' hP hf (hout k') (off hh₂ hy' ne₁' ne₂') hend' (v := r)
      ⟨hr0, hr1.2.2⟩ hx hv', e]

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Runs back to the same side are nested. -/
theorem Exits.mem_Ioo {t t' T u u' U : ℝ} (H : C.Exits i t T i t') (H' : C.Exits i u U i u')
    (hu : u ∈ Ioo t t') : u' ∈ Ioo t t' := by
  classical
  obtain ⟨ht, ht', h, hh, he⟩ := id H
  have htt : t < t' := hu.1.trans hu.2
  let g : Fin 2 → ℝ → X := ![h, fun s => C.side i (((t + s : ℝ) : ℂ) * I)]
  let a : Fin 2 → ℝ := ![T, t' - t]
  have hP : D.IsPieces g a := by
    refine ⟨fun k => ?_, fun k => ?_, locallyFinite_of_finite _⟩ <;> fin_cases k
    · exact hh.1
    · exact sub_pos.2 htt
    · exact Or.inl hh.2.1
    · exact Or.inr (isVSeg_side i t fun v hv => ⟨by linarith [ht.1, hv.1],
        by linarith [ht'.2, show v ≤ t' - t from hv.2]⟩)
  have hev : ∀ x, Even (ends g a x) := fun x => by
    rw [ends_eq_sum fun k => (hP.length_pos k).le, Fin.sum_univ_two]
    simp only [g, a, Matrix.cons_val_zero, Matrix.cons_val_one, hh.apply_zero, he, add_zero,
      add_sub_cancel]
    exact ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := hP.exists_isSide hev
  have hmem : ∀ p ∈ pieceSet g a, p ∈ h '' Icc 0 T ∨ ∃ y ∈ Icc t t', p = C.side i (y * I) := by
    rintro p hp
    obtain ⟨k, s, hs, rfl⟩ := mem_iUnion.1 hp
    fin_cases k
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨t + s, ⟨by linarith [hs.1], by linarith [show s ≤ t' - t from hs.2]⟩, rfl⟩
  have hin : ∀ p ∈ pieceSet g a, p ∈ C.inner → p ∈ h '' Icc 0 T := fun p hp hpi =>
    (hmem p hp).resolve_right fun ⟨y, hy, e⟩ =>
      side_notMem ⟨ht.1.trans_le hy.1, hy.2.trans_lt ht'.2⟩ (e ▸ hpi)
  have hout : ∀ l, ∀ x ∈ Ioo (-C.width) 0, ∀ v ∈ Ioo 0 (C.len l),
      C.side l (x + v * I) ∉ pieceSet g a := by
    intro l x hx v hv hp
    rcases hmem _ hp with ⟨s, hs, e⟩ | ⟨y, hy, e⟩
    · rcases hh.mem_inner_or_eq he hs with ⟨h1, -⟩ | h1 | h1
      · exact notMem_inner_of_neg hx hv (e ▸ h1)
      · exact side_ne_of_neg hx hv (Ioo_subset_Icc_self ht) (e.symm.trans h1)
      · exact side_ne_of_neg hx hv (Ioo_subset_Icc_self ht') (e.symm.trans h1)
    · exact side_ne_of_neg hx hv ⟨by linarith [ht.1, hy.1], by linarith [ht'.2, hy.2]⟩ e
  -- the passages through the side
  have hpass : ∀ y ∈ Ioo 0 (C.len i), y ≠ t → y ≠ t' → ∀ q ∈ passages g a (C.side i (y * I)),
      y ∈ Ioo t t' ∧ q = (1, y - t) := by
    rintro y hy h1 h2 ⟨k, s⟩ ⟨hs, e⟩
    fin_cases k
    · rcases hh.mem_inner_or_eq he hs with ⟨h3, -⟩ | h3 | h3
      · exact absurd ((show h s = _ from e) ▸ h3) (side_notMem hy)
      · exact absurd (C.side_injective i i y (Ioo_subset_Icc_self hy) t (Ioo_subset_Icc_self ht)
          ((show h s = _ from e).symm.trans h3)).2 h1
      · exact absurd (C.side_injective i i y (Ioo_subset_Icc_self hy) t' (Ioo_subset_Icc_self ht')
          ((show h s = _ from e).symm.trans h3)).2 h2
    · have hs' : t + s ∈ Icc t t' :=
        ⟨by linarith [hs.1], by linarith [show s ≤ t' - t from hs.2]⟩
      have hy' := (C.side_injective i i y (Ioo_subset_Icc_self hy) (t + s)
        ⟨by linarith [ht.1, hs'.1], by linarith [ht'.2, hs'.2]⟩ e.symm).2
      refine ⟨⟨lt_of_le_of_ne (hy' ▸ hs'.1) (Ne.symm h1), lt_of_le_of_ne (hy' ▸ hs'.2) h2⟩, ?_⟩
      exact Prod.ext rfl (show s = y - t by linarith)
  have huy : u ∈ Ioo 0 (C.len i) := H'.1
  have hu'y : u' ∈ Ioo 0 (C.len i) := H'.2.1
  have hu't : u' ≠ t := by
    rintro rfl
    exact hu.2.ne' (H.eq H'.symm).2.2
  have hu't' : u' ≠ t' := by
    rintro rfl
    exact hu.1.ne (H.symm.eq H'.symm).2.2
  by_contra hout'
  have h0 : multiplicity g a (C.side i (u' * I)) = 0 := by
    rw [multiplicity, eq_empty_of_forall_notMem fun q hq => hout' (hpass u' hu'y hu't hu't' q hq).1,
      ncard_empty]
  obtain ⟨h1, hend⟩ := multiplicity_eq_one (g := g) (a := a) (q := (1, u - t))
    ⟨⟨by simp; linarith [hu.1], by simp [a]; linarith [hu.2]⟩, by simp [g]⟩
    ⟨by simp; linarith [hu.1], by simp [a]; linarith [hu.2]⟩
    fun q hq => (hpass u huy hu.1.ne' hu.2.ne q hq).2
  have key := rim_mul_eq hh he ht ht' hP hf hout hin H' (fun h => hu.1.ne' h.2)
    (fun h => hu.2.ne h.2) (fun _ => hend) (fun hL => absurd h0 (hP.mem_pieceSet_iff.1 hL))
    (x := -C.width / 2) ⟨by linarith [C.width_pos], by linarith [C.width_pos]⟩ huy huy
  rw [h1, h0, pow_one, pow_zero, one_mul, neg_one_mul] at key
  exact units_ne_neg_self _ key.symm

/-- Runs to another side keep their order, when a horizontal segment outside joins the lower end of
the first side to the upper end of the second. -/
theorem Exits.antitone {t t' T u u' U : ℝ} (hij : i ≠ j) {p : ℝ → X} {l : ℝ} (hl : 0 < l)
    (hp : D.IsHSeg p (Icc 0 l)) (hp0 : p 0 = C.side i 0)
    (hpl : p l = C.side j (C.len j * I)) (hpin : ∀ x ∈ Icc 0 l, p x ∉ C.inner)
    (hpoff : ∀ k, ∀ x ∈ Ioo (-C.width) C.width, ∀ y ∈ Ioo 0 (C.len k),
      C.side k (x + y * I) ∉ p '' Icc 0 l)
    (H : C.Exits i t T j t') (H' : C.Exits i u U j u') (htu : t < u) : u' < t' := by
  classical
  obtain ⟨ht, ht', h, hh, he⟩ := id H
  let g : Fin 4 → ℝ → X := ![p, fun s => C.side i (((0 + s : ℝ) : ℂ) * I), h,
    fun s => C.side j (((t' + s : ℝ) : ℂ) * I)]
  let a : Fin 4 → ℝ := ![l, t, T, C.len j - t']
  have hP : D.IsPieces g a := by
    refine ⟨fun k => ?_, fun k => ?_, locallyFinite_of_finite _⟩ <;> fin_cases k
    · exact hl
    · exact ht.1
    · exact hh.1
    · exact sub_pos.2 ht'.2
    · exact Or.inl hp
    · exact Or.inr (isVSeg_side i 0 fun v hv => ⟨by linarith [hv.1],
        by linarith [ht.2, show v ≤ t from hv.2]⟩)
    · exact Or.inl hh.2.1
    · exact Or.inr (isVSeg_side j t' fun v hv => ⟨by linarith [ht'.1, hv.1],
        by linarith [show v ≤ C.len j - t' from hv.2]⟩)
  have hev : ∀ x, Even (ends g a x) := fun x => by
    rw [ends_eq_sum fun k => (hP.length_pos k).le, Fin.sum_univ_four]
    simp [g, a, hh.apply_zero, he, hp0, hpl, Nat.even_iff]
    split_ifs <;> rfl
  obtain ⟨f, hf⟩ := hP.exists_isSide hev
  have hmem : ∀ q ∈ pieceSet g a, q ∈ p '' Icc 0 l ∨ (∃ y ∈ Icc 0 t, q = C.side i (y * I)) ∨
      q ∈ h '' Icc 0 T ∨ ∃ y ∈ Icc t' (C.len j), q = C.side j (y * I) := by
    rintro q hq
    obtain ⟨k, s, hs, rfl⟩ := mem_iUnion.1 hq
    fin_cases k
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr (Or.inl ⟨0 + s, ⟨by linarith [hs.1], by linarith [show s ≤ t from hs.2]⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t' + s, ⟨by linarith [hs.1],
        by linarith [show s ≤ C.len j - t' from hs.2]⟩, rfl⟩))
  have hin : ∀ q ∈ pieceSet g a, q ∈ C.inner → q ∈ h '' Icc 0 T := by
    intro q hq hqi
    rcases hmem q hq with ⟨s, hs, rfl⟩ | ⟨y, hy, rfl⟩ | h1 | ⟨y, hy, rfl⟩
    · exact absurd hqi (hpin s hs)
    · rcases hy.1.eq_or_lt with rfl | h0
      · exact absurd hqi (by simpa [hp0] using hpin 0 ⟨le_rfl, hl.le⟩)
      · exact absurd hqi (side_notMem ⟨h0, hy.2.trans_lt ht.2⟩)
    · exact h1
    · rcases hy.2.eq_or_lt with rfl | h0
      · exact absurd hqi (hpl ▸ hpin l ⟨hl.le, le_rfl⟩)
      · exact absurd hqi (side_notMem ⟨ht'.1.trans_le hy.1, h0⟩)
  have hout : ∀ k, ∀ x ∈ Ioo (-C.width) 0, ∀ v ∈ Ioo 0 (C.len k),
      C.side k (x + v * I) ∉ pieceSet g a := by
    intro k x hx v hv hq
    rcases hmem _ hq with h1 | ⟨y, hy, e⟩ | ⟨s, hs, e⟩ | ⟨y, hy, e⟩
    · exact hpoff k x ⟨hx.1, hx.2.trans C.width_pos⟩ v hv h1
    · exact side_ne_of_neg hx hv ⟨hy.1, hy.2.trans ht.2.le⟩ e
    · rcases hh.mem_inner_or_eq he hs with ⟨h1, -⟩ | h1 | h1
      · exact notMem_inner_of_neg hx hv (e ▸ h1)
      · exact side_ne_of_neg hx hv (Ioo_subset_Icc_self ht) (e.symm.trans h1)
      · exact side_ne_of_neg hx hv (Ioo_subset_Icc_self ht') (e.symm.trans h1)
    · exact side_ne_of_neg hx hv ⟨ht'.1.le.trans hy.1, hy.2⟩ e
  -- the passages through the sides
  have hpass : ∀ k, ∀ y ∈ Ioo 0 (C.len k), ¬(k = i ∧ y = t) → ¬(k = j ∧ y = t') →
      ∀ q ∈ passages g a (C.side k (y * I)),
        (k = i ∧ y < t ∧ q = (1, y)) ∨ (k = j ∧ t' < y ∧ q = (3, y - t')) := by
    rintro k y hy h1 h2 ⟨c, s⟩ ⟨hs, e⟩
    fin_cases c
    · refine absurd ?_ (hpoff k 0 ⟨by linarith [C.width_pos], C.width_pos⟩ y hy)
      exact ⟨s, hs, by simpa [g] using e⟩
    · obtain ⟨h3, h4⟩ := C.side_injective k i y (Ioo_subset_Icc_self hy) (0 + s)
        ⟨by linarith [hs.1], by linarith [ht.2, show s ≤ t from hs.2]⟩ e.symm
      refine Or.inl ⟨h3, lt_of_le_of_ne (by linarith [show s ≤ t from hs.2]) fun h5 => h1 ⟨h3, h5⟩,
        Prod.ext rfl (show s = y by linarith)⟩
    · rcases hh.mem_inner_or_eq he hs with ⟨h3, -⟩ | h3 | h3
      · exact absurd ((show h s = _ from e) ▸ h3) (side_notMem hy)
      · exact absurd (C.side_injective k i y (Ioo_subset_Icc_self hy) t (Ioo_subset_Icc_self ht)
          ((show h s = _ from e).symm.trans h3)) h1
      · exact absurd (C.side_injective k j y (Ioo_subset_Icc_self hy) t' (Ioo_subset_Icc_self ht')
          ((show h s = _ from e).symm.trans h3)) h2
    · obtain ⟨h3, h4⟩ := C.side_injective k j y (Ioo_subset_Icc_self hy) (t' + s)
        ⟨by linarith [ht'.1, hs.1], by linarith [show s ≤ C.len j - t' from hs.2]⟩ e.symm
      refine Or.inr ⟨h3, lt_of_le_of_ne (by linarith [hs.1]) fun h5 => h2 ⟨h3, h5.symm⟩,
        Prod.ext rfl (show s = y - t' by linarith)⟩
  have hu't' : u' ≠ t' := by
    rintro rfl
    exact htu.ne (H.symm.eq H'.symm).2.2
  by_contra hlt
  replace hlt : t' < u' := lt_of_le_of_ne (not_lt.1 hlt) hu't'.symm
  -- a run below the first one
  obtain ⟨t₁, H₁, hlt₁⟩ :=
    ((H.eventually.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := t) (s := Iio t))).exists
  have hlt₁' : t₁ < t := hlt₁
  have ht₁ : t₁ ∈ Ioo 0 (C.len i) := H₁.1
  have hx : -C.width / 2 ∈ Ioo (-C.width) 0 := ⟨by linarith [C.width_pos], by linarith [C.width_pos]⟩
  obtain ⟨a₁, ae₁⟩ := multiplicity_eq_one (g := g) (a := a) (q := (1, t₁))
    (P := C.side i (t₁ * I)) ⟨⟨ht₁.1.le, hlt₁'.le⟩, by simp [g]⟩ ⟨ht₁.1, hlt₁'⟩ fun q hq => by
      rcases hpass i t₁ ht₁ (fun h => hlt₁'.ne h.2) (fun h => hij h.1) q hq with
        ⟨-, -, h⟩ | ⟨h, -⟩
      exacts [h, absurd h hij]
  have upper : ∀ {y}, y ∈ Ioo 0 (C.len j) → t' < y →
      multiplicity g a (C.side j (y * I)) = 1 ∧ ends g a (C.side j (y * I)) = 0 := by
    intro y hy hy'
    refine multiplicity_eq_one (g := g) (a := a) (q := (3, y - t'))
      ⟨⟨by simp; linarith, by simp [a]; linarith [hy.2]⟩, by simp [g]⟩
      ⟨by simp; linarith, by simp [a]; linarith [hy.2]⟩ fun q hq => ?_
    rcases hpass j y hy (fun h => hij h.1.symm) (fun h => hy'.ne' h.2) q hq with
      ⟨h, -⟩ | ⟨-, -, h⟩
    exacts [absurd h.symm hij, h]
  obtain ⟨b₁, be₁⟩ := upper H₁.2.1 (by linarith)
  obtain ⟨b, be⟩ := upper H'.2.1 hlt
  have a0 : multiplicity g a (C.side i (u * I)) = 0 := by
    rw [multiplicity,
      eq_empty_of_forall_notMem (s := passages g a (C.side i (u * I))) fun q hq => ?_, ncard_empty]
    rcases hpass i u H'.1 (fun h => htu.ne' h.2) (fun h => hij h.1) q hq with
      ⟨-, h, -⟩ | ⟨h, -⟩
    exacts [absurd h htu.le.not_gt, absurd h hij]
  have e₁ := rim_mul_eq hh he ht ht' hP hf hout hin H₁ (fun h => hlt₁'.ne h.2) (fun h => hij h.1)
    (fun _ => ae₁) (fun _ => be₁) hx H'.1 H'.2.1
  have e := rim_mul_eq hh he ht ht' hP hf hout hin H' (fun h => htu.ne' h.2) (fun h => hij h.1)
    (fun hL => absurd a0 (hP.mem_pieceSet_iff.1 hL)) (fun _ => be) hx H'.1 H'.2.1
  rw [a₁, b₁] at e₁
  rw [a0, b, pow_zero, one_mul] at e
  rw [pow_one, neg_one_mul, neg_one_mul, neg_inj] at e₁
  rw [pow_one, neg_one_mul] at e
  exact units_ne_neg_self _ (e₁.symm.trans e)

end Chamber

end Surface.FlatCover
