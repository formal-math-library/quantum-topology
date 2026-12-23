/-
Broken lines in the space of a triangulated disc: crosscuts and runs of sides.
-/
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.DiscImage

/-!
# Broken lines in a disc

A path of edges through different vertices is a broken line.  If it joins two vertices of the rim
through inner vertices its coordinates are a crosscut of the closed disc.  A run of sides of the
rim is an arc of the circle, and an arc of the circle between two vertices of the rim is one of
the two runs between them.

## Main definitions

* `DiscMoves.pathPoint v t`: the broken line through `v`.
* `DiscMoves.pathBody l`: the space of the edges of a list.

## Main results

* `DiscMoves.IsCoordinates.isCrosscut`: the crosscut of an inner path.
* `DiscMoves.IsCoordinates.isArc_run`, `DiscMoves.IsCoordinates.eq_run_or_eq_run`: runs of sides.
-/

open Set Function Metric AbstractSimplicialComplex Jordan

noncomputable section

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {U : Type*} [Fintype U] [DecidableEq U] {m : ℕ}

omit [Fintype U] in
/-- The broken line through `v 0, …, v m`, each edge taking time `1 / m`. -/
def pathPoint (v : Fin (m + 1) → U) (t : ℝ) : U → ℝ :=
  ∑ a : Fin (m + 1), Pi.single (v a) (max 0 (1 - |(m : ℝ) * t - (a : ℕ)|))

/-- The space of the edges between consecutive members of a list. -/
def pathBody (l : List U) : Set (U → ℝ) :=
  ⋃ p ∈ pairs l, closedFace {p.1, p.2}

omit [Fintype U] in
/-- The broken line is continuous. -/
theorem continuous_pathPoint (v : Fin (m + 1) → U) : Continuous (pathPoint v) :=
  continuous_pi fun i => by
    simp only [pathPoint, Finset.sum_apply, Pi.single_apply]
    refine continuous_finsetSum _ fun a _ => ?_
    split_ifs <;> fun_prop

/-- Broken lines go to broken lines. -/
theorem affineImage_pathPoint {V : Type*} [Fintype V] [DecidableEq V] (π : U → V)
    (v : Fin (m + 1) → U) (t : ℝ) :
    affineImage π (pathPoint v t) = pathPoint (π ∘ v) t := by
  show FunOnFinite.linearMap ℝ ℝ π (∑ a, _) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => affineImage_single π _ _

omit [Fintype U] in
/-- The broken line on one edge. -/
theorem pathPoint_eq (v : Fin (m + 1) → U) (a : Fin m) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : (m : ℝ) * t = (a : ℕ) + s) :
    pathPoint v t = Pi.single (v a.castSucc) (1 - s) + Pi.single (v a.succ) s := by
  have h1 : max 0 (1 - |(m : ℝ) * t - ((a.castSucc : Fin (m + 1)) : ℕ)|) = 1 - s := by
    rw [ht, Fin.val_castSucc, add_sub_cancel_left, abs_of_nonneg hs.1, max_eq_right]
    linarith [hs.2]
  have h2 : max 0 (1 - |(m : ℝ) * t - ((a.succ : Fin (m + 1)) : ℕ)|) = s := by
    rw [ht, Fin.val_succ]
    push_cast
    rw [abs_of_nonpos (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]
    ring
  rw [pathPoint, Finset.sum_eq_add a.castSucc a.succ (by simp [Fin.ext_iff]) (fun b _ hb => ?_)
    (by simp) (by simp), h1, h2]
  rw [max_eq_left, Pi.single_zero]
  rw [sub_nonpos, ht]
  rcases lt_or_ge (b : ℕ) a with hlt | hge
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hlt
    exact le_trans (by linarith [hs.1]) (le_abs_self _)
  · have h3 : (a : ℕ) + 2 ≤ b := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hb
      omega
    have : (a : ℝ) + 2 ≤ b := by exact_mod_cast h3
    exact le_trans (by linarith [hs.2]) (neg_le_abs _)

omit [Fintype U] in
/-- The start of the broken line. -/
theorem pathPoint_zero (v : Fin (m + 1) → U) : pathPoint v 0 = Pi.single (v 0) 1 := by
  rw [pathPoint, Finset.sum_eq_single 0 (fun b _ hb => ?_) (by simp)]
  · simp
  · have h1 : (1 : ℝ) ≤ (b : ℕ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun e => hb (Fin.ext e)
    rw [max_eq_left, Pi.single_zero]
    simp [h1]

omit [Fintype U] in
/-- The end of the broken line. -/
theorem pathPoint_one (v : Fin (m + 1) → U) : pathPoint v 1 = Pi.single (v (Fin.last m)) 1 := by
  rw [pathPoint, Finset.sum_eq_single (Fin.last m) (fun b _ hb => ?_) (by simp)]
  · simp
  · have h1 : (b : ℕ) + 1 ≤ m := by
      have := b.isLt
      have : (b : ℕ) ≠ m := fun e => hb (Fin.ext e)
      omega
    have h2 : ((b : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast h1
    rw [max_eq_left, Pi.single_zero]
    rw [mul_one, sub_nonpos]
    exact le_trans (by linarith) (le_abs_self _)

/-- The edge of a parameter. -/
theorem exists_param (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ a : Fin m, ∃ s ∈ Icc (0 : ℝ) 1, (m : ℝ) * t = (a : ℕ) + s := by
  have h0 : 0 ≤ (m : ℝ) * t := mul_nonneg (Nat.cast_nonneg m) ht.1
  by_cases h : ⌊(m : ℝ) * t⌋₊ < m
  · exact ⟨⟨_, h⟩, (m : ℝ) * t - ⌊(m : ℝ) * t⌋₊, ⟨by linarith [Nat.floor_le h0],
      by linarith [Nat.lt_floor_add_one ((m : ℝ) * t)]⟩, by simp⟩
  · have h1 : (m : ℝ) ≤ (m : ℝ) * t :=
      le_trans (Nat.cast_le.2 (not_lt.1 h)) (Nat.floor_le h0)
    refine ⟨⟨m - 1, by omega⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    have h2 : (m : ℝ) * t ≤ m * 1 := mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg m)
    have h3 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
      exact_mod_cast Nat.sub_add_cancel hm
    show _ = ((m - 1 : ℕ) : ℝ) + 1
    linarith

/-- The image of the broken line is the union of its edges. -/
theorem pathPoint_image (hm : 0 < m) {v : Fin (m + 1) → U} (hv : Injective v) :
    pathPoint v '' Icc (0 : ℝ) 1 = ⋃ a : Fin m, closedFace {v a.castSucc, v a.succ} := by
  ext y
  simp only [mem_image, mem_iUnion]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨a, s, hs, hts⟩ := exists_param hm ht
    refine ⟨a, ?_⟩
    rw [pathPoint_eq v a hs hts]
    have hne : v a.castSucc ≠ v a.succ := hv.ne (by simp [Fin.ext_iff])
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith [hs.1, hs.2]
    · simp [Finset.sum_add_distrib]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [hi.1, hi.2]
  · rintro ⟨a, hy⟩
    have hne : v a.castSucc ≠ v a.succ := hv.ne (by simp [Fin.ext_iff])
    have hsum : y (v a.castSucc) + y (v a.succ) = 1 := by
      rw [← hy.1.2, Finset.sum_eq_add _ _ hne
        (fun i _ hi => hy.2 i (by simp [hi.1, hi.2])) (by simp) (by simp)]
    have h0 := hy.1.1 (v a.castSucc)
    have h1 := hy.1.1 (v a.succ)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have ha : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a.isLt
    refine ⟨((a : ℕ) + y (v a.succ)) / m, ⟨by positivity, (div_le_one hm').2 (by linarith)⟩, ?_⟩
    rw [pathPoint_eq v a ⟨h1, by linarith⟩ (mul_div_cancel₀ _ hm'.ne')]
    funext i
    by_cases e1 : i = v a.castSucc
    · subst e1
      simp [hne]
      linarith
    by_cases e2 : i = v a.succ
    · subst e2
      simp [hne.symm]
    simp [e1, e2, hy.2 i (by simp [e1, e2])]

omit [Fintype U] in
/-- The broken line through different vertices is simple. -/
theorem injOn_pathPoint {v : Fin (m + 1) → U} (hv : Injective v) (hm : 0 < m) :
    InjOn (pathPoint v) (Icc (0 : ℝ) 1) := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1,
      ∑ b : Fin (m + 1), ((b : ℕ) : ℝ) * pathPoint v t (v b) = m * t := fun t ht => by
    obtain ⟨a, s, hs, hts⟩ := exists_param hm ht
    simp only [pathPoint_eq v a hs hts, Pi.add_apply, Pi.single_apply, hv.eq_iff, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Fin.val_castSucc, Fin.val_succ]
    push_cast
    linarith
  intro t ht t' ht' e
  have h := key t ht
  rw [e, key t' ht'] at h
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 hm.ne') h).symm

omit [Fintype U] [DecidableEq U] in
/-- The pairs of a list by position. -/
theorem mem_pairs_cons_iff {a : U} {l : List U} {p : U × U} :
    p ∈ pairs (a :: l) ↔
      ∃ k : Fin l.length, p = ((a :: l).get k.castSucc, (a :: l).get k.succ) := by
  induction l generalizing a with
  | nil => simp [pairs_singleton]
  | cons b l ih =>
    rw [pairs_cons_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨k, rfl⟩)
      exacts [⟨0, rfl⟩, ⟨k.succ, rfl⟩]
    · rintro ⟨k, rfl⟩
      obtain ⟨_ | k, hk⟩ := k
      exacts [Or.inl rfl, Or.inr ⟨⟨k, by simpa using hk⟩, rfl⟩]

/-- The edges of a list without repetitions are a broken line. -/
theorem pathBody_eq_image {a : U} {l : List U} (hl : l ≠ []) (hn : (a :: l).Nodup) :
    pathBody (a :: l) =
      pathPoint (fun k : Fin (l.length + 1) => (a :: l).get k) '' Icc (0 : ℝ) 1 := by
  rw [pathPoint_image (List.length_pos_iff.2 hl) (List.nodup_iff_injective_get.1 hn)]
  ext y
  simp only [pathBody, mem_iUnion, mem_pairs_cons_iff]
  constructor
  · rintro ⟨p, ⟨k, rfl⟩, hy⟩
    exact ⟨k, hy⟩
  · rintro ⟨k, hy⟩
    exact ⟨_, ⟨k, rfl⟩, hy⟩

variable {w : List U} {D : Finset (Finset U)} {q : (U → ℝ) → ℂ}

/-- **The crosscut of an inner path** between two vertices of the rim. -/
theorem IsCoordinates.isCrosscut (hq : IsCoordinates q w D) (hm : 2 ≤ m) {v : Fin (m + 1) → U}
    (hv : Injective v) (h0 : v 0 ∈ w) (hlast : v (Fin.last m) ∈ w)
    (hin : ∀ a, a ≠ 0 → a ≠ Fin.last m → v a ∉ w)
    (hedge : ∀ a : Fin m, ∃ t ∈ D, v a.castSucc ∈ t ∧ v a.succ ∈ t) :
    IsCrosscut fun t => q (pathPoint v t) := by
  have hmem : MapsTo (pathPoint v) (Icc 0 1) (discBody D) := fun t ht => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 ((pathPoint_image (by omega) hv).subset
      (mem_image_of_mem _ ht))
    obtain ⟨t', ht', h1, h2⟩ := hedge a
    exact mem_iUnion₂.2 ⟨t', ht',
      closedFace_subset (by simp [Finset.insert_subset_iff, h1, h2]) ha⟩
  have hrim : ∀ i ∈ w, Pi.single i (1 : ℝ) ∈ rimBody w := fun i hi => by
    obtain ⟨⟨j, hj⟩, -⟩ := exists_mem_sides hi
    exact mem_iUnion₂.2 ⟨(i, j), hj, single_mem_closedFace (by simp)⟩
  refine ⟨hq.continuousOn.comp (continuous_pathPoint v).continuousOn hmem,
    hq.bijOn.injOn.comp (injOn_pathPoint hv (by omega)) hmem, ?_, ?_, fun t ht => ?_⟩
  · refine (hq.mem_sphere _ (hmem (left_mem_Icc.2 zero_le_one))).2 ?_
    rw [pathPoint_zero]
    exact hrim _ h0
  · refine (hq.mem_sphere _ (hmem (right_mem_Icc.2 zero_le_one))).2 ?_
    rw [pathPoint_one]
    exact hrim _ hlast
  have ht' := Ioo_subset_Icc_self ht
  have hnot : q (pathPoint v t) ∉ sphere (0 : ℂ) 1 := fun hs => by
    have hz := (rimBody_subset_closedFace ((hq.mem_sphere _ (hmem ht')).1 hs)).2
    obtain ⟨a, s, hs', hts⟩ := exists_param (m := m) (by omega) ht'
    have hne : v a.castSucc ≠ v a.succ := hv.ne (by simp [Fin.ext_iff])
    rw [pathPoint_eq v a hs' hts] at hz
    have hin' : ∀ b : Fin (m + 1), b ≠ 0 → b ≠ Fin.last m → v b ∉ w.toFinset :=
      fun b hb hb' h => hin b hb hb' (List.mem_toFinset.1 h)
    by_cases hc : a.castSucc = 0
    · have hs1 : s = 0 := by
        have := hz _ (hin' a.succ (Fin.succ_ne_zero a) fun e => by
          simp [Fin.ext_iff] at e hc
          omega)
        simpa [hne.symm] using this
      have : (m : ℝ) * t = 0 := by
        simp [Fin.ext_iff] at hc
        rw [hts, hs1, hc]
        simp
      exact (mul_pos (by exact_mod_cast (show 0 < m by omega)) ht.1).ne' this
    · have hs1 : s = 1 := by
        have := hz _ (hin' a.castSucc hc (Fin.castSucc_lt_last a).ne)
        simp [hne] at this
        linarith
      by_cases hl : a.succ = Fin.last m
      · have hmt : (m : ℝ) * t = m * 1 := by
          simp [Fin.ext_iff] at hl
          rw [hts, hs1, mul_one]
          exact_mod_cast hl
        exact ht.2.ne (mul_left_cancel₀ (by exact_mod_cast (show m ≠ 0 by omega)) hmt)
      · have := hz _ (hin' a.succ (Fin.succ_ne_zero a) hl)
        simp [hs1] at this
  exact ((show closedBall (0 : ℂ) 1 = ball 0 1 ∪ sphere 0 1 from ball_union_sphere.symm).subset
    (hq.bijOn.mapsTo (hmem ht'))).resolve_right hnot

/-- **A run of sides is an arc of the circle.** -/
theorem IsCoordinates.isArc_run (hq : IsCoordinates q w D) (hd : Disc w D) {i j : U} {u : List U}
    (hn : (i :: u ++ [j]).Nodup) (hs : ∀ p ∈ pairs (i :: u ++ [j]), p ∈ sides w) :
    IsArc (q '' pathBody (i :: u ++ [j])) (q (Pi.single i 1)) (q (Pi.single j 1)) ∧
      q '' pathBody (i :: u ++ [j]) ⊆ sphere (0 : ℂ) 1 := by
  have hbody : pathBody (i :: u ++ [j]) ⊆ rimBody w := iUnion₂_subset fun p hp =>
    subset_iUnion₂_of_subset p (hs p hp) subset_rfl
  have heq := pathBody_eq_image (l := u ++ [j]) (by simp) hn
  set v : Fin ((u ++ [j]).length + 1) → U := fun k => (i :: (u ++ [j])).get k with hv
  have hvi : Injective v := List.nodup_iff_injective_get.1 hn
  have hm : 0 < (u ++ [j]).length := by simp
  have hmaps : MapsTo (pathPoint v) (Icc 0 1) (discBody D) := fun t ht =>
    hd.rimBody_subset (hbody (heq.symm.subset (mem_image_of_mem _ ht)))
  refine ⟨⟨fun t => q (pathPoint v t), hq.continuousOn.comp
    (continuous_pathPoint v).continuousOn hmaps,
    hq.bijOn.injOn.comp (injOn_pathPoint hvi hm) hmaps, ?_, ?_, ?_⟩, ?_⟩
  · rw [show (i :: u ++ [j]) = i :: (u ++ [j]) from rfl, heq, image_image]
  · simp [pathPoint_zero, hv]
  · simp only [pathPoint_one]
    congr 2
    simp [hv]
  · rintro _ ⟨y, hy, rfl⟩
    exact (hq.mem_sphere y (hd.rimBody_subset (hbody hy))).2 (hbody hy)

/-- **An arc of the circle between two vertices of the rim is one of the two runs.** -/
theorem IsCoordinates.eq_run_or_eq_run (hq : IsCoordinates q w D) (hd : Disc w D) {i j : U}
    {u v : List U} (hn : (i :: u ++ j :: v).Nodup)
    (hsides : ∀ p, p ∈ sides (i :: u ++ j :: v) ↔ p ∈ sides w) {A : Set ℂ}
    (hA : IsArc A (q (Pi.single i 1)) (q (Pi.single j 1))) (hAs : A ⊆ sphere (0 : ℂ) 1) :
    A = q '' pathBody (i :: u ++ [j]) ∨ A = q '' pathBody (j :: v ++ [i]) := by
  have hglue := sides_glue i j v u
  have hs₁ : ∀ p ∈ pairs (i :: u ++ [j]), p ∈ sides w := fun p hp =>
    (hsides p).1 (by rw [hglue]; exact List.mem_append_left _ hp)
  have hs₂ : ∀ p ∈ pairs (j :: v ++ [i]), p ∈ sides w := fun p hp =>
    (hsides p).1 (by rw [hglue]; exact List.mem_append_right _ hp)
  have hn₁ : (i :: u ++ [j]).Nodup := hn.sublist ((List.Sublist.refl (i :: u)).append
    ((List.nil_sublist v).cons_cons j))
  have hn' : (j :: v ++ i :: u).Nodup := List.nodup_append_comm.1 hn
  have hn₂ : (j :: v ++ [i]).Nodup := hn'.sublist ((List.Sublist.refl (j :: v)).append
    ((List.nil_sublist u).cons_cons i))
  obtain ⟨h₁, -⟩ := hq.isArc_run hd hn₁ hs₁
  obtain ⟨h₂', -⟩ := hq.isArc_run hd hn₂ hs₂
  have h₂ := h₂'.symm
  have hcov : A ⊆ q '' pathBody (i :: u ++ [j]) ∪ q '' pathBody (j :: v ++ [i]) := fun z hz => by
    obtain ⟨y, hyD, rfl⟩ := hq.bijOn.surjOn (sphere_subset_closedBall (hAs hz))
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 ((hq.mem_sphere y hyD).1 (hAs hz))
    have hp' := (hsides p).2 hp
    rw [hglue, List.mem_append] at hp'
    rcases hp' with h' | h'
    exacts [Or.inl (mem_image_of_mem q (mem_iUnion₂.2 ⟨p, h', hyp⟩)),
      Or.inr (mem_image_of_mem q (mem_iUnion₂.2 ⟨p, h', hyp⟩))]
  have hinter : q '' pathBody (i :: u ++ [j]) ∩ q '' pathBody (j :: v ++ [i]) ⊆
      {q (Pi.single i 1), q (Pi.single j 1)} := by
    rintro _ ⟨⟨y, hy, rfl⟩, ⟨y', hy', e⟩⟩
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
    obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hy'
    have hD : ∀ {o : U × U} {x : U → ℝ}, o ∈ sides w →
        x ∈ (closedFace {o.1, o.2} : Set (U → ℝ)) → x ∈ discBody D := fun ho hx =>
      hd.rimBody_subset (mem_iUnion₂.2 ⟨_, ho, hx⟩)
    obtain rfl := hq.bijOn.injOn (hD (hs₂ r hr) hyr) (hD (hs₁ p hp) hyp) e
    have hmem := (closedFace_inter _ _).subset ⟨hyp, hyr⟩
    obtain ⟨hp1, hp2⟩ := mem_of_mem_pairs hp
    obtain ⟨hr1, hr2⟩ := mem_of_mem_pairs hr
    have hcommon : ∀ x ∈ ({p.1, p.2} : Finset U) ∩ {r.1, r.2}, x = i ∨ x = j := fun x hx => by
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      have hx1 : x ∈ i :: u ++ [j] := hx.1.elim (· ▸ hp1) (· ▸ hp2)
      have hx2 : x ∈ j :: v ++ [i] := hx.2.elim (· ▸ hr1) (· ▸ hr2)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      by_contra hne
      push Not at hne
      have h1 : x ∈ u := (hx1.resolve_right hne.2).resolve_left hne.1
      have h2 : x ∈ v := (hx2.resolve_right hne.1).resolve_left hne.2
      exact (List.nodup_append.1 hn).2.2 x (List.mem_cons_of_mem _ h1) x
        (List.mem_cons_of_mem _ h2) rfl
    by_cases hi : i ∈ ({p.1, p.2} : Finset U) ∩ {r.1, r.2}
    · by_cases hj : j ∈ ({p.1, p.2} : Finset U) ∩ {r.1, r.2}
      · exfalso
        have hij : i ≠ j := by
          have := (List.nodup_append.1 hn).2.2 i (List.mem_cons_self ..) j (List.mem_cons_self ..)
          exact this
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hi hj
        have hends : ∀ {a b : U} {l : List U}, (a :: l ++ [b]).Nodup →
            ∀ o ∈ pairs (a :: l ++ [b]), (a = o.1 ∨ a = o.2) → (b = o.1 ∨ b = o.2) → l = [] := by
          intro a b l hl o ho ha hb
          rw [List.cons_append, mem_pairs_cons_iff] at ho
          obtain ⟨k, rfl⟩ := ho
          have hinj := List.nodup_iff_injective_get.1 hl
          have ha0 : (a :: (l ++ [b])).get (0 : Fin ((l ++ [b]).length + 1)) = a := rfl
          have hbl : (a :: (l ++ [b])).get (Fin.last (l ++ [b]).length) = b := by
            simp
          have h1 := ha.imp (fun e => congrArg Fin.val (hinj (ha0.trans e)))
            fun e => congrArg Fin.val (hinj (ha0.trans e))
          have h2 := hb.imp (fun e => congrArg Fin.val (hinj (hbl.trans e)))
            fun e => congrArg Fin.val (hinj (hbl.trans e))
          simp at h1 h2
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hu := hends hn₁ p hp hi.1 hj.1
        have hv := hends hn₂ r hr hj.2 hi.2
        subst hu hv
        have hw : w ⊆ [i, j] := fun x hx => by
          rw [← map_fst_sides w, List.mem_map] at hx
          obtain ⟨o, ho, rfl⟩ := hx
          have := (mem_of_mem_sides ((hsides o).2 ho)).1
          simpa using this
        have := (hd.nodup.subperm hw).length_le
        have := hd.three_le_length
        simp at *
        omega
      · refine Or.inl (congrArg q (eq_single_of_mem_closedFace (closedFace_subset ?_ hmem)))
        exact fun x hx => Finset.mem_singleton.2
          ((hcommon x hx).resolve_right fun e => hj (e ▸ hx))
    · refine Or.inr (congrArg q (eq_single_of_mem_closedFace (closedFace_subset ?_ hmem)))
      exact fun x hx => Finset.mem_singleton.2
        ((hcommon x hx).resolve_left fun e => hi (e ▸ hx))
  -- the arc without its ends lies on one side
  have hside : A ⊆ q '' pathBody (i :: u ++ [j]) ∨ A ⊆ q '' pathBody (j :: v ++ [i]) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨z₁, hz₁, hz₁'⟩, ⟨z₂, hz₂, hz₂'⟩⟩ := And.intro (not_subset.1 hnot.1)
      (not_subset.1 hnot.2)
    have hends : ∀ {z} {R : Set ℂ}, z ∉ R → IsArc R (q (Pi.single i 1)) (q (Pi.single j 1)) →
        z ∉ ({q (Pi.single i 1), q (Pi.single j 1)} : Set ℂ) := fun hz hR hz' => hz
      (hz'.elim (fun e => e.symm ▸ hR.left_mem) fun e => e.symm ▸ hR.right_mem)
    obtain ⟨x, hx, hx'⟩ := isPreconnected_closed_iff.1 hA.isPreconnected_diff_endpoints _ _
      h₁.isCompact.isClosed h₂.isCompact.isClosed (sdiff_subset.trans hcov)
      ⟨z₂, ⟨hz₂, hends hz₂' h₂⟩, (hcov hz₂).resolve_right hz₂'⟩
      ⟨z₁, ⟨hz₁, hends hz₁' h₁⟩, (hcov hz₁).resolve_left hz₁'⟩
    exact hx.2 (hinter hx')
  exact hside.imp (hA.eq_of_subset h₁) (hA.eq_of_subset h₂)

end ShortProofs.TuraevViroExtended.DiscMoves
