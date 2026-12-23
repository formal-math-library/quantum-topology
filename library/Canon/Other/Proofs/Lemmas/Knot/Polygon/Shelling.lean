import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.FreeTriangle
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Planar
import Canon.Other.Proofs.Lemmas.Knot.Polygon.EdgeCycle

/-!
# A polygon spanned by a disc is unknotted

The rim of an embedded disc of triangles is carried to a single triangle by triangle moves,
taking away one free triangle after another.
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {m : ℕ}

/-- Vertices `v 0, …, v m = v 0` that run once round the rim of a set of triangles. -/
private structure IsRimLoop (T : Finset (Finset α)) (m : ℕ) (v : ℕ → α) : Prop where
  three_le : 3 ≤ m
  closed : v m = v 0
  injOn : Set.InjOn v (Set.Iio m)
  boundary_eq : boundary T = (range m).image fun i => {v i, v (i + 1)}

namespace IsRimLoop

variable {v : ℕ → α}

private theorem isEdgeCycle (h : IsRimLoop T m v) : IsEdgeCycle T m v :=
  ⟨h.three_le, h.closed, h.injOn, fun _ hi =>
    boundary_subset_edges (h.boundary_eq ▸ mem_image_of_mem _ (mem_range.2 hi))⟩

private theorem isEmbedded {E : Type*} [AddCommGroup E] [Module ℝ E] {x : α → E}
    (h : IsRimLoop T m v) (hx : IsEmbedded T x) : Polygon.IsEmbedded m fun k => x (v k) :=
  h.isEdgeCycle.isEmbedded hx

private theorem isLabelledRim (h : IsRimLoop T m v) : IsLabelledRim T (range m) v := by
  have := h.three_le
  refine ⟨by simpa, fun i hi j hj => h.injOn (by simpa using hi) (by simpa using hj), fun e => ?_⟩
  rw [h.boundary_eq, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    rcases (show i + 1 < m ∨ i + 1 = m by omega) with h' | h'
    · exact ⟨i, i + 1, ⟨mem_range.2 hi, mem_range.2 h', by omega, .inl fun c _ => by omega⟩, rfl⟩
    · exact ⟨0, i, ⟨mem_range.2 (by omega), mem_range.2 hi, by omega,
        .inr fun c hc => ⟨by omega, by rw [mem_range] at hc; omega⟩⟩,
        by rw [h', h.closed, pair_comm]⟩
  · rintro ⟨a, b, ⟨ha, hb, hab, hs⟩, rfl⟩
    rw [mem_range] at ha hb
    rcases hs with hs | hs
    · obtain rfl : b = a + 1 := by
        have := hs (a + 1) (mem_range.2 (by omega)); omega
      exact ⟨a, mem_range.2 ha, rfl⟩
    · obtain rfl : a = 0 := by have := hs 0 (mem_range.2 (by omega)); omega
      obtain rfl : b = m - 1 := by have := hs (m - 1) (mem_range.2 (by omega)); omega
      exact ⟨m - 1, mem_range.2 hb, by rw [Nat.sub_add_cancel (by omega), h.closed, pair_comm]⟩

private theorem rotate (h : IsRimLoop T m v) (n : ℕ) :
    IsRimLoop T m fun k => v ((k + n) % m) := by
  have hm : 0 < m := by have := h.three_le; omega
  have hmod : ∀ i ≤ m, v (i % m) = v i := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · rw [Nat.mod_eq_of_lt hi]
    · rw [Nat.mod_self, h.closed]
  refine ⟨h.three_le, by simp, fun i hi j hj e => ?_, ?_⟩
  · have := Nat.ModEq.add_right_cancel' n
      (show i + n ≡ j + n [MOD m] from h.injOn (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) e)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  · have hs : ∀ i, v ((i + 1 + n) % m) = v ((i + n) % m + 1) := fun i => by
      rw [← hmod _ (show (i + n) % m + 1 ≤ m from Nat.mod_lt (i + n) hm), Nat.mod_add_mod,
        Nat.add_right_comm]
    rw [h.boundary_eq]
    ext e
    simp only [mem_image, mem_range, hs]
    refine ⟨?_, fun ⟨i, _, e⟩ => ⟨_, Nat.mod_lt _ hm, e⟩⟩
    rintro ⟨j, hj, rfl⟩
    refine ⟨(j + n * (m - 1)) % m, Nat.mod_lt _ hm, ?_⟩
    have : (j + n * (m - 1) + n) % m = j := by
      rw [Nat.add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [Nat.mod_add_mod, this]

end IsRimLoop

variable {x : α → EuclideanSpace ℝ (Fin 3)}

/-- A free triangle with one side on the rim is taken away by a triangle move. -/
private theorem exists_smaller_of_ear (hT : IsDisc T) (hx : IsEmbedded T x) {v' : ℕ → α}
    (hv' : IsRimLoop T m v') {w : α} (ht' : ({v' 0, v' (m - 1), w} : Finset α) ∈ T)
    (hw : w ∉ (range m).image v') :
    ∃ (T' : Finset (Finset α)) (m' : ℕ) (q : ℕ → α), IsDisc T' ∧ ∃ hx' : IsEmbedded T' x,
      ∃ hq : IsRimLoop T' m' q, T'.card < T.card ∧
        Polygon.type _ (hv'.isEmbedded hx) = Polygon.type _ (hq.isEmbedded hx') := by
  have hm3 := hv'.three_le
  obtain ⟨hD, hbd, -⟩ := hv'.isLabelledRim.erase_ear hT (a := 0) (b := m - 1)
    ⟨mem_range.2 (by omega), mem_range.2 (by omega), by omega,
      .inr fun c hc => ⟨Nat.zero_le c, by rw [mem_range] at hc; omega⟩⟩ ht' hw
  set T' := T.erase {v' 0, v' (m - 1), w}
  let q : ℕ → α := fun k => if k < m then v' k else if k = m then w else v' 0
  have hwne : ∀ k < m, w ≠ v' k := fun k hk e =>
    hw (e ▸ mem_image_of_mem v' (mem_range.2 hk))
  have hq : IsRimLoop T' (m + 1) q := by
    refine ⟨by omega, by simp [q, show 0 < m by omega], ?_, ?_⟩
    · intro k hk l hl e
      simp only [Set.mem_Iio] at hk hl
      simp only [q] at e
      split_ifs at e with h₁ h₂ h₃ h₄ <;>
        first
          | omega
          | exact hv'.injOn h₁ (by assumption) e
          | exact absurd e.symm (hwne _ (by assumption))
          | exact absurd e (hwne _ (by assumption))
    · have hlast : v' (m - 1 + 1) = v' 0 := by rw [Nat.sub_add_cancel (by omega), hv'.closed]
      have herase : (boundary T).erase {v' 0, v' (m - 1)} =
          (range (m - 1)).image fun k => {v' k, v' (k + 1)} := by
        ext e
        simp only [hv'.boundary_eq, mem_erase, mem_image, mem_range]
        constructor
        · rintro ⟨hne, k, hk, rfl⟩
          refine ⟨k, lt_of_le_of_ne (by omega) fun hk' => hne ?_, rfl⟩
          rw [hk', hlast, pair_comm]
        · rintro ⟨k, hk, rfl⟩
          refine ⟨fun e => hk.ne (hv'.isEdgeCycle.side_inj (by omega) (show m - 1 < m by omega) ?_), k,
            by omega, rfl⟩
          rw [e, hlast, pair_comm]
      rw [hbd, herase, range_add_one, image_insert, show range m = insert (m - 1) (range (m - 1))
        by rw [← range_add_one, Nat.sub_add_cancel (by omega)], image_insert]
      simp only [q, show m - 1 < m by omega, show ¬ m + 1 < m by omega, show ¬ m + 1 = m by omega,
        show m - 1 + 1 = m by omega, lt_irrefl, if_false, if_true]
      rw [pair_comm w (v' 0), pair_comm (v' (m - 1)) w]
      refine congrArg _ (congrArg _ (image_congr fun k hk => ?_))
      rw [coe_range, Set.mem_Iio] at hk
      simp [show k < m by omega, show k + 1 < m by omega]
  have hfree : Polygon.IsFreeTriangle m (fun k => x (v' k)) (x w) := by
    refine hx.isFreeTriangle ?_ fun k hk => ⟨boundary_subset_edges (hv'.boundary_eq ▸
      mem_image_of_mem _ (mem_range.2 (by omega))), hwne k (by omega), hwne _ (by omega)⟩
    rwa [hv'.closed, insert_comm]
  have hxT' : IsEmbedded T' x := ⟨fun t ht => hx.card_eq t (mem_of_mem_erase ht),
    fun t ht => hx.affineIndependent t (mem_of_mem_erase ht),
    fun s hs t ht => hx.convexHull_inter s (mem_of_mem_erase hs) t (mem_of_mem_erase ht)⟩
  refine ⟨T', m + 1, q, hD, hxT', hq, card_erase_lt_of_mem ht', ?_⟩
  rw [← Polygon.type_triangleMove (hv'.isEmbedded hx) hfree]
  refine Polygon.type_congr _ _ fun k _ => ?_
  simp only [Polygon.insertLast, q]
  split_ifs <;> rfl

/-- A triangle with two sides on the rim has three consecutive vertices of it. -/
private theorem exists_consecutive (hT : IsDisc T) {v : ℕ → α} (h : IsRimLoop T m v) {a b w : α}
    (htT : ({a, b, w} : Finset α) ∈ T) (hab : ({a, b} : Finset α) ∈ boundary T)
    (hw : ({b, w} : Finset α) ∈ boundary T) :
    ∃ k < m, ({v k, v ((k + 1) % m), v ((k + 2) % m)} : Finset α) ∈ T := by
  have hm3 := h.three_le
  have hmod : ∀ k ≤ m, v (k % m) = v k := fun k hk => by
    rcases hk.lt_or_eq with hk | rfl
    · rw [Nat.mod_eq_of_lt hk]
    · rw [Nat.mod_self, h.closed]
  rw [h.boundary_eq, mem_image] at hab hw
  obtain ⟨i, hi, hiab⟩ := hab
  obtain ⟨j, hj, hjbw⟩ := hw
  rw [mem_range] at hi
  rw [mem_range] at hj
  have hab' := ne_of_card_triple (hT.card_eq _ htT)
  have hA : a ∈ ({v i, v (i + 1)} : Finset α) := hiab ▸ mem_insert_self a {b}
  have hB : b ∈ ({v i, v (i + 1)} : Finset α) := hiab ▸ by simp
  have hB' : b ∈ ({v j, v (j + 1)} : Finset α) := hjbw ▸ mem_insert_self b {w}
  have hW : w ∈ ({v j, v (j + 1)} : Finset α) := hjbw ▸ by simp
  simp only [mem_insert, mem_singleton] at hA hB hB' hW
  obtain ⟨hab₁, haw, hbw⟩ := hab'
  have hji : i ≠ j := by
    rintro rfl
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hW with rfl | rfl <;>
      contradiction
  rcases hB with rfl | rfl <;> rcases hB' with e | e
  · exact absurd (h.injOn hi hj e) hji
  · -- the side `j` comes just before `i`
    obtain rfl := hA.resolve_left hab₁
    obtain rfl := hW.resolve_right fun e' => hbw (e.trans e'.symm)
    refine ⟨j, hj, ?_⟩
    rcases h.isEdgeCycle.eq_or hi.le (show j + 1 ≤ m by omega) e with e' | ⟨rfl, e'⟩ | ⟨e', -⟩
    · rw [show (j + 1) % m = i by rw [← e', Nat.mod_eq_of_lt hi],
        show (j + 2) % m = (i + 1) % m by rw [e'], hmod _ (by omega)]
      convert htT using 1
      ext z; simp only [mem_insert, mem_singleton]; tauto
    · rw [show (j + 1) % m = 0 by rw [← e', Nat.mod_self],
        show (j + 2) % m = 1 by rw [show j + 2 = 1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]]
      convert htT using 1
      ext z; simp only [mem_insert, mem_singleton]; tauto
    · omega
  · -- the side `j` comes just after `i`
    obtain rfl := hA.resolve_right hab₁
    obtain rfl := hW.resolve_left fun e' => hbw (e.trans e'.symm)
    refine ⟨i, hi, ?_⟩
    rcases h.isEdgeCycle.eq_or (show i + 1 ≤ m by omega) hj.le e with e' | ⟨e', -⟩ | ⟨e', rfl⟩
    · rw [hmod _ (by omega), show (i + 2) % m = (j + 1) % m by rw [← e'],
        hmod _ (show j + 1 ≤ m by omega)]
      exact htT
    · omega
    · rw [hmod _ (by omega), show (i + 2) % m = 1 by
        rw [show i + 2 = 1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
      exact htT
  · rcases h.isEdgeCycle.eq_or (show i + 1 ≤ m by omega) (show j + 1 ≤ m by omega) e with e' | e' | e' <;>
      omega

/-- A free triangle with two sides on the rim is taken away by a triangle move. -/
private theorem exists_smaller_of_corner (hT : IsDisc T) (hone : T.card ≠ 1) (hx : IsEmbedded T x)
    {v' : ℕ → α} (hv' : IsRimLoop T m v')
    (ht' : ({v' (m - 2), v' (m - 1), v' 0} : Finset α) ∈ T) :
    ∃ (T' : Finset (Finset α)) (m' : ℕ) (q : ℕ → α), IsDisc T' ∧ ∃ hx' : IsEmbedded T' x,
      ∃ hq : IsRimLoop T' m' q, T'.card < T.card ∧
        Polygon.type _ (hv'.isEmbedded hx) = Polygon.type _ (hq.isEmbedded hx') := by
  have hm3 := hv'.three_le
  have hside : ∀ l < m, ({v' l, v' (l + 1)} : Finset α) ∈ boundary T := fun l hl =>
    hv'.boundary_eq ▸ mem_image_of_mem _ (mem_range.2 hl)
  have hm4 : 4 ≤ m := by
    by_contra hm4
    obtain rfl : m = 3 := by omega
    refine hone (card_eq_one.2 ⟨_, hT.connected.eq_singleton ht' fun e he he2 => ?_⟩)
    refine (TriangleSurface.mem_boundary.1 ?_).2
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 he2
    have h₀ := hside 0 (by norm_num)
    have h₁ := hside 1 (by norm_num)
    have h₂ := hside 2 (by norm_num)
    simp only [Nat.zero_add, show (1 + 1 : ℕ) = 2 from rfl, show (2 + 1 : ℕ) = 3 from rfl,
      hv'.closed] at h₀ h₁ h₂
    simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton,
      show 3 - 2 = 1 from rfl, show 3 - 1 = 2 from rfl] at he
    obtain ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ := he <;>
      first
        | exact absurd rfl hpq
        | exact h₀
        | exact h₁
        | exact h₂
        | (rw [pair_comm]; exact h₀)
        | (rw [pair_comm]; exact h₁)
        | (rw [pair_comm]; exact h₂)
  have hl' := hv'.isLabelledRim
  have hne : ∀ {p q}, p < m → q < m → p ≠ q → v' p ≠ v' q := fun hp hq hpq e =>
    hpq (hv'.injOn hp hq e)
  obtain ⟨A, B, hA, -, hAB, hAlt, -, -, hlA, -⟩ := hl'.exists_chord_split hT
    (a := 0) (b := m - 2) (mem_range.2 (by omega)) (mem_range.2 (by omega)) (by omega)
    (fun hs => by
      rcases hs.2.2.2 with hs | hs
      · have := hs 1 (mem_range.2 (by omega)); omega
      · have := hs (m - 1) (mem_range.2 (by omega)); omega)
    (mem_edges_of_subset ht' (card_pair (hne (by omega) (by omega) (by omega)))
      (by simp [insert_subset_iff]))
  let q : ℕ → α := fun l => if l < m - 1 then v' l else v' 0
  have hq : IsRimLoop A (m - 1) q := by
    refine ⟨by omega, by simp [q], fun l hl l' hl' e => ?_, ?_⟩
    · simp only [Set.mem_Iio] at hl hl'
      simp only [q, hl, hl', if_true] at e
      exact hv'.injOn (show l < m by omega) (show l' < m by omega) e
    · ext e
      rw [hlA.boundary_iff, mem_image]
      constructor
      · rintro ⟨c, d, ⟨hc, hd, hcd, hs⟩, rfl⟩
        simp only [mem_filter, mem_range] at hc hd
        rcases hs with hs | hs
        · obtain rfl : d = c + 1 := by
            have := hs (c + 1) (mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega⟩)
            omega
          exact ⟨c, mem_range.2 (by omega),
            by simp [q, show c < m - 1 by omega, show c + 1 < m - 1 by omega]⟩
        · obtain rfl : c = 0 := by
            have := hs 0 (mem_filter.2 ⟨mem_range.2 (by omega), le_rfl, by omega⟩); omega
          obtain rfl : d = m - 2 := by
            have := hs (m - 2) (mem_filter.2 ⟨mem_range.2 (by omega), by omega, le_rfl⟩); omega
          exact ⟨m - 2, mem_range.2 (by omega), by
            simp [q, show m - 2 < m - 1 by omega, show ¬ m - 2 + 1 < m - 1 by omega, pair_comm]⟩
      · rintro ⟨l, hl, rfl⟩
        rw [mem_range] at hl
        by_cases hl' : l + 1 < m - 1
        · refine ⟨l, l + 1, ⟨mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega⟩,
            mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega⟩, by omega,
            .inl fun c _ => by omega⟩, by simp [q, hl, hl']⟩
        · exact ⟨0, l, ⟨mem_filter.2 ⟨mem_range.2 (by omega), le_rfl, by omega⟩,
            mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega⟩, by omega,
            .inr fun c hc => by simp only [mem_filter, mem_range] at hc; omega⟩,
            by simp [q, hl, hl', pair_comm]⟩
  have hxA : IsEmbedded A x := ⟨fun t ht => hx.card_eq t (hAB ▸ mem_union_left B ht),
    fun t ht => hx.affineIndependent t (hAB ▸ mem_union_left B ht),
    fun s hs t ht => hx.convexHull_inter s (hAB ▸ mem_union_left B hs) t
      (hAB ▸ mem_union_left B ht)⟩
  have hfree : Polygon.IsFreeTriangle (m - 1) (fun l => x (q l)) (x (v' (m - 1))) := by
    refine hx.isFreeTriangle ?_ fun l hl => ?_
    · simp only [q, show m - 1 - 1 < m - 1 by omega, lt_irrefl, if_true, if_false]
      rw [show m - 1 - 1 = m - 2 by omega]
      convert ht' using 1
      ext z; simp only [mem_insert, mem_singleton]; tauto
    · simp only [q, show l < m - 1 by omega, show l + 1 < m - 1 by omega, if_true]
      exact ⟨boundary_subset_edges (hside l (by omega)), hne (by omega) (by omega) (by omega),
        hne (by omega) (by omega) (by omega)⟩
  refine ⟨A, m - 1, q, hA, hxA, hq, hAlt, ?_⟩
  rw [← Polygon.type_triangleMove (hq.isEmbedded hxA) hfree]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine Polygon.type_congr _ _ fun l hl => ?_
  simp only [Polygon.insertLast, q, Nat.add_sub_cancel]
  split_ifs with h₁ h₂
  · rfl
  · rw [h₂]
  · rw [show l = n + 1 by omega, hv'.closed]
  · omega

/-- An embedded disc of triangles makes knots of the type of its rim unknotted. -/
private theorem isUnknot_of_rimLoop : ∀ {T : Finset (Finset α)} {m : ℕ} {v : ℕ → α},
    IsDisc T → ∀ hx : IsEmbedded T x, ∀ h : IsRimLoop T m v, ∀ {K : Knot},
      K.type = Polygon.type _ (h.isEmbedded hx) → K.1.IsUnknot := by
  intro T
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
  subst hn
  intro m v hT hx h K hK
  have hm3 := h.three_le
  have hl := h.isLabelledRim
  by_cases hone : T.card = 1
  · obtain ⟨t, rfl⟩ := card_eq_one.1 hone
    have hsub : (range m).image v ⊆ t := by
      rw [← hl.vertices_boundary]
      exact fun z hz => by simpa [vertices] using vertices_boundary_subset hz
    have hc : ((range m).image v).card = m := by rw [card_image_of_injOn hl.injOn, card_range]
    have ht3 := hT.card_eq t (mem_singleton_self t)
    obtain rfl : m = 3 := by have := card_le_card hsub; omega
    have ht : ({v 0, v 1, v 2} : Finset α) = t := by
      rw [← eq_of_subset_of_card_le hsub (by omega)]
      simp [show range 3 = ({0, 1, 2} : Finset ℕ) from rfl]
    have hv := hx.linearIndependent_sub (a := v 0) (b := v 1) (c := v 2) (mem_singleton.2 ht)
    exact Polygon.isUnknot_of_triangle (p := fun k => x (v k)) (h.isEmbedded hx) hv hK
  have hrot : ∀ n, K.type = Polygon.type _ ((h.rotate n).isEmbedded hx) := fun n =>
    hK.trans (Polygon.type_rotate (h.isEmbedded hx) n).symm
  obtain ⟨a, b, w, htT, hab, hw⟩ := hl.exists_free_triangle hT hone
  rcases hw with hw | hw
  · -- the apex is off the rim: it is put in on the last edge
    rw [h.boundary_eq, mem_image] at hab
    obtain ⟨i, hi, hiab⟩ := hab
    rw [mem_range] at hi
    have hlast : v ((i + 1) % m) = v (i + 1) := by
      rcases (show i + 1 < m ∨ i + 1 = m by omega) with hi' | hi'
      · rw [Nat.mod_eq_of_lt hi']
      · rw [hi', Nat.mod_self, h.closed]
    have ht' : ({v ((0 + (i + 1)) % m), v ((m - 1 + (i + 1)) % m), w} : Finset α) ∈ T := by
      convert htT using 1
      rw [Nat.zero_add, hlast, show m - 1 + (i + 1) = i + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
      ext z
      have := congrArg (z ∈ ·) hiab
      simp only [mem_insert, mem_singleton, eq_iff_iff] at this ⊢
      tauto
    obtain ⟨T', m', q, hD, hx', hq, hlt, htype⟩ := exists_smaller_of_ear hT hx (h.rotate (i + 1))
      ht' (by rwa [← (h.rotate (i + 1)).isLabelledRim.vertices_boundary])
    exact ih _ hlt rfl hD hx' hq ((hrot _).trans htype)
  · -- two sides of the triangle are on the rim: its middle vertex is taken out
    obtain ⟨k, hk, hkt⟩ := exists_consecutive hT h htT hab hw
    have ht' : ({v ((m - 2 + (k + 2)) % m), v ((m - 1 + (k + 2)) % m), v ((0 + (k + 2)) % m)} :
        Finset α) ∈ T := by
      rw [show m - 2 + (k + 2) = k + m by omega, show m - 1 + (k + 2) = k + 1 + m by omega,
        Nat.zero_add, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      exact hkt
    obtain ⟨T', m', q, hD, hx', hq, hlt, htype⟩ :=
      exists_smaller_of_corner hT hone hx (h.rotate (k + 2)) ht'
    exact ih _ hlt rfl hD hx' hq ((hrot _).trans htype)

/-- Knots of the type of a polygon spanned by an embedded disc are unknots. -/
theorem IsSpanningDisc.isUnknot {p : ℕ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSpanningDisc T x m p) (he : Polygon.IsEmbedded m p) {K : Knot}
    (hK : K.type = Polygon.type p he) : K.1.IsUnknot := by
  classical
  have hm0 := he.pos
  have hpinj : ∀ i < m, ∀ j < m, p i = p j → i = j := fun i hi j hj e =>
    (he.injective i hi j hj 0 ⟨le_rfl, one_pos⟩ 0 ⟨le_rfl, one_pos⟩ (by simpa using e)).1
  have hm : 3 ≤ m := by
    by_contra hm
    obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · exact he.edge_ne_zero one_pos (by simp [he.closed])
    · have := (he.injective 0 two_pos 1 one_lt_two (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2)
        ⟨by norm_num, by norm_num⟩ (by
          simp only [Nat.zero_add, show (1 + 1 : ℕ) = 2 from rfl, he.closed]
          module)).1
      omega
  have hex : ∀ i < m, ∃ a ∈ vertices (boundary T), x a = p i := fun i hi => by
    obtain ⟨e, he', hei⟩ : ({p i, p (i + 1)} : Set _) ∈
        (fun e : Finset α => x '' (e : Set α)) '' (boundary T : Set (Finset α)) :=
      h.boundary_image ▸ ⟨i, hi, rfl⟩
    obtain ⟨a, ha, hap⟩ : p i ∈ (fun e : Finset α => x '' (e : Set α)) e := by
      rw [hei]; exact Set.mem_insert _ _
    exact ⟨a, mem_vertices.2 ⟨e, he', ha⟩, hap⟩
  choose f hf hfp using fun i : Fin m => hex i i.2
  let v : ℕ → α := fun k => f ⟨k % m, Nat.mod_lt k hm0⟩
  have hxv : ∀ k ≤ m, x (v k) = p k := fun k hk =>
    (hfp ⟨k % m, Nat.mod_lt k hm0⟩).trans (Polygon.closed_mod he.closed hk)
  have hvT : ∀ k, v k ∈ vertices T := fun k => vertices_boundary_subset (hf _)
  have himg : ∀ i < m, ∀ e ∈ edges T,
      (x '' (e : Set α) = {p i, p (i + 1)} ↔ e = {v i, v (i + 1)}) := fun i hi e he' => by
    rw [← hxv i hi.le, ← hxv (i + 1) hi, ← Set.image_pair, ← coe_pair]
    refine ⟨fun h' => ?_, fun h' => by rw [h']⟩
    refine coe_injective ((h.injOn.image_eq_image_iff
      (coe_subset.2 (edge_subset_vertices he')) ?_).1
      h')
    simp [Set.insert_subset_iff, hvT]
  have hrim : IsRimLoop T m v := by
    refine ⟨hm, by simp [v], fun i hi j hj e => hpinj i hi j hj ?_, ?_⟩
    · rw [← hxv i (le_of_lt hi), e, hxv j (le_of_lt hj)]
    ext e
    rw [mem_image]
    constructor
    · intro he'
      obtain ⟨i, hi, hie⟩ : x '' (e : Set α) ∈ (fun i => ({p i, p (i + 1)} : Set _)) '' Set.Iio m :=
        h.boundary_image ▸ ⟨e, he', rfl⟩
      exact ⟨i, mem_range.2 hi, ((himg i hi e (boundary_subset_edges he')).1 hie.symm).symm⟩
    · rintro ⟨i, hi, rfl⟩
      rw [mem_range] at hi
      obtain ⟨e, he', hie⟩ : ({p i, p (i + 1)} : Set _) ∈
          (fun e : Finset α => x '' (e : Set α)) '' (boundary T : Set (Finset α)) :=
        h.boundary_image ▸ ⟨i, hi, rfl⟩
      rwa [(himg i hi e (boundary_subset_edges he')).1 hie] at he'
  have hne : (boundary T).Nonempty := by
    rw [hrim.boundary_eq]
    exact (nonempty_range_iff.2 hm0.ne').image _
  have hdisc : IsDisc T := isDisc_of_eulerChar_eq_one h.card_eq h.degree_le h.connected hne
    ((isAcyclic_iff_eulerChar_eq_one h.card_eq h.degree_le h.connected hne).1 h.acyclic)
  exact isUnknot_of_rimLoop hdisc h.toIsEmbedded hrim
    (hK.trans (Polygon.type_congr _ _ fun k hk => (hxv k hk).symm))

end Canon.PLDisc
