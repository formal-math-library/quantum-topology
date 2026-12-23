/-
Pictures without closed strings.
-/
import Canon.Lemmas.Planar.Slices.Split
import Canon.Lemmas.Planar.Slices.Strings

/-!
# Pictures without closed strings

A disc is pulled to the top of a picture through a region. Isotopies do not create closed strings.

## Main definitions

* `PlanarSlices.Tight`: there is no closed string.

## Main results

* `PlanarSlices.exists_move_plug`: a disc at the top is moved to another gap of the same
  region.
* `PlanarSlices.exists_pull`: a disc is pulled to the top.
* `PlanarSlices.IsoIn.tight_iff`: isotopies do not create closed strings.
-/

open ShadedPlanar

namespace PlanarSlices

/-! ### Pulling a disc to the top

When a boundary interval of a disc and a gap at the top of a picture lie in one region, the disc can
be pulled into the gap: the picture is isotopic to one that ends with the disc, which closes off as
many strands as it has marked points. -/

section Pull

variable {ι : Type} {ν : ι → ℕ} {C : Type*} {ε : ℕ}

/-- A colouring extends to a disc that closes off strands, when the gaps on both sides of these
strands have one colour. -/
theorem Colours.plug (hε : ε ≤ 1) {u : List (Slice ι)} {i : ι} {m p : ℕ} (hm : m ≤ ν i)
    (hi : i ∉ discs u) {d : ι → ℕ → C} {c : ℕ → C} (h : Colours ε ν u d c)
    (hp : ε = 0 → c p = c (p + ν i)) : ∃ d' c',
      Colours ε ν (u ++ sh p (plug ν m i)) d' c' ∧ (∀ j, j ≠ i → d' j = d j) ∧
      (∀ k, k + ε ≤ ν i →
        d' i ((m + (ν i - ε - k)) % ν i) = c (p + k)) ∧
      (∀ t, t + ε ≤ p → c' t = c t) ∧ ∀ t, p ≤ t → c' t = c (t + ν i) := by
  classical
  obtain ⟨c₀, h₀⟩ := h
  obtain ⟨c', k₁, k₂⟩ : ∃ c' : ℕ → C, (∀ t, t + ε ≤ p → c' t = c t) ∧
      ∀ t, p ≤ t → c' t = c (t + ν i) := by
    refine ⟨fun t => if t < p then c t else c (t + ν i), fun t ht => ?_, fun t ht =>
      if_neg (by omega)⟩
    rcases Nat.lt_or_ge t p with h | h
    · exact if_pos h
    · obtain ⟨rfl, rfl⟩ : t = p ∧ ε = 0 := by omega
      exact (if_neg (lt_irrefl t)).trans (hp rfl).symm
  have key : ∀ k, k + ε ≤ ν i → c (p + (m + ν i - ε -
      (m + (ν i - ε - k)) % ν i) % ν i) = c (p + k) := by
    intro k hk
    generalize ν i = n at *
    have h₁ := Nat.mod_add_div (m + (n - ε - k)) n
    rw [show m + n - ε - (m + (n - ε - k)) % n = k + n * ((m + (n - ε - k)) / n) by omega,
      Nat.add_mul_mod_self_left]
    rcases Nat.lt_or_ge k n with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨rfl, rfl⟩ : k = n ∧ ε = 0 := by omega
      rw [Nat.mod_self]
      exact hp rfl
  refine ⟨Function.update d i fun j => c (p + (m + ν i - ε - j) % ν i), c',
    ⟨c₀, col_append.2 ⟨c, h₀.congr_discs fun j hj => Function.update_of_ne ?_ _ _,
      (col_plug hε hm).2 ⟨k₁, k₂, fun k hk => ?_⟩⟩⟩, fun j hj => Function.update_of_ne hj _ _,
    fun k hk => ?_, k₁, k₂⟩
  · rintro rfl
    exact hi hj
  · rw [Function.update_self]
    exact (key k hk).symm
  · rw [Function.update_self]
    exact key k hk

/-- A disc on the last strands of a picture is moved to its left side, its strands being led below
the picture. -/
theorem red_around {v : List (Slice ι)} {i : ι} {m k : ℕ}
    (hv : Runs ν 0 v (k + ν i)) (g : ℕ) : Red ν (sh g v ++ sh (g + k) (plug ν m i))
      (mins g (ν i) ++ sh (g + ν i) v ++
        maxes (g + k + ν i) (ν i) ++ sh g (plug ν m i)) := by
  have h₁ := (Swap.block hv (turned m i) g 0).red.append_right (maxes (g + k) (ν i))
  have h₂ := (Red.turned ν g m i).append_right (sh g v ++ maxes (g + k) (ν i))
  have h₃ := ((Swap.block (runs_plug (ν := ν) m i) v g 0).red.append_left
    (mins g (ν i))).append_right (maxes (g + k) (ν i))
  have h₄ := (Swap.block (runs_plug (ν := ν) m i) (maxes 0 (ν i)) g k).red.append_left
    (mins g (ν i) ++ sh (g + ν i) v)
  simp only [sh_plug, sh_maxes, Nat.add_zero, List.append_assoc, Nat.add_right_comm g _ k,
    ← Nat.add_assoc] at h₁ h₂ h₃ h₄ ⊢
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- A disc on the first strands of a picture is moved to its right side, its strands being led below
the picture. -/
theorem red_around' {v : List (Slice ι)} {i : ι} {m k : ℕ}
    (hv : Runs ν 0 v (k + ν i)) (p : ℕ) :
    Red ν (mins p (ν i) ++ sh (p + ν i) v ++ maxes p (ν i) ++
      sh (p + k) (plug ν m i)) (sh p v ++ sh p (plug ν m i)) := by
  have h₁ := red_around (m := m) (hv.led (ν i)) p
  generalize hn : ν i = n at *
  have p₁ := maxes_runs_zero ν n
  have p₂ : Runs ν 0 (mins 0 n) (2 * n) := by simpa using runs_mins (ν := ν) (Nat.le_refl 0) n
  have h₂ := ((Swap.block p₁ (maxes 0 n) (p + n) k).red.append_left
    (mins p n ++ mins (p + n) n ++ sh (p + n + n) v)).append_right (sh p (plug ν m i))
  have h₃ := ((Swap.block hv (maxes 0 n) (p + n + n) 0).red.append_left
    (mins p n ++ mins (p + n) n)).append_right (maxes (p + n) n ++ sh p (plug ν m i))
  have h₄ := ((Red.zigzags' ν (p + n) n).append_left (mins p n)).append_right
    (sh (p + n + n) v ++ maxes (p + n) n ++ sh p (plug ν m i))
  have h₅ := (Swap.block p₂ v p 0).red.append_right (maxes (p + n) n ++ sh p (plug ν m i))
  have h₆ := ((Red.zigzags' ν p n).append_left (sh p v)).append_right (sh p (plug ν m i))
  simp only [turnBy, sh_append, sh_sh, sh_mins, sh_maxes, Nat.add_zero, List.append_assoc,
    List.nil_append] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  rw [show p + k + n = p + n + k by omega] at h₁
  rw [show p + n + 2 * n + k = p + n + n + (k + n) by omega] at h₂
  rw [show p + 2 * n = p + n + n by omega] at h₅
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))

/-- A disc that closes off strands at the top of a picture can be moved to every gap of the region
above it. -/
theorem exists_move_plug {u : List (Slice ι)} {i : ι} {m p g b : ℕ} (hm : m ≤ ν i)
    (hu : Runs ν 0 u (b + ν i)) (hd : (discs u).Nodup) (hi : i ∉ discs u) (hp : p ≤ b)
    (hg : g ≤ b) (h : Near 0 ν (u ++ sh p (plug ν m i)) p g) : ∃ u', Runs ν 0 u' (b + ν i) ∧
      IsoIn ν 0 b (u ++ sh p (plug ν m i)) (u' ++ sh g (plug ν m i)) := by
  have hw : Runs ν 0 (u ++ sh p (plug ν m i)) b :=
    hu.append ((runs_plug m i).sh_of (by omega) (by omega))
  -- it suffices to find a reduction, in one of the two directions
  suffices h' : ∃ u', Red ν (u ++ sh p (plug ν m i)) (u' ++ sh g (plug ν m i)) ∨
      Runs ν 0 (u' ++ sh g (plug ν m i)) b ∧
      Red ν (u' ++ sh g (plug ν m i)) (u ++ sh p (plug ν m i)) by
    obtain ⟨u', h'⟩ := h'
    have h₁ : IsoIn ν 0 b (u ++ sh p (plug ν m i)) (u' ++ sh g (plug ν m i)) :=
      h'.elim (fun h => (h _ _ hw).2) fun h => (h.2 _ _ h.1).2.symm
    obtain ⟨c, h₂, h₃⟩ := runs_append.1 (h₁.runs_iff.1 hw)
    have h₄ := h₃.add_eq ((runs_plug m i).shift g 0)
    obtain rfl : c = b + ν i := by omega
    exact ⟨u', h₂, h₁⟩
  obtain ⟨d', c', h₁, -, -, h₂, h₃⟩ := Colours.plug (ε := 0) (m := m) (p := p) (by omega) hm hi
    ((colours_near u p).comp₂ (· ∨ ·) (colours_near u (p + ν i))) fun _ =>
      propext ⟨fun _ => Or.inr (Near.refl _ _), fun _ => Or.inl (Near.refl _ _)⟩
  have h₄ := h d' c' h₁
  rw [h₂ p le_rfl] at h₄
  replace h₄ := h₄.1 (Or.inl (Near.refl _ _))
  rcases Nat.lt_trichotomy g p with hgp | rfl | hgp
  · rw [h₂ g hgp.le] at h₄
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgp.le
    rcases h₄ with h₄ | h₄
    · obtain ⟨u₁, v, a, hu₁, hv, ha, hs⟩ := exists_split hu hd h₄.symm (by omega)
      refine ⟨u₁ ++ sh (g + ν i) v, Or.inl ?_⟩
      have h₅ := hs.red.append_right (sh (g + k) (plug ν m i))
      have h₆ := (Swap.block hv (plug ν m i) g 0).red.append_left u₁
      have h₇ := (Swap.block (runs_plug (ν := ν) m i) v g 0).red.append_left u₁
      simp only [Nat.add_zero, List.append_assoc] at h₅ h₆ h₇ ⊢
      exact h₅.trans (h₆.trans h₇)
    · obtain ⟨u₁, v, a, hu₁, hv, ha, hs⟩ := exists_split hu hd (k := k + ν i)
        (by rw [← Nat.add_assoc]; exact h₄.symm) (by omega)
      refine ⟨u₁ ++ mins g (ν i) ++ sh (g + ν i) v ++
        maxes (g + k + ν i) (ν i), Or.inl ?_⟩
      have h₅ := hs.red.append_right (sh (g + k) (plug ν m i))
      have h₆ := (red_around (m := m) hv g).append_left u₁
      simp only [List.append_assoc] at h₅ h₆ ⊢
      exact h₅.trans h₆
  · exact ⟨u, Or.inl (Red.refl _ _)⟩
  · rw [h₃ g hgp.le] at h₄
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgp.le
    rcases h₄ with h₄ | h₄
    · obtain ⟨u₁, v, a, hu₁, hv, ha, hs⟩ := exists_split hu hd (k := k + ν i)
        (by rw [← Nat.add_assoc]; exact h₄) (by omega)
      have ha' := ((hs.runs_iff _ _).1 hu).eq (hu₁.append (hv.insert ha))
      refine ⟨u₁ ++ sh p (turnBy (ν i) v), Or.inr ⟨(hu₁.append
        ((hv.led _).insert ha)).append ((runs_plug m i).sh_of (by omega) (by omega)), ?_⟩⟩
      have h₅ := hs.symm.red.append_right (sh p (plug ν m i))
      have h₆ := (red_around' (m := m) hv p).append_left u₁
      simp only [turnBy, sh_append, sh_sh, sh_mins, sh_maxes, Nat.add_zero,
        List.append_assoc] at h₅ h₆ ⊢
      exact h₆.trans h₅
    · obtain ⟨u₁, v, a, hu₁, hv, ha, hs⟩ := exists_split (g := p + ν i) (k := k) hu hd
        (by rwa [Nat.add_right_comm]) (by omega)
      refine ⟨u₁ ++ sh p v, Or.inl ?_⟩
      have h₅ := hs.red.append_right (sh p (plug ν m i))
      have h₆ := (Swap.block (runs_plug (ν := ν) m i) v p 0).symm.red.append_left u₁
      have h₇ := (Swap.block hv (plug ν m i) p 0).symm.red.append_left u₁
      simp only [Nat.add_zero, List.append_assoc] at h₅ h₆ h₇ ⊢
      exact h₅.trans (h₆.trans h₇)

/-- A colouring with one colour at the top extends upwards with this colour. -/
theorem Colours.append_const (hε : ε ≤ 1) {u v : List (Slice ι)} {a b : ℕ} (hv : Runs ν a v b)
    (hd : (discs u).Disjoint (discs v)) {d : ι → ℕ → C} {c : ℕ → C} (h : Colours ε ν u d c) {α : C}
    (hc : ∀ t, t + ε ≤ a → c t = α) : ∃ d' c', Colours ε ν (u ++ v) d' c' ∧
      (∀ i ∈ discs u, d' i = d i) ∧ ∀ t, t + ε ≤ b → c' t = α := by
  classical
  obtain ⟨c₀, h₀⟩ := h
  obtain ⟨y, h₁, h₂⟩ := exists_col_const hε α hv hc
  exact ⟨fun i m => if i ∈ discs v then α else d i m, y, ⟨c₀, col_append.2 ⟨c,
    h₀.congr_discs fun i hi => funext fun m => if_neg (hd hi),
    h₁.congr_discs fun i hi => funext fun m => if_pos hi⟩⟩,
    fun i hi => funext fun m => if_neg (hd hi), h₂⟩

/-- Isotopic lists of slices have the same colours. -/
theorem IsoIn.colours (hε : ε ≤ 1) {b : ℕ} {w w' : List (Slice ι)} (h : IsoIn ν 0 b w w')
    (d : ι → ℕ → C) (c : ℕ → C) : Colours ε ν w d c ↔ Colours ε ν w' d c :=
  exists_congr fun _ => h.col hε d _ _

/-- Above isotopic lists of slices the same places belong to the region of an interval, or to the
string of a marked point, of a disc. -/
theorem IsoIn.nearDisc (hε : ε ≤ 1) {b : ℕ} {w w' : List (Slice ι)} (h : IsoIn ν 0 b w w')
    {x : ℕ} {i : ι} {m : ℕ} : NearDisc ε ν w x i m ↔ NearDisc ε ν w' x i m := by
  simp only [NearDisc, h.colours hε]

/-- The interval of a disc at the top that faces upwards lies in the region above it. -/
theorem nearDisc_plug {u : List (Slice ι)} {i : ι} {m : ℕ} (hm : m ≤ ν i) (h : ℕ) :
    NearDisc 0 ν (u ++ sh h (plug ν m i)) h i (m % ν i) := by
  rintro d c ⟨c₀, h₀⟩
  obtain ⟨c₁, -, h₁⟩ := col_append.1 h₀
  obtain ⟨h₂, -, h₃⟩ := (col_plug (by omega) hm).1 h₁
  have := h₃ 0 (by omega)
  rw [show m + (ν i - 0 - 0) = m + ν i by omega, Nat.add_mod_right] at this
  rw [h₂ h le_rfl, ← this]
  rfl

/-- A disc at the top of a part of a picture can be pulled to the top of the whole picture, into
every gap of the region next to its upper interval. -/
theorem exists_pull_plug {i : ι} {m : ℕ} (hm : m ≤ ν i) {v : List (Slice ι)} :
    ∀ {u : List (Slice ι)} {a b h g : ℕ}, Runs ν 0 u (a + ν i) → Runs ν a v b → h ≤ a →
      g ≤ b → (discs (u ++ sh h (plug ν m i) ++ v)).Nodup →
      NearDisc 0 ν (u ++ sh h (plug ν m i) ++ v) g i (m % ν i) →
      ∃ u', Runs ν 0 u' (b + ν i) ∧
        IsoIn ν 0 b (u ++ sh h (plug ν m i) ++ v) (u' ++ sh g (plug ν m i)) := by
  induction v with
  | nil =>
    intro u a b h g hu hv hh hg hd hN
    cases hv
    rw [List.append_nil] at hd hN ⊢
    rw [discs_append, discs_sh, discs_plug] at hd
    refine exists_move_plug hm hu hd.of_append_left ?_ hh hg fun d c hc => ?_
    · exact fun hi => List.disjoint_of_nodup_append hd hi (List.mem_singleton_self i)
    · exact (nearDisc_plug hm h d c hc).trans (hN d c hc).symm
  | cons s v ih =>
    intro u a b h g hu hv hh hg hd hN
    have hs : s.pos + s.inp ≤ a := hv.1
    have hplug : ∀ h ≤ a, Runs ν (a + ν i) (sh h (plug ν m i)) a := fun h hh =>
      (runs_plug m i).sh_of (by omega) (by omega)
    -- the disc passes the slice `s` when this does not join the strands next to it
    have key : ∀ {u : List (Slice ι)} {h : ℕ}, Runs ν 0 u (a + ν i) → h ≤ a →
        (discs (u ++ sh h (plug ν m i) ++ s :: v)).Nodup →
        NearDisc 0 ν (u ++ sh h (plug ν m i) ++ s :: v) g i (m % ν i) →
        (s.pos + s.inp ≤ h ∨ h ≤ s.pos) → ∃ u', Runs ν 0 u' (b + ν i) ∧
          IsoIn ν 0 b (u ++ sh h (plug ν m i) ++ s :: v) (u' ++ sh g (plug ν m i)) := by
      intro u h hu hh hd hN hsh
      obtain ⟨s', h', hs', hh', hswap⟩ : ∃ s' h', Runs ν (a + ν i) [s']
          (a - s.inp + s.legs ν + ν i) ∧ h' ≤ a - s.inp + s.legs ν ∧
          Swap ν (sh h (plug ν m i) ++ [s]) ([s'] ++ sh h' (plug ν m i)) := by
        rcases hsh with hsh | hsh
        · refine ⟨s, h - s.inp + s.legs ν, ⟨by omega, ?_⟩, by omega, ?_⟩
          · show a + ν i - s.inp + s.legs ν = _
            omega
          · have := (Swap.block (runs_slice ν s) (plug ν m i) s.pos (h - s.pos - s.inp)).symm
            rwa [sh_slice, setPos_pos, show s.pos + s.inp + (h - s.pos - s.inp) = h by omega,
              show s.pos + s.legs ν + (h - s.pos - s.inp) = h - s.inp + s.legs ν by omega] at this
        · refine ⟨s.setPos (s.pos + ν i), h, ⟨?_, ?_⟩, by omega, ?_⟩
          · rw [pos_setPos, inp_setPos]
            omega
          · show a + ν i - (s.setPos _).inp + (s.setPos _).legs ν = _
            rw [inp_setPos, out_setPos]
            omega
          · have := Swap.slice (runs_plug (ν := ν) m i) s h (s.pos - h)
            rwa [show h + 0 + (s.pos - h) = s.pos by omega, setPos_pos,
              show h + ν i + (s.pos - h) = s.pos + ν i by omega] at this
      have h₁ : Swap ν (u ++ sh h (plug ν m i) ++ s :: v)
          (u ++ [s'] ++ sh h' (plug ν m i) ++ v) := by
        have := hswap.append u v
        simpa using this
      have h₂ := (h₁.red 0 b ((hu.append (hplug h hh)).append hv)).2
      obtain ⟨u', h₃, h₄⟩ := ih (hu.append hs') hv.2 hh' hg (h₁.perm_discs.nodup_iff.1 hd)
        ((h₂.nearDisc (by omega)).1 hN)
      exact ⟨u', h₃, h₂.trans h₄⟩
    by_cases hsh : s.pos + s.inp ≤ h ∨ h ≤ s.pos
    · exact key hu hh hd hN hsh
    obtain ⟨p, rfl, rfl⟩ : ∃ p, s = .max p ∧ h = p + 1 := by
      cases s with
      | min p => simp only [Slice.pos, Slice.inp] at hsh; omega
      | max p => exact ⟨p, rfl, by simp only [Slice.pos, Slice.inp] at hsh; omega⟩
      | disc p j => simp only [Slice.pos, Slice.inp] at hsh; omega
    have hU := hu.append (hplug _ hh)
    -- the region above the disc has another gap, since it goes on to the top
    obtain ⟨h', hh', hne, hnear⟩ : ∃ h' ≤ a, h' ≠ p + 1 ∧
        Near 0 ν (u ++ sh (p + 1) (plug ν m i)) (p + 1) h' := by
      by_contra! hcon
      have h₁ := colours_near (ε := 0) (ν := ν) (u ++ sh (p + 1) (plug ν m i)) (p + 1)
      have hp : p + 2 ≤ a := hs
      have h₂ := h₁.snoc_max (p := p) (propext (iff_of_false (hcon _ (by omega) (by omega))
        (hcon _ hp (by omega))))
      have hd₁ : (discs (u ++ sh (p + 1) (plug ν m i) ++ [.max p])).Disjoint (discs v) := by
        refine List.disjoint_of_nodup_append ?_
        rwa [← discs_append, List.append_assoc, List.singleton_append]
      obtain ⟨d', c', h₃, h₄, h₅⟩ := h₂.append_const (α := False) (by omega) hv.2 hd₁ fun t ht => by
        have ht' : t ≤ a - 2 := ht
        split_ifs with h
        · exact propext (iff_of_false (hcon _ (by omega) (by omega)) id)
        · exact propext (iff_of_false (hcon _ (by omega) (by omega)) id)
      have h₆ := hN d' c' (by simpa using h₃)
      rw [h₅ g hg, h₄ i (by simp [discs_append])] at h₆
      exact h₆.2 fun d c hc => nearDisc_plug hm _ d c hc
    have hdu : (discs (u ++ sh (p + 1) (plug ν m i))).Nodup := by
      rw [discs_append] at hd
      exact hd.of_append_left
    rw [discs_append, discs_sh, discs_plug] at hdu
    obtain ⟨u', h₁, h₂⟩ := exists_move_plug hm hu hdu.of_append_left
      (fun hi => List.disjoint_of_nodup_append hdu hi (List.mem_singleton_self i)) hh hh' hnear
    have h₃ := h₂.append_right hv
    obtain ⟨u'', h₄, h₅⟩ := key h₁ hh' (h₃.perm_discs.nodup_iff.1 hd)
      ((h₃.nearDisc (by omega)).1 hN) (by simp only [Slice.pos, Slice.inp]; omega)
    exact ⟨u'', h₄, h₃.trans h₅⟩

/-- A disc is pulled to the top, into every gap of the region next to one of its intervals. -/
theorem exists_pull {w : List (Slice ι)} {b g : ℕ} {i : ι} {m : ℕ} (hw : Runs ν 0 w b)
    (hd : (discs w).Nodup) (hi : i ∈ discs w) (hm : m ≤ ν i) (hg : g ≤ b)
    (h : NearDisc 0 ν w g i (m % ν i)) : ∃ u, Runs ν 0 u (b + ν i) ∧
      IsoIn ν 0 b w (u ++ sh g (plug ν m i)) := by
  obtain ⟨s, hs, hsi⟩ := List.mem_filterMap.1 hi
  obtain ⟨p, rfl⟩ : ∃ p, s = .disc p i := by
    cases s with
    | min p => simp [Slice.name?] at hsi
    | max p => simp [Slice.name?] at hsi
    | disc p j => exact ⟨p, by simpa [Slice.name?] using hsi⟩
  obtain ⟨l, v, rfl⟩ := List.append_of_mem hs
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨a, hl, hp, hv⟩ := runs_append.1 hw
  -- the disc is turned until the interval `m` faces upwards, and its strands are led down
  have h₁ : Red ν [.disc p i] (mins p r ++ mins (p + r) (ν i) ++
      sh (p + r) (plug ν m i) ++ maxes p r) := by
    refine (Red.disc ν p i).trans (Red.at (Red.turned ν (p + r) m i) (mins p r) (maxes p r) ?_ ?_)
    · have e₁ := (congrArg (mins p) ((Nat.add_comm r m).trans hr.symm)).symm.trans
        (mins_add (ι := ι) p r m)
      have e₂ := (congrArg (maxes p) ((Nat.add_comm r m).trans hr.symm)).symm.trans
        (maxes_add (ι := ι) p r m)
      rw [sh_turned, sh_turned, e₁, e₂, show p + ν i = p + r + m by omega]
      simp
    · rw [sh_plug]
      simp
  have h₂ := (Red.at h₁ l v (by simp) rfl 0 b hw).2
  have e : l ++ (mins p r ++ mins (p + r) (ν i) ++ sh (p + r) (plug ν m i) ++ maxes p r) ++
      v = l ++ mins p r ++ mins (p + r) (ν i) ++ sh (p + r) (plug ν m i) ++
      (maxes p r ++ v) := by simp
  rw [e] at h₂
  have hp' : p ≤ a := hp
  have h₃ := (hl.append (runs_mins hp' r)).append
    (runs_mins (ν := ν) (show p + r ≤ a + 2 * r by omega) (ν i))
  have h₄ : Runs ν (a + 2 * r + ν i) (maxes p r) (a + ν i) := by
    have := runs_maxes (ν := ν) (show p ≤ a + ν i by omega) r
    rwa [Nat.add_right_comm] at this
  obtain ⟨u, h₅, h₆⟩ := exists_pull_plug hm (a := a + 2 * r + ν i)
    (by rwa [show a + 2 * r + ν i + ν i = a + 2 * r + 2 * ν i by omega])
    (h₄.append hv) (by omega) hg (h₂.perm_discs.nodup_iff.1 hd) ((h₂.nearDisc (by omega)).1 h)
  exact ⟨u, h₅, h₂.trans h₆⟩

end Pull

/-! ### Lists of slices without closed strings

A list of slices has no closed string when every string ends at a disc, or above or below the list.
In terms of colourings: a colouring of the strings that vanishes at all discs, below the list and
above it vanishes everywhere. -/

section Tight

variable {ι : Type} {ν : ι → ℕ} {C : Type*} {ε a b m n p : ℕ}
  {u v w w' l l' x y : List (Slice ι)}

/-- One colour may be given to all places, also to those that do not exist. -/
theorem col_const (ε : ℕ) (ν : ι → ℕ) (α : C) (w : List (Slice ι)) :
    Col ε ν (fun _ _ => α) w (fun _ => α) fun _ => α := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    refine ⟨fun _ => α, ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩, ih⟩
    cases g with
    | min p => rfl
    | max p => rfl
    | disc p i => exact fun _ _ => rfl

/-- The strands with the colour `True` in the colours `c` below the list `w` of slices and `c'`
above it belong to strings which end at no disc of `w`. -/
abbrev Free (ν : ι → ℕ) (w : List (Slice ι)) (c c' : ℕ → Prop) : Prop :=
  Col 1 ν (fun _ _ => False) w c c'

/-- The list `w` of slices has no closed string: a colouring of its strings which is false at all
discs, below `w` and above `w` is false in every row. -/
def Tight (ν : ι → ℕ) (w : List (Slice ι)) : Prop :=
  ∀ u v, w = u ++ v → ∀ c, Free ν u (fun _ => False) c → Free ν v c (fun _ => False) → ∀ t, ¬ c t

/-- The lower part of a list without closed strings has no closed string. -/
theorem Tight.of_append_left (h : Tight ν (u ++ v)) : Tight ν u := by
  rintro u₁ u₂ rfl c h₁ h₂
  exact h u₁ (u₂ ++ v) (by simp) c h₁ (col_append.2 ⟨_, h₂, col_const _ _ _ _⟩)

/-- The parts under an arc. -/
theorem Tight.of_arc (h : Tight ν (x ++ arc y)) : Tight ν y := by
  rintro u v rfl c h₁ h₂ t ht
  refine h (x ++ Slice.min 0 :: sh 1 u) (sh 1 v) (by simp [arc]) (fun | 0 => False | t + 1 => c t)
    (col_append.2 ⟨_, col_const _ _ _ _, col_append.2 ⟨_, col_const _ _ _ [.min 0], ?_⟩⟩) ?_
    (t + 1) ht
  · refine (col_sh le_rfl).2 ⟨fun t ht => ?_, ?_⟩
    · obtain rfl : t = 0 := by omega
      rfl
    · simpa [Nat.add_comm 1] using h₁
  · refine (col_sh le_rfl).2 ⟨fun t ht => ?_, ?_⟩
    · obtain rfl : t = 0 := by omega
      rfl
    · simpa [Nat.add_comm 1] using h₂

/-- A part of a list is replaced by another one with the same colourings. -/
theorem Tight.replace (h : Tight ν (u ++ l ++ v)) (hl' : Tight ν l')
    (hl : ∀ c c', Free ν l c c' ↔ Free ν l' c c') : Tight ν (u ++ l' ++ v) := by
  intro p q hpq c h₁ h₂
  rw [List.append_assoc] at hpq
  rcases List.append_eq_append_iff.1 hpq with ⟨u₂, rfl, h₃⟩ | ⟨q₁, rfl, rfl⟩
  · rcases List.append_eq_append_iff.1 h₃ with ⟨v₁, rfl, rfl⟩ | ⟨l₂, rfl, rfl⟩
    · -- the row is above the part
      refine h (u ++ l ++ v₁) q (by simp) c ?_ h₂
      simpa only [col_append, hl, exists_and_right, exists_and_left, and_assoc,
        List.append_assoc] using h₁
    · -- the row is inside the part
      obtain ⟨c₁, h₁, h₄⟩ := col_append.1 h₁
      obtain ⟨c₂, h₅, h₂⟩ := col_append.1 h₂
      have h₆ := (hl c₁ c₂).2 (col_append.2 ⟨c, h₄, h₅⟩)
      obtain rfl : c₁ = fun _ => False := funext fun t =>
        eq_false (h u (l ++ v) (by simp) c₁ h₁ (col_append.2 ⟨c₂, h₆, h₂⟩) t)
      obtain rfl : c₂ = fun _ => False := funext fun t =>
        eq_false (h (u ++ l) v rfl c₂ (col_append.2 ⟨_, h₁, h₆⟩) h₂ t)
      exact hl' u₂ l₂ rfl c h₄ h₅
  · -- the row is below the part
    refine h p (q₁ ++ (l ++ v)) (by simp) c h₁ ?_
    simpa only [col_append, hl] using h₂

/-- The empty list has no closed string. -/
theorem tight_nil (ν : ι → ℕ) : Tight ν [] := by
  intro u v h c h₁ h₂ t
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
  rw [← (h₁ : _ = c)]
  exact not_false

/-- Two slices have no closed string if each colouring of the strands between them that is false at
the discs, below and above is false. -/
theorem tight_pair {g k : Slice ι} (h : ∀ c, Free ν [g] (fun _ => False) c →
    Free ν [k] c (fun _ => False) → ∀ t, ¬ c t) : Tight ν [g, k] := by
  intro u v huv c h₁ h₂ t
  rcases u with - | ⟨g', - | ⟨k', u⟩⟩
  · rw [← (h₁ : _ = c)]
    exact not_false
  · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 huv
    exact h c h₁ h₂ t
  · obtain rfl : v = [] := by
      have := congrArg List.length huv
      simp only [List.length_cons, List.length_append, List.length_nil] at this
      exact List.length_eq_zero_iff.1 (by omega)
    rw [(h₂ : c = _)]
    exact not_false

/-- If no slice of a list takes strands away, a colouring that is false at the discs and above the
list is false below it. -/
theorem free_eq_of_inp (hu : ∀ g ∈ u, g.inp = 0) {c : ℕ → Prop}
    (h : Free ν u c fun _ => False) : c = fun _ => False := by
  induction u generalizing c with
  | nil => exact h
  | cons g u ih =>
    obtain ⟨c₁, ⟨h₁, h₂, -⟩, h⟩ := h
    obtain rfl := ih (fun g hg => hu g (List.mem_cons_of_mem _ hg)) h
    funext t
    rcases Nat.lt_or_ge t g.pos with ht | ht
    · exact (h₁ t ht).symm
    · have := h₂ t ht
      rw [hu g List.mem_cons_self] at this
      exact this.symm

/-- If no slice of a list adds strands, a colouring that is false at the discs and below the list is
false above it. -/
theorem free_eq_of_out (hv : ∀ g ∈ v, g.legs ν = 0) {c : ℕ → Prop}
    (h : Free ν v (fun _ => False) c) : c = fun _ => False := by
  induction v with
  | nil => exact h.symm
  | cons g v ih =>
    obtain ⟨c₁, ⟨h₁, h₂, -⟩, h⟩ := h
    obtain rfl : c₁ = fun _ => False := funext fun t => by
      rcases Nat.lt_or_ge t g.pos with ht | ht
      · exact h₁ t ht
      · have := h₂ t ht
        rwa [hv g List.mem_cons_self] at this
    exact ih (fun g hg => hv g (List.mem_cons_of_mem _ hg)) h

/-- First strands are only created, then strands are only joined. -/
theorem tight_append (hu : ∀ g ∈ u, g.inp = 0) (hv : ∀ g ∈ v, g.legs ν = 0)
    (h : ∀ c, Free ν u (fun _ => False) c → Free ν v c (fun _ => False) → ∀ t, ¬ c t) :
    Tight ν (u ++ v) := by
  intro p q hpq c h₁ h₂ t
  rcases List.append_eq_append_iff.1 hpq with ⟨p', rfl, rfl⟩ | ⟨q', rfl, rfl⟩
  · obtain ⟨c₁, h₁, h₃⟩ := col_append.1 h₁
    obtain rfl : c₁ = fun _ => False := funext fun t =>
      eq_false (h c₁ h₁ (col_append.2 ⟨c, h₃, h₂⟩) t)
    rw [free_eq_of_out (fun g hg => hv g (List.mem_append_left _ hg)) h₃]
    exact not_false
  · obtain ⟨c₁, h₂, h₃⟩ := col_append.1 h₂
    obtain rfl : c₁ = fun _ => False := funext fun t =>
      eq_false (h c₁ (col_append.2 ⟨c, h₁, h₂⟩) h₃ t)
    rw [free_eq_of_inp (fun g hg => hu g (List.mem_append_right _ hg)) h₂]
    exact not_false

/-- A single slice has no closed string. -/
theorem tight_singleton (ν : ι → ℕ) (g : Slice ι) : Tight ν [g] := by
  have h : Tight ν ([g] ++ []) := by
    rcases Nat.eq_zero_or_pos g.inp with h | h
    · exact tight_append (by simpa using h) (by simp) fun c _ h t => by
        rw [(h : c = _)]
        exact not_false
    · refine tight_append (u := []) (v := [g]) (by simp) ?_ fun c h _ t => by
        rw [← (h : _ = c)]
        exact not_false
      cases g with
      | min p => exact absurd h (by simp [Slice.inp])
      | max p => simp [Slice.legs]
      | disc p i => exact absurd h (by simp [Slice.inp])
  simpa using h

/-- A zigzag has no closed string. -/
theorem tight_zigzag (h : Zigzag l) : Tight ν l := by
  obtain ⟨p, rfl | rfl⟩ := h <;> refine tight_pair fun c h₁ h₂ t ht => ?_ <;>
  obtain ⟨h₁, h₃, h₄⟩ := col_singleton.1 h₁ <;> obtain ⟨h₂, h₅, h₆⟩ := col_singleton.1 h₂ <;>
  simp only [Slice.pos, Slice.inp, Slice.legs, inner, Nat.add_zero] at h₁ h₂ h₃ h₄ h₅ h₆
  · by_cases h : t ≤ p
    · rwa [← h₂ t (by omega)] at ht
    · obtain rfl | ⟨s, rfl⟩ : t = p + 1 ∨ ∃ s, t = p + s + 2 := by
        by_cases h' : t = p + 1
        · exact Or.inl h'
        · exact Or.inr ⟨t - p - 2, by omega⟩
      · rwa [← h₄, ← h₂ p (by omega)] at ht
      · rwa [h₃ _ (by omega)] at ht
  · by_cases h : t ≤ p
    · rwa [h₁ t (by omega)] at ht
    · obtain rfl | ⟨s, rfl⟩ : t = p + 1 ∨ ∃ s, t = p + s + 2 := by
        by_cases h' : t = p + 1
        · exact Or.inl h'
        · exact Or.inr ⟨t - p - 2, by omega⟩
      · rwa [h₄, show p + 1 + (2 - 1) = p + 2 by omega, ← h₅ p le_rfl] at ht
      · rwa [← h₅ _ (by omega)] at ht

/-- Two slices that lie side by side have no closed string, whichever of them is the lower one. -/
theorem tight_exchange (h : Exchange ν l l') : Tight ν l ∧ Tight ν l' := by
  obtain ⟨g, k, δ, rfl, rfl⟩ := h
  constructor <;> refine tight_pair fun c h₁ h₂ t ht => ?_ <;>
  obtain ⟨h₁, h₃, -⟩ := col_singleton.1 h₁ <;> obtain ⟨h₂, h₅, -⟩ := col_singleton.1 h₂ <;>
  simp only [pos_setPos, inp_setPos, out_setPos] at h₁ h₂ h₃ h₅
  · rcases Nat.lt_or_ge t (g.pos + g.legs ν) with h | h
    · rwa [← h₂ t (by omega)] at ht
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
      rwa [Nat.add_right_comm, h₃ _ (by omega)] at ht
  · rcases Nat.lt_or_ge t (g.pos + g.inp) with h | h
    · rwa [h₁ t (by omega)] at ht
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
      rwa [Nat.add_right_comm, ← h₅ _ (by omega)] at ht

/-- A turned disc has no closed string. -/
theorem tight_turned {i : ι} (hm : m ≤ ν i) (p : ℕ) : Tight ν (sh p (turned m i)) := by
  have h₁ : ∀ g ∈ mins p m ++ [Slice.disc (p + m) i], g.inp = 0 := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hg
      rfl
    · obtain rfl := List.mem_singleton.1 hg
      rfl
  have h₂ : ∀ g ∈ (maxes p m : List (Slice ι)), g.legs ν = 0 := by
    intro g hg
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hg
    rfl
  rw [sh_turned, List.append_cons]
  refine tight_append h₁ h₂ fun c h₃ h₄ t ht => ?_
  obtain ⟨c₁, h₃, h₅⟩ := col_append.1 h₃
  obtain ⟨h₅, h₆, h₇⟩ := col_singleton.1 h₅
  obtain ⟨g₁, g₂, g₃⟩ := (col_mins le_rfl).1 h₃
  obtain ⟨k₁, k₂, k₃⟩ := (col_mins le_rfl).1 (col_maxes.1 h₄)
  simp only [Slice.pos, Slice.inp, Slice.legs, inner, Nat.add_zero] at h₅ h₆ h₇
  rcases Nat.lt_or_ge t p with h | h
  · rwa [k₁ t h] at ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  by_cases h' : k + 1 ≤ m
  · rwa [k₃ k (by omega), show p + (2 * m - 1 - k) = p + m + (m - 1 - k) by omega,
      h₇ _ (by omega)] at ht
  by_cases h'' : k + 1 ≤ 2 * m
  · rwa [show p + k = p + m + (k - m) by omega, h₇ _ (by omega)] at ht
  · rwa [show p + k = p + (k - 2 * m) + 2 * m by omega, k₂ _ (by omega)] at ht

/-- Isotopies do not create closed strings. -/
theorem IsoIn.tight_iff (h : IsoIn ν a b w w') : Tight ν w ↔ Tight ν w' := by
  induction h with
  | rel w w' h =>
    obtain ⟨-, -, u, v, l, l', rfl, rfl, h⟩ := h
    have hl : ∀ c c', Free ν l c c' ↔ Free ν l' c c' := fun c c' => by
      rcases h with ⟨h, rfl⟩ | h | h
      · exact col_zigzag le_rfl h
      · exact col_exchange le_rfl h
      · exact col_turn le_rfl h
    have ht : Tight ν l ∧ Tight ν l' := by
      rcases h with ⟨h, rfl⟩ | h | h
      · exact ⟨tight_zigzag h, tight_nil ν⟩
      · exact tight_exchange h
      · obtain ⟨p, i, rfl, rfl⟩ := h
        exact ⟨tight_singleton ν _, sh_turned p (ν i) i ▸ tight_turned le_rfl p⟩
    exact ⟨fun h => h.replace ht.2 hl, fun h => h.replace ht.1 fun c c' => (hl c c').symm⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- An arc whose two ends are joined is a closed string. -/
theorem not_tight_loop (hy : Runs ν 0 y 0) (x : List (Slice ι)) :
    ¬ Tight ν (x ++ arc y ++ [Slice.max 0]) := by
  intro h
  obtain ⟨c, h₁, -⟩ := exists_col_const (ν := ν) (ε := 1) (x := fun t => t = 0) le_rfl False hy
    fun t ht => absurd ht (by omega)
  obtain rfl : c = fun t => t = 0 := funext fun t => by simpa using h₁.right hy t
  refine h (x ++ arc y) [.max 0] rfl (fun t => t ≤ 1) ?_ ?_ 0 (Nat.zero_le 1)
  · refine col_append.2 ⟨_, col_const _ _ _ _, fun t => t ≤ 1, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun t ht => absurd ht (by simp [Slice.pos])
    · exact fun t _ => eq_false (by simp [Slice.legs])
    · simp [inner, Slice.pos]
    · refine (col_sh le_rfl).2 ⟨fun _ _ => rfl, ?_⟩
      have e : (fun k => 1 + k ≤ 1) = fun t => t = 0 := funext fun k => propext (by omega)
      rwa [e]
  · refine col_singleton.2 ⟨?_, ?_, ?_⟩
    · exact fun t ht => absurd ht (by simp [Slice.pos])
    · exact fun t _ => (eq_false (by simp [Slice.inp])).symm
    · simp [inner, Slice.pos]

/-- The strands between gaps of different colours, when every disc has only one colour. -/
theorem Col.border {d : ι → ℕ → C} (hd : ∀ i ∈ discs w, ∀ m m', d i m = d i m') {c c' : ℕ → C}
    (h : Col 0 ν d w c c') : Free ν w (fun t => c t ≠ c (t + 1)) fun t => c' t ≠ c' (t + 1) := by
  induction w generalizing c with
  | nil => cases (h : c = c'); rfl
  | cons g w ih =>
    obtain ⟨c₁, ⟨h₁, h₂, h₃⟩, h⟩ := h
    rw [discs_cons] at hd
    refine ⟨_, ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩, ih (fun i hi => hd i (by simp [hi])) h⟩
    · rw [h₁ t (by omega), h₁ (t + 1) ht]
    · rw [h₂ t ht, Nat.add_right_comm, h₂ (t + 1) (by omega), Nat.add_right_comm]
    · cases g with
      | min p =>
        have h₃ : c₁ (p + 0) = c₁ (p + 2) := h₃
        show (c₁ (p + 0) ≠ c₁ (p + 0 + 1)) = (c₁ (p + 1) ≠ c₁ (p + 1 + 1))
        rw [h₃, ne_comm]
      | max p =>
        have h₃ : c (p + 0) = c (p + 2) := h₃
        show (c (p + 0) ≠ c (p + 0 + 1)) = (c (p + 1) ≠ c (p + 1 + 1))
        rw [h₃, ne_comm]
      | disc p i =>
        intro k hk
        have h₄ := h₃ k (by omega)
        have h₅ := h₃ (k + 1) hk
        refine eq_false (not_not.2 ?_)
        rw [Nat.add_assoc]
        exact h₄.trans ((hd i (by simp [Slice.name?]) _ _).trans h₅.symm)

/-- When there is no closed string and the regions are coloured so that every disc has only one
colour, all discs have the colour of the gaps at the top. -/
theorem Tight.eq_of_colours (ht : Tight ν w) (hw : Runs ν 0 w b) {d : ι → ℕ → C} {c : ℕ → C}
    (h : Colours 0 ν w d c) (hd : ∀ i ∈ discs w, ∀ m m', d i m = d i m') {α : C}
    (hc : ∀ t ≤ b, c t = α) {i : ι} (hi : i ∈ discs w) : d i 0 = α := by
  obtain ⟨c₀, h₀⟩ := h.congr_right (c' := fun _ => α) (Nat.zero_le 1) hw fun t ht => (hc t ht).symm
  obtain ⟨g, hg, hgi⟩ := List.mem_filterMap.1 hi
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hg
  obtain ⟨c₁, h₁, c₂, h₂, h₃⟩ := col_append.1 h₀
  obtain ⟨a, -, -, hv⟩ := hw.of_append
  have e₀ : ∀ t, c₀ t = α := fun t => by simpa using (h₀.right hw t).symm
  rw [discs_append, discs_cons] at hd
  have hd' : ∀ j ∈ discs (u ++ [g]), ∀ m m', d j m = d j m' := fun j hj => hd j <| by
    rw [discs_append, discs_cons] at hj
    exact (List.mem_append.1 hj).elim (List.mem_append_left _) fun hj =>
      List.mem_append_right _ (List.mem_append_left _ (by simpa [discs] using hj))
  have k₁ := Col.border hd' (col_append.2 ⟨c₁, h₁, col_singleton.2 h₂⟩)
  have k₂ := h₃.border fun j hj => hd j (by simp [hj])
  simp only [e₀, ne_eq, not_true_eq_false] at k₁ k₂
  have k₃ := ht (u ++ [g]) v (by simp) _ k₁ k₂
  have k₄ : ∀ s t, c₂ (s + t) = c₂ t := fun s t => by
    induction s with
    | zero => rw [Nat.zero_add]
    | succ s ih => rw [← ih, Nat.add_right_comm]; exact (not_not.1 (k₃ (s + t))).symm
  cases g with
  | min p => exact absurd hgi nofun
  | max p => exact absurd hgi nofun
  | disc p j =>
    obtain rfl : j = i := Option.some.inj hgi
    have h₄ : c₂ (p + 0) = d j (0 % ν j) := h₂.2.2 0 (Nat.zero_le _)
    rw [Nat.zero_mod] at h₄
    rw [← h₄, ← k₄ (a - 0 + ν j)]
    exact (h₃.right hv _).symm

end Tight

end PlanarSlices
