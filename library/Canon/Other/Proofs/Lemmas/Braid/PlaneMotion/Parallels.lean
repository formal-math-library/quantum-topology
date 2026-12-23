import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LayerTracks

/-!
# Parallels of tracks

Each of some slots is sent to a slot of tracks, and follows its track in a new horizontal
coordinate, a little shifted. As long as two tracks near one another horizontally differ in the
other coordinate these are tracks, and neither the shifts, the coordinate nor the tracks inside
their homotopy class matter up to homotopy.

## Main definitions

* `Canon.PlaneMotion.movedTracks`, `Canon.PlaneMotion.parallelTracks`: the parallels;
* `Canon.PlaneMotion.IsApart`: tracks that are near in `re` differ in `im`;
* `Canon.PlaneMotion.renumber`: an increasing coordinate that puts given points at `1, …, M`.

## Main results

* `Canon.PlaneMotion.homotopic_movedTracks`: moving coordinates;
* `Canon.PlaneMotion.homotopic_parallelTracks`: the shifts and the coordinate do not matter;
* `Canon.PlaneMotion.Homotopic.movedTracks`: nor do the tracks.
-/

noncomputable section

open Set
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.PlaneMotion

variable {n M : ℕ} {π : Fin M → Fin n} {γ δ : ℂ → ℝ → ℂ} {η : ℝ}

open Classical in
/-- The slot `m` follows the track of the slot `π m`, the horizontal coordinate changed by
`Φ m z` at the time `z`. -/
def movedTracks (π : Fin M → Fin n) (Φ : Fin M → ℝ → ℝ → ℝ) (γ : ℂ → ℝ → ℂ) (q : ℂ) (z : ℝ) : ℂ :=
  if h : ∃ m : Fin M, slotPoint m = q then
    ⟨Φ h.choose z (γ (slotPoint (π h.choose)) z).re, (γ (slotPoint (π h.choose)) z).im⟩
  else q

theorem movedTracks_slot (Φ : Fin M → ℝ → ℝ → ℝ) (m : Fin M) (z : ℝ) :
    movedTracks π Φ γ (slotPoint m) z =
      ⟨Φ m z (γ (slotPoint (π m)) z).re, (γ (slotPoint (π m)) z).im⟩ := by
  classical
  have h : ∃ m' : Fin M, slotPoint m' = slotPoint m := ⟨m, rfl⟩
  rw [movedTracks, dif_pos h, Fin.ext (slotPoint_injective h.choose_spec)]

/-- The slot `m` follows the track of `π m` shifted by `o m`, in the coordinate `F`. -/
def parallelTracks (π : Fin M → Fin n) (o : Fin M → ℝ) (F : ℝ → ℝ) (γ : ℂ → ℝ → ℂ) :
    ℂ → ℝ → ℂ :=
  movedTracks π (fun m _ x => F (x + o m)) γ

/-- Two tracks of slots nearer than `η` in `re` differ in `im`. -/
def IsApart (n : ℕ) (γ : ℂ → ℝ → ℂ) (η : ℝ) : Prop :=
  ∀ a b : Fin n, a ≠ b → ∀ z, |(γ (slotPoint a) z).re - (γ (slotPoint b) z).re| < η →
    (γ (slotPoint a) z).im ≠ (γ (slotPoint b) z).im

theorem IsApart.mono (h : IsApart n γ η) {η' : ℝ} (hη : η' ≤ η) : IsApart n γ η' :=
  fun a b hab z hz => h a b hab z (hz.trans_le hη)

/-- At a time `z` the coordinates `Φ m z` put the slots in place outside `(0, 1)`, stay in the
rectangle and make two slots meet only where two tracks are `η`-near. -/
structure IsMovement (π : Fin M → Fin n) (η : ℝ) (Φ : Fin M → ℝ → ℝ → ℝ) : Prop where
  ends : ∀ m, ∀ z ∉ Ioo (0 : ℝ) 1, Φ m z ((π m : ℝ) + 1) = (m : ℝ) + 1
  mem : ∀ m z, ∀ x ∈ Icc (0 : ℝ) (n + 1), Φ m z x ∈ Icc (0 : ℝ) (M + 1)
  near : ∀ m m', m ≠ m' → ∀ z, ∀ x ∈ Icc (0 : ℝ) (n + 1), ∀ x' ∈ Icc (0 : ℝ) (n + 1),
    (π m = π m' → x = x') → Φ m z x = Φ m' z x' → π m ≠ π m' ∧ |x - x'| < η

/-- Tracks moved by a movement are tracks. -/
theorem IsMovement.isTracks {Φ : Fin M → ℝ → ℝ → ℝ} (hΦ : IsMovement π η Φ)
    (hsm : ∀ m, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ m q.1 q.2)
    (hγ : IsTracks (rect n) (slots n) γ) (ha : IsApart n γ η) :
    IsTracks (rect M) (slots M) (movedTracks π Φ γ) where
  contDiff := by
    rintro _ ⟨m, rfl⟩
    rw [funext (movedTracks_slot Φ m)]
    have h := hγ.contDiff _ ⟨π m, rfl⟩
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      (((hsm m).comp (contDiff_id.prodMk (Complex.reCLM.contDiff.comp h))).prodMk
        (Complex.imCLM.contDiff.comp h))
  ends := by
    rintro _ ⟨m, rfl⟩ z hz
    rw [movedTracks_slot, hγ.ends _ ⟨π m, rfl⟩ z hz,
      show (slotPoint (π m)).re = (π m : ℝ) + 1 from rfl, hΦ.ends m z hz]
    rfl
  mem := by
    rintro _ ⟨m, rfl⟩ z
    rw [movedTracks_slot]
    obtain ⟨h₁, h₂⟩ := hγ.mem _ ⟨π m, rfl⟩ z
    exact ⟨hΦ.mem m z _ h₁, h₂⟩
  injective := by
    rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ z h
    rw [movedTracks_slot, movedTracks_slot, Complex.mk.injEq] at h
    by_contra hne
    obtain ⟨hπ, hd⟩ := hΦ.near m m' (fun e => hne (e ▸ rfl)) z _
      (hγ.mem _ ⟨π m, rfl⟩ z).1 _ (hγ.mem _ ⟨π m', rfl⟩ z).1 (fun e => e ▸ rfl) h.1
    exact ha _ _ hπ z hd h.2

/-- **Moving coordinates.** A smooth family of movements gives homotopic tracks. -/
theorem homotopic_movedTracks (hγ : IsTracks (rect n) (slots n) γ) (ha : IsApart n γ η)
    {Φ : ℝ → Fin M → ℝ → ℝ → ℝ}
    (hsm : ∀ m, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 m q.2.1 q.2.2)
    (hΦ : ∀ s ∈ Icc (0 : ℝ) 1, IsMovement π η (Φ s)) :
    Homotopic (rect M) (slots M) (movedTracks π (Φ 0) γ) (movedTracks π (Φ 1) γ) := by
  refine .single (IsHomotopyStep.of_family (Γ := fun s => movedTracks π (Φ s) γ) ?_
    (fun s hs => (hΦ s hs).isTracks
      (fun m => (hsm m).comp (contDiff_const.prodMk contDiff_id)) hγ ha)
    (fun _ _ => rfl) fun _ _ => rfl)
  rintro _ ⟨m, rfl⟩
  simp only [movedTracks_slot]
  have h := (hγ.contDiff _ ⟨π m, rfl⟩).comp (contDiff_snd (E := ℝ) (F := ℝ))
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((hsm m).comp (contDiff_fst.prodMk (contDiff_snd.prodMk
      (Complex.reCLM.contDiff.comp h)))).prodMk (Complex.imCLM.contDiff.comp h))

/-- A family of tracks is uniformly apart. -/
private theorem exists_isApart_family {Γ : ℝ → ℂ → ℝ → ℂ}
    (hsm : ∀ q ∈ slots n, ContDiff ℝ ∞ fun x : ℝ × ℝ => Γ x.1 q x.2)
    (hΓ : ∀ s, IsTracks (rect n) (slots n) (Γ s)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, IsApart n (Γ s) η := by
  have hc : ∀ a : Fin n, Continuous fun x : ℝ × ℝ => Γ x.1 (slotPoint a) x.2 :=
    fun a => (hsm _ ⟨a, rfl⟩).continuous
  have key : ∀ ab : Fin n × Fin n, ∃ η > (0 : ℝ), ab.1 ≠ ab.2 →
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        η ≤ ‖Γ x.1 (slotPoint ab.1) x.2 - Γ x.1 (slotPoint ab.2) x.2‖ := by
    intro ab
    by_cases hab : ab.1 = ab.2
    · exact ⟨1, one_pos, fun h => absurd hab h⟩
    obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      (nonempty_Icc.2 zero_le_one |>.prod (nonempty_Icc.2 zero_le_one))
      (((hc ab.1).sub (hc ab.2)).norm.continuousOn)
    refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun e => hab (Fin.ext (slotPoint_injective
      ((hΓ x₀.1).injective _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ x₀.2 e)))), fun _ x hx => hmin hx⟩
  choose η hη hle using key
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > (0 : ℝ), ∀ ab, ε ≤ η ab := by
    rcases isEmpty_or_nonempty (Fin n × Fin n) with h | h
    · exact ⟨1, one_pos, fun ab => isEmptyElim ab⟩
    · obtain ⟨ab, -, hab⟩ := Finset.univ.exists_min_image η Finset.univ_nonempty
      exact ⟨η ab, hη ab, fun c => hab c (Finset.mem_univ c)⟩
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun s hs a b hab z hz him => ?_⟩
  by_cases hz' : z ∈ Icc (0 : ℝ) 1
  · have h := (hεle (a, b)).trans (hle (a, b) hab (s, z) ⟨hs, hz'⟩)
    simp only at h
    have hnorm : ‖Γ s (slotPoint a) z - Γ s (slotPoint b) z‖ =
        |(Γ s (slotPoint a) z).re - (Γ s (slotPoint b) z).re| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      congr 1
      exact Complex.ext (by simp) (by simp [him])
    linarith [min_le_left ε 1]
  · have hz'' : z ∉ Ioo (0 : ℝ) 1 := fun h => hz' (Ioo_subset_Icc_self h)
    rw [(hΓ s).ends _ ⟨a, rfl⟩ z hz'', (hΓ s).ends _ ⟨b, rfl⟩ z hz''] at hz
    simp only [slotPoint, add_sub_add_right_eq_sub] at hz
    have : (1 : ℤ) ≤ |((a : ℕ) : ℤ) - (b : ℕ)| := Int.one_le_abs (sub_ne_zero.2 (by
      exact_mod_cast fun e => hab (Fin.ext e)))
    have : (1 : ℝ) ≤ |((a : ℕ) : ℝ) - (b : ℕ)| := by exact_mod_cast this
    linarith [min_le_right ε 1]

/-- **Homotopic tracks have homotopic parallels** for small shifts. -/
theorem Homotopic.movedTracks (h : Homotopic (rect n) (slots n) γ δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ IsApart n γ η ∧ IsApart n δ η ∧
      ∀ {M : ℕ} {π : Fin M → Fin n} {Φ : Fin M → ℝ → ℝ → ℝ}, IsMovement π η Φ →
        (∀ m, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ m q.1 q.2) →
        Homotopic (rect M) (slots M) (PlaneMotion.movedTracks π Φ γ)
          (PlaneMotion.movedTracks π Φ δ) := by
  have step : ∀ {γ δ}, IsHomotopyStep (rect n) (slots n) γ δ →
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ IsApart n γ η ∧ IsApart n δ η ∧
        ∀ {M : ℕ} {π : Fin M → Fin n} {Φ : Fin M → ℝ → ℝ → ℝ}, IsMovement π η Φ →
          (∀ m, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ m q.1 q.2) →
          Homotopic (rect M) (slots M) (PlaneMotion.movedTracks π Φ γ)
            (PlaneMotion.movedTracks π Φ δ) := by
    rintro γ δ ⟨Γ, hsm, hΓ, h₀, h₁⟩
    obtain ⟨η, hη, hη₁, ha⟩ := exists_isApart_family hsm hΓ
    refine ⟨η, hη, hη₁, fun a b hab z => ?_, fun a b hab z => ?_, fun {M π Φ} hΦ hΦs => ?_⟩
    · rw [← h₀ _ ⟨a, rfl⟩, ← h₀ _ ⟨b, rfl⟩]
      exact ha 0 ⟨le_rfl, zero_le_one⟩ a b hab z
    · rw [← h₁ _ ⟨a, rfl⟩, ← h₁ _ ⟨b, rfl⟩]
      exact ha 1 ⟨zero_le_one, le_rfl⟩ a b hab z
    refine .single (IsHomotopyStep.of_family (Γ := fun s => PlaneMotion.movedTracks π Φ (Γ s)) ?_
      (fun s hs => hΦ.isTracks hΦs (hΓ s) (ha s hs)) ?_ ?_)
    · rintro _ ⟨m, rfl⟩
      simp only [movedTracks_slot]
      have h := hsm _ ⟨π m, rfl⟩
      exact Complex.equivRealProdCLM.symm.contDiff.comp
        (((hΦs m).comp (contDiff_snd.prodMk (Complex.reCLM.contDiff.comp h))).prodMk
          (Complex.imCLM.contDiff.comp h))
    · rintro _ ⟨m, rfl⟩
      funext z
      rw [movedTracks_slot, movedTracks_slot, h₀ _ ⟨π m, rfl⟩]
    · rintro _ ⟨m, rfl⟩
      funext z
      rw [movedTracks_slot, movedTracks_slot, h₁ _ ⟨π m, rfl⟩]
  induction h with
  | single h => exact step h
  | @tail δ ε _ h ih =>
    obtain ⟨η, hη, hη₁, hγ, -, ih⟩ := ih
    obtain ⟨η', hη', -, -, hε, ih'⟩ := step h
    refine ⟨min η η', lt_min hη hη', (min_le_left _ _).trans hη₁, hγ.mono (min_le_left _ _),
      hε.mono (min_le_right _ _), fun {M π Φ} hΦ hΦs => (ih ⟨hΦ.ends, hΦ.mem,
        fun m m' hne z x hx x' hx' e e' => ?_⟩ hΦs).trans (ih' ⟨hΦ.ends, hΦ.mem,
        fun m m' hne z x hx x' hx' e e' => ?_⟩ hΦs)⟩
    all_goals obtain ⟨a, b⟩ := hΦ.near m m' hne z x hx x' hx' e e'
    exacts [⟨a, b.trans_le (min_le_left _ _)⟩, ⟨a, b.trans_le (min_le_right _ _)⟩]

/-! ### Increasing coordinates -/

/-- The points `a` between `0` and `L`. -/
def knots (a : Fin M → ℝ) (L : ℝ) : Fin (M + 2) → ℝ := Fin.cons 0 (Fin.snoc a L)

/-- A coordinate on `[0, L]` that increases from `0` to `M + 1` and takes `a m` to `m + 1`. -/
def renumber (a : Fin M → ℝ) (L x : ℝ) : ℝ :=
  ∑ i : Fin (M + 1),
    smoothTransition ((x - knots a L i.castSucc) / (knots a L i.succ - knots a L i.castSucc))

/-- The points are increasing and lie strictly between `0` and `L`. -/
structure IsKnots (a : Fin M → ℝ) (L : ℝ) : Prop where
  pos : 0 < L
  strictMono : StrictMono a
  mem : ∀ m, a m ∈ Ioo (0 : ℝ) L

namespace IsKnots

variable {a : Fin M → ℝ} {L : ℝ}

theorem strictMono_knots (h : IsKnots a L) : StrictMono (knots a L) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  induction i using Fin.cases with
  | zero =>
    rcases M with _ | M
    · simpa [knots, Fin.snoc] using h.pos
    · simp only [knots, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
      rw [show (0 : Fin (M + 2)) = (0 : Fin (M + 1)).castSucc from rfl, Fin.snoc_castSucc]
      exact (h.mem 0).1
  | succ i =>
    simp only [knots, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
    rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨j, hj⟩ | hl
    · rw [hj, Fin.snoc_castSucc]
      exact h.strictMono (Fin.castSucc_lt_castSucc_iff.1 (hj ▸ Fin.castSucc_lt_succ))
    · rw [hl, Fin.snoc_last]
      exact (h.mem i).2

theorem knots_sub_pos (h : IsKnots a L) (i : Fin (M + 1)) :
    0 < knots a L i.succ - knots a L i.castSucc :=
  sub_pos.2 (h.strictMono_knots Fin.castSucc_lt_succ)

theorem strictMonoOn (h : IsKnots a L) : StrictMonoOn (renumber a L) (Icc 0 L) := by
  intro x hx y hy hxy
  refine Finset.sum_lt_sum (fun i _ => smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (h.knots_sub_pos i).le)) ?_
  obtain ⟨i, hi, hi'⟩ : ∃ i : Fin (M + 1), knots a L i.castSucc < y ∧ x < knots a L i.succ := by
    by_contra hcon
    push Not at hcon
    have key : ∀ j : Fin (M + 2), knots a L j < y ∧ knots a L j ≤ x ∨ j = 0 := by
      intro j
      induction j using Fin.induction with
      | zero => exact .inr rfl
      | succ i ih =>
        have h₀ : knots a L i.castSucc < y := by
          rcases ih with ih | ih
          · exact ih.1
          · rw [ih]; exact hx.1.trans_lt hxy
        exact .inl ⟨(hcon i h₀).trans_lt hxy, hcon i h₀⟩
    rcases key (Fin.last (M + 1)) with e | e
    · have hL : knots a L (Fin.last (M + 1)) = L := by
        rw [knots, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
      linarith [hy.2, e.1]
    · simp [Fin.ext_iff] at e
  refine ⟨i, Finset.mem_univ _, ?_⟩
  have hd := h.knots_sub_pos i
  set u := (x - knots a L i.castSucc) / (knots a L i.succ - knots a L i.castSucc)
  set v := (y - knots a L i.castSucc) / (knots a L i.succ - knots a L i.castSucc)
  have hu : u < 1 := (div_lt_one hd).2 (by linarith)
  have hv : 0 < v := div_pos (by linarith) hd
  have huv : u < v := div_lt_div_of_pos_right (by linarith) hd
  calc smoothTransition u = smoothTransition (max u 0) := by
        rcases le_total u 0 with e | e
        · rw [max_eq_right e, smoothTransition.zero_of_nonpos e, smoothTransition.zero]
        · rw [max_eq_left e]
    _ < smoothTransition (min v 1) := smoothTransition_strictMonoOn
        ⟨le_max_right _ _, max_le hu.le zero_le_one⟩ ⟨le_min hv.le zero_le_one, min_le_right _ _⟩
        (max_lt (lt_min huv hu) (lt_min hv one_pos))
    _ = smoothTransition v := by
        rcases le_total v 1 with e | e
        · rw [min_eq_left e]
        · rw [min_eq_right e, smoothTransition.one_of_one_le e, smoothTransition.one]

theorem renumber_knots (h : IsKnots a L) (j : Fin (M + 2)) :
    renumber a L (knots a L j) = (j : ℝ) := by
  have key : ∀ i : Fin (M + 1), smoothTransition ((knots a L j - knots a L i.castSucc) /
      (knots a L i.succ - knots a L i.castSucc)) = if (i : ℕ) < j then 1 else 0 := fun i => by
    split_ifs with hij
    · refine smoothTransition.one_of_one_le ((one_le_div (h.knots_sub_pos i)).2 ?_)
      linarith [h.strictMono_knots.monotone (show i.succ ≤ j from Nat.succ_le_of_lt hij)]
    · refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_
        (h.knots_sub_pos i).le)
      linarith [h.strictMono_knots.monotone (show j ≤ i.castSucc from Nat.le_of_not_lt hij)]
  rw [renumber, Finset.sum_congr rfl fun i _ => key i, Finset.sum_boole]
  congr 1
  rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ j.isLt)]

theorem renumber_apply (h : IsKnots a L) (m : Fin M) : renumber a L (a m) = (m : ℝ) + 1 := by
  have e : knots a L m.castSucc.succ = a m := by simp [knots]
  rw [← e, h.renumber_knots]
  simp

end IsKnots

/-- It stays between `0` and `M + 1`. -/
theorem mapsTo_renumber (a : Fin M → ℝ) (L : ℝ) :
    MapsTo (renumber a L) (Icc 0 L) (Icc 0 (M + 1)) := by
  intro x _
  refine ⟨Finset.sum_nonneg fun i _ => smoothTransition.nonneg _, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => smoothTransition.le_one _).trans ?_
  simp

/-- The coordinate depends smoothly on its points. -/
theorem contDiff_renumber {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → Fin M → ℝ} {L : E → ℝ} {f : E → ℝ} (ha : ∀ m, ContDiff ℝ ∞ fun e => a e m)
    (hL : ContDiff ℝ ∞ L) (hf : ContDiff ℝ ∞ f) (hk : ∀ e, IsKnots (a e) (L e)) :
    ContDiff ℝ ∞ fun e => renumber (a e) (L e) (f e) := by
  have hknot : ∀ j : Fin (M + 2), ContDiff ℝ ∞ fun e => knots (a e) (L e) j := by
    intro j
    induction j using Fin.cases with
    | zero => simpa [knots] using contDiff_const
    | succ j =>
      induction j using Fin.lastCases with
      | last => simpa [knots] using hL
      | cast j => simpa [knots] using ha j
  exact ContDiff.sum fun i _ => smoothTransition.contDiff.comp ((hf.sub (hknot _)).div
    ((hknot _).sub (hknot _)) fun e => ((hk e).knots_sub_pos i).ne')

/-! ### Shifts -/

/-- Shifts less than `η`, increasing on each fibre, with a coordinate for them. -/
structure IsParallel (π : Fin M → Fin n) (η : ℝ) (o : Fin M → ℝ) (F : ℝ → ℝ) : Prop where
  mem : ∀ m, o m ∈ Ico 0 η
  lt : ∀ m m', m < m' → π m = π m' → o m < o m'
  contDiff : ContDiff ℝ ∞ F
  strictMonoOn : StrictMonoOn F (Icc 0 (n + 1 + η))
  mapsTo : MapsTo F (Icc 0 (n + 1 + η)) (Icc 0 (M + 1))
  apply : ∀ m, F ((π m : ℝ) + 1 + o m) = (m : ℝ) + 1

theorem IsParallel.add_mem {o : Fin M → ℝ} {F : ℝ → ℝ} (h : IsParallel π η o F) (m : Fin M)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (n + 1)) : x + o m ∈ Icc (0 : ℝ) (n + 1 + η) :=
  ⟨add_nonneg hx.1 (h.mem m).1, add_le_add hx.2 (h.mem m).2.le⟩

/-- Increasing coordinates on the shifted points move the slots. -/
theorem isMovement_coordinates {o : Fin M → ℝ} (ho : ∀ m, o m ∈ Ico 0 η)
    (hlt : ∀ m m', m < m' → π m = π m' → o m < o m') {G : ℝ → ℝ → ℝ}
    (hG : ∀ z, StrictMonoOn (G z) (Icc 0 (n + 1 + η)))
    (hmem : ∀ z, MapsTo (G z) (Icc 0 (n + 1 + η)) (Icc 0 (M + 1)))
    (hends : ∀ m, ∀ z ∉ Ioo (0 : ℝ) 1, G z ((π m : ℝ) + 1 + o m) = (m : ℝ) + 1) :
    IsMovement π η fun m z x => G z (x + o m) where
  ends := hends
  mem m z x hx := hmem z ⟨add_nonneg hx.1 (ho m).1, add_le_add hx.2 (ho m).2.le⟩
  near m m' hne z x hx x' hx' hπ e := by
    have e' := (hG z).injOn ⟨add_nonneg hx.1 (ho m).1, add_le_add hx.2 (ho m).2.le⟩
      ⟨add_nonneg hx'.1 (ho m').1, add_le_add hx'.2 (ho m').2.le⟩ e
    refine ⟨fun he => ?_, ?_⟩
    · have := hπ he
      rcases lt_or_gt_of_ne hne with h | h
      · linarith [hlt m m' h he]
      · linarith [hlt m' m h he.symm]
    · rw [abs_lt]
      constructor <;> linarith [(ho m).1, (ho m).2, (ho m').1, (ho m').2]

/-- Parallels are movements. -/
theorem IsParallel.isMovement {o : Fin M → ℝ} {F : ℝ → ℝ} (h : IsParallel π η o F) :
    IsMovement π η fun m _ x => F (x + o m) :=
  isMovement_coordinates h.mem h.lt (fun _ => h.strictMonoOn) (fun _ => h.mapsTo)
    fun m _ _ => h.apply m

theorem IsParallel.isTracks {o : Fin M → ℝ} {F : ℝ → ℝ} (h : IsParallel π η o F)
    (hγ : IsTracks (rect n) (slots n) γ) (ha : IsApart n γ η) :
    IsTracks (rect M) (slots M) (parallelTracks π o F γ) :=
  h.isMovement.isTracks (fun _ => h.contDiff.comp (contDiff_snd.add contDiff_const)) hγ ha

/-- The shifted points are in order. -/
theorem isKnots_shifted (hπ : Monotone π) {o : Fin M → ℝ} (hη : η ≤ 1)
    (hη₀ : 0 < η) (hmem : ∀ m, o m ∈ Ico 0 η)
    (hlt : ∀ m m', m < m' → π m = π m' → o m < o m') :
    IsKnots (fun m => (π m : ℝ) + 1 + o m) (n + 1 + η) where
  pos := by positivity
  strictMono m m' hm := by
    rcases (hπ hm.le).eq_or_lt with e | e
    · simp only [e]; linarith [hlt m m' hm e]
    · have : ((π m : ℕ) : ℝ) + 1 ≤ (π m' : ℕ) := by exact_mod_cast e
      linarith [(hmem m).2, (hmem m').1]
  mem m := by
    have : ((π m : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (π m).isLt
    constructor <;> linarith [(hmem m).1, (hmem m).2,
      (Nat.cast_nonneg (π m : ℕ) : (0 : ℝ) ≤ _)]

/-- There are parallels with any small shifts. -/
theorem exists_isParallel (hπ : Monotone π) {o : Fin M → ℝ} (hη : η ≤ 1) (hη₀ : 0 < η)
    (hmem : ∀ m, o m ∈ Ico 0 η) (hlt : ∀ m m', m < m' → π m = π m' → o m < o m') :
    IsParallel π η o (renumber (fun m => (π m : ℝ) + 1 + o m) (n + 1 + η)) :=
  have h := isKnots_shifted hπ hη hη₀ hmem hlt
  { mem := hmem
    lt := hlt
    contDiff := contDiff_renumber (fun _ => contDiff_const) contDiff_const contDiff_id fun _ => h
    strictMonoOn := h.strictMonoOn
    mapsTo := mapsTo_renumber _ _
    apply := h.renumber_apply }

/-- **Neither the shifts nor the coordinate matter.** -/
theorem homotopic_parallelTracks (hπ : Monotone π) (hη : η ≤ 1) (hη₀ : 0 < η)
    (hγ : IsTracks (rect n) (slots n) γ) (ha : IsApart n γ η) {o o' : Fin M → ℝ} {F F' : ℝ → ℝ}
    (h : IsParallel π η o F) (h' : IsParallel π η o' F') :
    Homotopic (rect M) (slots M) (parallelTracks π o F γ) (parallelTracks π o' F' γ) := by
  have hF : ∀ {o : Fin M → ℝ} {F F' : ℝ → ℝ}, IsParallel π η o F → IsParallel π η o F' →
      Homotopic (rect M) (slots M) (parallelTracks π o F γ) (parallelTracks π o F' γ) := by
    intro o F F' h h'
    have := homotopic_movedTracks hγ ha (π := π)
      (Φ := fun s m _ x => (1 - s) * F (x + o m) + s * F' (x + o m))
      (fun m => ((contDiff_const.sub contDiff_fst).mul (h.contDiff.comp
        ((contDiff_snd.comp contDiff_snd).add contDiff_const))).add (contDiff_fst.mul
        (h'.contDiff.comp ((contDiff_snd.comp contDiff_snd).add contDiff_const))))
      fun s hs => by
        have hmono : StrictMonoOn (fun y => (1 - s) * F y + s * F' y) (Icc 0 (n + 1 + η)) := by
          intro y hy y' hy' hlt
          rcases hs.1.eq_or_lt with rfl | hs0
          · simpa using h.strictMonoOn hy hy' hlt
          · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left
              (h.strictMonoOn hy hy' hlt).le (sub_nonneg.2 hs.2))
              (mul_lt_mul_of_pos_left (h'.strictMonoOn hy hy' hlt) hs0)
        exact IsParallel.isMovement (o := o) (F := fun y => (1 - s) * F y + s * F' y)
          { mem := h.mem
            lt := h.lt
            contDiff := (contDiff_const.mul h.contDiff).add (contDiff_const.mul h'.contDiff)
            strictMonoOn := hmono
            mapsTo := fun y hy => convex_Icc _ _ (h.mapsTo hy) (h'.mapsTo hy)
              (sub_nonneg.2 hs.2) hs.1 (by ring)
            apply := fun m => by simp only [h.apply, h'.apply]; ring }
    simpa [parallelTracks] using this
  set r : ℝ → Fin M → ℝ := fun s m => (1 - s) * o m + s * o' m
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m, r s m ∈ Ico 0 η := fun s hs m =>
    convex_Ico _ _ (h.mem m) (h'.mem m) (sub_nonneg.2 hs.2) hs.1 (by ring)
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m m', m < m' → π m = π m' → r s m < r s m' :=
    fun s hs m m' hm e => by
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa [r] using h.lt m m' hm e
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (h.lt m m' hm e).le
          (sub_nonneg.2 hs.2)) (mul_lt_mul_of_pos_left (h'.lt m m' hm e) hs0)
  -- the family of standard coordinates, its parameter kept in `[0, 1]`
  set R : ℝ → ℝ → ℝ := fun s =>
    renumber (fun m => (π m : ℝ) + 1 + r (smoothTransition s) m) (n + 1 + η)
  have hs : ∀ s, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hmid := homotopic_movedTracks hγ ha (π := π)
    (Φ := fun s m _ x => R s (x + r (smoothTransition s) m)) (fun m => by
      have hr : ∀ m, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => r (smoothTransition q.1) m := fun m =>
        ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
          contDiff_const).add ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
      exact contDiff_renumber (fun m' => contDiff_const.add (hr m')) contDiff_const
        ((contDiff_snd.comp contDiff_snd).add (hr m)) fun q =>
          isKnots_shifted hπ hη hη₀ (hmem _ (hs _)) (hlt _ (hs _)))
    fun s _ => (exists_isParallel hπ hη hη₀ (hmem _ (hs s)) (hlt _ (hs s))).isMovement
  have hR₀ : IsParallel π η o (R 0) := by
    simpa [R, r, smoothTransition.zero] using exists_isParallel hπ hη hη₀ h.mem h.lt
  have hR₁ : IsParallel π η o' (R 1) := by
    simpa [R, r, smoothTransition.one] using exists_isParallel hπ hη hη₀ h'.mem h'.lt
  refine ((hF h hR₀).trans ?_).trans (hF hR₁ h')
  simpa [parallelTracks, r, smoothTransition.zero, smoothTransition.one] using hmid

end Canon.PlaneMotion
