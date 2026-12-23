import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.StableColimit
import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.Telescope
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# The homotopy groups of a telescope

If the levels of a sequence of orthogonal spectra have a size, a continuous function that vanishes
only at the base point and is preserved by the maps of the sequence, then a compact family in the
telescope has bounded height. Hence the homotopy groups of the telescope are the colimits.

## Main results

* `OrthogonalSpectrum.TelescopeSize.isStableColimit`: the homotopy groups of the telescope.
-/

open CategoryTheory Topology TopologicalSpace FurtherTheory
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace OrthogonalSpectrum

/-- A size on a sequence of orthogonal spectra. -/
structure TelescopeSize (W : ℕ ⥤ OrthogonalSpectrum.{0}) where
  /-- The size of a point. -/
  size {k n : ℕ} : (W.obj k).X n → ℝ
  continuous_size {k n : ℕ} : Continuous (size : (W.obj k).X n → ℝ)
  size_map {k l n : ℕ} (h : k ≤ l) (x : (W.obj k).X n) : size ((W.map (homOfLE h)).f n x) = size x
  size_eq_zero {k n : ℕ} (x : (W.obj k).X n) : size x = 0 ↔ x = (W.obj k).base n

/-- There is a continuous function above given values at a sequence of points that tends to
infinity. -/
theorem exists_continuous_ge (s c : ℕ → ℝ) (hs : ∀ M, M ≤ s M) :
    ∃ φ : C(ℝ, ℝ), ∀ M, c M ≤ φ (s M) := by
  obtain ⟨φ, hφ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun y : ℝ => {z : ℝ | ∀ M, s M = y → c M ≤ z})
    (fun _ _ ha _ hb _ _ hu hv huv M hM => convex_Ici (c M) (ha M hM) (hb M hM) hu hv huv)
    fun x => by
      refine ⟨∑ M ∈ Finset.range (⌈x⌉₊ + 2), |c M|, ?_⟩
      filter_upwards [Iio_mem_nhds (lt_add_one x)] with y hy M hM
      refine (le_abs_self _).trans (Finset.single_le_sum (f := fun M => |c M|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 ?_))
      have h1 := Nat.le_ceil x
      have h2 := hs M
      have h3 : (M : ℝ) < (⌈x⌉₊ + 2 : ℕ) := by
        push_cast
        have h4 : y < x + 1 := hy
        linarith
      exact_mod_cast h3
  exact ⟨φ, fun M => hφ _ M rfl⟩

namespace TelescopeSize

variable {W : ℕ ⥤ OrthogonalSpectrum.{0}} {n d : ℕ} (S : TelescopeSize W)
include S

theorem size_base (k : ℕ) : S.size ((W.obj k).base n) = 0 :=
  (S.size_eq_zero _).2 rfl

/-- The product of the size and a function of the height. -/
def weight (φ : C(ℝ, ℝ)) : TelescopeLevel W n → ℝ :=
  Quot.lift (fun p => S.size p.2.1.2 * φ p.2.1.1) (by
    rintro _ _ (⟨h, s, x, hk, hl⟩ | ⟨s, t, hs, ht⟩) <;> dsimp only
    · rw [S.size_map]
    · rw [S.size_base, S.size_base, zero_mul, zero_mul])

theorem continuous_weight (φ : C(ℝ, ℝ)) : Continuous (S.weight φ : TelescopeLevel W n → ℝ) :=
  continuous_quot_lift _ (continuous_sigma fun _ => (S.continuous_size.comp (continuous_snd.comp
    continuous_subtype_val)).mul (φ.continuous.comp (continuous_fst.comp continuous_subtype_val)))

/-- A point of height at most `M`, or the base point. -/
def IsLow (M : ℕ) : TelescopeLevel W n → Prop :=
  Quot.lift (fun p => p.2.1.1 ≤ M ∨ S.size p.2.1.2 = 0) (by
    rintro _ _ (⟨h, s, x, hk, hl⟩ | ⟨s, t, hs, ht⟩) <;> dsimp only
    · rw [S.size_map]
    · rw [S.size_base, S.size_base]
      simp)

theorem IsLow.mono {M N : ℕ} (h : M ≤ N) {p : TelescopeLevel W n} (hp : S.IsLow M p) :
    S.IsLow N p := by
  induction p using TelescopeLevel.ind with
  | h k s x hk => exact hp.imp_left fun h' => h'.trans (Nat.cast_le.2 h)

/-- A compact family in the telescope has bounded height. -/
theorem exists_isLow {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {g : Z → TelescopeLevel W n}
    (hg : Continuous g) : ∃ M, ∀ z, S.IsLow M (g z) := by
  by_contra! h
  choose z hz using h
  have h' (M : ℕ) : ∃ k s x hk, g (z M) = TelescopeLevel.mk k s x hk := by
    induction g (z M) using TelescopeLevel.ind with
    | h k s x hk => exact ⟨k, s, x, hk, rfl⟩
  choose k s x hk hg' using h'
  have hs (M : ℕ) : (M : ℝ) < s M ∧ S.size (x M) ≠ 0 := by
    have := hz M
    rw [hg'] at this
    exact (not_or.1 this).imp_left not_le.1
  obtain ⟨φ, hφ⟩ := exists_continuous_ge s (fun M => M / |S.size (x M)|) fun M => (hs M).1.le
  obtain ⟨b, hb⟩ := (isCompact_range ((S.continuous_weight φ).comp hg).abs).bddAbove
  obtain ⟨M, hM⟩ := exists_nat_gt b
  have h₁ := hb ⟨z M, rfl⟩
  have h₂ : S.weight φ (g (z M)) = S.size (x M) * φ (s M) := by rw [hg']; rfl
  have h₃ := hφ M
  dsimp only [Function.comp_apply] at h₁
  rw [h₂, abs_mul] at h₁
  rw [div_le_iff₀ (abs_pos.2 (hs M).2)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (le_abs_self (φ (s M))) (abs_nonneg (S.size (x M)))
  linarith

omit S in
/-- The image in `W_M` of a point of height at most `M`. -/
def atHeight (M : ℕ) : TelescopeLevel W n → (W.obj M).X n :=
  Quot.lift (fun p => if h : p.2.1.1 ≤ M then
      (W.map (homOfLE (Nat.cast_le.1 (p.2.2.trans h)))).f n p.2.1.2 else (W.obj M).base n) (by
    rintro _ _ (⟨h, s, x, hk, hl⟩ | ⟨s, t, hs, ht⟩) <;> dsimp only
    · split_ifs with h'
      · exact congrArg (fun φ : W.obj _ ⟶ W.obj M => φ.f n x) (W.map_comp (homOfLE h) (homOfLE _))
      · rfl
    · simp only [(W.map _).f_base, dite_eq_ite, ite_self])

omit S in
theorem atHeight_base (M k : ℕ) (s : ℝ) (hk : (k : ℝ) ≤ s) :
    atHeight M (.mk k s ((W.obj k).base n) hk) = (W.obj M).base n := by
  change dite _ _ _ = _
  simp only [(W.map _).f_base, dite_eq_ite, ite_self]

theorem continuous_atHeight {Z : Type*} [TopologicalSpace Z] {g : Z → TelescopeLevel W n} {M : ℕ}
    (hg : Continuous g) (h : ∀ z, S.IsLow M (g z)) : Continuous fun z => atHeight M (g z) := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have hD : IsClosed {p : TelescopeLevel W n | S.IsLow M p ∧ atHeight M p ∈ C} := by
    refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sigma_iff.2 fun k => ?_)
    have hx : Continuous fun q : TelescopePiece W n k => q.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hs : Continuous fun q : TelescopePiece W n k => q.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have h₀ : IsClosed {q : TelescopePiece W n k | S.size q.1.2 = 0 ∧ (W.obj M).base n ∈ C} :=
      (isClosed_eq (S.continuous_size.comp hx) continuous_const).inter isClosed_const
    have h₁ : IsClosed {q : TelescopePiece W n k | q.1.1 ≤ M ∧
        ∃ h : k ≤ M, (W.map (homOfLE h)).f n q.1.2 ∈ C} := by
      by_cases h : k ≤ M
      · simp only [h, exists_true_left]
        exact (isClosed_le hs continuous_const).inter
          (hC.preimage (((W.map (homOfLE h)).continuous_f n).comp hx))
      · simp only [h, IsEmpty.exists_iff, and_false]
        exact isClosed_empty
    convert h₁.union h₀ using 1
    ext ⟨⟨s, x⟩, hk⟩
    change (s ≤ M ∨ S.size x = 0) ∧ atHeight M (.mk k s x hk) ∈ C ↔
      (s ≤ M ∧ ∃ h : k ≤ M, (W.map (homOfLE h)).f n x ∈ C) ∨ S.size x = 0 ∧ (W.obj M).base n ∈ C
    by_cases hx : S.size x = 0
    · obtain rfl : x = (W.obj k).base n := (S.size_eq_zero _).1 hx
      rw [atHeight_base]
      simp only [S.size_base, or_true, true_and, (W.map _).f_base]
      exact ⟨Or.inr, fun h => h.elim (fun h => h.2.2) id⟩
    · simp only [hx, or_false, false_and]
      refine and_congr_right fun hs => ?_
      have e : atHeight M (.mk k s x hk) =
        (W.map (homOfLE (Nat.cast_le.1 (hk.trans hs)))).f n x := dif_pos hs
      rw [e]
      exact ⟨fun h => ⟨_, h⟩, fun h => h.2⟩
  convert hD.preimage hg using 1
  ext z
  exact ⟨fun hz => ⟨h z, hz⟩, fun hz => hz.2⟩

omit S in
/-- The point raised to the height `u`. -/
def raise (u : ℝ) : TelescopeLevel W n → TelescopeLevel W n :=
  Quot.lift (fun p => .mk p.1 (max p.2.1.1 u) p.2.1.2 (p.2.2.trans (le_max_left _ _))) (by
    rintro _ _ (⟨h, s, x, hk, hl⟩ | ⟨s, t, hs, ht⟩) <;> dsimp only
    · exact (TelescopeLevel.mk_up h x _ _).symm
    · exact TelescopeLevel.mk_base _ _)

omit S in
theorem continuous_raise : Continuous fun q : TelescopeLevel W n × ℝ => raise q.2 q.1 :=
  TelescopeLevel.continuous_prod fun k => TelescopeLevel.continuous_mk
    (f := fun q : TelescopePiece W n k × ℝ => max q.1.1.1 q.2) (by fun_prop)
    (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)) _

omit S in
theorem raise_zero (p : TelescopeLevel W n) : raise 0 p = p := by
  induction p using TelescopeLevel.ind with
  | h k s x hk =>
    have e : max s 0 = s := max_eq_left (k.cast_nonneg.trans hk)
    change TelescopeLevel.mk k (max s 0) x _ = _
    simp only [e]

theorem raise_eq {M : ℕ} {p : TelescopeLevel W n} (hp : S.IsLow M p) :
    raise M p = (toTelescope W M).f n (atHeight M p) := by
  induction p using TelescopeLevel.ind with
  | h k s x hk =>
    change TelescopeLevel.mk k (max s M) x _ = TelescopeLevel.mk M M (dite _ _ _) _
    rcases hp with hp | hp
    · rw [dif_pos hp, TelescopeLevel.mk_up _ _ (hk.trans hp)]
      simp only [max_eq_right hp]
    · obtain rfl : x = (W.obj k).base n := (S.size_eq_zero _).1 hp
      simp only [(W.map _).f_base, dite_eq_ite, ite_self]
      exact TelescopeLevel.mk_base _ _

omit S in
theorem atHeight_toTelescope {k M : ℕ} (h : k ≤ M) (x : (W.obj k).X n) :
    atHeight M ((toTelescope W k).f n x) = (W.map (homOfLE h)).f n x :=
  dif_pos (Nat.cast_le.2 h)

omit S in
theorem raise_base (u : ℝ) : raise u ((telescopeObj W).base n) = (telescopeObj W).base n :=
  TelescopeLevel.mk_base _ _

/-- The homotopy groups of the telescope are the colimits of those of the sequence. -/
theorem isStableColimit : IsStableColimit W (toTelescope W) where
  map_eq {k l} h {d n} x := by
    induction x using Quotient.inductionOn with
    | h p =>
      have hk (r : I) : (k : ℝ) ≤ r * k + (1 - r) * l := by
        have : (k : ℝ) ≤ l := Nat.cast_le.2 h
        nlinarith [r.2.1, r.2.2]
      refine Quotient.sound ⟨{
        toFun := fun q => .mk k (q.1 * k + (1 - q.1) * l) (p q.2) (hk q.1)
        continuous_toFun := TelescopeLevel.continuous_mk (by fun_prop)
          (p.1.continuous.comp continuous_snd) _
        map_zero_left := fun t => ?_
        map_one_left := fun t => ?_
        prop' := fun r t ht => ?_ }⟩
      · simp only [Set.Icc.coe_zero, zero_mul, sub_zero, one_mul, zero_add]
        exact (TelescopeLevel.mk_up h (p t) _ le_rfl).symm
      · simp only [Set.Icc.coe_one, one_mul, sub_self, zero_mul, add_zero]
        rfl
      · change TelescopeLevel.mk k _ (p t) _ =
          TelescopeLevel.mk l _ ((W.map (homOfLE h)).f n (p t)) _
        have hp : p t = (W.obj k).base n := p.2 t ht
        simp only [hp, (W.map (homOfLE h)).f_base]
        exact TelescopeLevel.mk_base _ _
  exists_eq {d n} y := by
    induction y using Quotient.inductionOn with
    | h p =>
      obtain ⟨M, hM⟩ := S.exists_isLow (Z := Fin d → I) (n := n) (g := fun t => p t) p.1.continuous
      let δ : Ω^ (Fin d) ((W.obj M).X n) ((W.obj M).base n) :=
        ⟨⟨fun t => atHeight M (p t), S.continuous_atHeight p.1.continuous hM⟩, fun t ht =>
          (congrArg (atHeight M) (p.2 t ht)).trans (atHeight_base M 0 0 _)⟩
      refine ⟨M, Quotient.mk _ δ, Quotient.sound ⟨{
        toFun := fun q => raise ((1 - q.1) * M) (p q.2)
        continuous_toFun := continuous_raise.comp ((p.1.continuous.comp continuous_snd).prodMk
          (by fun_prop))
        map_zero_left := fun t => ?_
        map_one_left := fun t => ?_
        prop' := fun r t ht => ?_ }⟩⟩
      · simp only [Set.Icc.coe_zero, sub_zero, one_mul]
        exact S.raise_eq (hM t)
      · simp only [Set.Icc.coe_one, sub_self, zero_mul]
        exact raise_zero _
      · exact ((congrArg (raise _) (p.2 t ht)).trans (raise_base _)).trans ((congrArg
          ((toTelescope W M).f n) (δ.2 t ht)).trans ((toTelescope W M).f_base n)).symm
  exists_map_eq {k d n} x x' h := by
    induction x using Quotient.inductionOn with
    | h p =>
      induction x' using Quotient.inductionOn with
      | h p' =>
        obtain ⟨H⟩ := Quotient.exact h
        obtain ⟨M, hM⟩ := S.exists_isLow (n := n) (g := fun t => H t) H.continuous
        refine ⟨max M k, le_max_right M k, Quotient.sound ⟨{
          toFun := fun q => atHeight (max M k) (H q)
          continuous_toFun := S.continuous_atHeight H.continuous fun q =>
            (hM q).mono S (le_max_left M k)
          map_zero_left := fun t => ?_
          map_one_left := fun t => ?_
          prop' := fun r t ht => ?_ }⟩⟩
        · exact (congrArg (atHeight _) (H.apply_zero t)).trans (atHeight_toTelescope _ (p t))
        · exact (congrArg (atHeight _) (H.apply_one t)).trans (atHeight_toTelescope _ (p' t))
        · exact (congrArg (atHeight _) (H.eq_fst r ht)).trans (atHeight_toTelescope _ (p t))

end TelescopeSize

end OrthogonalSpectrum
