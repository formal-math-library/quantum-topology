import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Linking

/-!
# Straightening a braid without winding

Straight strands in the place of a pure braid that turns no pair of strands leave the Gauss
integral of two curves unchanged.
-/

noncomputable section

open scoped ContDiff
open Set Topology Filter Real
open Canon.BraidGroup (ofWord)

namespace Canon.BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {c m : ℕ} {e : V → V} {w : BraidWord m} {g : Fin c → ℝ → V}

/-- A strand pushed to the back, except close to its ends. -/
def park (η : ℝ) (p : Fin m) (z : ℝ) : V :=
  !₂[(p : ℝ) + 1, 7 / 8 * (smoothTransition (z / η) * smoothTransition ((1 - z) / η)), z]

/-- A strand turned about the straight strand in position `q` through the angle `θ`. -/
def turned (q p : Fin m) (θ : ℝ) (z : ℝ) : V :=
  !₂[(q : ℝ) + 1 + turnX ((p : ℝ) - q) θ, turnY ((p : ℝ) - q) θ, z]

/-- The point that divides the segment from `x` to `y` in the ratio `s`. -/
def between (s : ℝ) (x y : V) : V := (1 - s) • x + s • y

lemma between_apply (s : ℝ) (x y : V) (k : Fin 3) :
    between s x y k = (1 - s) * x k + s * y k := by
  simp [between]

lemma between_mem_box {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x y : V} (hx : x ∈ box m)
    (hy : y ∈ box m) : between s x y ∈ box m := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := hx
  obtain ⟨⟨c0, d0⟩, ⟨c1, d1⟩, c2, d2⟩ := hy
  obtain ⟨h0, h1⟩ := hs
  simp only [box, mem_ofPred_eq, mem_Icc, between_apply]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

lemma contDiff_park (η : ℝ) (p : Fin m) : ContDiff ℝ ∞ (park η p) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [park]
  · exact contDiff_const
  · exact contDiff_const.mul ((smoothTransition.contDiff.comp (contDiff_id.div_const _)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))
  · exact contDiff_id

lemma park_outside {η : ℝ} (hη : 0 < η) (p : Fin m) {z : ℝ} (hz : z ∉ Ioo (0 : ℝ) 1) :
    park η p z = strand ([] : BraidWord m) p z := by
  simp only [mem_Ioo, not_and_or, not_lt] at hz
  rcases hz with hz | hz
  · simp [park, strand_nil,
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hz hη.le)]
  · simp [park, strand_nil,
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) hη.le)]

lemma turned_zero (q p : Fin m) (z : ℝ) : turned q p 0 z = strand ([] : BraidWord m) p z := by
  simp [turned, strand_nil, turnX_zero, turnY_zero]
  ring

lemma contDiff_turned (q p : Fin m) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => turned q p (φ x) x.2 := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [turned]
  · exact contDiff_const.add ((contDiff_turnX _).comp hφ)
  · exact (contDiff_const.mul (contDiff_sin.comp hφ)).div_const 4
  · exact contDiff_snd

lemma turned_mem_box (q p : Fin m) (θ : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    turned q p θ z ∈ box m := by
  have hy := abs_le.1 (abs_turnY_le (((p : ℕ) : ℝ) - (q : ℕ)) θ)
  have hq : ((q : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast q.isLt
  have hp : ((p : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
  simp only [box, mem_ofPred_eq, mem_Icc, turned]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ⟨by linarith [hy.1], by linarith [hy.2]⟩, hz⟩
  rcases eq_or_ne p q with rfl | hpq
  · simp [turnX]
    linarith [(Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)]
  · obtain ⟨h1, h2⟩ := turnX_mem (one_le_abs_natCast_sub hpq) θ
    constructor
    · rcases min_le_iff.1 h1 with h | h <;>
        linarith [(Nat.cast_nonneg (q : ℕ) : (0 : ℝ) ≤ _), (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)]
    · rcases le_max_iff.1 h2 with h | h <;> linarith

/-- A strand that stays in the front and starts and ends near its position. -/
def StaysLow (η : ℝ) (p : Fin m) (a : ℝ → V) : Prop :=
  ∀ z ∈ Icc (0 : ℝ) 1, |a z 1| ≤ 1 / 2 ∧ (z ∉ Icc η (1 - η) → |a z 0 - ((p : ℝ) + 1)| < 1)

lemma StaysLow.between {η s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : Fin m} {a b : ℝ → V}
    (ha : StaysLow η p a) (hb : StaysLow η p b) :
    StaysLow η p fun z => between s (a z) (b z) := by
  intro z hz
  obtain ⟨a1, a0⟩ := ha z hz
  obtain ⟨b1, b0⟩ := hb z hz
  obtain ⟨h0, h1⟩ := hs
  rw [abs_le] at a1 b1
  refine ⟨?_, fun hnear => ?_⟩
  · simp only [between_apply, abs_le]
    constructor <;> nlinarith
  · have a0' := abs_lt.1 (a0 hnear)
    have b0' := abs_lt.1 (b0 hnear)
    simp only [between_apply, abs_lt]
    rcases h0.eq_or_lt with rfl | h0'
    · constructor <;> linarith
    · constructor <;> nlinarith

lemma StaysLow.ne_park {η : ℝ} (hη : 0 < η) {p q : Fin m} (hpq : p ≠ q) {a : ℝ → V}
    (ha : StaysLow η p a) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : a z ≠ park η q z := by
  intro he
  obtain ⟨h1, h0⟩ := ha z hz
  by_cases hmid : z ∈ Icc η (1 - η)
  · have e1 : a z 1 = 7 / 8 := by
      rw [he]
      simp [park, smoothTransition.one_of_one_le ((one_le_div hη).2 hmid.1),
        smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith [hmid.2] : η ≤ 1 - z))]
    rw [e1, abs_of_pos (by norm_num)] at h1
    norm_num at h1
  · have e0 : a z 0 = ((q : ℕ) : ℝ) + 1 := by rw [he]; simp [park]
    have hlt := h0 hmid
    rw [e0, show ((q : ℕ) : ℝ) + 1 - ((p : ℕ) + 1) = (q : ℕ) - (p : ℕ) by ring] at hlt
    linarith [one_le_abs_natCast_sub hpq.symm]

/-- The strand lies in the box as a graph over the height and stays in the front. -/
structure Fits (η : ℝ) (p : Fin m) (a : ℝ → V) : Prop where
  height : ∀ z, a z 2 = z
  mem_box : ∀ z ∈ Icc (0 : ℝ) 1, a z ∈ box m
  staysLow : StaysLow η p a

lemma Fits.between {η s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : Fin m} {a b : ℝ → V}
    (ha : Fits η p a) (hb : Fits η p b) : Fits η p fun z => between s (a z) (b z) :=
  ⟨fun z => by rw [between_apply, ha.height, hb.height]; ring,
    fun z hz => between_mem_box hs (ha.mem_box z hz) (hb.mem_box z hz),
    ha.staysLow.between hs hb.staysLow⟩

open Classical in
/-- The strand `pin` follows `X`, the other strands of the curves in `J` are pushed to the back
and the remaining ones follow `Y`. -/
def arrange (η : ℝ) (J : Fin m → Prop) (pin : Option (Fin m)) (X Y : Fin m → ℝ → V) (p : Fin m) :
    ℝ → V :=
  if pin = some p then X p else if J p then park η p else Y p

lemma arrange_pin {η : ℝ} {J : Fin m → Prop} {pin : Option (Fin m)} {X Y : Fin m → ℝ → V}
    {p : Fin m} (h : pin = some p) : arrange η J pin X Y p = X p :=
  if_pos h

lemma arrange_back {η : ℝ} {J : Fin m → Prop} {pin : Option (Fin m)} {X Y : Fin m → ℝ → V}
    {p : Fin m} (h : pin ≠ some p) (hJ : J p) : arrange η J pin X Y p = park η p := by
  rw [arrange, if_neg h, if_pos hJ]

lemma arrange_front {η : ℝ} {J : Fin m → Prop} {pin : Option (Fin m)} {X Y : Fin m → ℝ → V}
    {p : Fin m} (h : pin ≠ some p) (hJ : ¬J p) : arrange η J pin X Y p = Y p := by
  rw [arrange, if_neg h, if_neg hJ]

lemma arrange_family {η : ℝ} (hη : 0 < η) (J : Fin m → Prop) (pin : Option (Fin m))
    {X Y : ℝ → Fin m → ℝ → V}
    (hX : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => X x.1 p x.2)
    (hY : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => Y x.1 p x.2)
    (oX : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, X s p z = strand ([] : BraidWord m) p z)
    (oY : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, Y s p z = strand ([] : BraidWord m) p z) :
    (∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => arrange η J pin (X x.1) (Y x.1) p x.2) ∧
      ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, arrange η J pin (X s) (Y s) p z =
        strand ([] : BraidWord m) p z := by
  refine ⟨fun p => ?_, fun s p z hz => ?_⟩ <;> simp only [arrange] <;> split_ifs
  exacts [hX p, (contDiff_park η p).comp contDiff_snd, hY p, oX s p z hz, park_outside hη p hz,
    oY s p z hz]

lemma contDiff_between {a b : ℝ × ℝ → V} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => between x.1 (a x) (b x) :=
  ((contDiff_const.sub contDiff_fst).smul ha).add (contDiff_fst.smul hb)

lemma between_self (s : ℝ) (x : V) : between s x x = x := by
  rw [between, ← add_smul, sub_add_cancel, one_smul]

lemma park_fits_box {η : ℝ} (p : Fin m) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    park η p z ∈ box m := by
  have hp : ((p : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
  have h1 := smoothTransition.le_one (z / η)
  have h2 := smoothTransition.le_one ((1 - z) / η)
  have h3 := smoothTransition.nonneg (z / η)
  have h4 := smoothTransition.nonneg ((1 - z) / η)
  simp only [box, mem_ofPred_eq, mem_Icc, park]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨⟨by positivity, by linarith⟩, ⟨by nlinarith, by nlinarith [mul_le_one₀ h1 h4 h2]⟩, hz⟩

/-- Near both ends a finite family of turning strands keeps near the positions. -/
lemma exists_nearEnds (w : BraidWord m) (hw : BraidGroup.toPerm (ofWord w) = 1)
    {φ : Fin m → Fin m → ℝ → ℝ} (hφs : ∀ p q, ContDiff ℝ ∞ (φ p q))
    (hφ0 : ∀ p q, ∀ z ∉ Ioo (0 : ℝ) 1, φ p q z = 0) :
    ∃ η > 0, ∀ p, StaysLow η p (strand w p) ∧
      ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, StaysLow η p fun z => turned q p (s * φ p q z) z := by
  set Good : ℝ → Prop := fun z => ∀ p : Fin m, |strand w p z 0 - ((p : ℝ) + 1)| < 1 ∧
    ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, |turned q p (s * φ p q z) z 0 - ((p : ℝ) + 1)| < 1
  have hnear : ∀ z₀ : ℝ, z₀ ∉ Ioo (0 : ℝ) 1 → ∀ᶠ z in 𝓝 z₀, Good z := by
    intro z₀ hz₀
    refine eventually_all.2 fun p => ?_
    have hc : ∀ {α : Type} [TopologicalSpace α] {f : α → ℝ} {a : α}, Continuous f →
        f a = (p : ℝ) + 1 → ∀ᶠ x in 𝓝 a, |f x - ((p : ℝ) + 1)| < 1 := fun hf ha =>
      ((hf.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const
        (by simp [ha]))
    refine (hc ((PiLp.continuous_apply 2 _ 0).comp (contDiff_strand w p).continuous)
      (by simp [strand_eq_nil w hw p hz₀, strand_nil])).and (eventually_all.2 fun q => ?_)
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    refine hc (α := ℝ × ℝ) (f := fun x => turned q p (x.2 * φ p q x.1) x.1 0) ?_
      (by simp [hφ0 p q z₀ hz₀, turned_zero, strand_nil])
    simp only [turned, Matrix.cons_val_zero]
    exact continuous_const.add ((contDiff_turnX _).continuous.comp
      (continuous_snd.mul ((hφs p q).continuous.comp continuous_fst)))
  obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.1 (hnear 0 (by simp))
  obtain ⟨b, hb, hb'⟩ := Metric.eventually_nhds_iff.1 (hnear 1 (by simp))
  have hgood : ∀ z ∈ Icc (0 : ℝ) 1, z ∉ Icc (min a b) (1 - min a b) → Good z := by
    intro z hz hn
    simp only [mem_Icc, not_and_or, not_le] at hn
    rcases hn with hn | hn
    · exact ha' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.1]; linarith [min_le_left a b])
    · exact hb' (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hz.2)]
        linarith [min_le_right a b])
  exact ⟨min a b, lt_min ha hb, fun p => ⟨fun z hz =>
    ⟨by simpa [strand] using (strand_mem_box w p _).2, fun hn => (hgood z hz hn p).1⟩,
    fun q s hs z hz => ⟨by
      simpa [turned] using (abs_turnY_le _ _).trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2),
      fun hn => (hgood z hz hn p).2 q s hs⟩⟩⟩

namespace SeesBraid

lemma isAdmissible_arrange (h : SeesBraid e w g) {i j : Fin c} (hij : i ≠ j) {η : ℝ} (hη : 0 < η)
    (pin : Option (Fin m)) {X Y : Fin m → ℝ → V} (hX : ∀ p, Fits η p (X p))
    (hY : ∀ p, Fits η p (Y p))
    (hne : ∀ p q, p ≠ q → pin = some q → ∀ z ∈ Icc (0 : ℝ) 1, Y p z ≠ X q z) :
    IsAdmissible e w g i j (arrange η (Carries e w g j) pin X Y) := by
  refine ⟨fun p z => ?_, fun p z hz => ?_, fun p q hp hq z hz => ?_⟩
  · simp only [arrange]
    split_ifs
    exacts [(hX p).height z, by simp [park], (hY p).height z]
  · simp only [arrange]
    split_ifs
    exacts [(hX p).mem_box z hz, park_fits_box p hz, (hY p).mem_box z hz]
  · have hpJ : ¬Carries e w g j p := fun hp' => hij (h.carries_unique hp hp')
    have hpq : p ≠ q := fun hpq => hpJ (hpq ▸ hq)
    by_cases hqp : pin = some q
    · rw [arrange_pin hqp, arrange_front (fun hh => hpq (Option.some.inj (hh.symm.trans hqp))) hpJ]
      exact hne p q hpq hqp z hz
    · rw [arrange_back hqp hq]
      by_cases hpp : pin = some p
      · rw [arrange_pin hpp]
        exact (hX p).staysLow.ne_park hη hpq hz
      · rw [arrange_front hpp hpJ]
        exact (hY p).staysLow.ne_park hη hpq hz

/-- Straight strands in the place of a pure braid that turns no pair leave the Gauss integral of
two curves unchanged. -/
theorem relinkedIntegral_strand_eq_straight (h : SeesBraid e w g)
    (ht : BraidGroup.pairTurn (ofWord w) = 1) {i j : Fin c} (hij : i ≠ j) :
    relinkedIntegral e w g i j (strand w) =
      relinkedIntegral e w g i j (strand ([] : BraidWord m)) := by
  classical
  choose φ hφs hφ0 hφ using fun p q : Fin m => exists_angle w h.isPure ht p q
  obtain ⟨η, hη, hlow⟩ := exists_nearEnds w h.isPure hφs hφ0
  set J := Carries e w g j
  set S₀ : Fin m → ℝ → V := strand ([] : BraidWord m) with hS₀
  set M : ℝ → Fin m → ℝ → V := fun s p z => between s (strand w p z) (S₀ p z)
  set T : Fin m → ℝ → Fin m → ℝ → V := fun q s p z => turned q p (s * φ p q z) z
  set N : Fin m → ℝ → Fin m → ℝ → V := fun q s p z => between s (strand w p z) (T q 1 p z)
  have f0 : ∀ p, Fits η p (S₀ p) := fun p => ⟨strand_two _ p, fun z => strand_mem _ p,
    fun z _ => by simp [S₀, strand_nil]⟩
  have fW : ∀ p, Fits η p (strand w p) :=
    fun p => ⟨strand_two w p, fun z => strand_mem w p, (hlow p).1⟩
  have fT : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, Fits η p (T q s p) := fun q s hs p =>
    ⟨fun z => by simp [T, turned], fun z => turned_mem_box q p _, (hlow p).2 q s hs⟩
  have fM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, Fits η p (M s p) := fun s hs p => (fW p).between hs (f0 p)
  have fN : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, Fits η p (N q s p) := fun q s hs p =>
    (fW p).between hs (fT q 1 (by simp) p)
  have hout : ∀ p, ∀ z ∉ Ioo (0 : ℝ) 1, strand w p z = S₀ p z := fun p z hz =>
    strand_eq_nil w h.isPure p hz
  have oT : ∀ q s p, ∀ z ∉ Ioo (0 : ℝ) 1, T q s p z = S₀ p z := fun q s p z hz => by
    simp only [T, hφ0 p q z hz, mul_zero, turned_zero, S₀]
  have cS : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => S₀ p x.2 :=
    fun p => (contDiff_strand _ p).comp contDiff_snd
  have cW : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => strand w p x.2 :=
    fun p => (contDiff_strand w p).comp contDiff_snd
  have cM : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => M x.1 p x.2 :=
    fun p => contDiff_between (cW p) (cS p)
  have oM : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, M s p z = S₀ p z := fun s p z hz => by
    simp only [M, hout p z hz, between_self]
  obtain ⟨cA, oA⟩ := arrange_family hη J none cM cM oM oM
  have kB := fun q => arrange_family (Y := N q) hη J (some q) cM
    (fun p => contDiff_between (cW p)
      (contDiff_turned q p (contDiff_const.mul ((hφs p q).comp contDiff_snd))))
    oM (fun s p z hz => by simp only [N, hout p z hz, oT q 1 p z hz, between_self, S₀])
  have kC := fun q => arrange_family (X := fun _ => S₀) (Y := fun s => T q (1 - s)) hη J (some q)
    cS (fun p => contDiff_turned q p
      ((contDiff_const.sub contDiff_fst).mul ((hφs p q).comp contDiff_snd)))
    (fun _ _ _ _ => rfl) (fun s => oT q (1 - s))
  set A := fun s => arrange η J none (M s) (M s)
  set B := fun q s => arrange η J (some q) (M s) (N q s)
  set C := fun q s => arrange η J (some q) S₀ (T q (1 - s))
  have admA : ∀ s ∈ Icc (0 : ℝ) 1, IsAdmissible e w g i j (A s) := fun s hs =>
    h.isAdmissible_arrange hij hη none (fM s hs) (fM s hs) fun p q _ hq => by cases hq
  have admB : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, IsAdmissible e w g i j (B q s) := fun q s hs =>
    h.isAdmissible_arrange hij hη (some q) (fM s hs) (fN q s hs) fun p q' hpq hq z _ he => by
      obtain rfl : q = q' := Option.some.inj hq
      obtain ⟨r, hr, ex, ey⟩ := hφ p q hpq z
      have h0 := congrArg (fun x : V => x 0) he
      have h1 := congrArg (fun x : V => x 1) he
      simp only [M, N, T, S₀, one_mul, between_apply, turned, strand_nil, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero] at h0 h1
      rcases turn_combination_ne_zero (one_le_abs_natCast_sub hpq) hr hs.1 hs.2 (φ p q z)
          with hn | hn
      · exact hn (by rw [← ex]; linear_combination h0)
      · exact hn (by rw [← ey]; linear_combination h1)
  have admC : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, IsAdmissible e w g i j (C q s) := fun q s hs =>
    h.isAdmissible_arrange hij hη (some q) f0
      (fT q (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) fun p q' hpq hq z _ he => by
      obtain rfl : q = q' := Option.some.inj hq
      have h0 := congrArg (fun x : V => x 0) he
      have h1 := congrArg (fun x : V => x 1) he
      simp [T, S₀, turned, strand_nil] at h0 h1
      rcases turn_combination_ne_zero (one_le_abs_natCast_sub hpq) one_pos zero_le_one le_rfl
          ((1 - s) * φ p q z) with hn | hn <;> simp [h0, h1] at hn
  have eA := h.relinkedIntegral_eq_of_family hij A cA oA admA
  have eBC : ∀ q, B q 1 = C q 0 := fun q => by
    funext p z
    simp [B, C, M, N, T, arrange, between]
  have eB : ∀ q, relinkedIntegral e w g i j (B q 0) = relinkedIntegral e w g i j (C q 1) :=
    fun q => (h.relinkedIntegral_eq_of_family hij (B q) (kB q).1 (kB q).2 (admB q)).trans
      (eBC q ▸ h.relinkedIntegral_eq_of_family hij (C q) (kC q).1 (kC q).2 (admC q))
  have full : ∀ v : BraidWord m, BraidGroup.toPerm (ofWord v) = 1 →
      IsAdmissible e w g i j (strand v) ∧ (∀ p, ContDiff ℝ ∞ (strand v p)) ∧
        ∀ p, ∀ z ∉ Ioo (0 : ℝ) 1, strand v p z = S₀ p z := fun v hv =>
    ⟨⟨strand_two v, fun p z => strand_mem v p, fun p q hp hq z _ he =>
      hij (h.carries_unique hp ((strand_injective v he).1 ▸ hq))⟩, contDiff_strand v,
      fun p z hz => strand_eq_nil v hv p hz⟩
  have one : ∀ {F : ℝ → Fin m → ℝ → V}, (∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 p x.2) →
      ∀ s p, ContDiff ℝ ∞ (F s p) := fun hF s p => (hF p).comp (contDiff_const.prodMk contDiff_id)
  have notJ : ∀ {p}, Carries e w g i p → ¬J p := fun hi hj => hij (h.carries_unique hi hj)
  have M0 : ∀ p, M 0 p = strand w p := fun p => funext fun z => by simp [M, between]
  have N0 : ∀ q p, N q 0 p = strand w p := fun q p => funext fun z => by simp [N, between]
  have M1 : ∀ p, M 1 p = S₀ p := fun p => funext fun z => by simp [M, between]
  have T0 : ∀ q p, T q (1 - 1) p = S₀ p := fun q p => funext fun z => by
    simp [T, S₀, turned_zero]
  have d₀ := h.relinkedIntegral_sum hij (strand w) (A 0) (fun q => B q 0)
    (fun p hp => (arrange_front (by simp) (notJ hp)).trans (M0 p))
    (fun q p hp => by
      show arrange η J (some q) (M 0) (N q 0) p = _
      unfold arrange
      split_ifs with hpin hJ
      exacts [M0 p, absurd hJ (notJ hp), N0 q p])
    (fun q p hp => by
      show arrange η J (some q) (M 0) (N q 0) p = if p = q then _ else arrange η J none _ _ p
      split_ifs with hpq
      · rw [arrange_pin (by rw [hpq]), M0]
      · rw [arrange_back (by simpa using Ne.symm hpq) hp, arrange_back (by simp) hp])
    (by
      rintro F (rfl | rfl | ⟨q, rfl⟩)
      · exact full w h.isPure
      · exact ⟨admA 0 (by simp), one cA 0, oA 0⟩
      · exact ⟨admB q 0 (by simp), one (kB q).1 0, (kB q).2 0⟩)
  have d₁ := h.relinkedIntegral_sum hij S₀ (A 1) (fun q => C q 1)
    (fun p hp => (arrange_front (by simp) (notJ hp)).trans (M1 p))
    (fun q p hp => by
      show arrange η J (some q) S₀ (T q (1 - 1)) p = _
      unfold arrange
      split_ifs with hpin hJ
      exacts [rfl, absurd hJ (notJ hp), T0 q p])
    (fun q p hp => by
      show arrange η J (some q) S₀ (T q (1 - 1)) p = if p = q then _ else arrange η J none _ _ p
      split_ifs with hpq
      · rw [arrange_pin (by rw [hpq])]
      · rw [arrange_back (by simpa using Ne.symm hpq) hp, arrange_back (by simp) hp])
    (by
      rintro F (rfl | rfl | ⟨q, rfl⟩)
      · exact full [] (by simp [ofWord])
      · exact ⟨admA 1 (by simp), one cA 1, oA 1⟩
      · exact ⟨admC q 1 (by simp), one (kC q).1 1, (kC q).2 1⟩)
  simp only [eA, eB] at d₀
  linarith

end SeesBraid

end Canon.BraidWord
