/-
No passage returns beside two levels of index two, where the word is in the orbit of a commutator.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ReturnSlots.CommutatorExponents
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ReturnSlots.Crossings
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ReturnSlots.EndSlots
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ReturnSlots.PieceChords
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightPattern
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StraightTight

/-!
# No return where the word is in the orbit of a commutator

Let the part `q` of multiplicity two have its two unit levels and no piece of winding zero, and let
a passage return between gaps in the part `r`, where two waves cross three times or more. If the
windings are in the orbit of a commutator, those of `q` are `±1`, so on the dividing circle the
pieces of `q` face each other in two blocks and those of `r` fill three, one of them round the
spots: such a word is in no such orbit.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.false_of_return_commutator`
-/

open Set Function
open FreeGroup (of)
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

/-- The strip before one of `r` is one of the other part. -/
private theorem stripPart_pred {k : ℤ} {q r : Fin 3} (hq : q ≠ 0) (hqr : q ≠ r)
    (hk : stripPart k = r) : stripPart (k - 1) = q := by
  subst hk
  rcases Int.even_or_odd k with g | g
  · have : ¬Even (k - 1) := by simpa [parity_simps] using g
    simp only [stripPart, if_pos g, if_neg this] at hqr ⊢
    omega
  · have h' : Even (k - 1) := by simpa [parity_simps] using Int.not_even_iff_odd.2 g
    simp only [stripPart, if_neg (Int.not_even_iff_odd.2 g), if_pos h'] at hqr ⊢
    omega

/-- The next of `2 * N` crossings in turn, starting at an odd one. -/
private theorem bijective_turns (N : ℕ) :
    Bijective (Sum.elim (fun p : Fin N => (⟨2 * p + 1, by omega⟩ : Fin (2 * N)))
      fun p : Fin N =>
        (⟨(2 * p + 2) % (2 * N), Nat.mod_lt _ (by have := p.2; omega)⟩ : Fin (2 * N))) := by
  have hnext : ∀ p : Fin N, (p : ℕ) + 1 = N ∧ (2 * (p : ℕ) + 2) % (2 * N) = 0 ∨
      (p : ℕ) + 1 < N ∧ (2 * (p : ℕ) + 2) % (2 * N) = 2 * p + 2 := fun p => by
    rcases Nat.lt_or_ge ((p : ℕ) + 1) N with g | g
    · exact .inr ⟨g, Nat.mod_eq_of_lt (by omega)⟩
    · have e : (p : ℕ) + 1 = N := by omega
      exact .inl ⟨e, by rw [show 2 * (p : ℕ) + 2 = 2 * N by omega, Nat.mod_self]⟩
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp; omega⟩
  rintro (p | p) (p' | p') g <;> simp [Fin.ext_iff] at g ⊢ <;>
    (have := hnext p; have := hnext p'; omega)

/-- The pairs of crossings in turn from the first. -/
private theorem bijective_pairs (N : ℕ) :
    Bijective (Sum.elim (fun p : Fin N => (⟨2 * p, by omega⟩ : Fin (2 * N)))
      fun p : Fin N => (⟨2 * p + 1, by omega⟩ : Fin (2 * N))) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp; omega⟩
  rintro (p | p) (p' | p') g <;> simp [Fin.ext_iff] at g ⊢ <;> omega

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

omit [T2Space M] in
/-- A time of a cut at which the curve is on the dividing circle is one of the cuts. -/
private theorem exists_cut_of_mem {τ : ℕ → Fin 3} {K : ℕ} {ν : ℕ → ℝ}
    (hp : ∀ p, F.IsPiece (fun t => (γ t : M)) (τ p) (ν p) (ν (p + 1))) {t : ℝ}
    (ht : t ∈ Ico (ν 0) (ν K)) (hD : (γ t : M) ∈ D') : ∃ p < K, ν p = t := by
  induction K with
  | zero => exact absurd (ht.1.trans_lt ht.2) (lt_irrefl _)
  | succ K ih =>
    rcases lt_trichotomy t (ν K) with g | g | g
    · obtain ⟨p, hpK, e⟩ := ih ⟨ht.1, g⟩
      exact ⟨p, hpK.trans K.lt_succ_self, e⟩
    · exact ⟨K, K.lt_succ_self, g.symm⟩
    · exact absurd hD ((hp K).notMem t ⟨g, ht.2⟩)

omit [T2Space M] in
/-- The crossings of a period have different places. -/
private theorem injective_cutPlace (hT : F.IsTautCircle γ) {m : ℕ} {ν : ℕ → ℝ} (hν : StrictMono ν)
    (hlen : ν m = ν 0 + 1) (hD' : ∀ p, (γ (ν p) : M) ∈ D') (j : ℤ) :
    Injective fun p : Fin m => Int.fract (F.dividingPlace j (γ (ν p))) := by
  intro p p' he
  have hmem : ∀ i, (γ (ν i) : M) ∈ (L \ D) ∩ D' := fun i =>
    ⟨⟨(γ (ν i)).2, fun h => hT.triple _ h (hD' i)⟩, hD' i⟩
  have hrange : ∀ x, Int.fract (F.dividingPlace j x) = F.dividingPlace j x := fun x =>
    Int.fract_fract _
  simp only [hrange] at he
  have hγ := F.injOn_dividingPlace j (hmem p) (hmem p') he
  refine Fin.ext (hν.injective (hT.isCrossingCircle.eq_of_abs_lt (Subtype.ext hγ) (abs_lt.2 ?_)))
  have h1 : ∀ i : Fin m, ν 0 ≤ ν i ∧ ν i < ν 0 + 1 := fun i =>
    ⟨hν.monotone (Nat.zero_le _), hlen ▸ hν i.2⟩
  constructor <;> linarith [(h1 p).1, (h1 p).2, (h1 p').1, (h1 p').2]

namespace IsTautCircle

variable (hT : F.IsTautCircle γ)
include hT

omit [T2Space M] in
/-- A circle cut at the dividing circle, a piece of `q` first. -/
private theorem exists_cut_before (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3}
    (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r) {W : M → Circle} {G : M → Circle × Circle}
    {R : M → ℝ} (hM : F.IsPartMap r W G R) {u w : ℝ}
    (hp : F.IsPiece (fun t => (γ t : M)) r u w) :
    ∃ (N : ℕ) (ν : ℕ → ℝ), 0 < N ∧ StrictMono ν ∧ ν (2 * N) = ν 0 + 1 ∧
      ∀ p, F.IsPiece (fun t => (γ t : M)) (if Even p then q else r) (ν p) (ν (p + 1)) := by
  obtain ⟨N, ν₀, hN, hν₀, hν₀0, hν₀2, hp₀, -⟩ := hT.exists_cut hfin hr hq hqr.symm hp
  refine ⟨N, fun p => ν₀ (p + 1), hN, fun x y h => hν₀ (Nat.succ_lt_succ h), ?_, fun p => ?_⟩
  · have h₁ := hp₀ 0
    have h₂ := hp₀ (2 * N)
    rw [if_pos Even.zero] at h₁
    rw [if_pos (even_two_mul N)] at h₂
    obtain ⟨_, _, _, x, y, _, _, hz⟩ := hT.exists_torus_winding hr hM h₁
    have h₃ := (h₁.add_int (fun t => congrArg Subtype.val (hT.isCrossingCircle.periodic t)) hz 1).1
    rw [Int.cast_one, hν₀0, ← hν₀2] at h₃
    exact h₂.right_eq h₃
  · have h := hp₀ (p + 1)
    by_cases g : Even p <;> simp [Nat.even_add_one, g] at h ⊢ <;> exact h

/-- **The winding of a piece beside a return** is not zero, and a multiple of the multiplicity just
where the piece crosses no strip. -/
private theorem winding_of_return {r : Fin 3} (hr : r ≠ 0) {W : M → Circle}
    {G : M → Circle × Circle} {R : M → ℝ} (hM : F.IsPartMap r W G R) (hβr : 3 ≤ β r)
    (hcr : IsCoprime (α r) (β r)) {k j : ℤ} (hk : stripPart k = r)
    (hj : HasLevel (F.crossingEnds γ k) j) {u w : ℝ} {c : ℝ → ℂ} (hc : F.IsPassage γ k u w c)
    (hu : c u ∉ spots) (hw : c w ∉ spots) (hre : (c u).re = (c w).re) {a₀ b₀ : ℝ}
    (hp : F.IsPiece (fun t => (γ t : M)) r a₀ b₀) :
    ∃ θ : ℝ → ℂ, ContinuousOn θ (Icc a₀ b₀) ∧ (∀ t ∈ Icc a₀ b₀, G (γ t) =
        (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) ∧
      ∃ x : ℤ, (θ b₀).re - (θ a₀).re = x ∧
        ∀ z, HasWinding W (fun t => (γ t : M)) a₀ b₀ z → z ≠ 0 ∧ (β r ∣ z ↔ x = 0) := by
  obtain ⟨θ, hθ, hθG, x, y, hx, hxy, hwin⟩ := hT.exists_torus_winding hr hM hp
  have hx1 := abs_le.1 (hT.abs_crossed_le_one_of_return hr hM hk hj hc hu hw hre hp hθ hθG hx)
  have hx0 : ∀ {v : ℤ}, β r ∣ α r * v → -1 ≤ v → v ≤ 1 → v = 0 := fun hd h₁ h₂ =>
    Int.eq_zero_of_abs_lt_dvd (hcr.symm.dvd_of_dvd_mul_left hd) (by rw [abs_lt]; omega)
  refine ⟨θ, hθ, hθG, x, hx, fun z hz => ?_⟩
  rw [hz.unique hp.lt.le hwin, dvd_add_left (dvd_mul_right _ _)]
  refine ⟨fun h0 => ?_, fun hd => hx0 hd hx1.1 hx1.2, fun hd => by simp [hd]⟩
  have e := hx0 ⟨-y, by linarith⟩ hx1.1 hx1.2
  rw [e, mul_zero, zero_add] at h0
  exact hxy e ((mul_eq_zero.1 h0).resolve_left (by omega))

/-- **The piece of a passage of `r`**: a multiple of the multiplicity just where it comes back. -/
private theorem exists_piece_of_passage {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r)
    {W : M → Circle} {G : M → Circle × Circle} {R : M → ℝ} (hM : F.IsPartMap r W G R)
    (hβr : 3 ≤ β r) (hcr : IsCoprime (α r) (β r)) {k j : ℤ} (hk : stripPart k = r)
    (hj : HasLevel (F.crossingEnds γ k) j) {u w : ℝ} {c : ℝ → ℂ} (hc : F.IsPassage γ k u w c)
    (hu : c u ∉ spots) (hw : c w ∉ spots) (hre : (c u).re = (c w).re) {N : ℕ} {ν : ℕ → ℝ}
    {z : ℕ → ℤ} (hν2 : ν (2 * N) = ν 0 + 1)
    (hpiece : ∀ p, F.IsPiece (fun t => (γ t : M)) (if Even p then q else r) (ν p) (ν (p + 1)))
    (hz : ∀ i, HasWinding W (fun t => (γ t : M)) (ν (2 * i + 1)) (ν (2 * i + 1 + 1))
      (z (2 * i + 1)))
    {k' : ℤ} {s t : ℝ} {c' : ℝ → ℂ} (hk' : stripPart k' = r) (hc' : F.IsPassage γ k' s t c')
    (hs : c' s ∉ spots) (ht : c' t ∉ spots) :
    ∃ i < N, ∃ l : ℤ, ν (2 * i + 1) = s + l ∧
      (β r ∣ z (2 * i + 1) ↔ (c' t).re = (c' s).re) := by
  have hper : Periodic (fun t => (γ t : M)) 1 := fun t =>
    congrArg Subtype.val (hT.isCrossingCircle.periodic t)
  have hp : F.IsPiece (fun t => (γ t : M)) r s t := hk' ▸ hc'.isPiece hs ht
  obtain ⟨θ', hθ', hθ'G, x', hx', hdvd⟩ :=
    hT.winding_of_return hr hM hβr hcr hk hj hc hu hw hre hp
  obtain ⟨_, -, -, _, _, -, -, hwin'⟩ := hT.exists_torus_winding hr hM hp
  set l : ℤ := -⌊s - ν 0⌋ with hl
  obtain ⟨hp', hwin''⟩ := hp.add_int hper hwin' l
  have hI : s + (l : ℝ) ∈ Ico (ν 0) (ν (2 * N)) := by
    rw [hν2, hl]
    push_cast
    constructor <;> linarith [Int.floor_le (s - ν 0), Int.lt_floor_add_one (s - ν 0)]
  obtain ⟨p, hpN, hps⟩ := exists_cut_of_mem hpiece hI hp'.start_mem
  have hq' := hpiece p
  rw [hps] at hq'
  have hpt : ν (p + 1) = t + l := hq'.right_eq hp'
  rw [hpt] at hq'
  obtain ⟨v, hv⟩ := nonempty_Ioo.2 hp'.lt
  have hτr : (if Even p then q else r) = r := F.eq_of_mem_part (by split_ifs <;> assumption) hr
    (hq'.mapsTo (Ioo_subset_Icc_self hv)).1 (hp'.mapsTo (Ioo_subset_Icc_self hv)).1
    (hp'.notMem v hv)
  obtain ⟨i, rfl⟩ : ∃ i, p = 2 * i + 1 := by
    rcases Nat.even_or_odd' p with ⟨i, g | g⟩
    · subst g
      rw [if_pos (even_two_mul i)] at hτr
      exact absurd hτr hqr
    · exact ⟨i, g⟩
  refine ⟨i, by omega, l, hps, ?_⟩
  have hwp := hz i
  rw [hps, hpt] at hwp
  have e := (hT.lift_step hM hp hθ' hθ'G hc' hk' le_rfl le_rfl).1
  rw [hx'] at e
  rw [hwp.unique hp'.lt.le hwin'', (hdvd _ hwin').2]
  constructor
  · intro hd
    rw [hd, Int.cast_zero] at e
    linarith
  · intro hd
    exact_mod_cast (show (x' : ℝ) = 0 by rw [e, hd]; ring)

/-- **No return beside a commutator.** -/
theorem false_of_return_commutator (hfin : (range γ ∩ Subtype.val ⁻¹' D').Finite) {q r : Fin 3}
    (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r) {W : Fin 3 → M → Circle}
    {G : Fin 3 → M → Circle × Circle} {R : Fin 3 → M → ℝ}
    (hM : ∀ i, i ≠ 0 → F.IsPartMap i (W i) (G i) (R i)) (hβq : β q = 2) (hβr : 3 ≤ β r)
    (hcr : IsCoprime (α r) (β r)) {e : ℤ} (he : α q + 2 * e = -1) {kq : ℤ}
    (hkq : stripPart kq = q) (he₀ : HasLevel (F.crossingEnds γ kq) e)
    (he₁ : HasLevel (F.crossingEnds γ kq) (e + 1))
    (hqne : ∀ a b z, F.IsPiece (fun t => (γ t : M)) q a b →
      HasWinding (W q) (fun t => (γ t : M)) a b z → z ≠ 0)
    (horbit : F.HasCommutatorWords γ q r W)
    {k : ℤ} {u w : ℝ} {c : ℝ → ℂ} (hk : stripPart k = r) (hc : F.IsPassage γ k u w c)
    (hu : c u ∉ spots) (hw : c w ∉ spots) (hre : (c u).re = (c w).re)
    {a b : ℝ} {d : ℝ → ℂ} {P : ℤ} (hwave : F.IsReturn (fun t => (γ t : M)) a b d)
    (hlen : b < a + 1) (haD : (γ a : M) ∈ D) (hoff : ∀ t ∈ Ioo a b, (γ t : M) ∉ D)
    (hP : 3 ≤ |P|) (hdP : (d b).re = (d a).re + P)
    {a' b' : ℝ} {d' : ℝ → ℂ} {P' : ℤ} (hwave' : F.IsReturn (fun t => (γ t : M)) a' b' d')
    (haD' : (γ a' : M) ∈ D) (hoff' : ∀ t ∈ Ioo a' b', (γ t : M) ∉ D)
    (hP' : 3 ≤ |P'|) (hdP' : (d' b').re = (d' a').re + P')
    (hclass : latticeClass (d a) ≠ latticeClass (d' a')) : False := by
  classical
  have hper : Periodic (fun t => (γ t : M)) 1 := fun t =>
    congrArg Subtype.val (hT.isCrossingCircle.periodic t)
  -- three crossings of `r`, so a level there
  obtain ⟨F₃, hsep, hF₃⟩ := hT.exists_three_crossings hr hwave hwave' hlen haD haD' hoff hoff'
    hclass hP hP' hdP hdP'
  obtain ⟨j, hj⟩ : ∃ j, HasLevel (F.crossingEnds γ k) j := by
    obtain ⟨k₁, t₁, c₁, hk₁, hc₁, hs₁, hs₂, hne⟩ := hF₃ 0
    rw [← F.crossingEnds_eq_of_stripPart (γ := γ) (hk₁.trans hk.symm)]
    have hgap : ∀ {s}, c₁ s ∈ stripSides k₁ → c₁ s ∉ spots → IsGap (c₁ s).im := fun hs hsp =>
      hs.elim (fun g => isGap_of_notMem_spots (m := k₁) g hsp)
        fun g => isGap_of_notMem_spots (m := k₁ + 1) (by simpa using g) hsp
    rcases hc₁.left_mem with g | g <;> rcases hc₁.right_mem with g' | g'
    · exact absurd (g.trans g'.symm) hne
    · exact ⟨_, ((c₁ (F₃ 0)).im, (c₁ t₁).im),
        ⟨F₃ 0, t₁, c₁, hc₁, .inl ⟨Complex.ext g rfl, Complex.ext g' rfl⟩⟩,
        hgap hc₁.left_mem hs₁, hgap hc₁.right_mem hs₂, (add_sub_cancel _ _).symm⟩
    · exact ⟨_, ((c₁ t₁).im, (c₁ (F₃ 0)).im),
        ⟨F₃ 0, t₁, c₁, hc₁, .inr ⟨Complex.ext g rfl, Complex.ext g' rfl⟩⟩,
        hgap hc₁.right_mem hs₂, hgap hc₁.left_mem hs₁, (add_sub_cancel _ _).symm⟩
    · exact absurd (g.trans g'.symm) hne
  -- the cuts and their windings
  obtain ⟨N, ν, hN, hν, hν2, hpiece⟩ :=
    hT.exists_cut_before hfin hq hr hqr (hM r hr) (hk ▸ hc.isPiece hu hw)
  have hτ0 : ∀ p : ℕ, (if Even p then q else r) ≠ 0 := fun p => by split_ifs <;> assumption
  choose θ _ _ x y _ _ hwin using fun p =>
    hT.exists_torus_winding (hτ0 p) (hM _ (hτ0 p)) (hpiece p)
  set z : ℕ → ℤ := fun p =>
    α (if Even p then q else r) * x p + β (if Even p then q else r) * y p with hz
  obtain ⟨φ, n, hconj⟩ := horbit N ν z hν hν2 fun p => ⟨hτ0 p, hpiece p, hwin p⟩
  replace hconj : IsConj ((List.range (2 * N)).map fun p =>
      of (if Even p then 0 else 1 : Fin 2) ^ z p).prod
        (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)) := by
    convert hconj using 4 with p
    by_cases g : Even p <;> simp [g, Ne.symm hqr]
  have hpq : ∀ i, F.IsPiece (fun t => (γ t : M)) q (ν (2 * i)) (ν (2 * i + 1)) ∧
      HasWinding (W q) (fun t => (γ t : M)) (ν (2 * i)) (ν (2 * i + 1)) (z (2 * i)) := fun i => by
    have h₁ := hpiece (2 * i)
    have h₂ : HasWinding (W (if Even (2 * i) then q else r)) (fun t => (γ t : M)) (ν (2 * i))
      (ν (2 * i + 1)) (z (2 * i)) := hwin _
    rw [if_pos (even_two_mul i)] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hpr : ∀ i, F.IsPiece (fun t => (γ t : M)) r (ν (2 * i + 1)) (ν (2 * i + 1 + 1)) ∧
      HasWinding (W r) (fun t => (γ t : M)) (ν (2 * i + 1)) (ν (2 * i + 1 + 1))
        (z (2 * i + 1)) := fun i => by
    have h₁ := hpiece (2 * i + 1)
    have h₂ : HasWinding (W (if Even (2 * i + 1) then q else r)) (fun t => (γ t : M))
      (ν (2 * i + 1)) (ν (2 * i + 1 + 1)) (z (2 * i + 1)) := hwin _
    rw [if_neg (Nat.not_even_two_mul_add_one i)] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hzr : ∀ i, z (2 * i + 1) ≠ 0 := fun i => by
    obtain ⟨_, -, -, _, -, h⟩ :=
      hT.winding_of_return hr (hM r hr) hβr hcr hk hj hc hu hw hre (hpr i).1
    exact (h _ (hpr i).2).1
  have hlocate := fun {k' s t c'} => hT.exists_piece_of_passage (z := z) (N := N) (k' := k')
    (s := s) (t := t) (c' := c') hq hr hqr (hM r hr) hβr hcr hk hj hc hu hw hre hν2 hpiece
    fun i => (hpr i).2
  obtain ⟨i₀, hi₀, -, -, hi₀z⟩ := hlocate hk hc hu hw
  replace hi₀z : β r ∣ z (2 * i₀ + 1) := hi₀z.2 hre.symm
  -- the windings in `q` are units
  obtain ⟨hn, hunit⟩ : n ≠ 0 ∧ ∀ i < N, z (2 * i) = 1 ∨ z (2 * i) = -1 := by
    refine unit_exponents_of_commutator hN (fun i _ => hqne _ _ _ (hpq i).1 (hpq i).2)
      (fun i _ => hzr i) ⟨i₀, hi₀, fun h1 => ?_⟩ hconj
    obtain ⟨t, ht⟩ := hi₀z
    rw [ht, Int.natAbs_mul] at h1
    have := Nat.eq_one_of_mul_eq_one_right h1
    omega
  -- the pieces in the bands of the two parts
  have hkp : stripPart (k - 1) = q := stripPart_pred hq hqr hk
  have hlev : ∀ k', stripPart k' = q →
      HasLevel (F.crossingEnds γ k') e ∧ HasLevel (F.crossingEnds γ k') (e + 1) := fun k' hk' =>
    have h := F.crossingEnds_eq_of_stripPart (γ := γ) (hk'.trans hkq.symm)
    ⟨h ▸ he₀, h ▸ he₁⟩
  set φq : Fin (2 * N) → ℝ := fun i => F.dividingPlace (k - 1) (γ (ν i)) with hφq
  set φr : Fin (2 * N) → ℝ := fun i => F.dividingPlace k (γ (ν i)) with hφr
  have hbq : ∀ p : Fin N, ∃ x₁ y₁ a₁ b₁,
      IsBandPiece (F.arcEnds γ (k - 1) false true) (F.backEnds γ (k - 1)) x₁ y₁ a₁ b₁ ∧
      (((∃ l : ℤ, φq ⟨2 * p, by omega⟩ = a₁ + l) ∧ (∃ l : ℤ, φq ⟨2 * p + 1, by omega⟩ = b₁ + l) ∧
          z (2 * p) = α q * x₁ + β q * y₁) ∨
        ((∃ l : ℤ, φq ⟨2 * p + 1, by omega⟩ = a₁ + l) ∧ (∃ l : ℤ, φq ⟨2 * p, by omega⟩ = b₁ + l) ∧
          z (2 * p) = -(α q * x₁ + β q * y₁))) := by
    intro p
    obtain ⟨h₁, h₂⟩ := hpq p
    have hzu := hunit p p.2
    obtain ⟨x₁, y₁, a₁, b₁, hbp, hcase⟩ := hT.exists_bandPiece hq (hM q hq) hkp (hlev _ hkp).1
      (fun hk' h' => hT.notMem_spots_of_levels (hlev _ hk').1 (hlev _ hk').2 h') h₁
      fun θ' x' y' hθ' hθ'G hx' _ hw' => by
        have h2 := abs_le.1 (hT.abs_crossed_le_two hq (hM q hq) hkp (hlev _ hkp).1 (hlev _ hkp).2
          h₁ hθ' hθ'G hx' (h₁.le_add_one hper))
        have hzz := h₂.unique h₁.lt.le hw'
        rw [hβq] at hzz
        rw [abs_le]
        by_contra hbad
        have hev : x' = 2 ∨ x' = -2 := by omega
        rcases hev with rfl | rfl <;> omega
    exact ⟨x₁, y₁, a₁, b₁, hbp, hcase.imp (fun g => ⟨g.1, g.2.1, h₂.unique h₁.lt.le g.2.2⟩)
      fun g => ⟨g.1, g.2.1, h₂.unique h₁.lt.le g.2.2⟩⟩
  have hbr : ∀ p : Fin N, ∃ x₁ y₁ a₁ b₁,
      IsBandPiece (F.arcEnds γ k false true) (F.backEnds γ k) x₁ y₁ a₁ b₁ ∧
      (((∃ l : ℤ, φr ⟨2 * p + 1, by omega⟩ = a₁ + l) ∧
          (∃ l : ℤ, φr ⟨(2 * p + 2) % (2 * N), Nat.mod_lt _ (by omega)⟩ = b₁ + l) ∧
          z (2 * p + 1) = α r * x₁ + β r * y₁) ∨
        ((∃ l : ℤ, φr ⟨(2 * p + 2) % (2 * N), Nat.mod_lt _ (by omega)⟩ = a₁ + l) ∧
          (∃ l : ℤ, φr ⟨2 * p + 1, by omega⟩ = b₁ + l) ∧
          z (2 * p + 1) = -(α r * x₁ + β r * y₁))) := by
    intro p
    obtain ⟨h₁, h₂⟩ := hpr p
    have hend : γ (ν ((2 * p + 2) % (2 * N))) = γ (ν (2 * p + 1 + 1)) := by
      rcases Nat.lt_or_ge (2 * (p : ℕ) + 2) (2 * N) with g | g
      · rw [Nat.mod_eq_of_lt g]
      · rw [show 2 * (p : ℕ) + 1 + 1 = 2 * N by omega, Nat.mod_self, hν2]
        exact (hT.isCrossingCircle.periodic _).symm
    obtain ⟨x₁, y₁, a₁, b₁, hbp, hcase⟩ := hT.exists_bandPiece hr (hM r hr) hk hj
      (fun hk' h' h'' => hT.notMem_spots_of_return hj hc hu hw hre (hk'.trans hk.symm) h' h'')
      h₁ fun θ' x' _ hθ' hθ'G hx' _ _ =>
        hT.abs_crossed_le_one_of_return hr (hM r hr) hk hj hc hu hw hre h₁ hθ' hθ'G hx'
    simp only [φr, hend]
    exact ⟨x₁, y₁, a₁, b₁, hbp, hcase.imp (fun g => ⟨g.1, g.2.1, h₂.unique h₁.lt.le g.2.2⟩)
      fun g => ⟨g.1, g.2.1, h₂.unique h₁.lt.le g.2.2⟩⟩
  have hD' : ∀ p, (γ (ν p) : M) ∈ D' := fun p => (hpiece p).start_mem
  have hinj := fun j => injective_cutPlace hT (m := 2 * N) hν hν2 hD' j
  obtain ⟨sq, tq, xq, yq, cq, jq, q₀, q₁, q₂, hstq, horq, hcq, hqsum, hqslot⟩ :=
    (hT.isBandChords (k := k - 1)).exists_end_slots (φ := φq) (hinj (k - 1)) (bijective_pairs N) hbq
  obtain ⟨sr, tr, xr, yr, cr, jr, r₀, r₁, r₂, hstr, horr, hcr', hrsum, hrslot⟩ :=
    (hT.isBandChords (k := k)).exists_end_slots (φ := φr) (hinj k) (bijective_turns N) hbr
  rw [Fintype.card_fin] at hqsum hrsum
  simp only [Fintype.card_fin] at hqslot
  have hyq : ∀ p, xq p = 1 ∧ (yq p = e ∨ yq p = e + 1) := fun p => by
    obtain ⟨o, m, i, -, -, -, h⟩ := hqslot p
    have := hunit p p.2
    have hzz : z (2 * p) = α q * xq p + β q * yq p ∨ z (2 * p) = -(α q * xq p + β q * yq p) :=
      (horq p).imp (·.2.2) (·.2.2)
    rw [hβq] at hzz
    have hx : xq p = 1 ∨ xq p = 0 ∧ yq p = 1 := by omega
    rcases hx with g | ⟨g, g'⟩ <;> rw [g] at hzz ⊢
    · exact ⟨rfl, by omega⟩
    · omega
  -- no piece of `q` goes round a slit
  obtain rfl : q₂ = 0 := by
    have hlt' : ∀ p, circleSlot φq cq (sq p) < q₀ + q₁ := fun p => by
      obtain ⟨o, m, i, hi, h₁, -, h₃⟩ := hqslot p
      have := (hyq p).1
      omega
    have := Finset.card_le_card_of_injOn (fun p => circleSlot φq cq (sq p)) (s := Finset.univ)
      (t := Finset.range (q₀ + q₁)) (fun p _ => Finset.mem_coe.2 (Finset.mem_range.2 (hlt' p)))
      (Injective.injOn fun p p' g => by
        have := hstq.injective (a₁ := .inl p) (a₂ := .inl p') (injective_circleSlot hcq g)
        simpa using this)
    simp at this
    omega
  obtain ⟨σ, bh, hσ, hbh, hhalf⟩ := exists_half_slots
    (S := fun p => circleSlot φq cq (sq p)) (T := fun p => circleSlot φq cq (tq p)) hqsum rfl
    (fun p => (hyq p).2) hqslot
  have hψ : ∀ i, ∃ l : ℤ, φq i = -φr i + l := fun i => by
    obtain ⟨l, hl⟩ := F.exists_dividingPlace_succ (k - 1) (γ (ν i)).2
      (fun h => hT.triple _ h (hD' i)) (hD' i)
    rw [sub_add_cancel] at hl
    exact ⟨l, by simp only [φq, φr]; linarith⟩
  obtain ⟨s', hs', u', hu', hloops⟩ := exists_partLoops_reflect (by simp) (by simp) hN hcr' hψ cq
    hrsum hrslot (α r) (β r)
  have hndvd : ¬β r ∣ α r := fun hd => by
    have := Int.isUnit_iff.1 (hcr.isUnit_of_dvd' (x := β r) hd dvd_rfl)
    omega
  -- a piece of `r` across is no multiple of the multiplicity, one round is
  have hxr : ∀ p : Fin N, xr p = 1 ∧ ¬β r ∣ z (2 * p + 1) ∨ xr p = 0 ∧ β r ∣ z (2 * p + 1) :=
    fun p => by
    obtain ⟨_, _, _, -, -, -, h⟩ := hrslot p
    have hzz : β r ∣ z (2 * p + 1) ↔ β r ∣ α r * xr p + β r * yr p := by
      rcases horr p with ⟨-, -, g⟩ | ⟨-, -, g⟩ <;> rw [g]
      exact dvd_neg
    rw [hzz, dvd_add_left (dvd_mul_right _ _)]
    rcases h with ⟨-, -, g, -⟩ | ⟨-, -, g, -⟩ | ⟨-, -, g, -⟩ <;> rw [g] <;> simp [hndvd]
  have hm₀₁ : 3 ≤ r₁ + r₀ := by
    have hloc : ∀ m : Fin 3, ∃ (i : Fin N) (l : ℤ), ν (2 * i + 1) = F₃ m + l ∧
        ¬β r ∣ z (2 * i + 1) := fun m => by
      obtain ⟨k₁, t₁, c₁, hk₁, hc₁, hs₁, hs₂, hne⟩ := hF₃ m
      obtain ⟨i, hi, l, hl, hd⟩ := hlocate hk₁ hc₁ hs₁ hs₂
      exact ⟨⟨i, hi⟩, l, hl, fun g => hne (hd.1 g).symm⟩
    choose i l hl hd using hloc
    have hv : ∀ m, circleSlot φr cr (sr (i m)) < r₀ + r₁ := fun m => by
      obtain ⟨o, mm, ii, hii, h₁, -, h₃⟩ := hrslot (i m)
      have := (hxr (i m)).resolve_right fun g => hd m g.2
      omega
    have := Finset.card_le_card_of_injOn (fun m => circleSlot φr cr (sr (i m))) (s := Finset.univ)
      (t := Finset.range (r₀ + r₁)) (fun m _ => Finset.mem_coe.2 (Finset.mem_range.2 (hv m)))
      (Injective.injOn fun m m' g => hsep m m' (l m' - l m) <| by
        have e₁ : i m = i m' := by
          simpa using hstr.injective (a₁ := .inl (i m)) (a₂ := .inl (i m'))
            (injective_circleSlot hcr' g)
        have e₂ := hl m
        rw [e₁, hl m'] at e₂
        push_cast
        linarith)
    simp at this
    omega
  have hm₂ : 0 < r₂ := by
    obtain ⟨o, m, i, hi, -, -, h₃⟩ := hrslot ⟨i₀, hi₀⟩
    have := (hxr ⟨i₀, hi₀⟩).resolve_left fun g => g.2 hi₀z
    omega
  let S : ℕ → ℕ := fun i => if h : i < 2 * N then slotShift N σ (circleSlot φq cq ⟨i, h⟩) else 0
  have hS : ∀ (i : Fin (2 * N)) {m : ℕ}, (i : ℕ) = m →
      S m = slotShift N σ (circleSlot φq cq i) := fun i m g => by
    subst g
    simp [S, i.2]
  have hlt : ∀ i, circleSlot φq cq i < 2 * N := fun i => by simpa using circleSlot_lt φq cq i
  refine false_of_slotWord φ hn hbh (slotShift_lt hσ hs') (show r₁ + r₀ + r₂ = N by omega) hm₀₁
    hm₂ (show 3 ≤ |β r| by rw [abs_of_nonneg (by omega)]; exact hβr) (hu' hndvd) (S := S) (z := z)
    ?_ ?_ ?_ hconj
  · intro i hi i' hi' g
    simp only [S, dif_pos (show i < 2 * N from hi), dif_pos (show i' < 2 * N from hi')] at g
    simpa using injective_circleSlot hcq
      (injOn_slotShift hσ (show _ < 2 * N from hlt _) (show _ < 2 * N from hlt _) g)
  · intro p hp
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hhalf ⟨p, hp⟩
    obtain ⟨hx', hy'⟩ := hyq ⟨p, hp⟩
    have hu₁ := hunit p hp
    rw [hS ⟨2 * p, by omega⟩ rfl, hS ⟨2 * p + 1, by omega⟩ rfl]
    rcases horq ⟨p, hp⟩ with ⟨g₁, g₂, g⟩ | ⟨g₁, g₂, g⟩ <;> simp only at g g₁ g₂ <;>
      simp only [g₁, g₂] at h₁ h₂ h₃ h₄ h₅ h₆ <;> rw [hx', hβq] at g
    · refine ⟨h₃, h₁, ?_⟩
      rcases hy' with e₁ | e₁
      · exact .inr ⟨(h₆ e₁).2, by omega⟩
      · exact .inl ⟨(h₅ e₁).1, by omega⟩
    · refine ⟨h₄, h₂, ?_⟩
      rcases hy' with e₁ | e₁
      · exact .inl ⟨(h₆ e₁).1, by omega⟩
      · exact .inr ⟨(h₅ e₁).2, by omega⟩
  · intro p hp
    rw [hS ⟨2 * p + 1, by omega⟩ rfl, hS ⟨(2 * p + 2) % (2 * N), Nat.mod_lt _ (by omega)⟩ rfl]
    refine IsPartLoop.shift hσ (by omega) hs' ?_
    rcases horr ⟨p, hp⟩ with ⟨g₁, g₂, g⟩ | ⟨g₁, g₂, g⟩ <;> simp only at g g₁ g₂
    · have := (hloops ⟨p, hp⟩).1
      rw [g₁, g₂] at this
      rwa [g]
    · have := (hloops ⟨p, hp⟩).2
      rw [g₁, g₂] at this
      rwa [g]

end IsTautCircle

end Manifold3.SeifertIsotopy.LevelFrame

end
