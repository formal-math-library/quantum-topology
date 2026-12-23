/-
Arcs which avoid given classes of axes.
-/
import Canon.Lemmas.Surface.CurveGraph.AxisCoord

/-!
# Arcs avoiding axes

If two crossing pairs of cusps are separated by no axis of a family, then neither are their
corners, so unicorn arcs avoid what both arcs avoid. A family of axes which do not cross and are
permuted by their own matrices leaves a pair of cusps unseparated: take the nearest of the axes
separating two cusps and translate the first cusp along it. A pair with the least determinant is
a simple one, by Plücker's relation, so one axis, or two which do not cross, are avoided by an arc.

* `Surface.SameSide.corner`, `arcAvoids_of_mem_unicornSet`.
* `Surface.exists_arcAvoids`, `exists_arcAvoids_of_adj`.
-/

open scoped MatrixGroups
open FareySet FareySet.Modular

namespace Surface

variable {Γ : Subgroup SL(2, ℤ)} {γ δ : SL(2, ℤ)} {c d : AxisClass Γ}

/-- Two pairs of cusps cross exactly when the four determinants alternate in sign. -/
theorem cr_iff_det {s t : Cusp × Cusp} : Cr s t ↔
    Modular.det (vec s.1) (vec s.2) ≠ 0 ∧
      Modular.det (vec s.1) (vec t.1) * Modular.det (vec s.2) (vec t.2) *
        (Modular.det (vec s.1) (vec t.2) * Modular.det (vec s.2) (vec t.1)) < 0 := by
  have hdet : ∀ x y z, (modularPlacement (⊤ : Subgroup SL(2, ℤ))).det x y z =
      ((Modular.det (vec x) (vec y) * Modular.det (vec y) (vec z) *
        Modular.det (vec z) (vec x) : ℤ) : ℝ) := fun x y z => det3_conic _ _ _
  rw [(modularPlacement (⊤ : Subgroup SL(2, ℤ))).cr_iff, hdet, hdet, ← Int.cast_mul,
    Int.cast_lt_zero, det_swap (vec s.1) (vec t.1), det_swap (vec s.1) (vec t.2)]
  set D := Modular.det (vec s.1) (vec s.2)
  set A := Modular.det (vec s.1) (vec t.1)
  set B := Modular.det (vec s.2) (vec t.2)
  set A' := Modular.det (vec s.1) (vec t.2)
  set B' := Modular.det (vec s.2) (vec t.1)
  have e : D * B' * -A * (D * B * -A') = D * D * (A * B * (A' * B')) := by ring
  rw [e, mul_neg_iff]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, -⟩)
    · exact ⟨fun h0 => by simp [h0] at h, h'⟩
    · exact absurd h (mul_self_nonneg D).not_gt
  · exact fun ⟨h, h'⟩ => Or.inl ⟨mul_self_pos.2 h, h'⟩

/-- The corners of crossing pairs lie on the side of the pairs. -/
theorem SameSide.corner {s t : Cusp × Cusp} (hγ : 2 < |γ 0 0 + γ 1 1|) (hx : Cr s t)
    (hs : SameSide γ s.1 s.2) (ht : SameSide γ t.1 t.2) : SameSide γ s.1 t.1 := by
  obtain ⟨hD, hX⟩ := cr_iff_det.1 hx
  set u := vec s.1
  set w := vec s.2
  -- write `v` on the basis `u`, `w`
  obtain ⟨L, hL⟩ : ∃ L : ℤ, ∀ v : ℤ × ℤ, Modular.det u w ^ 2 * axisForm γ v =
      Modular.det w v ^ 2 * axisForm γ u + Modular.det u v ^ 2 * axisForm γ w -
        Modular.det u v * Modular.det w v * L :=
    ⟨2 * γ 1 0 * (u.1 * w.1) + (γ 1 1 - γ 0 0) * (u.1 * w.2 + u.2 * w.1) -
      2 * γ 0 1 * (u.2 * w.2), fun v => by simp only [axisForm_eq, Modular.det]; ring⟩
  by_contra hn
  rw [not_sameSide_iff hγ] at hn
  set qu := axisForm γ u
  set qw := axisForm γ w
  set α := Modular.det u (vec t.1) * Modular.det w (vec t.1)
  set β := Modular.det u (vec t.2) * Modular.det w (vec t.2)
  have hαβ : α * β < 0 := by
    have : α * β = Modular.det u (vec t.1) * Modular.det w (vec t.2) *
        (Modular.det u (vec t.2) * Modular.det w (vec t.1)) := by ring
    rwa [this]
  -- the values at the ends of `t` are of the sign opposite to that at `u`
  have hq : ∀ v : Cusp, qu * axisForm γ (vec v) < 0 →
      0 < Modular.det u (vec v) * Modular.det w (vec v) * (L * qu) := fun v hv => by
    have h := hL (vec v)
    have h1 : 0 ≤ Modular.det w (vec v) ^ 2 * (qu * qu) :=
      mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    have h2 : 0 ≤ Modular.det u (vec v) ^ 2 * (qu * qw) := mul_nonneg (sq_nonneg _) hs.le
    have h3 : Modular.det u w ^ 2 * (qu * axisForm γ (vec v)) < 0 :=
      mul_neg_of_pos_of_neg (pow_two_pos_of_ne_zero hD) hv
    have h4 : qu * (Modular.det u w ^ 2 * axisForm γ (vec v)) = qu * _ := congrArg _ h
    linarith
  have hn2 : qu * axisForm γ (vec t.2) < 0 := by
    rw [← not_sameSide_iff hγ (x := s.1)] at hn ⊢
    exact fun h => hn (h.trans ht.symm)
  have := mul_pos (hq _ hn) (hq _ hn2)
  have e : α * (L * qu) * (β * (L * qu)) = α * β * (L * qu) ^ 2 := by ring
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hαβ.le (sq_nonneg (L * qu))]

/-- The ends of the pair are separated by no axis of the classes. -/
def Unseparated (S : Set (AxisClass Γ)) (s : Cusp × Cusp) : Prop :=
  ∀ c ∈ S, ∀ γ, IsAxisOf γ c → SameSide γ s.1 s.2

variable {S : Set (AxisClass Γ)} {s t : Cusp × Cusp}

/-- Translates of an unseparated pair are unseparated. -/
theorem Unseparated.smul (h : Unseparated S s) (g : deckGroup Γ) : Unseparated S (g • s) := by
  intro c hc γ hγ
  obtain ⟨k, hk, hg⟩ := exists_of_mem_deckGroup g
  rw [Prod.smul_fst, Prod.smul_snd, hg, hg, sameSide_conj_inv]
  simpa using h c hc _ (hγ.conj (Γ.inv_mem hk))

/-- Being unseparated depends only on the unordered pair. -/
theorem Unseparated.of_samePair (h : Unseparated S s) (e : SamePair t s) : Unseparated S t := by
  rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> intro c hc γ hγ <;> rw [e1, e2]
  exacts [h c hc γ hγ, (h c hc γ hγ).symm]

/-- An arc avoids a family of axes exactly when its lift is unseparated. -/
theorem arcAvoids_iff_unseparated {q : ArcOrbit Cusp (deckGroup Γ)} (hs : IsLift s q) :
    (∀ c ∈ S, ArcAvoids q c) ↔ Unseparated S s := by
  refine ⟨fun h c hc γ hγ => h c hc s hs γ hγ, fun h c hc t ht γ hγ => ?_⟩
  obtain ⟨g, e, -⟩ := hs.exists_smul ht
  exact (h.smul g).of_samePair e c hc γ hγ

/-- Unicorn arcs avoid what both arcs avoid. -/
theorem arcAvoids_of_mem_unicornSet (P : Placement (deckGroup Γ) Cusp)
    {q r f : ArcOrbit Cusp (deckGroup Γ)} (hq : ArcAvoids q c) (hr : ArcAvoids r c)
    (hf : f ∈ P.unicornSet q r) : ArcAvoids f c := by
  obtain ⟨s, t, x, hs, ht, hx, g, e⟩ := hf
  have hs' : Unseparated {c} s := (arcAvoids_iff_unseparated hs).1 (by simpa using hq)
  have ht' : Unseparated {c} t := (arcAvoids_iff_unseparated ht).1 (by simpa using hr)
  have : Unseparated {c} (g • x) := by
    rcases e with e | e | ⟨h, hu, e⟩
    · exact hs'.of_samePair e
    · exact ht'.of_samePair e
    · refine Unseparated.of_samePair (fun c' hc γ hγ => ?_) e
      exact SameSide.corner hγ.hyperbolic hu.1 (hs' c' hc γ hγ) ((ht'.smul h) c' hc γ hγ)
  simpa using (arcAvoids_iff_unseparated (hx.smul g)).2 this

/-- A family of axes which do not cross and are permuted by their matrices leaves two cusps
unseparated. -/
theorem exists_pair_sameSide {L : Set SL(2, ℤ)} {T : ℤ}
    (htr : ∀ δ ∈ L, 2 < |δ 0 0 + δ 1 1| ∧ |δ 0 0 + δ 1 1| ≤ T)
    (hconj : ∀ δ ∈ L, ∀ ε ∈ L, δ⁻¹ * ε * δ ∈ L)
    (hcross : ∀ δ ∈ L, ∀ ε ∈ L, ¬ AxesCross δ ε) :
    ∃ x y : Cusp, x ≠ y ∧ ∀ δ ∈ L, SameSide δ x y := by
  set N := {δ ∈ L | 0 < δ 1 0 * δ 0 1}
  have hfin : N.Finite := by
    set I := Set.Icc (-(T * T)) (T * T)
    have hI : I.Finite := Set.finite_Icc _ _
    refine Set.Finite.of_finite_image (f := fun δ : SL(2, ℤ) => ((δ 0 0, δ 0 1), (δ 1 0, δ 1 1)))
      (((hI.prod hI).prod (hI.prod hI)).subset ?_) fun δ _ ε _ e => ?_
    · rintro _ ⟨δ, ⟨hδ, hbc⟩, rfl⟩
      obtain ⟨h2, hT⟩ := htr δ hδ
      have hd := δ.det_coe
      rw [Matrix.det_fin_two] at hd
      have hT' := abs_le.1 hT
      have hTT : T ≤ T * T := le_mul_of_one_le_left (by linarith) (by linarith)
      have hb := abs_le_abs_mul_self_of_ne_zero (X := δ 0 1) (left_ne_zero_of_mul hbc.ne')
      have hc := abs_le_abs_mul_self_of_ne_zero (X := δ 1 0) (right_ne_zero_of_mul hbc.ne')
      have hbc' : δ 0 1 * δ 1 0 ≤ T * T := by
        nlinarith [sq_nonneg (δ 0 0 - δ 1 1), sq_abs (δ 0 0 + δ 1 1),
          mul_le_mul hT hT (abs_nonneg _) (by linarith)]
      rw [abs_of_pos (by linarith : 0 < δ 0 1 * δ 1 0)] at hb
      rw [abs_of_pos hbc] at hc
      have ha : |δ 0 0| ≤ T ∧ |δ 1 1| ≤ T := by
        have hp : 0 < δ 0 0 * δ 1 1 := by linarith
        rcases mul_pos_iff.1 hp with ⟨h, h'⟩ | ⟨h, h'⟩ <;> constructor <;> rw [abs_le] <;>
          constructor <;> linarith
      simp only [I, Set.mem_prod, Set.mem_Icc, ← abs_le]
      exact ⟨⟨ha.1.trans hTT, hb.trans hbc'⟩, hc.trans (by linarith), ha.2.trans hTT⟩
    · simp only [Prod.mk.injEq] at e
      exact Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [e])
  rcases N.eq_empty_or_nonempty with hN | hN
  · refine ⟨infty, ofRat 0, Development.infty_ne_ofRat_zero, fun δ hδ => ?_⟩
    have hδN : δ 1 0 * δ 0 1 < 0 :=
      lt_of_le_of_ne (not_lt.1 fun h => hN.subset ⟨hδ, h⟩)
        (mul_ne_zero (offDiag_ne_zero (htr δ hδ).1).1 (offDiag_ne_zero (htr δ hδ).1).2)
    rw [SameSide, vec_infty, vec_ofRat, axisForm_eq, axisForm_eq]
    simp
    linarith
  obtain ⟨δ, hδN, hmax⟩ := hfin.exists_maximalFor axisHi _ hN
  obtain ⟨hδ, hbc⟩ := hδN
  have hδh := (htr δ hδ).1
  -- membership in `N` says that the ends are on both sides of `0`
  have hmem : ∀ ε ∈ L, (0 < ε 1 0 * ε 0 1 ↔ axisLo ε < 0 ∧ 0 < axisHi ε) := fun ε hε => by
    have hεh := (htr ε hε).1
    have hlt := axisLo_lt_axisHi hεh
    have e : ((ε 1 0 * ε 0 1 : ℤ) : ℝ) = (ε 1 0 : ℝ) ^ 2 * (-(axisHi ε * axisLo ε)) := by
      push_cast
      linear_combination (ε 1 0 : ℝ) * axisHi_mul_axisLo hεh
    rw [← Int.cast_pos (R := ℝ), e, mul_pos_iff_of_pos_left
      (pow_two_pos_of_ne_zero (offDiag_cast_ne_zero hεh)), neg_pos, mul_neg_iff]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> constructor <;> linarith
    · exact fun h => Or.inl ⟨h.2, h.1⟩
  obtain ⟨hlo, hhi⟩ := (hmem δ hδ).1 hbc
  refine ⟨infty, δ • infty, fun e => ?_, fun ε hε => ?_⟩
  · rw [Development.smul_infty, ofVec_of_ne_zero (offDiag_ne_zero hδh).1] at e
    exact ofRat_ne_infty _ e.symm
  by_contra hn
  have hεh := (htr ε hε).1
  have hε' := hconj δ hδ ε hε
  set ε' := δ⁻¹ * ε * δ with hε'def
  have hval : ∀ r, axisValue δ r = 0 →
      axisValue ε' r = (δ 1 0 * r + δ 1 1) ^ 2 * axisValue ε r := fun r hr => by
    have e : δ * ε' * δ⁻¹ = ε := by rw [hε'def]; group
    have h := fun v => (axisForm_conj δ ε' v).symm.trans (by rw [e])
    have h1 : axisForm ε' (1, 0) = axisForm ε (act δ (1, 0)) := h _
    have h2 : axisForm ε' (0, 1) = axisForm ε (act δ (0, 1)) := h _
    have h3 : axisForm ε' (1, 1) = axisForm ε (act δ (1, 1)) := h _
    simp only [axisForm_eq, act] at h1 h2 h3
    rify at h1 h2 h3
    simp only [axisValue] at hr ⊢
    linear_combination (r ^ 2 - r) * h1 + (1 - r) * h2 + r * h3 -
      ((ε 1 0 : ℝ) * ((δ 0 0 * r + δ 0 1) + r * (δ 1 0 * r + δ 1 1)) +
        ((ε 1 1 : ℝ) - ε 0 0) * (δ 1 0 * r + δ 1 1)) * hr
  by_cases hz : axisValue ε (axisHi δ) * axisValue ε (axisLo δ) = 0
  · refine hn ((sameSide_congr hδh hεh ?_ _ _).1 (sameSide_smul_self hδh _))
    rcases mul_eq_zero.1 hz with h | h
    exacts [commute_of_axisValue_eq_zero hδh (axisValue_axisHi hδh) h,
      commute_of_axisValue_eq_zero hδh (axisValue_axisLo hδh) h]
  have hpos : 0 < axisValue ε (axisHi δ) * axisValue ε (axisLo δ) :=
    lt_of_le_of_ne (not_lt.1 fun h => hcross δ hδ ε hε ((axesCross_iff_axisValue hδh ε).2 h))
      (Ne.symm hz)
  -- one of `ε`, `ε'` encloses the axis of `δ` and is nearer to `∞`
  have hsep : ∀ η ∈ L, (η 1 0 : ℝ) * axisValue η (axisHi δ) < 0 →
      (η 1 0 : ℝ) * axisValue η (axisLo δ) < 0 → False := fun η hη h1 h2 => by
    have hηh := (htr η hη).1
    have hlt := axisLo_lt_axisHi hηh
    have key : ∀ r, (η 1 0 : ℝ) * axisValue η r < 0 → axisLo η < r ∧ r < axisHi η := fun r h => by
      rw [axisValue_self hηh, ← mul_assoc, ← mul_assoc] at h
      by_contra hc
      have : 0 ≤ (r - axisHi η) * (r - axisLo η) := by
        rcases not_and_or.1 hc with h' | h' <;> rw [not_lt] at h'
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · exact mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg (mul_self_nonneg (η 1 0 : ℝ)) this]
    obtain ⟨k1, k2⟩ := key _ h1
    obtain ⟨k3, k4⟩ := key _ h2
    exact k2.not_ge (hmax (j := η) ⟨hη, (hmem η hη).2 ⟨k3.trans hlo, hhi.trans k2⟩⟩ k2.le)
  have hopp : (ε 1 0 : ℝ) * ε' 1 0 < 0 := by
    rw [not_sameSide_iff hεh] at hn
    have e : δ * ε' * δ⁻¹ = ε := by rw [hε'def]; group
    have h := axisForm_conj_smul δ ε' infty
    rw [e] at h
    rw [h, vec_infty, axisForm_eq, axisForm_eq] at hn
    simp at hn
    exact_mod_cast hn
  have hsq : ∀ r, axisValue δ r = 0 → 0 < ((δ 1 0 : ℝ) * r + δ 1 1) ^ 2 := by
    intro r hr
    refine pow_two_pos_of_ne_zero fun h => ?_
    have hd : (δ 0 0 : ℝ) * δ 1 1 - δ 0 1 * δ 1 0 = 1 := by
      have := δ.det_coe
      rw [Matrix.det_fin_two] at this
      exact_mod_cast this
    simp only [axisValue] at hr
    have : (δ 0 0 : ℝ) * r + δ 0 1 = 0 := by linear_combination r * h - hr
    have : (1 : ℝ) = 0 := by linear_combination (δ 0 0 : ℝ) * h - (δ 1 0 : ℝ) * this - hd
    simp at this
  have hh := left_ne_zero_of_mul hpos.ne'
  have hflip : ∀ {q p : ℝ}, 0 < (ε 1 0 : ℝ) * q → 0 < p → (ε' 1 0 : ℝ) * (p * q) < 0 :=
    fun {q p} hq hp => by
      by_contra hc
      nlinarith [mul_nonneg hq.le (not_lt.1 hc),
        mul_neg_of_neg_of_pos hopp (mul_pos hp (sq_pos_of_ne_zero (right_ne_zero_of_mul hq.ne')))]
  rcases lt_or_gt_of_ne (mul_ne_zero (offDiag_cast_ne_zero hεh) hh) with h | h
  · exact hsep ε hε h (by nlinarith [sq_pos_of_ne_zero (offDiag_cast_ne_zero hεh)])
  · refine hsep ε' hε' ?_ ?_
    · rw [hval _ (axisValue_axisHi hδh)]
      exact hflip h (hsq _ (axisValue_axisHi hδh))
    · rw [hval _ (axisValue_axisLo hδh)]
      refine hflip ((pos_iff_pos_of_mul_pos ?_).1 h) (hsq _ (axisValue_axisLo hδh))
      have := mul_pos (sq_pos_of_ne_zero (offDiag_cast_ne_zero hεh)) hpos
      linarith

/-- Unseparated pairs contain simple ones. -/
theorem exists_arcAvoids_all (hΓ : IsModularSurfaceGroup Γ) (hs : s.1 ≠ s.2)
    (h : Unseparated S s) : ∃ q : ArcOrbit Cusp (deckGroup Γ), ∀ c ∈ S, ArcAvoids q c := by
  have := hΓ.isFareyAction
  classical
  set D := fun p : Cusp × Cusp => (Modular.det (vec p.1) (vec p.2)).natAbs
  have hex : ∃ n, ∃ p : Cusp × Cusp, p.1 ≠ p.2 ∧ Unseparated S p ∧ D p = n := ⟨_, s, hs, h, rfl⟩
  obtain ⟨p, hp, hpu, hpn⟩ := Nat.find_spec hex
  have hsimple : IsSimplePair (deckGroup Γ) s(p.1, p.2) := by
    refine ⟨by simpa using hp, fun g hx => ?_⟩
    rw [map_smul_pair] at hx
    set t := g • p
    obtain ⟨hD, hX⟩ := cr_iff_det.1 hx
    have hmin : ∀ r : Cusp × Cusp, r.1 ≠ r.2 → Unseparated S r → D p ≤ D r :=
      fun r h1 h2 => hpn ▸ Nat.find_min' hex ⟨r, h1, h2, rfl⟩
    have hX1 := left_ne_zero_of_mul hX.ne
    have hu := hpu.smul g
    have h13 : Unseparated S (p.1, t.1) := fun c hc γ hγ =>
      SameSide.corner hγ.hyperbolic hx (hpu c hc γ hγ) (hu c hc γ hγ)
    have h24 : Unseparated S (p.2, t.2) := fun c hc γ hγ =>
      ((hpu c hc γ hγ).symm.trans (h13 c hc γ hγ)).trans (hu c hc γ hγ)
    have k13 := hmin _ (fun e => left_ne_zero_of_mul hX1
      (by rw [show t.1 = p.1 from e.symm, det_self])) h13
    have k24 := hmin _ (fun e => right_ne_zero_of_mul hX1
      (by rw [show t.2 = p.2 from e.symm, det_self])) h24
    have hDt : D t = D p := by
      obtain ⟨k, -, hk⟩ := exists_of_mem_deckGroup g
      have hn : ∀ u v : ℤ × ℤ, Modular.det (-u) v = -Modular.det u v ∧
          Modular.det u (-v) = -Modular.det u v := fun u v =>
        ⟨by simp [Modular.det]; ring, by simp [Modular.det]; ring⟩
      simp only [D, t, Prod.smul_fst, Prod.smul_snd, hk]
      rcases isCoprime_vec_smul k p.1 with e | e <;> rcases isCoprime_vec_smul k p.2 with e' | e' <;>
        simp [e, e', (hn _ _).1, (hn _ _).2, det_act]
    have e := congrArg Int.natAbs (det_mul_det (vec p.1) (vec p.2) (vec t.1) (vec t.2))
    simp only [D] at hDt k13 k24
    rw [Int.natAbs_mul, hDt] at e
    have hlt : (Modular.det (vec p.1) (vec t.1) * Modular.det (vec p.2) (vec t.2)).natAbs <
        (Modular.det (vec p.1) (vec t.1) * Modular.det (vec p.2) (vec t.2) -
          Modular.det (vec p.1) (vec t.2) * Modular.det (vec p.2) (vec t.1)).natAbs := by
      rcases mul_neg_iff.1 hX with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    rw [← e, Int.natAbs_mul] at hlt
    exact (Nat.mul_le_mul k13 k24).not_gt hlt
  obtain ⟨q, hq⟩ := Placement.exists_isLift_eq isInnerPair_cusp hsimple
  exact ⟨q, (arcAvoids_iff_unseparated hq).2 hpu⟩

/-- A finite family of axes without crossings is avoided by some arc. -/
theorem exists_arcAvoids_of_not_cross (hΓ : IsModularSurfaceGroup Γ)
    (hS : S.Finite) (h : ∀ c ∈ S, ∀ d ∈ S, ∀ γ δ, IsAxisOf γ c → IsAxisOf δ d → ¬ AxesCross γ δ) :
    ∃ q : ArcOrbit Cusp (deckGroup Γ), ∀ c ∈ S, ArcAvoids q c := by
  choose a ha using fun c : AxisClass Γ => exists_isAxisOf c
  set L := {δ | ∃ c ∈ S, ∃ k ∈ Γ, δ = k * a c * k⁻¹}
  obtain ⟨T, hT⟩ := (hS.image fun c => |a c 0 0 + a c 1 1|).bddAbove
  have hax : ∀ δ ∈ L, ∃ c ∈ S, IsAxisOf δ c := by
    rintro _ ⟨c, hc, k, hk, rfl⟩
    exact ⟨c, hc, (ha c).conj hk⟩
  have htr : ∀ δ ∈ L, 2 < |δ 0 0 + δ 1 1| ∧ |δ 0 0 + δ 1 1| ≤ T := by
    rintro _ ⟨c, hc, k, hk, rfl⟩
    rw [trace_conj]
    exact ⟨(ha c).hyperbolic, hT ⟨c, hc, rfl⟩⟩
  have hconj : ∀ δ ∈ L, ∀ ε ∈ L, δ⁻¹ * ε * δ ∈ L := by
    intro δ hδ ε hε
    obtain ⟨c, -, hc⟩ := hax δ hδ
    obtain ⟨d, hd, k, hk, rfl⟩ := hε
    exact ⟨d, hd, δ⁻¹ * k, Γ.mul_mem (Γ.inv_mem hc.mem) hk, by group⟩
  obtain ⟨x, y, hxy, hside⟩ := exists_pair_sameSide htr hconj fun δ hδ ε hε => by
    obtain ⟨c, hc, hδc⟩ := hax δ hδ
    obtain ⟨d, hd, hεd⟩ := hax ε hε
    exact h c hc d hd δ ε hδc hεd
  refine exists_arcAvoids_all hΓ (s := (x, y)) hxy fun c hc γ hγ => ?_
  obtain ⟨-, k, hk, hcomm⟩ := (isAxisOf_iff (ha c)).1 hγ
  exact (sameSide_congr ((ha c).conj hk).hyperbolic hγ.hyperbolic hcomm _ _).1
    (hside _ ⟨c, hc, k, hk, rfl⟩)

/-- Two axes of one class do not cross. -/
theorem not_axesCross_of_isAxisOf {γ δ : SL(2, ℤ)} (hγ : IsAxisOf γ c) (hδ : IsAxisOf δ c) :
    ¬ AxesCross γ δ := by
  obtain ⟨-, k, hk, hcomm⟩ := (isAxisOf_iff hγ).1 hδ
  rw [axesCross_comm, ← axesCross_congr_left (hγ.conj hk).hyperbolic hδ.hyperbolic hcomm,
    axesCross_comm]
  exact hγ.1.2.2 k hk

/-- Every class is avoided by an arc. -/
theorem exists_arcAvoids (hΓ : IsModularSurfaceGroup Γ) (c : AxisClass Γ) :
    ∃ q : ArcOrbit Cusp (deckGroup Γ), ArcAvoids q c := by
  obtain ⟨q, hq⟩ := exists_arcAvoids_of_not_cross hΓ (Set.finite_singleton c) (by
    rintro _ rfl _ rfl γ δ
    exact not_axesCross_of_isAxisOf)
  exact ⟨q, hq c rfl⟩

/-- Adjacent classes are avoided by a common arc. -/
theorem exists_arcAvoids_of_adj (hΓ : IsModularSurfaceGroup Γ) (h : (axisGraph Γ).Adj c d) :
    ∃ q : ArcOrbit Cusp (deckGroup Γ), ArcAvoids q c ∧ ArcAvoids q d := by
  obtain ⟨q, hq⟩ := exists_arcAvoids_of_not_cross hΓ (S := {c, d}) (Set.toFinite _) (by
    have key : ∀ {γ δ}, IsAxisOf γ c → IsAxisOf δ d → ¬ AxesCross γ δ := fun hγ hδ => by
      simpa using ((axisGraph_adj_iff hγ hδ).1 h).2 1 Γ.one_mem
    rintro x (rfl | rfl) y (rfl | rfl) γ δ hγ hδ
    exacts [not_axesCross_of_isAxisOf hγ hδ, key hγ hδ, fun hx => key hδ hγ hx.symm,
      not_axesCross_of_isAxisOf hγ hδ])
  exact ⟨q, hq c (by simp), hq d (by simp)⟩

end Surface
