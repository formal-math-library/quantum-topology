/-
The linking number of a torus knot with its parallel on the torus.
-/
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Analysis.GaussLinking.TorusSlope
import Canon.Lemmas.Braid.Band
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# The framing number of the torus framing

On the torus of revolution with core radius `2` and tube radius `1` the curve that goes `m`
times around the axis and `n` times around the tube is, for coprime `m` and `n`, a closure of the
torus braid on `m` strands with `n` twists, and its linking number with its parallel on the torus
is `m n`.

## Main results

* `Braid.isClosure_torusBraid_of_revolution`: the curve is a closure of the torus braid.
* `Braid.linkingNumber_revolutionPair`: the linking number of the two parallel curves is `m n`.
* `Braid.exists_parallel_torus_pair`: the pair of parallel curves for every closure.
-/

open scoped Manifold ContDiff
open Real

namespace Braid

namespace ClosedBraid

variable {m : ℕ} {n : ℤ}

/-- The curve on a surface of revolution with the section `S`, that goes `m` times around the axis
while the parameter of the section increases by `n` times a full turn, starting at `c`. -/
noncomputable def revolutionCurve (S : ℝ → ℝ × ℝ) (m : ℕ) (n : ℤ) (c t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  cyl (S (n * t + c)) (m * t)

/-- The circle of radius `1` about the point at radius `2` in the half-plane. -/
noncomputable def sineSection (ψ : ℝ) : ℝ × ℝ :=
  (2 + sin ψ, cos ψ)

/-- A section which is periodic gives a closed curve. -/
theorem revolutionCurve_periodic {S : ℝ → ℝ × ℝ} (hS : Function.Periodic S (2 * π)) (m : ℕ)
    (n : ℤ) (c : ℝ) : Function.Periodic (revolutionCurve S m n c) (2 * π) := fun t => by
  have e : (n : ℝ) * (t + 2 * π) + c = n * t + c + (n : ℝ) * (2 * π) := by ring
  have e' : (m : ℝ) * (t + 2 * π) = m * t + (m : ℕ) * (2 * π) := by ring
  unfold revolutionCurve
  rw [e, hS.int_mul n, e']
  simp [cyl, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

/-- The curve is smooth when the section is. -/
theorem contDiff_revolutionCurve {S : ℝ → ℝ × ℝ} (hS : ContDiff ℝ ∞ S) (m : ℕ) (n : ℤ)
    (c : ℝ) : ContDiff ℝ ∞ (revolutionCurve S m n c) :=
  contDiff_cyl (hS.comp (by fun_prop)) (by fun_prop)

/-- The curve is immersed when it goes around the axis. -/
theorem deriv_revolutionCurve_ne_zero {S : ℝ → ℝ × ℝ} (hS : ContDiff ℝ ∞ S)
    (hpos : ∀ ψ, 0 < (S ψ).1) (hm : 0 < m) (n : ℤ) (c t : ℝ) :
    deriv (revolutionCurve S m n c) t ≠ 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have e : revolutionCurve S m n c =
      fun t : ℝ => cyl ((fun θ : ℝ => S (n / m * θ + c)) (m * t)) (m * t) := by
    funext t
    show cyl (S (n * t + c)) (m * t) = cyl (S (n / m * (m * t) + c)) (m * t)
    rw [← mul_assoc, div_mul_cancel₀ _ hm'.ne']
  rw [e]
  exact deriv_cyl_ne_zero (P := fun θ : ℝ => S (n / m * θ + c)) (hS.comp (by fun_prop))
    (fun θ => hpos _) hm' t

/-- Two curves whose starting parameters differ by fewer than `2` half steps meet only at the
same starting parameter, and at parameters which differ by full turns. -/
theorem revolutionCurve_inj {S : ℝ → ℝ × ℝ} (hm : 0 < m) (hmn : Int.gcd m n = 1)
    (hpos : ∀ ψ, 0 < (S ψ).1)
    (hS : ∀ ψ ψ', S ψ = S ψ' → ∃ l : ℤ, ψ - ψ' = l * (2 * π)) {i j : Fin 2} {c s t : ℝ}
    (h : revolutionCurve S m n (c + (i : ℕ) * π / m) s =
      revolutionCurve S m n (c + (j : ℕ) * π / m) t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨hp, k, hk⟩ := cyl_eq_cyl (hpos _) (hpos _) h
  obtain ⟨l, hl⟩ := hS _ _ hp
  have key : 2 * (n * k) + ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = 2 * ((m : ℤ) * l) := by
    have h1 : ((2 * (n * k) + ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ) * π =
        ((2 * ((m : ℤ) * l) : ℤ) : ℝ) * π := by
      push_cast
      field_simp at hl
      linear_combination hl - (n : ℝ) * hk
    exact_mod_cast mul_right_cancel₀ pi_ne_zero h1
  have hi := i.isLt
  have hj := j.isLt
  generalize hA : n * k = A at key
  generalize hB : (m : ℤ) * l = B at key
  refine ⟨Fin.ext (by omega), ?_⟩
  have hnk : (m : ℤ) * l = n * k := by omega
  obtain ⟨d, rfl⟩ : (m : ℤ) ∣ k :=
    (Int.isCoprime_iff_gcd_eq_one.2 hmn).dvd_of_dvd_mul_left ⟨l, hnk.symm⟩
  refine ⟨d, mul_left_cancel₀ hm' ?_⟩
  push_cast at hk
  linear_combination hk

/-- A smooth family of surfaces of revolution and starting parameters gives an isotopy of the
knots on them, if for more than one turn around the axis the sections are embedded circles. -/
theorem isotopic_revolution (hm : 0 < m) (hmn : Int.gcd m n = 1) (S : ℝ → ℝ → ℝ × ℝ)
    (c : ℝ → ℝ) (hS : ContDiff ℝ ∞ fun p : ℝ × ℝ => S p.1 p.2) (hc : ContDiff ℝ ∞ c)
    (hper : ∀ v, Function.Periodic (S v) (2 * π))
    (hpos : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ ψ, 0 < (S v ψ).1)
    (hinj : m = 1 ∨ ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ ψ ψ', S v ψ = S v ψ' →
      ∃ l : ℤ, ψ - ψ' = l * (2 * π))
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h0 : ∀ t, L 0 t = revolutionCurve (S 0) m n (c 0) t)
    (h1 : ∀ t, L' 0 t = revolutionCurve (S 1) m n (c 1) t) : L.IsotopicB L' := by
  have hSv : ∀ v, ContDiff ℝ ∞ (S v) := fun v => hS.comp (contDiff_const.prodMk contDiff_id)
  have hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => revolutionCurve (S p.1) m n (c p.1) p.2 :=
    contDiff_cyl (hS.comp (contDiff_fst.prodMk
      ((contDiff_const.mul contDiff_snd).add (hc.comp contDiff_fst)))) (by fun_prop)
  refine Knot.Link.isotopic_of_curveFamily L L'
    (fun v _ t => revolutionCurve (S v) m n (c v) t) (fun _ => hΓ)
    (fun v _ _ => revolutionCurve_periodic (hper v) m n _)
    (fun v hv _ t => deriv_revolutionCurve_ne_zero (hSv v) (hpos v hv) hm n _ t)
    (fun v hv i j s t h => ⟨Subsingleton.elim i j, ?_⟩)
    (fun i t => by rw [Subsingleton.elim i 0, h0]) (fun i t => by rw [Subsingleton.elim i 0, h1])
  rcases hinj with rfl | hinj
  · obtain ⟨-, k, hk⟩ := cyl_eq_cyl (hpos v hv _) (hpos v hv _) h
    exact ⟨k, by simpa using hk⟩
  · exact (revolutionCurve_inj (i := 0) (j := 0) (c := c v) hm hmn (hpos v hv) (hinj v hv)
      (by simpa using h)).2

/-- The circle section is smooth. -/
theorem contDiff_sineSection : ContDiff ℝ ∞ sineSection := by
  unfold sineSection
  fun_prop

/-- The circle section is periodic. -/
theorem periodic_sineSection : Function.Periodic sineSection (2 * π) := fun ψ => by
  simp [sineSection]

/-- The circle section stays away from the axis. -/
theorem sineSection_pos (ψ : ℝ) : 0 < (sineSection ψ).1 := by
  show 0 < 2 + sin ψ
  linarith [neg_one_le_sin ψ]

/-- The circle section is embedded. -/
theorem sineSection_inj (ψ ψ' : ℝ) (h : sineSection ψ = sineSection ψ') :
    ∃ l : ℤ, ψ - ψ' = l * (2 * π) :=
  Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (congrArg Prod.snd h)
    (by simpa [sineSection] using congrArg Prod.fst h)

/-- The section moved in a straight line from that of the stereographic image of the Clifford
torus to the circle section. -/
noncomputable def mixSection (v ψ : ℝ) : ℝ × ℝ :=
  ((1 - v) * trackRadius 0 ψ + v * (2 + sin ψ), (1 - v) * trackHeight 0 ψ + v * cos ψ)

/-- The moving sections are embedded. -/
theorem mixSection_inj {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (ψ ψ' : ℝ)
    (h : mixSection v ψ = mixSection v ψ') : ∃ l : ℤ, ψ - ψ' = l * (2 * π) := by
  have hD := sqrt_two_sub_trackU_pos le_rfl zero_lt_one ψ
  have hD' := sqrt_two_sub_trackU_pos le_rfl zero_lt_one ψ'
  rw [trackU_zero] at hD hD'
  simp only [mixSection, trackRadius, trackHeight, trackU_zero, trackV_zero, Prod.mk.injEq] at h
  obtain ⟨hr, hz⟩ := h
  have hpos : ∀ {a : ℝ}, 0 < a → 0 < (1 - v) / a + v := by
    intro a ha
    rcases hv.1.lt_or_eq with h0 | rfl
    · have h1 : 0 ≤ (1 - v) / a := div_nonneg (sub_nonneg.2 hv.2) ha.le
      linarith
    · simpa using ha
  have e : (sin ψ - sin ψ') * ((1 - v) / ((√2 - sin ψ) * (√2 - sin ψ')) + v) = 0 := by
    field_simp at hr ⊢
    linear_combination hr
  have hs : sin ψ = sin ψ' := by
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · exact absurd h (hpos (mul_pos hD hD')).ne'
  refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_right_cancel₀ (hpos hD).ne' ?_) hs
  rw [← hs] at hz
  linear_combination hz

/-- The word of the product of all generators in decreasing order, repeated `q` times, and the
word of inverse letters. -/
theorem mk_mirrored_word (p q : ℕ) :
    ∃ w : List (Fin (p - 1) × Bool),
      BraidGroup.mk p (FreeGroup.mk w) = dualGarside p ^ q ∧
      BraidGroup.mk p (FreeGroup.mk (w.map fun a => (a.1, !a.2))) = torusBraid p (-q) := by
  set w₀ : List (Fin (p - 1) × Bool) := (List.finRange (p - 1)).map fun i => (i, true) with hw₀
  refine ⟨(List.replicate q w₀.reverse).flatten, ?_, ?_⟩
  · rw [mk_flatten_replicate, hw₀, ← List.map_reverse, mk_map_true_eq_prod, dualGarside_eq_prod]
  · have e : w₀.reverse.map (fun a => (a.1, !a.2)) = FreeGroup.invRev w₀ := by
      simp [FreeGroup.invRev, List.map_reverse]
    rw [List.map_flatten, List.map_replicate, mk_flatten_replicate, e, ← FreeGroup.inv_mk,
      map_inv, hw₀, mk_map_true_eq_prod, torusBraid_neg, torusBraid_natCast, inv_pow]

/-- A point of the torus knot, doubled, in the coordinates of the Gauss linking integral. -/
theorem coords3_cyl_sineSection (ψ φ : ℝ) :
    (2 : ℝ) • Knot.coords3 (cyl (sineSection ψ) φ) =
      GaussLinking.cyc (GaussLinking.torusPoint 2 (π / 2 - ψ) (π / 2 - φ)) := by
  rw [GaussLinking.cyc_apply, Knot.coords3_apply]
  simp [cyl, sineSection, GaussLinking.torusPoint, cos_pi_div_two_sub, sin_pi_div_two_sub]
  constructor <;> ring

/-- Curves of slope `(p, q)` on a torus about the first axis, with any starting angles, are
closed. -/
theorem torusPoint_periodic_offset (ρ a b : ℝ) (p q : ℤ) :
    Function.Periodic (fun t => GaussLinking.torusPoint ρ (p * t + a) (q * t + b)) (2 * π) := by
  intro t
  have e : (p : ℝ) * (t + 2 * π) + a = p * t + a + (p : ℤ) * (2 * π) := by ring
  have e' : (q : ℝ) * (t + 2 * π) + b = q * t + b + (q : ℤ) * (2 * π) := by ring
  simp [GaussLinking.torusPoint, e, e']

/-- Two disjoint curves of the same slope on one torus have the Gauss linking integral `4πpq`:
one of them is moved to a smaller torus, and then the starting angles are undone. -/
theorem gaussLinking_torusPoint_parallel (p q : ℤ) (a a' b : ℝ)
    (hne : ∀ s t : ℝ, GaussLinking.torusPoint 2 (p * s + a) (q * s + b) ≠
      GaussLinking.torusPoint 2 (p * t + a') (q * t + b)) :
    GaussLinking.gaussLinking (2 * π) (fun s => GaussLinking.torusPoint 2 (p * s + a) (q * s + b))
      (fun t => GaussLinking.torusPoint 2 (p * t + a') (q * t + b)) = 4 * π * p * q := by
  have h1 := GaussLinking.gaussLinking_eq_of_smooth_family (T := 2 * π)
    (g₁ := fun _ s => GaussLinking.torusPoint 2 (p * s + a) (q * s + b))
    (g₂ := fun v t => GaussLinking.torusPoint (2 - sin v ^ 2) (p * t + a') (q * t + b))
    (by unfold GaussLinking.torusPoint; fun_prop) (by unfold GaussLinking.torusPoint; fun_prop)
    (fun v t => torusPoint_periodic_offset _ _ _ p q t)
    (fun v t => torusPoint_periodic_offset _ _ _ p q t)
    (fun v s t => by
      by_cases hv : sin v = 0
      · simpa [hv] using hne s t
      · exact GaussLinking.torusPoint_ne (by nlinarith [sin_sq_le_one v])
          (by linarith [(sq_pos_iff.2 hv : 0 < sin v ^ 2)]) (by norm_num) _ _ _ _)
    0 (π / 2)
  have h2 := GaussLinking.gaussLinking_eq_of_smooth_family (T := 2 * π)
    (g₁ := fun v s => GaussLinking.torusPoint 2 (p * s + (1 - v) * a) (q * s + (1 - v) * b))
    (g₂ := fun v t => GaussLinking.torusPoint 1 (p * t + (1 - v) * a') (q * t + (1 - v) * b))
    (by unfold GaussLinking.torusPoint; fun_prop) (by unfold GaussLinking.torusPoint; fun_prop)
    (fun v t => torusPoint_periodic_offset _ _ _ p q t)
    (fun v t => torusPoint_periodic_offset _ _ _ p q t)
    (fun v s t => GaussLinking.torusPoint_ne zero_le_one one_lt_two (by norm_num) _ _ _ _) 0 1
  norm_num at h1 h2
  rw [h1, h2]
  exact GaussLinking.gaussLinking_torusPoint_slope p q zero_le_one one_lt_two (by norm_num)

end ClosedBraid

open ClosedBraid

variable {m : ℕ} {n : ℤ}

/-- The knot on the circle section is a closure of the torus braid, for a positive number of
twists and at least two strands. -/
theorem isClosure_torusBraid_of_revolution_pos {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q)
    (hpq : Int.gcd p q = 1) {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t, K 0 t = revolutionCurve sineSection p q 0 t) :
    IsClosure (torusBraid p q) K := by
  have hgcd : Int.gcd (q : ℤ) p = 1 := by rwa [Int.gcd_comm]
  obtain ⟨K₀, hK₀, hsph⟩ := exists_isClosure_torusBraid p q hp hq hgcd
  refine hK₀.of_isotopic ?_
  refine isotopic_revolution (m := p) (n := q) (by omega) hpq mixSection (fun _ => 0) ?_
    contDiff_const (fun v ψ => ?_) (fun v hv ψ => ?_) (Or.inr fun v hv => mixSection_inj hv)
    (fun t => ?_) (fun t => ?_)
  · have hr := contDiff_trackRadius (f := fun _ : ℝ × ℝ => (0 : ℝ)) contDiff_const
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) (fun _ => le_rfl) (fun _ => zero_lt_one)
    have hz := contDiff_trackHeight (f := fun _ : ℝ × ℝ => (0 : ℝ)) contDiff_const
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) (fun _ => le_rfl) (fun _ => zero_lt_one)
    exact ((((contDiff_const.sub contDiff_fst).mul hr).add
      (contDiff_fst.mul (contDiff_const.add (contDiff_sin.comp contDiff_snd)))).prodMk
      (((contDiff_const.sub contDiff_fst).mul hz).add
        (contDiff_fst.mul (contDiff_cos.comp contDiff_snd))))
  · simp [mixSection, trackRadius, trackHeight, trackU_zero, trackV_zero]
  · have h1 := trackRadius_pos le_rfl zero_lt_one ψ
    have h2 := sineSection_pos ψ
    show 0 < (1 - v) * trackRadius 0 ψ + v * (2 + sin ψ)
    rcases hv.1.lt_or_eq with h0 | rfl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hv.2) h1.le) (mul_pos h0 h2)
    · simpa using h1
  · apply Knot.stereoInv_injective
    have e := congrArg (fun L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1
      => L 0 t) hsph
    simp only [Knot.Link.toSphere_apply] at e
    rw [e]
    refine Subtype.ext ?_
    have e' : (Knot.torusKnot q p hgcd 0 t : EuclideanSpace ℝ (Fin 4)) =
        Knot.torusPoint (1 / √2) (1 / √2) (p * t) (q * t) := by
      show Knot.torusCurve q p 0 t = _
      unfold Knot.torusCurve
      rw [hgcd]
      simp
    rw [e', ← stereoInv_cyl_track]
    simp [revolutionCurve, mixSection]
  · rw [hK]
    simp [revolutionCurve, mixSection, sineSection]

/-- The knot on the circle section is a closure of the torus braid. -/
theorem isClosure_torusBraid_of_revolution (hm : 0 < m) (hmn : Int.gcd m n = 1)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t, K 0 t = revolutionCurve sineSection m n 0 t) :
    IsClosure (torusBraid m n) K := by
  obtain rfl | hm2 : m = 1 ∨ 2 ≤ m := by omega
  · -- one strand: the tube shrinks onto a round circle
    have e : torusBraid 1 n = 1 := by simp [torusBraid]
    rw [e]
    refine isClosure_one_unknot.of_isotopic ?_
    refine isotopic_revolution one_pos hmn
      (fun v ψ => (1 + v + v * sin ψ, v * cos ψ)) (fun _ => 0) (by fun_prop) contDiff_const
      (fun v ψ => by simp) (fun v hv ψ => ?_) (Or.inl rfl) (fun t => ?_) (fun t => ?_)
    · show 0 < 1 + v + v * sin ψ
      nlinarith [neg_one_le_sin ψ, hv.1]
    · show Knot.unknotCurve t = _
      simp [revolutionCurve, cyl, Knot.unknotCurve]
    · rw [hK]
      simp [revolutionCurve, sineSection, one_add_one_eq_two]
  obtain ⟨q, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · refine isClosure_torusBraid_of_revolution_pos hm2 ?_ hmn hK
    by_contra hq
    obtain rfl : q = 0 := by omega
    simp at hmn
    omega
  · have hmq : Int.gcd m q = 1 := by simpa using hmn
    have hq : 1 ≤ q := by
      by_contra hq
      obtain rfl : q = 0 := by omega
      simp at hmn
      omega
    -- the knot with `q` twists, whose mirror image is the given one with a shifted parameter
    let J : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
      Knot.Link.ofContDiff (fun _ => revolutionCurve sineSection m q 0)
        (fun _ => contDiff_revolutionCurve contDiff_sineSection m q 0)
        (fun _ => revolutionCurve_periodic periodic_sineSection m q 0)
        (fun _ t => deriv_revolutionCurve_ne_zero contDiff_sineSection sineSection_pos hm q 0 t)
        (fun i j s t h => ⟨Subsingleton.elim i j,
          (revolutionCurve_inj (i := 0) (j := 0) (c := 0) hm hmq sineSection_pos sineSection_inj
            (by simpa using h)).2⟩)
    have hJ := isClosure_torusBraid_of_revolution_pos hm2 hq hmq (K := J) fun _ => rfl
    obtain ⟨w, hw, hw'⟩ := mk_mirrored_word m q
    have hiso : K.IsotopicB J.mirror :=
      isotopic_revolution hm hmn (fun _ => sineSection) (fun v => v * π)
        (contDiff_sineSection.comp contDiff_snd) (by fun_prop) (fun _ => periodic_sineSection)
        (fun _ _ => sineSection_pos) (Or.inr fun _ _ => sineSection_inj)
        (fun t => by rw [hK, zero_mul]) fun t => by
          show Knot.mirrorMap (revolutionCurve sineSection m q 0 t) = _
          ext j
          fin_cases j <;> simp [Knot.mirrorMap_apply, revolutionCurve, cyl, sineSection,
            neg_add_eq_sub, cos_pi_sub, sin_pi_sub]
    obtain ⟨γ, hγ⟩ := isConj_iff.1 (isConj_torusBraid_dualGarside_zpow m q)
    have hd : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) J := by
      rw [hw, ← zpow_natCast, ← hγ]
      exact (isClosure_conj_iff γ).2 hJ
    obtain ⟨w', L', hwL, hL', hiso'⟩ := hd
    obtain ⟨L'', hL'', hiso''⟩ := hL'.exists_isotopic_of_mk_eq hwL
    rw [← hw']
    exact (isClosure_of_isClosedBraid hL''.mirror).of_isotopic
      (((hiso''.symm.trans hiso').map _ _ _ _).trans hiso.symm)

/-- The knot on the circle section and its parallel have linking number `m n`. -/
theorem linkingNumber_revolutionPair (P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (hP : ∀ (i : Fin 2) (t : ℝ), P i t = revolutionCurve sineSection m n ((i : ℕ) * π / m) t) :
    P.linkingNumber 0 1 = m * n := by
  refine P.linkingNumber_eq_of_linkingIntegral_eq (by decide) ?_
  have e : ∀ (i : Fin 2) (t : ℝ), (2 : ℝ) • Knot.coords3 (P i t) =
      GaussLinking.cyc (GaussLinking.torusPoint 2
        (((-n : ℤ) : ℝ) * t + (π / 2 - (i : ℕ) * π / m))
        (((-(m : ℤ) : ℤ) : ℝ) * t + π / 2)) := by
    intro i t
    rw [hP, revolutionCurve, coords3_cyl_sineSection]
    push_cast
    congr 2 <;> ring
  rw [Knot.linkingIntegral, ← GaussLinking.gaussLinking_const_smul two_pos]
  simp only [e]
  rw [GaussLinking.gaussLinking_cyc, gaussLinking_torusPoint_parallel]
  · push_cast
    ring
  · intro s t h
    have h' := congrArg GaussLinking.cyc h
    rw [← e 0 s, ← e 1 t] at h'
    exact P.apply_ne_of_ne (by decide : (0 : Fin 2) ≠ 1) s t
      (Knot.coords3_injective (smul_right_injective _ (two_ne_zero' ℝ) h'))

/-- **The torus framing has the framing number `m n`.**  For `m ≥ 1` and `n` coprime to `m`,
every closure of the torus braid on `m` strands with `n` twists is isotopic to the first of two
parallel curves on the standard torus, whose linking number is `m n`. -/
theorem exists_parallel_torus_pair (hm : 0 < m) (hmn : Int.gcd m n = 1)
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hL : IsClosure (torusBraid m n) L₀) :
    ∃ P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ (i : Fin 2) (t : ℝ), P i t =
        !₂[(2 + Real.sin (n * t + (i : ℕ) * Real.pi / m)) * Real.cos (m * t),
          (2 + Real.sin (n * t + (i : ℕ) * Real.pi / m)) * Real.sin (m * t),
          Real.cos (n * t + (i : ℕ) * Real.pi / m)]) ∧
        (P.component 0).IsotopicB L₀ ∧ P.linkingNumber 0 1 = m * n := by
  let P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
    Knot.Link.ofContDiff (fun i : Fin 2 => revolutionCurve sineSection m n ((i : ℕ) * π / m))
      (fun _ => contDiff_revolutionCurve contDiff_sineSection m n _)
      (fun _ => revolutionCurve_periodic periodic_sineSection m n _)
      (fun _ t => deriv_revolutionCurve_ne_zero contDiff_sineSection sineSection_pos hm n _ t)
      (fun i j s t h => revolutionCurve_inj (c := 0) hm hmn sineSection_pos sineSection_inj
        (by simpa using h))
  refine ⟨P, fun _ _ => rfl, ?_, linkingNumber_revolutionPair P fun _ _ => rfl⟩
  refine Knot.Link.equivalent_iff_isotopic.1
    ((isClosure_torusBraid_of_revolution hm hmn (K := P.component 0) fun t => ?_).equivalent hL)
  show revolutionCurve sineSection m n (((0 : Fin 2) : ℕ) * π / m) t = _
  simp

end Braid
