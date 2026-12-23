/-
The column over a small parallelogram at a crossing of a diagram.
-/
import Canon.Lemmas.Skein.Shadow.FibreMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The column over a small parallelogram at a crossing

Let the shadows of the two cores of a diagram through a crossing be straight near the crossing,
with the directions `u₀`, `v₀`.  The points of the cores whose shadows lie, modulo `ℤ²`, in a
small parallelogram spanned by `u₀`, `v₀` about the crossing point are the points of the two
straight pieces: no other part of the cores comes over the parallelogram.

## Main results

* `Skein.Shadow.exists_pos_forall_eq_zero_of_det_ne_zero`: small combinations of two independent
  vectors of the plane are not vectors with integer coordinates, unless zero.
* `Skein.Shadow.IsDiagram.eq_or_eq_of_sameShadow`: the points of the cores over a crossing point
  are the two points of the crossing.
* `Skein.Shadow.IsDiagram.exists_pos_forall_exists_abs_sub_lt`: the points of the cores whose
  shadows are close to a crossing point have parameters close to those of the crossing.
* `Skein.Shadow.exists_column`: the column over a small parallelogram at a crossing.
-/

open Set

namespace Skein

namespace Shadow

/-- The points of a band modulo the lattice `ℤ² × 0` whose first parameters differ by an integer
lie over the same point of the torus. -/
theorem sameShadow_add_intCast {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamilyMod gridLattice b) (i : Fin n) (s t : ℝ) (m : ℤ) :
    SameShadow (b i (s + m, t)) (b i (s, t)) := by
  suffices h : b i (s + m, t) - b i (s, t) ∈ gridLattice from (sub_mem_gridLattice_iff.1 h).1
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := hb.2.1 i (s + k) t
    have h2 : b i (s + ((k + 1 : ℤ) : ℝ), t) - b i (s, t) =
        (b i (s + k + 1, t) - b i (s + k, t)) + (b i (s + (k : ℤ), t) - b i (s, t)) := by
      push_cast
      rw [← add_assoc]
      abel
    rw [h2]
    exact gridLattice.add_mem h1 ih
  | pred k ih =>
    have h1 := hb.2.1 i (s + ((-k - 1 : ℤ) : ℝ)) t
    have h2 : b i (s + ((-k - 1 : ℤ) : ℝ), t) - b i (s, t) =
        (b i (s + ((-k : ℤ) : ℝ), t) - b i (s, t)) -
          (b i (s + ((-k - 1 : ℤ) : ℝ) + 1, t) - b i (s + ((-k - 1 : ℤ) : ℝ), t)) := by
      have h3 : s + ((-k - 1 : ℤ) : ℝ) + 1 = s + ((-k : ℤ) : ℝ) := by
        push_cast
        ring
      rw [h3]
      abel
    rw [h2]
    exact gridLattice.sub_mem ih h1

/-- Small combinations of two independent vectors of the plane are not vectors with
integer coordinates, unless zero. -/
theorem exists_pos_forall_eq_zero_of_det_ne_zero {u₀ v₀ : ℝ × ℝ} (hdet : det u₀ v₀ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (a c : ℝ) (k l : ℤ), |a| ≤ ρ → |c| ≤ ρ →
      a • u₀ + c • v₀ = ((k : ℝ), (l : ℝ)) → a = 0 ∧ c = 0 := by
  set B : ℝ := |u₀.1| + |u₀.2| + |v₀.1| + |v₀.2| + 1 with hB
  have hBpos : 0 < B := by positivity
  refine ⟨1 / (2 * B), by positivity, fun a c k l ha hc h => ?_⟩
  have h1 : a * u₀.1 + c * v₀.1 = k := by simpa using congrArg Prod.fst h
  have h2 : a * u₀.2 + c * v₀.2 = l := by simpa using congrArg Prod.snd h
  have key : ∀ x y : ℝ, |x| + |y| < B → ∀ j : ℤ, a * x + c * y = j → j = 0 := by
    intro x y hxy j hj
    have h3 : |(j : ℝ)| < 1 := by
      rw [← hj]
      calc |a * x + c * y| ≤ |a| * |x| + |c| * |y| := by
            rw [← abs_mul, ← abs_mul]
            exact abs_add_le _ _
        _ ≤ 1 / (2 * B) * |x| + 1 / (2 * B) * |y| := by gcongr
        _ = (|x| + |y|) / (2 * B) := by ring
        _ < 1 := by
            rw [div_lt_one (by positivity)]
            linarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  have hk : k = 0 := key _ _ (by rw [hB]; linarith [abs_nonneg u₀.2, abs_nonneg v₀.2]) k h1
  have hl : l = 0 := key _ _ (by rw [hB]; linarith [abs_nonneg u₀.1, abs_nonneg v₀.1]) l h2
  rw [hk, Int.cast_zero] at h1
  rw [hl, Int.cast_zero] at h2
  have hd : u₀.1 * v₀.2 - u₀.2 * v₀.1 ≠ 0 := hdet
  have ha0 : a * (u₀.1 * v₀.2 - u₀.2 * v₀.1) = 0 := by
    linear_combination v₀.2 * h1 - v₀.1 * h2
  have hc0 : c * (u₀.1 * v₀.2 - u₀.2 * v₀.1) = 0 := by
    linear_combination u₀.1 * h2 - u₀.2 * h1
  exact ⟨(mul_eq_zero.1 ha0).resolve_right hd, (mul_eq_zero.1 hc0).resolve_right hd⟩

/-- The points of the cores of a diagram over a crossing point are the two points of the
crossing, up to integer translations of the parameter. -/
theorem IsDiagram.eq_or_eq_of_sameShadow {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsDiagram b) {i₁ i₂ : Fin n} {s₁ s₂ : ℝ}
    (hsame : SameShadow (b i₁ (s₁, 0)) (b i₂ (s₂, 0)))
    (hne : b i₁ (s₁, 0) 2 ≠ b i₂ (s₂, 0) 2) {i : Fin n} {s : ℝ}
    (h : SameShadow (b i₁ (s₁, 0)) (b i (s, 0))) :
    (i = i₁ ∧ ∃ m : ℤ, s = s₁ + m) ∨ (i = i₂ ∧ ∃ m : ℤ, s = s₂ + m) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  by_cases hz : b i₁ (s₁, 0) 2 = b i (s, 0) 2
  · obtain ⟨hi, -, hm⟩ := hb.isBandFamilyMod.2.2.2 i₁ i s₁ 0 s 0 h0 h0
      (sub_mem_gridLattice_iff.2 ⟨h, hz⟩)
    exact Or.inl ⟨hi.symm, hm⟩
  · have hz' : b i₂ (s₂, 0) 2 = b i (s, 0) 2 :=
      hb.regular.no_triple i₁ i₂ i s₁ s₂ s hsame h hne hz
    obtain ⟨hi, -, hm⟩ := hb.isBandFamilyMod.2.2.2 i₂ i s₂ 0 s 0 h0 h0
      (sub_mem_gridLattice_iff.2 ⟨hsame.symm.trans h, hz'⟩)
    exact Or.inr ⟨hi.symm, hm⟩

/-- The points of the cores of a diagram whose shadows are close, modulo `ℤ²`, to a crossing
point have parameters close, modulo `ℤ`, to the parameters of the two points of the crossing. -/
theorem IsDiagram.exists_pos_forall_exists_abs_sub_lt {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsDiagram b) {i₁ i₂ : Fin n}
    {s₁ s₂ : ℝ} (hsame : SameShadow (b i₁ (s₁, 0)) (b i₂ (s₂, 0)))
    (hne : b i₁ (s₁, 0) 2 ≠ b i₂ (s₂, 0) 2) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : Fin n) (s : ℝ) (x : ℝ × ℝ) (k l : ℤ), |x.1| ≤ δ → |x.2| ≤ δ →
      shadow (b i (s, 0)) = shadow (b i₁ (s₁, 0)) + x + ((k : ℝ), (l : ℝ)) →
      ∃ m : ℤ, (i = i₁ ∧ |s - s₁ - m| < r) ∨ (i = i₂ ∧ |s - s₂ - m| < r) := by
  set x₀ : ℝ × ℝ := shadow (b i₁ (s₁, 0)) with hx₀
  -- the defect of the shadow of a point of the cores from the crossing point, modulo `ℤ²`
  set G : Fin n → ℝ → ℝ := fun i s =>
    (1 - Real.cos (2 * Real.pi * ((shadow (b i (s, 0))).1 - x₀.1))) +
      (1 - Real.cos (2 * Real.pi * ((shadow (b i (s, 0))).2 - x₀.2))) with hG
  have hcos : ∀ (y : ℝ) (a : ℤ),
      Real.cos (2 * Real.pi * (y + a)) = Real.cos (2 * Real.pi * y) := by
    intro y a
    rw [mul_add, mul_comm (2 * Real.pi) (a : ℝ)]
    exact Real.cos_add_int_mul_two_pi _ _
  have hGcont : ∀ i, Continuous (G i) := by
    intro i
    have h1 : Continuous fun s : ℝ => shadow (b i (s, 0)) :=
      shadow.continuous.comp ((hb.isBandFamilyMod.1 i).continuous.comp
        (continuous_id.prodMk continuous_const))
    exact (continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul (h1.fst.sub continuous_const)))).add
      (continuous_const.sub (Real.continuous_cos.comp
        (continuous_const.mul (h1.snd.sub continuous_const))))
  have hGnonneg : ∀ i s, 0 ≤ G i s := fun i s =>
    add_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (sub_nonneg.2 (Real.cos_le_one _))
  have hGshift : ∀ i s s', SameShadow (b i (s, 0)) (b i (s', 0)) → G i s = G i s' := by
    intro i s s' h
    obtain ⟨k, l, hkl⟩ := sameShadow_iff.1 h
    simp only [hG, hkl, Prod.fst_add, Prod.snd_add]
    rw [add_sub_right_comm, hcos, add_sub_right_comm, hcos]
  have hGzero : ∀ i s, G i s = 0 → SameShadow (b i₁ (s₁, 0)) (b i (s, 0)) := by
    intro i s h
    have h1 := Real.cos_le_one (2 * Real.pi * ((shadow (b i (s, 0))).1 - x₀.1))
    have h2 := Real.cos_le_one (2 * Real.pi * ((shadow (b i (s, 0))).2 - x₀.2))
    simp only [hG] at h
    have h3 : Real.cos (2 * Real.pi * ((shadow (b i (s, 0))).1 - x₀.1)) = 1 := by linarith
    have h4 : Real.cos (2 * Real.pi * ((shadow (b i (s, 0))).2 - x₀.2)) = 1 := by linarith
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h3
    obtain ⟨l, hl⟩ := (Real.cos_eq_one_iff _).1 h4
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hk' : (shadow (b i (s, 0))).1 - x₀.1 = k :=
      mul_left_cancel₀ hpi (by linarith)
    have hl' : (shadow (b i (s, 0))).2 - x₀.2 = l :=
      mul_left_cancel₀ hpi (by linarith)
    refine sameShadow_iff.2 ⟨-k, -l, ?_⟩
    rw [← hx₀, Prod.ext_iff]
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    constructor <;> linarith
  have hGsmall : ∀ i s (x : ℝ × ℝ) (k l : ℤ),
      shadow (b i (s, 0)) = x₀ + x + ((k : ℝ), (l : ℝ)) →
      G i s ≤ 2 * Real.pi ^ 2 * (x.1 ^ 2 + x.2 ^ 2) := by
    intro i s x k l h
    simp only [hG, h, Prod.fst_add, Prod.snd_add]
    have e1 : x₀.1 + x.1 + (k : ℝ) - x₀.1 = x.1 + k := by ring
    have e2 : x₀.2 + x.2 + (l : ℝ) - x₀.2 = x.2 + l := by ring
    rw [e1, e2, hcos, hcos]
    have c1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * x.1)
    have c2 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * x.2)
    linarith
  -- the parameters of the unit interval away from those of the crossing
  set C : Fin n → Set ℝ := fun i => Icc (0 : ℝ) 1 ∩
    {s | ∀ m : ℤ, (i = i₁ → r ≤ |s - s₁ - m|) ∧ (i = i₂ → r ≤ |s - s₂ - m|)} with hC
  have hCcompact : ∀ i, IsCompact (C i) := by
    intro i
    refine isCompact_Icc.inter_right ?_
    have h1 : {s : ℝ | ∀ m : ℤ, (i = i₁ → r ≤ |s - s₁ - m|) ∧ (i = i₂ → r ≤ |s - s₂ - m|)} =
        ⋂ m : ℤ, ({s | i = i₁ → r ≤ |s - s₁ - m|} ∩ {s | i = i₂ → r ≤ |s - s₂ - m|}) := by
      ext s
      exact ⟨fun h => mem_iInter.2 fun m => h m, fun h m => mem_iInter.1 h m⟩
    rw [h1]
    refine isClosed_iInter fun m => IsClosed.inter ?_ ?_
    · exact isClosed_imp isOpen_const (isClosed_le continuous_const (by fun_prop))
    · exact isClosed_imp isOpen_const (isClosed_le continuous_const (by fun_prop))
  have hGpos : ∀ i, ∀ s ∈ C i, 0 < G i s := by
    intro i s hs
    refine lt_of_le_of_ne (hGnonneg i s) fun h0 => ?_
    rcases hb.eq_or_eq_of_sameShadow hsame hne (hGzero i s h0.symm) with
      ⟨hi, m, hm⟩ | ⟨hi, m, hm⟩
    · have h1 := (hs.2 m).1 hi
      rw [hm, add_sub_cancel_left, sub_self, abs_zero] at h1
      linarith
    · have h1 := (hs.2 m).2 hi
      rw [hm, add_sub_cancel_left, sub_self, abs_zero] at h1
      linarith
  have hmin : ∀ i, ∃ d : ℝ, 0 < d ∧ ∀ s ∈ C i, d ≤ G i s := by
    intro i
    rcases (C i).eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, fun s hs => by rw [he] at hs; exact hs.elim⟩
    · obtain ⟨s', hs', hmin⟩ := (hCcompact i).exists_isMinOn hne' (hGcont i).continuousOn
      exact ⟨G i s', hGpos i s' hs', fun s hs => hmin hs⟩
  choose d hdpos hd using hmin
  set d₀ : ℝ := Finset.univ.inf' ⟨i₁, Finset.mem_univ _⟩ d with hd₀
  have hd₀pos : 0 < d₀ := (Finset.lt_inf'_iff _).2 fun i _ => hdpos i
  have hd₀le : ∀ i, d₀ ≤ d i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨min 1 (d₀ / (8 * Real.pi ^ 2)), lt_min one_pos (by positivity),
    fun i s x k l hx1 hx2 hsh => ?_⟩
  by_contra hcon
  push Not at hcon
  have hfr : Int.fract s ∈ C i := by
    refine ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, fun m => ?_⟩
    have e1 : Int.fract s - s₁ - m = s - s₁ - ((m + ⌊s⌋ : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor]
      push_cast
      ring
    have e2 : Int.fract s - s₂ - m = s - s₂ - ((m + ⌊s⌋ : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor]
      push_cast
      ring
    rw [e1, e2]
    exact hcon (m + ⌊s⌋)
  have h1 : G i (Int.fract s) = G i s := by
    refine (hGshift i s (Int.fract s) ?_).symm
    have h2 := sameShadow_add_intCast hb.isBandFamilyMod i (Int.fract s) 0 ⌊s⌋
    rwa [Int.fract_add_floor] at h2
  have h2 := hd i _ hfr
  have h3 := hGsmall i s x k l hsh
  have hsq : ∀ y : ℝ, |y| ≤ min 1 (d₀ / (8 * Real.pi ^ 2)) →
      y ^ 2 ≤ d₀ / (8 * Real.pi ^ 2) := by
    intro y hy
    have h4 : y ^ 2 = |y| * |y| := by rw [← sq, sq_abs]
    rw [h4]
    calc |y| * |y| ≤ 1 * (d₀ / (8 * Real.pi ^ 2)) :=
          mul_le_mul (hy.trans (min_le_left _ _)) (hy.trans (min_le_right _ _)) (abs_nonneg _)
            zero_le_one
      _ = d₀ / (8 * Real.pi ^ 2) := one_mul _
  have h4 : 2 * Real.pi ^ 2 * (x.1 ^ 2 + x.2 ^ 2) ≤ d₀ / 2 := by
    have h5 := hsq x.1 hx1
    have h6 := hsq x.2 hx2
    calc 2 * Real.pi ^ 2 * (x.1 ^ 2 + x.2 ^ 2)
        ≤ 2 * Real.pi ^ 2 * (d₀ / (8 * Real.pi ^ 2) + d₀ / (8 * Real.pi ^ 2)) := by gcongr
      _ = d₀ / 2 := by
          field_simp
          ring
  linarith [hd₀le i]

/-- **The column over a small parallelogram at a crossing.**  Let the shadows of the
cores of a diagram be straight near the two points of a crossing.  Then the points of the cores
whose shadows lie, modulo `ℤ²`, in a small parallelogram about the crossing point are the points
of the two straight pieces. -/
theorem exists_column {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsDiagram b) {i₁ i₂ : Fin n} {s₁ s₂ : ℝ}
    (hsame : SameShadow (b i₁ (s₁, 0)) (b i₂ (s₂, 0)))
    (hne : b i₁ (s₁, 0) 2 ≠ b i₂ (s₂, 0) 2) {u₀ v₀ : ℝ × ℝ} (hdet : det u₀ v₀ ≠ 0) {ρ : ℝ}
    (hρ : 0 < ρ)
    (h₁ : ∀ τ, |τ| ≤ ρ → shadow (b i₁ (s₁ + τ, 0)) = shadow (b i₁ (s₁, 0)) + τ • u₀)
    (h₂ : ∀ τ, |τ| ≤ ρ → shadow (b i₂ (s₂ + τ, 0)) = shadow (b i₂ (s₂, 0)) + τ • v₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ ρ ∧ ∀ (i : Fin n) (s a c : ℝ) (k l : ℤ), |a| ≤ ρ₁ → |c| ≤ ρ₁ →
      shadow (b i (s, 0)) = shadow (b i₁ (s₁, 0)) + a • u₀ + c • v₀ + ((k : ℝ), (l : ℝ)) →
      (i = i₁ ∧ c = 0 ∧ ∃ m : ℤ, s = s₁ + a + m) ∨ (i = i₂ ∧ a = 0 ∧ ∃ m : ℤ, s = s₂ + c + m) := by
  obtain ⟨ρC, hρC, hC⟩ := exists_pos_forall_eq_zero_of_det_ne_zero hdet
  have hr : 0 < min ρ (ρC / 2) := lt_min hρ (by positivity)
  obtain ⟨δ, hδ, hA⟩ := hb.exists_pos_forall_exists_abs_sub_lt hsame hne hr
  set B : ℝ := |u₀.1| + |u₀.2| + |v₀.1| + |v₀.2| + 1 with hB
  have hBpos : 0 < B := by positivity
  refine ⟨min (min ρ (ρC / 2)) (δ / B), lt_min hr (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), fun i s a c k l ha hc hsh => ?_⟩
  have ha1 : |a| ≤ ρC / 2 := ha.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc1 : |c| ≤ ρC / 2 := hc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha2 : |a| ≤ δ / B := ha.trans (min_le_right _ _)
  have hc2 : |c| ≤ δ / B := hc.trans (min_le_right _ _)
  have hsmall : ∀ x y : ℝ, |x| + |y| ≤ B → |a * x + c * y| ≤ δ := by
    intro x y hxy
    calc |a * x + c * y| ≤ |a| * |x| + |c| * |y| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ δ / B * |x| + δ / B * |y| := by gcongr
      _ = δ / B * (|x| + |y|) := by ring
      _ ≤ δ / B * B := by gcongr
      _ = δ := by field_simp
  obtain ⟨m, ⟨hi, hm⟩ | ⟨hi, hm⟩⟩ := hA i s (a • u₀ + c • v₀) k l
    (by simpa using hsmall u₀.1 v₀.1 (by rw [hB]; linarith [abs_nonneg u₀.2, abs_nonneg v₀.2]))
    (by simpa using hsmall u₀.2 v₀.2 (by rw [hB]; linarith [abs_nonneg u₀.1, abs_nonneg v₀.1]))
    (by rw [hsh, add_assoc (shadow _) (a • u₀)])
  · subst hi
    set τ : ℝ := s - s₁ - m with hτ
    have h1 := h₁ τ (hm.le.trans (min_le_left _ _))
    have hτC : |τ| ≤ ρC / 2 := hm.le.trans (min_le_right _ _)
    obtain ⟨k', l', hkl⟩ := sameShadow_iff.1
      (sameShadow_add_intCast hb.isBandFamilyMod i (s₁ + τ) 0 m)
    have hs : s₁ + τ + m = s := by
      rw [hτ]
      ring
    rw [hs, h1, hsh] at hkl
    have hcomb : (a - τ) • u₀ + c • v₀ = (((k' - k : ℤ) : ℝ), ((l' - l : ℤ) : ℝ)) := by
      rw [Prod.ext_iff] at hkl ⊢
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hkl ⊢
      push_cast
      constructor <;> linarith [hkl.1, hkl.2]
    obtain ⟨h0, hc0⟩ := hC (a - τ) c (k' - k) (l' - l)
      ((abs_sub _ _).trans (by linarith)) (by linarith) hcomb
    exact Or.inl ⟨rfl, hc0, m, by linarith⟩
  · subst hi
    set τ : ℝ := s - s₂ - m with hτ
    have h2 := h₂ τ (hm.le.trans (min_le_left _ _))
    have hτC : |τ| ≤ ρC / 2 := hm.le.trans (min_le_right _ _)
    obtain ⟨k', l', hkl⟩ := sameShadow_iff.1
      (sameShadow_add_intCast hb.isBandFamilyMod i (s₂ + τ) 0 m)
    obtain ⟨k₀, l₀, hkl₀⟩ := sameShadow_iff.1 hsame
    have hs : s₂ + τ + m = s := by
      rw [hτ]
      ring
    rw [hs, h2, hsh, hkl₀] at hkl
    have hcomb : a • u₀ + (c - τ) • v₀ =
        (((k' - k - k₀ : ℤ) : ℝ), ((l' - l - l₀ : ℤ) : ℝ)) := by
      rw [Prod.ext_iff] at hkl ⊢
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hkl ⊢
      push_cast
      constructor <;> linarith [hkl.1, hkl.2]
    obtain ⟨ha0, h0⟩ := hC a (c - τ) (k' - k - k₀) (l' - l - l₀) (by linarith)
      ((abs_sub _ _).trans (by linarith)) hcomb
    exact Or.inr ⟨rfl, ha0, m, by linarith⟩

end Shadow

end Skein
