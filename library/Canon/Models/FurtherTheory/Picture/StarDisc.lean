/-
Star-like discs as pictures.
-/
import Canon.Lemmas.FurtherTheory.Picture.RegularChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Star-like discs

A regular picture on the unit cube that does not change along the last coordinate has a chart on
the middle horizontal square of the cube, too. The star-like discs are such pictures: the centre of
the square with any number of rays at equal angles, all with any signs. The disc is a square here,
as charts are piecewise linear.

## Main definitions

* `FurtherTheory.middleDisc`: the middle square.
* `FurtherTheory.starMark`: the star-like disc with the given signs.

## Main results

* `FurtherTheory.exists_discChart_of_regular`: pictures that do not change along the last
  coordinate have charts on the square.
* `FurtherTheory.isRegularPicture_starMark`, `FurtherTheory.isSemilinear_starMark`.
-/

open Set Filter Topology DefectTQFT

noncomputable section

namespace FurtherTheory

universe u

variable {L : Fin 4 → Type u} {μ : (Fin 3 → ℝ) → Mark L}

/-- The middle horizontal square of the unit cube, which stands for the closed disc. -/
def middleDisc : Set (Fin 3 → ℝ) :=
  {q | q 2 = 1 / 2 ∧ ∀ i, q i ∈ Set.Icc (0 : ℝ) 1}

/-- If a picture does not change along the last coordinate, a tuple of the middle square with one
mark inside and a point above its first one are a tuple of the cube with this mark inside. -/
theorem raise_tuple (hvert : ∀ (q : Fin 3 → ℝ) (z : ℝ), μ (q + z • Pi.single 2 1) = μ q)
    {m : Mark L} {k : ℕ} {q : Fin (k + 1) → Fin 3 → ℝ}
    (hq : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ middleDisc ∧ μ (∑ a, w a • q a) = m)
    (hind : ∀ b : Fin (k + 1) → ℝ, ∑ a, b a = 0 → ∑ a, b a • q a = 0 → b = 0) :
    let Q : Fin (k + 2) → Fin 3 → ℝ := Fin.snoc q (q 0 + (1 / 4 : ℝ) • Pi.single 2 1)
    (∀ w ∈ stdSimplex ℝ (Fin (k + 2)), (∀ a, 0 < w a) →
      ∑ a, w a • Q a ∈ boxWithHoles ![1, 1, 1] [] ∧ μ (∑ a, w a • Q a) = m) ∧
    ∀ b : Fin (k + 2) → ℝ, ∑ a, b a = 0 → ∑ a, b a • Q a = 0 → b = 0 := by
  set e : Fin 3 → ℝ := Pi.single 2 1
  have hq2 : ∀ a, q a 2 = 1 / 2 := fun a => by
    set u : Fin (k + 1) → ℝ := fun _ => ((k : ℝ) + 1)⁻¹
    have hu : u ∈ stdSimplex ℝ (Fin (k + 1)) := ⟨fun _ => by positivity, by simp [u]; field_simp⟩
    have hu0 : ∀ b, 0 < u b := fun _ => by simp only [u]; positivity
    have h1 := (hq u hu hu0).1.1
    have hh : (0 : ℝ) < 1 / 2 := by norm_num
    have h2 := (hq _ (convex_stdSimplex ℝ _ hu (single_mem_stdSimplex ℝ a) hh.le hh.le (by norm_num))
      fun b => add_pos_of_pos_of_nonneg (smul_pos hh (hu0 b))
        (smul_nonneg hh.le ((single_mem_stdSimplex ℝ a).1 b))).1.1
    have h3 : ∑ b, (Pi.single a 1 : Fin (k + 1) → ℝ) b • q b = q a := by
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
        fun b _ hb => by simp [Pi.single_eq_of_ne hb]]
      simp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, h3] at h2
    rw [h1] at h2
    linarith
  refine ⟨fun w hw hw0 => ?_, fun b hb hbq => ?_⟩
  · set w' : Fin (k + 1) → ℝ := fun a =>
      w a.castSucc + if a = 0 then w (Fin.last _) else 0 with hw'
    have hw'0 : ∀ a, 0 < w' a := fun a => by
      simp only [hw']
      split_ifs
      · exact add_pos (hw0 _) (hw0 _)
      · simpa using hw0 _
    have hw'1 : ∑ a, w' a = 1 := by
      rw [← hw.2, Fin.sum_univ_castSucc (f := w)]
      simp [hw', Finset.sum_add_distrib]
    have hsum : ∑ a, w a • Fin.snoc (α := fun _ => Fin 3 → ℝ) q (q 0 + (1 / 4 : ℝ) • e) a =
        ∑ a, w' a • q a + (w (Fin.last _) / 4) • e := by
      rw [Fin.sum_univ_castSucc]
      simp [hw', add_smul, ite_smul, Finset.sum_add_distrib, smul_add, smul_smul,
        div_eq_mul_inv]
      abel
    obtain ⟨hin, hmk⟩ := hq w' ⟨fun a => (hw'0 a).le, hw'1⟩ hw'0
    rw [hsum]
    refine ⟨?_, (hvert _ _).trans hmk⟩
    have hlast : w (Fin.last _) ≤ 1 := hw.2 ▸ Finset.single_le_sum (fun a _ => hw.1 a)
      (Finset.mem_univ _)
    have hlast0 : 0 ≤ w (Fin.last _) := hw.1 _
    refine ⟨fun i => ?_, fun o ho => absurd ho List.not_mem_nil⟩
    have hi := hin.2 i
    have h2' := hin.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at hi ⊢
    fin_cases i <;> simp [e] at hi h2' ⊢ <;> constructor <;> linarith
  · rw [Fin.sum_univ_castSucc] at hb hbq
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hbq
    have hlast : b (Fin.last _) = 0 := by
      have h := congrFun hbq 2
      simp [Finset.sum_apply, hq2, e, ← Finset.sum_mul] at h
      nlinarith
    rw [hlast, zero_smul, add_zero] at hbq
    rw [hlast, add_zero] at hb
    have := hind _ hb hbq
    funext a
    refine Fin.lastCases hlast (fun a => congrFun this a) a

/-- A regular picture on the cube that does not change along the last coordinate orients every
tuple of full dimension in its middle square, completed by a vertical vector. -/
theorem markVolume_disc_ne_zero (hreg : IsRegularPicture μ (boxWithHoles ![1, 1, 1] []))
    (hvert : ∀ (q : Fin 3 → ℝ) (z : ℝ), μ (q + z • Pi.single 2 1) = μ q) {r : ℝ} (hr : r ≠ 0)
    {m : Mark L} {k : ℕ} {q : Fin (k + 1) → Fin 3 → ℝ} (hk : k + 1 + 1 = m.stratum.1 + 1)
    (hq : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ middleDisc ∧ μ (∑ a, w a • q a) = m)
    (hind : ∀ b : Fin (k + 1) → ℝ, ∑ a, b a = 0 → ∑ a, b a • q a = 0 → b = 0) :
    markVolume μ (fun _ => [r • Pi.single 2 1]) (k + 1) q ≠ 0 := by
  set e : Fin 3 → ℝ := Pi.single 2 1
  obtain ⟨h2, h3⟩ := raise_tuple hvert hq hind
  have hne := hreg.isTame.ne_zero _ (k + 2) _ (Nat.succ_pos _) hk
    (fun w hw hw0 => ⟨(h2 w hw hw0).1, congrArg Mark.stratum (h2 w hw hw0).2⟩) h3
  have hbar := (h2 (fun _ => (((k + 1 : ℕ) : ℝ) + 1)⁻¹)
    ⟨fun _ => by positivity, by simp; field_simp; ring⟩ fun _ => by positivity).2
  have hbar' : μ (∑ a, ((k : ℝ) + 1)⁻¹ • q a) = m :=
    (hq _ ⟨fun _ => by positivity, by simp; field_simp⟩ fun _ => by positivity).2
  simp only [markVolume, hbar, List.append_nil] at hne
  simp only [markVolume, hbar']
  intro h0
  refine hne ?_
  have hlist : (List.ofFn fun a : Fin (k + 1) =>
      Fin.snoc (α := fun _ => Fin 3 → ℝ) q (q 0 + (1 / 4 : ℝ) • e) a.succ -
        Fin.snoc (α := fun _ => Fin 3 → ℝ) q (q 0 + (1 / 4 : ℝ) • e) 0) =
      List.ofFn (fun a : Fin k => q a.succ - q 0) ++ [(1 / 4 / r : ℝ) • r • e] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    have h0 : Fin.snoc (α := fun _ => Fin 3 → ℝ) q (q 0 + (1 / 4 : ℝ) • e) 0 = q 0 :=
      Fin.snoc_castSucc (α := fun _ => Fin 3 → ℝ) _ q 0
    simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, h0, Fin.succ_last, Fin.snoc_last,
      add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hr]
  rw [hlist]
  exact orientValue_smul_last _ _ _ h0

/-- A regular semilinear picture on the cube that does not change along the last coordinate has on
the middle square, completed by a vertical vector, the chart of a complex of shift one. -/
theorem exists_discChart_of_regular (hreg : IsRegularPicture μ (boxWithHoles ![1, 1, 1] []))
    (hμ : IsSemilinear μ)
    (hvert : ∀ (q : Fin 3 → ℝ) (z : ℝ), μ (q + z • Pi.single 2 1) = μ q) {r : ℝ} (hr : r ≠ 0) :
    ∃ P : StratifiedComplex L 1,
      Nonempty (P.PictureIso middleDisc μ fun _ => [r • Pi.single 2 1]) := by
  classical
  have hcl : IsClosed middleDisc := by
    simp only [middleDisc, ofPred_and, ofPred_forall]
    exact (isClosed_eq (continuous_apply 2) continuous_const).inter
      (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i))
  have hmem : IsSemilinear fun r => r ∈ middleDisc := by
    have hcoord : ∀ i, IsSemilinear fun r : Fin 3 → ℝ => 0 ≤ r i ∧ r i ≤ 1 := fun i =>
      ((IsPiecewiseAffine.const 0).isSemilinear_le (IsPiecewiseAffine.id.apply i)).and
        ((IsPiecewiseAffine.id.apply i).isSemilinear_le (IsPiecewiseAffine.const 1))
    have h3 := ((IsPiecewiseAffine.id.apply 2).isSemilinear_eq
      (IsPiecewiseAffine.const (1 / 2 : ℝ))).and ((hcoord 0).and ((hcoord 1).and (hcoord 2)))
    simpa [middleDisc, Fin.forall_fin_succ] using h3
  obtain ⟨K, hK, hKS⟩ := Geometry.SimplicialComplex.exists_simplex_superset_box 3 1
  obtain ⟨T, hfin, hspace, hconst⟩ := exists_subcomplex_of_isSemilinear hμ hmem hcl K hK
    fun q hq => hKS ⟨fun i => by simpa using le_trans (by norm_num) (hq.2 i).1,
      fun i => by simpa using (hq.2 i).2⟩
  have hull := fun σ hσ => tuple_of_simplex T μ hspace hconst (σ := σ) hσ
  obtain ⟨P, -, φ, -⟩ := exists_chart_of_triangulation (c := 1) T hfin μ
    (fun _ => [r • Pi.single 2 1])
    (fun σ hσ w w' hw hw' h1 h1' => ⟨hconst σ hσ w w' hw hw' h1 h1', rfl⟩)
    (fun σ hσ => by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 (Finset.card_pos.2 (T.nonempty_of_mem_faces hσ))
      obtain ⟨q, hq, himg⟩ : ∃ q : Fin (k + 1) → Fin 3 → ℝ, Function.Injective q ∧
        Finset.univ.image q = σ := hk ▸ exists_listing σ
      obtain ⟨h2, h3⟩ := hull σ hσ _ _ hq himg
      obtain ⟨h4, h5⟩ := raise_tuple hvert h2 h3
      have := hreg.card_le_of_hull _
        (fun w hw hw0 => ⟨(h4 w hw hw0).1, congrArg Mark.stratum (h4 w hw hw0).2⟩) h5
      omega)
    (fun σ hσ k q hq himg hc => by
      obtain ⟨h2, h3⟩ := hull σ hσ k q hq himg
      rcases k with _ | k
      · simp at himg
        exact absurd himg.symm (T.nonempty_of_mem_faces hσ).ne_empty
      exact markVolume_disc_ne_zero hreg hvert hr hc h2 h3)
  revert φ
  rw [hspace]
  exact fun φ => ⟨P, ⟨φ⟩⟩

/-- The direction of the ray `α` of `p` rays at equal angles. The first ray is turned by a quarter of
the angle between them, so that none is parallel to the first axis. -/
def rayDirection (p : ℕ) (α : Fin p) : Fin 3 → ℝ :=
  ![Real.cos ((4 * α + 1) * Real.pi / (2 * p)), Real.sin ((4 * α + 1) * Real.pi / (2 * p)), 0]

/-- The points above and below the open ray `α` from the centre of the square. -/
def rayWall (p : ℕ) (α : Fin p) : Set (Fin 3 → ℝ) :=
  {q | ∃ r : ℝ, 0 < r ∧ q 0 = 1 / 2 + r * rayDirection p α 0 ∧ q 1 = 1 / 2 + r * rayDirection p α 1}

open Classical in
/-- The star-like disc with `p` rays at equal angles and the cylinder over it, without decorations.
The signs of its rays are `ε`, of its centre `κ` and of its regions `δ`. -/
def starMark {p : ℕ} (ε : Fin p → ℤˣ) (κ δ : ℤˣ) (q : Fin 3 → ℝ) : Mark fun _ => Unit :=
  if q 0 = 1 / 2 ∧ q 1 = 1 / 2 then .line () (κ * δ)
  else if h : ∃ α, q ∈ rayWall p α then
    .surface ((), if q 1 < 1 / 2 then ε h.choose * δ else -(ε h.choose * δ))
  else .bulk ()

/-- No ray is parallel to the first axis. -/
theorem rayDirection_one_ne_zero {p : ℕ} (α : Fin p) : rayDirection p α 1 ≠ 0 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast α.pos.ne'
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have h2 : (2 * p * n : ℝ) = 4 * α + 1 := by
    field_simp at hn
    linarith
  have h3 : 4 * (α : ℤ) + 1 = 2 * (p * n) := by
    rw [← mul_assoc]
    exact_mod_cast h2.symm
  omega

/-- Different rays have different directions. -/
theorem rayDirection_injective (p : ℕ) : Function.Injective (rayDirection p) := fun α β h => by
  have hp : (0 : ℝ) < p := by exact_mod_cast α.pos
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (congrFun h 0) (congrFun h 1))
  have h2 : ((α : ℝ) - β) = p * k := by
    field_simp at hk
    linarith
  have h3 : (α : ℤ) - β = p * k := by exact_mod_cast h2
  have hα := α.isLt
  have hβ := β.isLt
  have hk0 : k = 0 := by
    by_contra hne
    have : (p : ℤ) ≤ |(α : ℤ) - β| := by
      rw [h3, abs_mul, Nat.abs_cast]
      exact le_mul_of_one_le_right (Int.natCast_nonneg p) (Int.one_le_abs hne)
    rw [le_abs] at this
    omega
  rw [hk0, mul_zero] at h3
  exact Fin.ext (by omega)

/-- The rays are disjoint. -/
theorem eq_of_mem_rayWall {p : ℕ} {α β : Fin p} {q : Fin 3 → ℝ} (hα : q ∈ rayWall p α)
    (hβ : q ∈ rayWall p β) : α = β := by
  obtain ⟨r, hr, h0, h1⟩ := hα
  obtain ⟨s, hs, h0', h1'⟩ := hβ
  have e0 : r * rayDirection p α 0 = s * rayDirection p β 0 := by linarith
  have e1 : r * rayDirection p α 1 = s * rayDirection p β 1 := by linarith
  have norm : ∀ γ : Fin p, rayDirection p γ 0 ^ 2 + rayDirection p γ 1 ^ 2 = 1 :=
    fun γ => Real.cos_sq_add_sin_sq _
  have hrs : r ^ 2 = s ^ 2 := by
    calc r ^ 2 = (r * rayDirection p α 0) ^ 2 + (r * rayDirection p α 1) ^ 2 := by
          linear_combination -r ^ 2 * norm α
      _ = s ^ 2 := by rw [e0, e1]; linear_combination s ^ 2 * norm β
  obtain rfl : r = s := by
    rwa [sq_eq_sq₀ hr.le hs.le] at hrs
  refine rayDirection_injective p (funext fun i => ?_)
  fin_cases i
  exacts [mul_left_cancel₀ hr.ne' e0, mul_left_cancel₀ hr.ne' e1, rfl]

/-- A ray is cut out by a line and a half plane. -/
theorem mem_rayWall_iff {p : ℕ} {α : Fin p} {q : Fin 3 → ℝ} : q ∈ rayWall p α ↔
    (q 0 - 1 / 2) * rayDirection p α 1 = (q 1 - 1 / 2) * rayDirection p α 0 ∧
      0 < (q 1 - 1 / 2) * rayDirection p α 1 := by
  have h1 := rayDirection_one_ne_zero α
  constructor
  · rintro ⟨r, hr, e0, e1⟩
    rw [e0, e1]
    refine ⟨by ring, ?_⟩
    rw [add_sub_cancel_left, mul_assoc]
    exact mul_pos hr (mul_self_pos.2 h1)
  · rintro ⟨h, h0⟩
    refine ⟨(q 1 - 1 / 2) / rayDirection p α 1, ?_, ?_, ?_⟩
    · have := div_pos h0 (mul_self_pos.2 h1)
      rwa [mul_div_mul_right _ _ h1] at this
    · field_simp
      linarith
    · field_simp
      ring

variable {p : ℕ} {ε : Fin p → ℤˣ} {κ δ : ℤˣ}

/-- The centre of the star-like disc. -/
theorem starMark_centre {q : Fin 3 → ℝ} (hq : q 0 = 1 / 2 ∧ q 1 = 1 / 2) :
    starMark ε κ δ q = .line () (κ * δ) :=
  if_pos hq

/-- A point of a ray is not the centre. -/
theorem not_centre_of_mem_rayWall {α : Fin p} {q : Fin 3 → ℝ} (hq : q ∈ rayWall p α) :
    ¬(q 0 = 1 / 2 ∧ q 1 = 1 / 2) := fun h => by
  have := (mem_rayWall_iff.1 hq).2
  rw [h.2, sub_self, zero_mul] at this
  exact this.false

/-- The marks on a ray. -/
theorem starMark_ray {α : Fin p} {q : Fin 3 → ℝ} (hq : q ∈ rayWall p α) : starMark ε κ δ q =
    .surface ((), if rayDirection p α 1 < 0 then ε α * δ else -(ε α * δ)) := by
  have h : ∃ α, q ∈ rayWall p α := ⟨α, hq⟩
  have hs : q 1 < 1 / 2 ↔ rayDirection p α 1 < 0 := by
    obtain ⟨r, hr, -, h1⟩ := hq
    rw [h1, add_lt_iff_neg_left, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hr, neg_pos]
  rw [starMark, if_neg (not_centre_of_mem_rayWall hq), dif_pos h, eq_of_mem_rayWall h.choose_spec hq]
  simp only [hs]

/-- The marks off the centre and the rays. -/
theorem starMark_region {q : Fin 3 → ℝ} (h0 : ¬(q 0 = 1 / 2 ∧ q 1 = 1 / 2))
    (h : ∀ α, q ∉ rayWall p α) : starMark ε κ δ q = .bulk () := by
  rw [starMark, if_neg h0, dif_neg (not_exists.2 h)]

/-- Every point is over the centre, over a ray or over a region. -/
theorem starMark_cases (q : Fin 3 → ℝ) :
    ((q 0 = 1 / 2 ∧ q 1 = 1 / 2) ∧ starMark ε κ δ q = .line () (κ * δ)) ∨
      (∃ α, q ∈ rayWall p α ∧ starMark ε κ δ q =
        .surface ((), if rayDirection p α 1 < 0 then ε α * δ else -(ε α * δ))) ∨
      (¬(q 0 = 1 / 2 ∧ q 1 = 1 / 2) ∧ ∀ α, q ∉ rayWall p α) ∧ starMark ε κ δ q = .bulk () := by
  by_cases hc : q 0 = 1 / 2 ∧ q 1 = 1 / 2
  · exact .inl ⟨hc, starMark_centre hc⟩
  by_cases hr : ∃ α, q ∈ rayWall p α
  · exact .inr (.inl (hr.imp fun α hα => ⟨hα, starMark_ray hα⟩))
  · exact .inr (.inr ⟨⟨hc, not_exists.1 hr⟩, starMark_region hc (not_exists.1 hr)⟩)

/-- The star-like disc is the same at every height. -/
theorem starMark_add_vertical (q : Fin 3 → ℝ) (z : ℝ) :
    starMark ε κ δ (q + z • Pi.single 2 1) = starMark ε κ δ q := by
  have h0 : (q + z • Pi.single 2 1 : Fin 3 → ℝ) 0 = q 0 := by simp
  have h1 : (q + z • Pi.single 2 1 : Fin 3 → ℝ) 1 = q 1 := by simp
  have h : ∀ α : Fin p, q + z • Pi.single 2 1 ∈ rayWall p α ↔ q ∈ rayWall p α := fun α => by
    rw [mem_rayWall_iff, mem_rayWall_iff, h0, h1]
  by_cases hc : q 0 = 1 / 2 ∧ q 1 = 1 / 2
  · rw [starMark_centre hc, starMark_centre (by rwa [h0, h1])]
  by_cases hr : ∃ α, q ∈ rayWall p α
  · obtain ⟨α, hα⟩ := hr
    rw [starMark_ray hα, starMark_ray ((h α).2 hα)]
  · rw [not_exists] at hr
    rw [starMark_region hc hr, starMark_region (by rwa [h0, h1]) fun α => mt (h α).1 (hr α)]

/-- The star-like discs have no creases. -/
theorem starMark_ne_crease (q : Fin 3 → ℝ) (x : Unit) : starMark ε κ δ q ≠ .crease x := by
  unfold starMark
  split_ifs <;> nofun

/-- The star-like discs are regular pictures. -/
theorem isRegularPicture_starMark (S : Set (Fin 3 → ℝ)) :
    IsRegularPicture (starMark ε κ δ) S := by
  have hcases := fun q => starMark_cases (ε := ε) (κ := κ) (δ := δ) q
  refine ⟨fun q _ _ => eventually_nhdsWithin_of_eventually_nhds ?_,
    fun q _ x hx => absurd hx (starMark_ne_crease q x), fun y z => ?_, fun z => ?_, fun q _ => ?_⟩
  · rcases hcases q with ⟨-, e⟩ | ⟨α, hα, e⟩ | ⟨-, e⟩
    · refine .of_forall fun r hr => ?_
      rcases hcases r with ⟨-, e'⟩ | ⟨β, -, e'⟩ | ⟨-, e'⟩ <;> rw [e, e'] at hr ⊢ <;>
        simp [Mark.stratum] at hr
    · -- nearby there are no other rays
      have hother : ∀ β, β ≠ α → ∀ᶠ r in 𝓝 q, r ∉ rayWall p β := fun β hβ => by
        have hcl : IsClosed {r : Fin 3 → ℝ | (r 0 - 1 / 2) * rayDirection p β 1 =
            (r 1 - 1 / 2) * rayDirection p β 0 ∧ 0 ≤ (r 1 - 1 / 2) * rayDirection p β 1} := by
          refine (isClosed_eq ?_ ?_).and (isClosed_le ?_ ?_) <;> fun_prop
        refine (hcl.isOpen_compl.eventually_mem fun h => hβ ?_).mono fun r hr h =>
          hr ((mem_rayWall_iff.1 h).imp_right le_of_lt)
        refine eq_of_mem_rayWall (mem_rayWall_iff.2 ⟨h.1, h.2.lt_of_ne fun h0 => ?_⟩) hα
        have h1 : q 1 - 1 / 2 = 0 :=
          (mul_eq_zero.1 h0.symm).resolve_right (rayDirection_one_ne_zero β)
        have h2 := h.1
        rw [h1, zero_mul] at h2
        exact not_centre_of_mem_rayWall hα ⟨sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right
          (rayDirection_one_ne_zero β)), sub_eq_zero.1 h1⟩
      filter_upwards [eventually_all.2 fun β => eventually_imp_distrib_left.2 (hother β)] with r hr hs
      rcases hcases r with ⟨-, e'⟩ | ⟨β, hβ, e'⟩ | ⟨-, e'⟩
      · rw [e, e'] at hs
        simp [Mark.stratum] at hs
      · obtain rfl : β = α := by_contra fun h => hr β h hβ
        rw [e, e']
      · rw [e, e'] at hs
        simp [Mark.stratum] at hs
    · refine .of_forall fun r hr => ?_
      rcases hcases r with ⟨-, e'⟩ | ⟨β, -, e'⟩ | ⟨-, e'⟩ <;> rw [e, e'] at hr ⊢ <;>
        simp [Mark.stratum] at hr
  · refine (finite_range fun α : Fin p =>
      (![1 / 2 + (y - 1 / 2) * rayDirection p α 0 / rayDirection p α 1, y, z] : Fin 3 → ℝ)).subset ?_
    rintro q ⟨-, rfl, rfl, h2⟩
    rcases hcases q with ⟨-, e⟩ | ⟨α, hα, -⟩ | ⟨-, e⟩
    · rw [e] at h2
      exact absurd h2 (by decide : (1 : Fin 4) ≠ 2)
    · refine ⟨α, funext fun i => ?_⟩
      have := (mem_rayWall_iff.1 hα).1
      have h1 := rayDirection_one_ne_zero α
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        field_simp
        linarith
      · rfl
      · rfl
    · rw [e] at h2
      exact absurd h2 (by decide : (3 : Fin 4) ≠ 2)
  · refine (finite_singleton (![1 / 2, 1 / 2, z] : Fin 3 → ℝ)).subset ?_
    rintro q ⟨-, rfl, h1⟩
    rcases hcases q with ⟨⟨h0, h1⟩, -⟩ | ⟨α, -, e⟩ | ⟨-, e⟩
    · funext i
      fin_cases i
      exacts [h0, h1, rfl]
    · rw [e] at h1
      exact absurd h1 (by decide : (2 : Fin 4) ≠ 1)
    · rw [e] at h1
      exact absurd h1 (by decide : (3 : Fin 4) ≠ 1)
  · rcases hcases q with ⟨-, e⟩ | ⟨α, -, e⟩ | ⟨-, e⟩ <;> simp [e, Mark.stratum]

/-- The star-like discs are semilinear. -/
theorem isSemilinear_starMark : IsSemilinear (starMark ε κ δ) := by
  classical
  have hc : ∀ i, IsPiecewiseAffine fun q : Fin 3 → ℝ => q i - 1 / 2 := fun i =>
    (IsPiecewiseAffine.id.apply i).sub (.const _)
  have hray : ∀ α : Fin p, IsSemilinear fun q => q ∈ rayWall p α := fun α => by
    simp only [mem_rayWall_iff]
    refine (((hc 0).mul_const _).isSemilinear_eq ((hc 1).mul_const _)).and ?_
    simpa only [not_le] using (((hc 1).mul_const _).isSemilinear_le (.const 0)).map Not
  choose R hR using hray
  obtain ⟨A, hA⟩ := ((hc 0).isSemilinear_eq (.const 0)).and ((hc 1).isSemilinear_eq (.const 0))
  refine ⟨A ∪ Finset.univ.biUnion R, fun x y h => ?_⟩
  have ha := hA x y fun a ha => h a (Finset.mem_union_left _ ha)
  have hr : ∀ α, (x ∈ rayWall p α) = (y ∈ rayWall p α) := fun α => hR α x y fun a ha =>
    h a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, ha⟩))
  simp only [sub_eq_zero] at ha
  rcases starMark_cases (ε := ε) (κ := κ) (δ := δ) x with ⟨hx, e⟩ | ⟨α, hα, e⟩ | ⟨⟨hx, hx'⟩, e⟩
  · rw [e, starMark_centre (ha ▸ hx)]
  · rw [e, starMark_ray (hr α ▸ hα)]
  · rw [e, starMark_region (ha ▸ hx) fun α => hr α ▸ hx' α]

end FurtherTheory

end
