/-
The canonical family of rounded polygons through a fold.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.FoldModel
import Canon.Lemmas.LowDimensionalTopology.Moves.FoldPosition
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedNear

/-!
# The family through a fold

At a folded position let `c` be the end of the folded edge and `N` the vector of the edge after
it.  The family `R + (τ - η X) H N` moves the rounded polygons `R` by the rounded hat `H` of `c`,
with `X` the coordinate along the fold which kills the projection of `N`: for `η = 0` these are
the roundings of the polygons with `c` moved by `τ N`.  In the frame of the fold it is the fold
model.

## Main results

* `LowDimensionalTopology.foldCurve`: the family.
* `LowDimensionalTopology.exists_isNearPolygon_foldCurve`: it stays near the polygons.
* `LowDimensionalTopology.IsFoldPosition.exists_model`: in the window round the fold it is the model.
* `LowDimensionalTopology.IsFoldPosition.foldHat_eq_zero`: away from two edges it rests.
-/

open Set Diagram Reidemeister
open scoped ContDiff Topology

noncomputable section

namespace LowDimensionalTopology

variable {κ : Type*} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A small periodic perturbation of a curve near a polygon stays near it. -/
theorem IsNearPolygon.add_small {η a : ℝ} {v : κ × ZMod m → E} {c p : κ → ℝ → E}
    (hc : IsNearPolygon η v c) (hp : ∀ i, ContDiff ℝ 1 (p i))
    (hper : ∀ i, Function.Periodic (p i) (m : ℝ)) (ha : ∀ i x, ‖p i x‖ ≤ a)
    (hd : ∀ i x, ‖deriv (p i) x‖ ≤ a) : IsNearPolygon (η + a) v fun i x => c i x + p i x := by
  have hda : ∀ i x, deriv (fun x => c i x + p i x) x = deriv (c i) x + deriv (p i) x := fun i x =>
    deriv_fun_add ((hc.contDiff i).differentiable one_ne_zero x)
      ((hp i).differentiable one_ne_zero x)
  refine ⟨fun i => (hc.contDiff i).add (hp i), fun i x => ?_, fun i x => ?_,
    fun i K x hx => ?_, fun i K x hx => ?_⟩
  · show c i (x + m) + p i (x + m) = c i x + p i x
    rw [hc.periodic i x, hper i x]
  · rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (hc.norm_sub_le i x) (ha i x))
  · have h0 : 0 ≤ a := (norm_nonneg _).trans (ha i x)
    rw [hda, add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add
      (hc.deriv_edge i K x ⟨by linarith [hx.1], by linarith [hx.2]⟩) (hd i x))
  · have h0 : 0 ≤ a := (norm_nonneg _).trans (ha i x)
    obtain ⟨w, hw, hxw⟩ := hc.deriv_vertex i K x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨w, hw, ?_⟩
    rw [hda, add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add hxw (hd i x))

/-- Curves near given polygons are bounded together with their velocities. -/
theorem exists_bound_of_isNearPolygon [Finite κ] [NeZero m] (v : κ × ZMod m → E) :
    ∃ B > 0, ∀ c, IsNearPolygon (1 / 4) v c →
      ∀ i x, ‖c i x‖ ≤ B ∧ ‖deriv (c i) x‖ ≤ B := by
  obtain ⟨B, hB, hle⟩ := exists_pos_forall_ge_of_finite fun a : κ × ZMod m => ‖v a‖
  refine ⟨2 * B + 1 / 4, by positivity, fun c hc i x => ⟨?_, ?_⟩⟩
  · have h1 : ‖polyCurve v i x‖ ≤ B := by
      rw [polyCurve_eq_edgePoint, edgePoint]
      have hs := Int.fract_nonneg x
      have hs' : 0 ≤ 1 - Int.fract x := by linarith [Int.fract_lt_one x]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
        abs_of_nonneg hs']
      calc _ ≤ (1 - Int.fract x) * B + Int.fract x * B :=
            add_le_add (mul_le_mul_of_nonneg_left (hle _) hs')
              (mul_le_mul_of_nonneg_left (hle _) hs)
        _ = B := by ring
    linarith [norm_le_norm_sub_add (c i x) (polyCurve v i x), hc.norm_sub_le i x]
  · obtain ⟨hr₁, hr₂⟩ := abs_le.1 (abs_sub_round x)
    obtain ⟨w, ⟨s, t, hs, ht, hst, rfl⟩, hw⟩ :=
      hc.deriv_vertex i (round x) x ⟨by linarith, by linarith⟩
    refine (norm_le_norm_sub_add (deriv (c i) x) (s • (v (i, ((round x : ℤ) : ZMod m)) -
      v (i, ((round x - 1 : ℤ) : ZMod m))) + t • (v (i, ((round x + 1 : ℤ) : ZMod m)) -
      v (i, ((round x : ℤ) : ZMod m))))).trans ?_
    have hb : ∀ p q, ‖v p - v q‖ ≤ 2 * B := fun p q =>
      (norm_sub_le _ _).trans (by linarith [hle p, hle q])
    have bd : ∀ r : ℝ, 0 ≤ r → ∀ p q, ‖r • (v p - v q)‖ ≤ r * (2 * B) := fun r hr p q => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left (hb p q) hr
    refine le_trans (add_le_add hw
      ((norm_add_le _ _).trans (add_le_add (bd s hs _ _) (bd t ht _ _)))) ?_
    rw [← add_mul, hst]
    linarith

/-- Up to the rounding before the next vertices a rounded polygon is the arc at a vertex. -/
theorem roundedCurve_eq_cornerArc_of_le {ε x : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (v : κ × ZMod m → E) (i : κ) {K : ℤ} (hx : |x - K| ≤ 1 - ε) :
    roundedCurve ε v i x = cornerArc ε (v (i, (K : ZMod m)))
      (v (i, (K : ZMod m)) - v (i, ((K - 1 : ℤ) : ZMod m)))
      (v (i, ((K + 1 : ℤ) : ZMod m)) - v (i, (K : ZMod m))) (x - K) := by
  rcases lt_or_ge |x - K| (3 / 4) with h | h
  · exact roundedCurve_eq_cornerArc hε hε4 h
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  rcases le_abs.1 h with g | g
  · have hf : ⌊x⌋ = K := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    have hd : ε ≤ |x - round x| := by
      rw [abs_sub_round_eq_min, Int.fract, hf]
      exact le_min (by linarith) (by linarith)
    rw [roundedCurve_eq_polyCurve hε v i hd, cornerArc_of_ge hε (by linarith),
      polyCurve_eq_edgePoint, Int.fract, hf, edgePoint_eq_add]
    simp [cyclicNext]
  · have hf : ⌊x⌋ = K - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hd : ε ≤ |x - round x| := by
      rw [abs_sub_round_eq_min, Int.fract, hf]
      push_cast
      exact le_min (by linarith) (by linarith)
    rw [roundedCurve_eq_polyCurve hε v i hd, cornerArc_of_le hε (by linarith),
      polyCurve_eq_edgePoint, Int.fract, hf, edgePoint_eq_add]
    simp only [cyclicNext]
    push_cast
    rw [sub_add_cancel, sub_smul x (K : ℝ)]
    module

variable (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : κ × ZMod m → E) (g : κ × ZMod m)

/-- The coordinate along the fold which kills the edge after the folded one. -/
def foldAlong : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  let n := pdir π (cyclicNext κ m) v (cyclicNext κ m (cyclicNext κ m g))
  (planeDet (pdir π (cyclicNext κ m) v g) n)⁻¹ •
    (n 1 • EuclideanSpace.proj 0 - n 0 • EuclideanSpace.proj 1)

/-- The coordinate across the fold. -/
def foldAcross : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  let e := pdir π (cyclicNext κ m) v g
  (planeDet e (pdir π (cyclicNext κ m) v (cyclicNext κ m (cyclicNext κ m g))))⁻¹ •
    (e 0 • EuclideanSpace.proj 1 - e 1 • EuclideanSpace.proj 0)

/-- The frame of the fold. -/
def foldFrame : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj 0).smulRight (pdir π (cyclicNext κ m) v g) +
    (EuclideanSpace.proj 1).smulRight
      (pdir π (cyclicNext κ m) v (cyclicNext κ m (cyclicNext κ m g)))

variable [DecidableEq κ]

/-- The rounded hat of the end of the folded edge. -/
def foldHat (ε : ℝ) : κ → ℝ → ℝ :=
  roundedCurve ε (Pi.single (cyclicNext κ m (cyclicNext κ m g)) (1 : ℝ))

/-- The family through the fold. -/
def foldCurve (ε τ η : ℝ) (i : κ) (x : ℝ) : E :=
  roundedCurve ε v i x +
    ((τ - η * foldAlong π v g (π (roundedCurve ε v i x) - π (v (cyclicNext κ m g)))) *
      foldHat g ε i x) •
      (v (cyclicNext κ m (cyclicNext κ m (cyclicNext κ m g))) -
        v (cyclicNext κ m (cyclicNext κ m g)))

/-- The polygons with the end of the folded edge moved along the edge after it. -/
def foldSlide (τ : ℝ) : κ × ZMod m → E :=
  v + τ • (Pi.single (cyclicNext κ m (cyclicNext κ m g))
    (v (cyclicNext κ m (cyclicNext κ m (cyclicNext κ m g))) -
      v (cyclicNext κ m (cyclicNext κ m g))) : κ × ZMod m → E)

/-- The rounded hat times a vector. -/
theorem foldHat_smul (ε : ℝ) (w : E) (i : κ) (x : ℝ) :
    foldHat g ε i x • w =
      roundedCurve ε (Pi.single (cyclicNext κ m (cyclicNext κ m g)) w) i x := by
  have h := roundedCurve_map ((ContinuousLinearMap.id ℝ ℝ).smulRight w) ε
    (Pi.single (cyclicNext κ m (cyclicNext κ m g)) (1 : ℝ)) i x
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at h
  rw [foldHat, h]
  congr 1
  funext a
  by_cases ha : a = cyclicNext κ m (cyclicNext κ m g)
  · subst ha; simp
  · simp [Pi.single_eq_of_ne ha]

/-- The family is the rounded slide, perturbed. -/
theorem foldCurve_eq (ε τ η : ℝ) (i : κ) (x : ℝ) :
    foldCurve π v g ε τ η i x = roundedCurve ε (foldSlide v g τ) i x +
      (-(η * (foldAlong π v g (π (roundedCurve ε v i x) - π (v (cyclicNext κ m g))) *
        foldHat g ε i x))) •
      (v (cyclicNext κ m (cyclicNext κ m (cyclicNext κ m g))) -
        v (cyclicNext κ m (cyclicNext κ m g))) := by
  rw [foldCurve, foldSlide, roundedCurve_add, roundedCurve_smul, ← foldHat_smul, smul_smul,
    add_assoc, ← add_smul]
  congr 2
  ring

/-- Without perturbation the family is the rounded slide. -/
theorem foldCurve_zero (ε τ : ℝ) (i : κ) (x : ℝ) :
    foldCurve π v g ε τ 0 i x = roundedCurve ε (foldSlide v g τ) i x := by
  rw [foldCurve_eq]; simp

/-- The family is smooth in the two constants and the parameter. -/
theorem contDiff_foldCurve {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (i : κ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => foldCurve π v g ε p.1 p.2.1 i p.2.2 := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hR := (contDiff_roundedCurve hε hε4 v i).comp hx
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => foldHat g ε i p.2.2 :=
    (contDiff_roundedCurve hε hε4 _ i).comp hx
  exact hR.add (((contDiff_fst.sub ((contDiff_fst.comp contDiff_snd).mul
    ((foldAlong π v g).contDiff.comp ((π.contDiff.comp hR).sub contDiff_const)))).mul hH).smul
      contDiff_const)

/-- The family has the period of the polygons. -/
theorem periodic_foldCurve (ε τ η : ℝ) (i : κ) :
    Function.Periodic (foldCurve π v g ε τ η i) (m : ℝ) := fun x => by
  simp only [foldCurve, foldHat]
  rw [periodic_roundedCurve ε v i x,
    periodic_roundedCurve ε (Pi.single (cyclicNext κ m (cyclicNext κ m g)) (1 : ℝ)) i x]

/-- The projection of the family moves along the projection of the edge after the folded one. -/
theorem map_foldCurve (ε τ η : ℝ) (i : κ) (x : ℝ) :
    π (foldCurve π v g ε τ η i x) = π (roundedCurve ε v i x) +
      ((τ - η * foldAlong π v g (π (roundedCurve ε v i x) - π (v (cyclicNext κ m g)))) *
        foldHat g ε i x) •
        pdir π (cyclicNext κ m) v (cyclicNext κ m (cyclicNext κ m g)) := by
  simp only [foldCurve, map_add, map_smul, map_sub, pdir]

/-- **The family stays near the polygons.** -/
theorem exists_isNearPolygon_foldCurve [Finite κ] [NeZero m] (τ₀ : ℝ) {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∃ δ > 0, ∀ ε τ η : ℝ, 0 < ε → ε < δ → |τ - τ₀| < δ → |η| < δ →
      IsNearPolygon η₁ (foldSlide v g τ₀) (foldCurve π v g ε τ η) := by
  set c := cyclicNext κ m (cyclicNext κ m g)
  set N := v (cyclicNext κ m c) - v c with hN
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_isNearPolygon_roundedCurve (foldSlide v g τ₀) (half_pos hη₁)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_isNearPolygon_roundedCurve v (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_isNearPolygon_roundedCurve (Pi.single c (1 : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨B, hB, hBle⟩ := exists_bound_of_isNearPolygon v
  obtain ⟨B', hB', hB'le⟩ := exists_bound_of_isNearPolygon (Pi.single c (1 : ℝ))
  set L := (foldAlong π v g).comp π
  set C := (2 * (‖L‖ * (B + ‖v (cyclicNext κ m g)‖)) * B' + 1) * (‖N‖ + 1) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨min (min (min δ₁ (δ₁ / (‖N‖ + 1))) (min δ₂ δ₃)) (min (1 / 4) (η₁ / (2 * C))),
    by positivity, fun ε τ η hε hεδ hτ hη => ?_⟩
  simp only [lt_min_iff] at hεδ hτ hη
  obtain ⟨⟨⟨hε₁, -⟩, hε₂, hε₃⟩, hε4, -⟩ := hεδ
  have hw : ∀ a, ‖foldSlide v g τ a - foldSlide v g τ₀ a‖ < δ₁ := fun a => by
    have h4 : |τ - τ₀| * (‖N‖ + 1) < δ₁ := (lt_div_iff₀ (by positivity)).1 hτ.1.1.2
    simp only [foldSlide, Pi.add_apply, Pi.smul_apply, add_sub_add_left_eq_sub, ← sub_smul,
      norm_smul, Real.norm_eq_abs]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) h4
    by_cases ha : a = c
    · rw [ha, Pi.single_eq_same]; exact le_add_of_nonneg_right zero_le_one
    · rw [Pi.single_eq_of_ne ha, norm_zero]; positivity
  have key := (h₁ ε ⟨hε, hε₁⟩ _ hw).add_small (p := fun i x =>
    (-(η * (foldAlong π v g (π (roundedCurve ε v i x) - π (v (cyclicNext κ m g))) *
      foldHat g ε i x))) • N) (a := η₁ / 2) ?_ ?_ ?_ ?_
  · rw [add_halves] at key
    convert key using 2 with i
    funext x
    exact foldCurve_eq π v g ε τ η i x
  · intro i
    refine ((contDiff_const.mul (((foldAlong π v g).contDiff.comp ((π.contDiff.comp
      ((contDiff_roundedCurve hε hε4.le v i).of_le (by simp))).sub contDiff_const)).mul
        ((contDiff_roundedCurve hε hε4.le _ i).of_le (by simp)))).neg).smul contDiff_const
  · intro i x
    simp only [foldHat]
    rw [periodic_roundedCurve ε v i x, periodic_roundedCurve ε (Pi.single c (1 : ℝ)) i x]
  all_goals
    intro i x
    obtain ⟨bR, bR'⟩ := hBle _ (h₂ ε ⟨hε, hε₂⟩ v fun a => by simp [hδ₂]) i x
    obtain ⟨bH, bH'⟩ := hB'le _
      (h₃ ε ⟨hε, hε₃⟩ (Pi.single c (1 : ℝ)) fun a => by simp [hδ₃]) i x
    rw [Real.norm_eq_abs] at bH bH'
    set F := ‖L‖ * (B + ‖v (cyclicNext κ m g)‖) with hF
    have hF0 : 0 ≤ F := by positivity
    have hηC : |η| * C ≤ η₁ / 2 := by
      have := (lt_div_iff₀ (by positivity)).1 hη.2.2
      linarith
    have f0 : |foldAlong π v g (π (roundedCurve ε v i x) - π (v (cyclicNext κ m g)))| ≤ F := by
      rw [← map_sub, ← Real.norm_eq_abs]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _))
  · rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_mul, abs_mul]
    refine le_trans ?_ hηC
    rw [mul_assoc |η|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc _ ≤ F * B' * ‖N‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul f0 bH (abs_nonneg _) hF0) (norm_nonneg _)
      _ ≤ C := by
          rw [hC]
          exact mul_le_mul (by nlinarith) (by linarith) (norm_nonneg _) (by positivity)
  · have dR := ((contDiff_roundedCurve hε hε4.le v i).differentiable (by simp) x).hasDerivAt
    have dH : HasDerivAt (foldHat g ε i) (deriv (foldHat g ε i) x) x :=
      ((contDiff_roundedCurve hε hε4.le _ i).differentiable (by simp) x).hasDerivAt
    have dp := ((((foldAlong π v g).hasFDerivAt.comp_hasDerivAt x
      ((π.hasFDerivAt.comp_hasDerivAt x dR).sub_const (π (v (cyclicNext κ m g))))).mul
        dH).const_mul η).neg.smul_const N
    have dp' : HasDerivAt (fun x => (-(η * (foldAlong π v g (π (roundedCurve ε v i x) -
      π (v (cyclicNext κ m g))) * foldHat g ε i x))) • N) _ x := dp
    rw [dp'.deriv, norm_smul, norm_neg, Real.norm_eq_abs, abs_mul]
    refine le_trans ?_ hηC
    rw [mul_assoc |η|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have f1 : |foldAlong π v g (π (deriv (roundedCurve ε v i) x))| ≤ F := by
      rw [← Real.norm_eq_abs]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (bR'.trans (le_add_of_nonneg_right (norm_nonneg _))) (norm_nonneg _))
    calc _ ≤ (F * B' + F * B') * ‖N‖ := mul_le_mul_of_nonneg_right
          ((abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul]; exact mul_le_mul f1 bH (abs_nonneg _) hF0)
            (by rw [abs_mul]; exact mul_le_mul f0 bH' (abs_nonneg _) hF0))) (norm_nonneg _)
      _ ≤ C := by
          rw [hC]
          exact mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)

namespace IsFoldPosition

variable {π v g} {s₀ : ℝ} [NeZero m]

omit [DecidableEq κ] [NeZero m] in
/-- The two directions of the frame are independent. -/
theorem det_ne_zero (h : IsFoldPosition π v g s₀) : planeDet (pdir π (cyclicNext κ m) v g)
    (pdir π (cyclicNext κ m) v (cyclicNext κ m (cyclicNext κ m g))) ≠ 0 := by
  obtain ⟨hd, -, -⟩ := xParam_of_start v h.fold h.side
  rw [Reidemeister.planeDet_swap, hd, neg_neg]
  exact h.side

omit [DecidableEq κ] [NeZero m] in
/-- The coordinates in the frame. -/
theorem foldFrame_coord (h : IsFoldPosition π v g s₀) (z : EuclideanSpace ℝ (Fin 2)) :
    foldFrame π v g !₂[foldAlong π v g z, foldAcross π v g z] = z := by
  set e := pdir π (cyclicNext κ m) v g
  set n := pdir π (cyclicNext κ m) v (cyclicNext κ m (cyclicNext κ m g))
  have hD : e 0 * n 1 - e 1 * n 0 ≠ 0 := h.det_ne_zero
  have hi := mul_inv_cancel₀ hD
  ext j
  fin_cases j <;> simp [foldFrame, foldAlong, foldAcross, Diagram.planeDet, e, n] at hi ⊢
  · linear_combination z 0 * hi
  · linear_combination z 1 * hi

omit [DecidableEq κ] [NeZero m] in
/-- The frame of the vertices round the fold. -/
theorem coord_vertices (h : IsFoldPosition π v g s₀) :
    foldAlong π v g (pdir π (cyclicNext κ m) v g) = 1 ∧
      foldAcross π v g (pdir π (cyclicNext κ m) v g) = 0 ∧
      foldAlong π v g (pdir π (cyclicNext κ m) v (cyclicNext κ m g)) = -(1 - s₀) ∧
      foldAcross π v g (pdir π (cyclicNext κ m) v (cyclicNext κ m g)) = 0 ∧
      foldAlong π v g (pdir π (cyclicNext κ m) v (cyclicNext κ m (cyclicNext κ m g))) = 0 ∧
      foldAcross π v g (pdir π (cyclicNext κ m) v (cyclicNext κ m (cyclicNext κ m g))) = 1 := by
  set e := pdir π (cyclicNext κ m) v g
  set n := pdir π (cyclicNext κ m) v (cyclicNext κ m (cyclicNext κ m g))
  have hD : e 0 * n 1 - e 1 * n 0 ≠ 0 := h.det_ne_zero
  have hi := mul_inv_cancel₀ hD
  have a1 : foldAlong π v g e = 1 := by
    simp [foldAlong, Diagram.planeDet, e, n] at hi ⊢; linear_combination hi
  have a2 : foldAcross π v g e = 0 := by
    simp [foldAcross, Diagram.planeDet, e]; right; ring
  rw [pdir_next_of_fold h.fold, map_smul, map_smul, a1, a2]
  refine ⟨rfl, rfl, by simp, by simp, ?_, ?_⟩
  · simp [foldAlong, Diagram.planeDet, n]; right; ring
  · simp [foldAcross, Diagram.planeDet, e, n] at hi ⊢; linear_combination hi

omit [DecidableEq κ] [NeZero m] in
/-- The hat at the vertices round the fold. -/
theorem hat_vertices (h : IsFoldPosition π v g s₀) :
    cyclicNext κ m g ≠ cyclicNext κ m (cyclicNext κ m g) ∧
      g ≠ cyclicNext κ m (cyclicNext κ m g) ∧
      cyclicNext κ m (cyclicNext κ m (cyclicNext κ m g)) ≠ cyclicNext κ m (cyclicNext κ m g) := by
  obtain ⟨-, h2, h3⟩ := ne_of_fold h.mem h.fold h.side
  exact ⟨h3, h2, fun e => h3 (cyclicNext_injective _ _ e).symm⟩

/-- **The family in the window is the model.** -/
theorem exists_model (h : IsFoldPosition π v g s₀) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ X S₀ H : ℝ → ℝ, ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ S₀ ∧ ContDiff ℝ ∞ H ∧
      (∀ x ∈ Icc (-1 + ε) (1 - ε), X x = cornerArc ε 0 1 (-(1 - s₀)) x ∧ S₀ x = 0 ∧
        H x = cornerRamp ε x) ∧
      (∀ x ∈ Icc ε (2 - ε), X x = cornerArc ε (-(1 - s₀)) (-(1 - s₀)) 0 (x - 1) ∧
        S₀ x = 1 * cornerRamp ε (x - 1) ∧ H x = cornerArc ε (1 : ℝ) 1 (-1) (x - 1)) ∧
      (∀ x, foldHat g ε g.1 (foldParam g + x) = H x) ∧
      ∀ τ η x, π (foldCurve π v g ε τ η g.1 (foldParam g + x)) = π (v (cyclicNext κ m g)) +
        foldFrame π v g !₂[X x, S₀ x + (τ - η * X x) * H x] := by
  obtain ⟨hA, hB, hC⟩ := foldParam_edges g
  obtain ⟨n1, n2, n3⟩ := h.hat_vertices
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := h.coord_vertices
  set K := foldParam g with hK
  have hD : (g.1, ((K + 2 : ℤ) : ZMod m)) =
      cyclicNext κ m (cyclicNext κ m (cyclicNext κ m g)) := by
    rw [hC]; simp [cyclicNext, hK]; ring
  let R : ℝ → EuclideanSpace ℝ (Fin 2) := fun x =>
    π (roundedCurve ε v g.1 (K + x)) - π (v (cyclicNext κ m g))
  have hR : ContDiff ℝ ∞ R := ((π.contDiff.comp (contDiff_roundedCurve hε hε4 v g.1)).comp
    (contDiff_const.add contDiff_id)).sub contDiff_const
  refine ⟨fun x => foldAlong π v g (R x), fun x => foldAcross π v g (R x),
    fun x => foldHat g ε g.1 (K + x), (foldAlong π v g).contDiff.comp hR,
    (foldAcross π v g).contDiff.comp hR,
    (contDiff_roundedCurve hε hε4 _ g.1).comp (contDiff_const.add contDiff_id),
    fun x hx => ?_, fun x hx => ?_, fun _ => rfl, fun τ η x => ?_⟩
  · have hx' : |((K : ℝ) + x) - (K : ℤ)| ≤ 1 - ε :=
      abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [R, foldHat, roundedCurve_eq_cornerArc_of_le hε hε4 _ _ hx']
    rw [show ((K - 1 : ℤ) : ZMod m) = ((K + -1 : ℤ) : ZMod m) from rfl,
      show ((K : ℤ) : ZMod m) = ((K + 0 : ℤ) : ZMod m) by simp, ← hA, ← hB, ← hC,
      Pi.single_eq_of_ne n1, Pi.single_eq_of_ne n2, Pi.single_eq_same, add_sub_cancel_left]
    refine ⟨?_, ?_, ?_⟩
    · simp only [pdir, map_sub] at a1 b1
      simp only [cornerArc, map_add, map_smul, map_sub, smul_eq_mul]
      linear_combination x * a1 + cornerRamp ε x * (b1 - a1)
    · simp only [cornerArc, map_add, map_smul, map_sub, smul_eq_mul]
      simp only [pdir, map_sub] at a2 b2
      linear_combination x * a2 + cornerRamp ε x * (b2 - a2)
    · simp [cornerArc]
  · have hx' : |((K : ℝ) + x) - (K + 1 : ℤ)| ≤ 1 - ε := by
      push_cast
      exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [R, foldHat, roundedCurve_eq_cornerArc_of_le hε hε4 _ _ hx']
    rw [show ((K + 1 - 1 : ℤ) : ZMod m) = ((K + 0 : ℤ) : ZMod m) by simp,
      show ((K + 1 + 1 : ℤ) : ZMod m) = ((K + 2 : ℤ) : ZMod m) by simp; ring, ← hC, ← hB, hD,
      Pi.single_eq_of_ne n1, Pi.single_eq_of_ne n3, Pi.single_eq_same,
      show ((K : ℝ) + x - ((K + 1 : ℤ) : ℝ)) = x - 1 by push_cast; ring]
    refine ⟨?_, ?_, ?_⟩
    · simp only [pdir, map_sub] at b1 c1
      simp only [cornerArc, map_add, map_smul, map_sub, smul_eq_mul]
      linear_combination b1 + (x - 1) * b1 + cornerRamp ε (x - 1) * (c1 - b1)
    · simp only [pdir, map_sub] at b2 c2
      simp only [cornerArc, map_add, map_smul, map_sub, smul_eq_mul]
      linear_combination b2 + (x - 1) * b2 + cornerRamp ε (x - 1) * (c2 - b2)
    · simp [cornerArc]
  · rw [map_foldCurve]
    conv_lhs => rw [show π (roundedCurve ε v g.1 (K + x)) =
      π (v (cyclicNext κ m g)) + R x by simp [R]]
    have lin : ∀ a b T : ℝ, foldFrame π v g !₂[a, b + T] = foldFrame π v g !₂[a, b] +
        T • pdir π (cyclicNext κ m) v (cyclicNext κ m (cyclicNext κ m g)) := fun a b T => by
      simp [foldFrame, add_smul]; abel
    rw [lin, h.foldFrame_coord, add_assoc, add_sub_cancel_left]

omit [NeZero m] in
/-- **Away from the folded edge and the edge after it the family rests on straight edges.** -/
theorem foldHat_eq_zero {ε x : ℝ} (hε : 0 < ε) {i : κ} (hx : ε ≤ |x - round x|)
    (h₁ : ((i, ((⌊x⌋ : ℤ) : ZMod m)) : κ × ZMod m) ≠ cyclicNext κ m g)
    (h₂ : ((i, ((⌊x⌋ : ℤ) : ZMod m)) : κ × ZMod m) ≠ cyclicNext κ m (cyclicNext κ m g)) :
    foldHat g ε i x = 0 := by
  rw [foldHat, roundedCurve_eq_polyCurve hε _ i hx, polyCurve_eq_edgePoint, edgePoint,
    Pi.single_eq_of_ne h₂, Pi.single_eq_of_ne fun e => h₁ (cyclicNext_injective _ _ e)]
  simp

end IsFoldPosition

end LowDimensionalTopology
