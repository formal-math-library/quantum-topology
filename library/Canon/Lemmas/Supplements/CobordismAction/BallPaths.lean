import Canon.Lemmas.Supplements.CobordismAction.FlatFaces
import Canon.Lemmas.Supplements.CobordismAction.PictureMotion
import Canon.Lemmas.Supplements.CobordismAction.StrandBall

/-!
# Structure maps and paths of balls, discs and saddles with a strand

The structure maps of the bordisms of revolution with the cubic function are given by selected cuts,
restricted parameters and other labels.  Two such bordisms are the ends of a path when the cuts on
the straight way from the one to the other are good.

## Main definitions

* `Supplements.BallCuts.point`, `Supplements.BallCuts.path`: cuts without parameters and the
  straight way between them.

## Main results

* `Supplements.BallCuts.toTuple_congr`: the bordism depends on the values of the data over the
  extended simplex, and on the strand at the points of the bordism.
* `Supplements.BallCuts.reindex_toTuple`, `Supplements.BallCuts.gamma_toTuple`,
  `Supplements.BallCuts.spatial_toTuple`: the structure maps.
* `Supplements.BallCuts.spatial_path_zero`, `Supplements.BallCuts.spatial_path_one`: the ends of
  a path.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l l' m m' : ℕ} {k k' len : Fin 3 → ℕ} {Z Z' : Set ℝ}

namespace BallCuts

variable {X Y : BallCuts k l} {S : AxisStrand len Z} {S' : AxisStrand len Z'} {c : Fin (m + 1)}
  {h : c ≠ 0 → X.IsGood Z}

/-- The bordism depends on the values of the data over the extended simplex, and on the strand at
the points of the bordism. -/
theorem toTuple_congr {h' : c ≠ 0 → Y.IsGood Z'}
    (hcut : ∀ i j (s : ExtSimplex l), X.cut i j s.1 = Y.cut i j s.1)
    (hfst : ∀ s : ExtSimplex l, X.fst s.1 = Y.fst s.1)
    (hsnd : ∀ s : ExtSimplex l, X.snd s.1 = Y.snd s.1) (h₁ : S.fst = S'.fst) (h₂ : S.snd = S'.snd)
    (hheight : ∀ p ∈ halfPlane X.intervals (rate l) X.height, p.1 < 1 / 8 →
      S.height p.2.1 = S'.height p.2.1 ∧ deriv S.height p.2.1 = deriv S'.height p.2.1) :
    (X.toFlat S c h).toTuple = (Y.toFlat S' c h').toTuple := by
  refine FlatTuple.toTuple_congr_of_mem rfl
    (funext fun i => IntSimplex.ext (funext fun j => funext fun s => ?_)
      (funext fun j => funext fun s => ?_)) (fun u s => ?_) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ => Iff.rfl) fun _ q hq => ?_
  · exact congrArg (· - ballWidth i) (hcut i j s)
  · exact congrArg (· + ballWidth i) (hcut i j s)
  · refine funext (Fin.cases rfl fun i => ?_)
    fin_cases i
    · rfl
    · refine congrArg (1 * (u 0 ^ 2 + u 1 ^ 2) + ·) ?_
      exact congrArg₂ (fun κ a => cubicValue κ a (u 2)) (hfst s) (hsnd s)
  · have hρ : q.1 0 ^ 2 + q.1 1 ^ 2 < 1 / 8 := by
      have key : ∀ x : ℝ, |x - 0| < 1 / 4 → x ^ 2 < (1 / 4) ^ 2 := fun x hx =>
        sq_lt_sq.2 (by rwa [sub_zero, ← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hx)
      linarith [key _ hq.2.1, key _ hq.2.2]
    obtain ⟨h₃, h₄⟩ := hheight _ (mem_halfPlane hq.1) hρ
    constructor
    · funext i
      fin_cases i
      · exact congrArg (fun a : ℕ => 4 * (a : ℝ) + (1 / 4)⁻¹ * (q.1 0 - 0)) h₁
      · exact congrArg (fun a : ℕ => 4 * (a : ℝ) + (1 / 4)⁻¹ * (q.1 1 - 0)) h₂
      · exact h₃
    · funext i
      by_cases hi : i = 2
      · subst hi
        exact (S.fderiv_heightWith _).trans
          (h₄.trans (S'.fderiv_heightWith (q.1 2, q.2.1)).symm)
      · exact (coordinateSlope_strandCoord (fun _ => contDiff_const) _ hi).trans
          (coordinateSlope_strandCoord (fun _ => contDiff_const) _ hi).symm

/-- The bordism between selected cuts. -/
theorem reindex_toTuple (e : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) :
    (X.toFlat S c h).toTuple.reindex e =
      ((X.reindex e).toFlat S c fun hc => (h hc).reindex e).toTuple :=
  (FlatTuple.toTuple_reindex _ e).symm

/-- The bordism with another label. -/
theorem gamma_toTuple (f : Fin (m + 1) → Fin (m' + 1)) (hf : f 0 = 0) :
    (X.toFlat S c h).toTuple.gamma f =
      (X.toFlat S (f c) fun hc => h fun h₀ => hc ((congrArg f h₀).trans hf)).toTuple := by
  rw [← FlatTuple.toTuple_gamma]
  refine FlatTuple.toTuple_congr_of_mem rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun j => congrArg (timeDomain _ _) (Set.ext fun q => ?_)) (fun _ _ _ => Iff.rfl)
    fun _ _ _ => ⟨rfl, rfl⟩
  refine Set.mem_iUnion₂.trans ⟨fun ⟨β, hβ, hq⟩ => ?_, fun hq => ?_⟩
  · exact (congrArg f hq).trans hβ
  · have hc : c ≠ 0 := fun hc => j.succ_ne_zero (hq.symm.trans ((congrArg f hc).trans hf))
    obtain ⟨β, rfl⟩ := Fin.exists_succ_eq.2 hc
    exact ⟨β, hq, rfl⟩

variable (X) in
/-- Restricted parameters. -/
def spatial (f : Fin (l' + 1) →o Fin (l + 1)) : BallCuts k l' where
  cut i j s := X.cut i j (ExtSimplex.pushforward f s)
  fst s := X.fst (ExtSimplex.pushforward f s)
  snd s := X.snd (ExtSimplex.pushforward f s)
  monotone _ := X.monotone _
  smooth_cut i j := (X.smooth_cut i j).comp (ExtSimplex.pushforward f).contDiff
  smooth_fst := X.smooth_fst.comp (ExtSimplex.pushforward f).contDiff
  smooth_snd := X.smooth_snd.comp (ExtSimplex.pushforward f).contDiff

/-- The bordism at restricted parameters. -/
theorem spatial_toTuple (f : Fin (l' + 1) →o Fin (l + 1)) {h' : c ≠ 0 → (X.spatial f).IsGood Z} :
    (X.toFlat S c h).toTuple.spatial f = ((X.spatial f).toFlat S c h').toTuple := by
  rw [← FlatTuple.toTuple_spatial]
  refine FlatTuple.toTuple_congr_of_mem rfl rfl (fun u _ => ?_) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ => Iff.rfl) fun _ q _ => ⟨?_, ?_⟩
  · refine funext (Fin.cases rfl fun i => ?_)
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · exact (coordinateSlope_pullParam f (fun i => contDiff_strandCoord (fun _ => contDiff_const)
      (S.isStrandHeight l).smooth i) q).trans (funext fun i => by
        by_cases hi : i = 2
        · subst hi
          exact (S.fderiv_heightWith _).trans (S.fderiv_heightWith (q.1 2, q.2.1)).symm
        · exact (coordinateSlope_strandCoord (fun _ => contDiff_const) _ hi).trans
            (coordinateSlope_strandCoord (fun _ => contDiff_const) _ hi).symm)

end BallCuts

/-! ### Paths -/

/-- A number on the way from `x` to `y`. -/
def between (x y t : ℝ) : ℝ := x + t * (y - x)

/-- The way between two numbers is smooth. -/
theorem contDiff_between_ramp (x y : ℝ) : ContDiff ℝ ∞ fun s => between x y (ramp s) :=
  contDiff_const.add (contDiff_ramp.mul contDiff_const)

/-- The way between two numbers is monotone in both. -/
theorem between_le_between {x x' y y' t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ≤ x')
    (hy : y ≤ y') : between x y t ≤ between x' y' t := by
  have e : ∀ x y : ℝ, between x y t = (1 - t) * x + t * y := fun x y => by
    rw [between]
    ring
  rw [e, e]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)

/-- Between a number and itself nothing moves. -/
theorem between_self (x t : ℝ) : between x x t = x := by
  rw [between, sub_self, mul_zero, add_zero]

/-- The way between two numbers of an interval stays in it. -/
theorem between_mem_Icc {x y t u v : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc u v)
    (hy : y ∈ Set.Icc u v) : between x y t ∈ Set.Icc u v :=
  ⟨(between_self u t).ge.trans (between_le_between ht hx.1 hy.1),
    (between_le_between ht hx.2 hy.2).trans_eq (between_self v t)⟩

namespace BallCuts

/-- Cuts without parameters. -/
def point (c : ∀ i : Fin 3, Fin (k i + 1) → ℝ) (hc : ∀ i, Monotone (c i)) (κ a : ℝ) :
    BallCuts k 0 where
  cut i j _ := c i j
  fst _ := κ
  snd _ := a
  monotone _ := hc
  smooth_cut _ _ := contDiff_const
  smooth_fst := contDiff_const
  smooth_snd := contDiff_const

/-- The straight way between cuts without parameters. -/
def path (X Y : BallCuts k 0) : BallCuts k 1 where
  cut i j s := between (X.cut i j 1) (Y.cut i j 1) (ramp s)
  fst s := between (X.fst 1) (Y.fst 1) (ramp s)
  snd s := between (X.snd 1) (Y.snd 1) (ramp s)
  monotone s i _ _ h := between_le_between (ramp_mem_Icc s) (X.monotone _ i h)
    (Y.monotone _ i h)
  smooth_cut _ _ := contDiff_between_ramp _ _
  smooth_fst := contDiff_between_ramp _ _
  smooth_snd := contDiff_between_ramp _ _

variable {X Y : BallCuts k 0} {S : AxisStrand len Z} {c : Fin (m + 1)}
  {h : c ≠ 0 → (path X Y).IsGood Z} {f : Fin 1 →o Fin 2}

/-- The extended simplex of dimension zero has one point. -/
theorem extSimplex_zero_eq (s : ExtSimplex 0) : s.1 = 1 :=
  funext fun i => by
    rw [Fin.fin_one_eq_zero i]
    exact (Fin.sum_univ_one _).symm.trans s.2

/-- The beginning of a path. -/
theorem spatial_path_zero {h₀ : c ≠ 0 → X.IsGood Z} (hf : f 0 = 0) :
    ((path X Y).toFlat S c h).toTuple.spatial f = (X.toFlat S c h₀).toTuple := by
  have key : ∀ (s : ExtSimplex 0) (x y : ℝ),
      between x y (ramp (ExtSimplex.pushforward f s.1)) = x := fun s x y => by
    rw [between, ramp_vertex, hf]
    simp
  refine (spatial_toTuple f (h' := fun hc s => h hc _)).trans
    (toTuple_congr (fun i j s => ?_) (fun s => ?_) (fun s => ?_) rfl rfl fun _ _ _ => ⟨rfl, rfl⟩)
  · exact (key s _ _).trans (congrArg (X.cut i j) (extSimplex_zero_eq s).symm)
  · exact (key s _ _).trans (congrArg X.fst (extSimplex_zero_eq s).symm)
  · exact (key s _ _).trans (congrArg X.snd (extSimplex_zero_eq s).symm)

/-- The end of a path. -/
theorem spatial_path_one {h₁ : c ≠ 0 → Y.IsGood Z} (hf : f 0 = 1) :
    ((path X Y).toFlat S c h).toTuple.spatial f = (Y.toFlat S c h₁).toTuple := by
  have key : ∀ (s : ExtSimplex 0) (x y : ℝ),
      between x y (ramp (ExtSimplex.pushforward f s.1)) = y := fun s x y => by
    rw [between, ramp_vertex, hf]
    simp
  refine (spatial_toTuple f (h' := fun hc s => h hc _)).trans
    (toTuple_congr (fun i j s => ?_) (fun s => ?_) (fun s => ?_) rfl rfl fun _ _ _ => ⟨rfl, rfl⟩)
  · exact (key s _ _).trans (congrArg (Y.cut i j) (extSimplex_zero_eq s).symm)
  · exact (key s _ _).trans (congrArg Y.fst (extSimplex_zero_eq s).symm)
  · exact (key s _ _).trans (congrArg Y.snd (extSimplex_zero_eq s).symm)

end BallCuts

end Supplements
