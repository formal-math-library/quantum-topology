import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.BoxCochains
import Canon.Other.Proofs.Lemmas.Topology.TorusPairing
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The cocycle of the zeros of a complex function

An edge along which a complex function has no zero has a number of turns of the function, real and
additive on the triangles without zeros. The coboundary of this number is a two-cocycle that
vanishes on every simplex without zeros. For the two coordinate planes through the centre of the
four-cube the cup product of these cocycles is one on the finely subdivided chain of the cube.

## Main results

* `Canon.planeCocycle_mem_relativeTwoCocycles`
* `Canon.BoxCochain.cupEvaluation_planeCocycle`
-/

noncomputable section

open Set Filter
open scoped Real

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

open scoped Classical in
/-- The number of turns of `a` along an edge on which it has no zero, and zero on the others. -/
def planeTurns (a : C(X, ℂ)) (e : SingularSimplex X 1) : ℝ :=
  if h : ∀ t, a (e t) ≠ 0 then
    (logIncrement (⟨fun t => ⟨a (e t), h t⟩, (a.comp e).continuous.subtype_mk _⟩ :
      C(stdSimplex ℝ (Fin 2), {z : ℂ // z ≠ 0})) (ContinuousMap.id _) 0 1).im / (2 * π)
  else 0

/-- The turns are read from any logarithm along the edge. -/
theorem planeTurns_eq {a : C(X, ℂ)} {e : SingularSimplex X 1} (L : C(stdSimplex ℝ (Fin 2), ℂ))
    (hL : ∀ t, Complex.exp (L t) = a (e t)) :
    planeTurns a e = (L (simplexVertex 1) - L (simplexVertex 0)).im / (2 * π) := by
  rw [planeTurns, dif_pos fun t => hL t ▸ Complex.exp_ne_zero _, logIncrement_eq _ _ L hL]

/-- An edge on which a multiple of `a` by a number stays off the negative axis turns by the
difference of the arguments. -/
theorem planeTurns_eq_arg {a : C(X, ℂ)} {e : SingularSimplex X 1} {ζ : ℂ} (hζ : ζ ≠ 0)
    (h : ∀ t, ζ * a (e t) ∈ Complex.slitPlane) :
    planeTurns a e = ((ζ * a (e (simplexVertex 1))).arg - (ζ * a (e (simplexVertex 0))).arg) /
      (2 * π) := by
  let L : C(stdSimplex ℝ (Fin 2), ℂ) :=
    ⟨fun t => Complex.log (ζ * a (e t)) - Complex.log ζ,
      ((continuous_const.mul (a.comp e).continuous).clog h).sub continuous_const⟩
  rw [planeTurns_eq L fun t => ?_]
  · simp [L, Complex.log_im]
  · show Complex.exp (Complex.log (ζ * a (e t)) - Complex.log ζ) = _
    rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (h t)), Complex.exp_log hζ,
      mul_div_cancel_left₀ _ hζ]

/-- The turns add round a triangle without zeros. -/
theorem planeTurns_triangle {a : C(X, ℂ)} {σ : SingularSimplex X 2} (h : ∀ t, a (σ t) ≠ 0) :
    planeTurns a (σ.face 0) - planeTurns a (σ.face 1) + planeTurns a (σ.face 2) = 0 := by
  let b : C(stdSimplex ℝ (Fin 3), {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨a (σ t), h t⟩, (a.comp σ).continuous.subtype_mk _⟩
  let L := simplexLog b (ContinuousMap.id _)
  have hf : ∀ i : Fin 3, planeTurns a (σ.face i) =
      (L (simplexVertex (i.succAbove 1)) - L (simplexVertex (i.succAbove 0))).im / (2 * π) :=
    fun i => by
      rw [planeTurns_eq (L.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩)
        fun t => exp_simplexLog b _ _]
      simp [simplexVertex, stdSimplex.map_vertex]
  rw [hf, hf, hf]
  simp [Fin.succAbove, Fin.lt_def, Complex.sub_im]
  ring

/-- The cocycle of the zeros of `a`: the coboundary of the number of turns. -/
def planeCocycle (a : C(X, ℂ)) (σ : SingularSimplex X 2) : ℝ :=
  planeTurns a (σ.face 0) - planeTurns a (σ.face 1) + planeTurns a (σ.face 2)

theorem planeCocycle_eq_zero {a : C(X, ℂ)} {σ : SingularSimplex X 2} (h : ∀ t, a (σ t) ≠ 0) :
    planeCocycle a σ = 0 :=
  planeTurns_triangle h

/-- The cocycle of the zeros is a cocycle relative to any set without zeros. -/
theorem planeCocycle_mem_relativeTwoCocycles (a : C(X, ℂ)) {A : Set X} (hA : ∀ p ∈ A, a p ≠ 0) :
    planeCocycle a ∈ relativeTwoCocycles A := by
  refine ⟨fun τ => ?_, fun σ hσ => planeCocycle_eq_zero fun t => hA _ (hσ ⟨t, rfl⟩)⟩
  simp only [Fin.sum_univ_four, planeCocycle, SingularSimplex.face_eq_restrictVertices,
    SingularSimplex.restrictVertices_restrictVertices]
  have e : ∀ (i : Fin 4) (j : Fin 3), i.succAbove ∘ j.succAbove =
      ![i.succAbove (j.succAbove 0), i.succAbove (j.succAbove 1)] := fun i j => by
    funext k; fin_cases k <;> rfl
  simp only [e]
  norm_num [Fin.succAbove, Fin.lt_def, show Fin.succ (2 : Fin 3) = 3 from rfl,
    show Fin.castSucc (2 : Fin 3) = 2 from rfl]
  ring

/-- The coboundary of a one-cochain. -/
def coboundaryOne (g : SingularSimplex X 1 → ℝ) (σ : SingularSimplex X 2) : ℝ :=
  g (σ.face 0) - g (σ.face 1) + g (σ.face 2)

/-- The cup product of a one-cochain and a two-cochain. -/
def cupOneTwo (g : SingularSimplex X 1 → ℝ) (b : SingularSimplex X 2 → ℝ)
    (τ : SingularSimplex X 3) : ℝ :=
  g (τ.restrictVertices ![0, 1]) * b (τ.restrictVertices ![1, 2, 3])

/-- The cup product of a two-cochain and a one-cochain. -/
def cupTwoOne (a : SingularSimplex X 2 → ℝ) (g : SingularSimplex X 1 → ℝ)
    (τ : SingularSimplex X 3) : ℝ :=
  a (τ.restrictVertices ![0, 1, 2]) * g (τ.restrictVertices ![2, 3])

/-- A cochain vanishing on a kind of simplices vanishes on their chains. -/
theorem evalChain_eq_zero_of_mem {n : ℕ} {P : SingularSimplex X n → Prop}
    {a : SingularSimplex X n → ℝ} (h : ∀ σ, P σ → a σ = 0) {c : singularChains X n}
    (hc : c ∈ chainsOf P) : evalChain a c = 0 :=
  AddSubgroup.mem_bot.1 (map_mem_of_mem_chainsOf (evalChain a) (H := ⊥)
    (fun σ hσ => AddSubgroup.mem_bot.2 ((evalChain_toChain a σ).trans (h σ hσ))) hc)

/-- The product of a coboundary with a cocycle is the coboundary of the product. -/
theorem cupEvaluation_coboundary_left (g : SingularSimplex X 1 → ℝ) {b : SingularSimplex X 2 → ℝ}
    {A : Set X} (hb : b ∈ relativeTwoCocycles A) (c : singularChains X 4) :
    cupEvaluation c (coboundaryOne g) b = evalChain (cupOneTwo g b) (singularBoundary X 3 c) := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := evalChain (cupTwoTwo (coboundaryOne g) b))
    (g := (evalChain (cupOneTwo g b)).comp (singularBoundary X 3)) fun σ => ?_) c
  rw [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, evalChain_toChain]
  have h5 : ∀ f : Fin 5 → ℝ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => Fin.sum_univ_five f
  rw [h5]
  simp only [map_zsmul, evalChain_toChain, cupOneTwo, cupTwoTwo, coboundaryOne,
    SingularSimplex.face_eq_restrictVertices, SingularSimplex.restrictVertices_restrictVertices,
    Fin.val_zero, pow_zero, one_smul]
  have e2 : ∀ (i : Fin 3) (p q r : Fin 5), ![p, q, r] ∘ i.succAbove =
      ![![p, q, r] (i.succAbove 0), ![p, q, r] (i.succAbove 1)] := fun i p q r => by
    funext k; fin_cases k <;> rfl
  have e3 : ∀ (i : Fin 5) (p q r : Fin 4), i.succAbove ∘ ![p, q, r] =
      ![i.succAbove p, i.succAbove q, i.succAbove r] := fun i p q r => by
    funext k; fin_cases k <;> rfl
  have e4 : ∀ (i : Fin 5) (p q : Fin 4), i.succAbove ∘ ![p, q] =
      ![i.succAbove p, i.succAbove q] := fun i p q => by
    funext k; fin_cases k <;> rfl
  have hB := relativeTwoCocycles_tetrahedron hb σ ![1, 2, 3, 4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hB
  simp only [e2, e3, e4]
  simp only [
    show (0 : Fin 3).succAbove (0 : Fin 2) = 1 by decide,
    show (0 : Fin 3).succAbove (1 : Fin 2) = 2 by decide,
    show (1 : Fin 3).succAbove (0 : Fin 2) = 0 by decide,
    show (1 : Fin 3).succAbove (1 : Fin 2) = 2 by decide,
    show (2 : Fin 3).succAbove (0 : Fin 2) = 0 by decide,
    show (2 : Fin 3).succAbove (1 : Fin 2) = 1 by decide,
    show (0 : Fin 5).succAbove (0 : Fin 4) = 1 by decide,
    show (0 : Fin 5).succAbove (1 : Fin 4) = 2 by decide,
    show (0 : Fin 5).succAbove (2 : Fin 4) = 3 by decide,
    show (0 : Fin 5).succAbove (3 : Fin 4) = 4 by decide,
    show (1 : Fin 5).succAbove (0 : Fin 4) = 0 by decide,
    show (1 : Fin 5).succAbove (1 : Fin 4) = 2 by decide,
    show (1 : Fin 5).succAbove (2 : Fin 4) = 3 by decide,
    show (1 : Fin 5).succAbove (3 : Fin 4) = 4 by decide,
    show (2 : Fin 5).succAbove (0 : Fin 4) = 0 by decide,
    show (2 : Fin 5).succAbove (1 : Fin 4) = 1 by decide,
    show (2 : Fin 5).succAbove (2 : Fin 4) = 3 by decide,
    show (2 : Fin 5).succAbove (3 : Fin 4) = 4 by decide,
    show (3 : Fin 5).succAbove (0 : Fin 4) = 0 by decide,
    show (3 : Fin 5).succAbove (1 : Fin 4) = 1 by decide,
    show (3 : Fin 5).succAbove (2 : Fin 4) = 2 by decide,
    show (3 : Fin 5).succAbove (3 : Fin 4) = 4 by decide,
    show (4 : Fin 5).succAbove (0 : Fin 4) = 0 by decide,
    show (4 : Fin 5).succAbove (1 : Fin 4) = 1 by decide,
    show (4 : Fin 5).succAbove (2 : Fin 4) = 2 by decide,
    show (4 : Fin 5).succAbove (3 : Fin 4) = 3 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  linear_combination (g (σ.restrictVertices ![0, 1])) * hB

/-- The product of a cocycle with a coboundary is the coboundary of the product. -/
theorem cupEvaluation_coboundary_right {a : SingularSimplex X 2 → ℝ} {A : Set X}
    (ha : a ∈ relativeTwoCocycles A) (g : SingularSimplex X 1 → ℝ) (c : singularChains X 4) :
    cupEvaluation c a (coboundaryOne g) = evalChain (cupTwoOne a g) (singularBoundary X 3 c) := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := evalChain (cupTwoTwo a (coboundaryOne g)))
    (g := (evalChain (cupTwoOne a g)).comp (singularBoundary X 3)) fun σ => ?_) c
  rw [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, evalChain_toChain]
  have h5 : ∀ f : Fin 5 → ℝ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => Fin.sum_univ_five f
  rw [h5]
  simp only [map_zsmul, evalChain_toChain, cupTwoOne, cupTwoTwo, coboundaryOne,
    SingularSimplex.face_eq_restrictVertices, SingularSimplex.restrictVertices_restrictVertices,
    Fin.val_zero, pow_zero, one_smul]
  have e2 : ∀ (i : Fin 3) (p q r : Fin 5), ![p, q, r] ∘ i.succAbove =
      ![![p, q, r] (i.succAbove 0), ![p, q, r] (i.succAbove 1)] := fun i p q r => by
    funext k; fin_cases k <;> rfl
  have e3 : ∀ (i : Fin 5) (p q r : Fin 4), i.succAbove ∘ ![p, q, r] =
      ![i.succAbove p, i.succAbove q, i.succAbove r] := fun i p q r => by
    funext k; fin_cases k <;> rfl
  have e4 : ∀ (i : Fin 5) (p q : Fin 4), i.succAbove ∘ ![p, q] =
      ![i.succAbove p, i.succAbove q] := fun i p q => by
    funext k; fin_cases k <;> rfl
  have hA := relativeTwoCocycles_tetrahedron ha σ ![0, 1, 2, 3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA
  simp only [e2, e3, e4]
  simp only [
    show (0 : Fin 3).succAbove (0 : Fin 2) = 1 by decide,
    show (0 : Fin 3).succAbove (1 : Fin 2) = 2 by decide,
    show (1 : Fin 3).succAbove (0 : Fin 2) = 0 by decide,
    show (1 : Fin 3).succAbove (1 : Fin 2) = 2 by decide,
    show (2 : Fin 3).succAbove (0 : Fin 2) = 0 by decide,
    show (2 : Fin 3).succAbove (1 : Fin 2) = 1 by decide,
    show (0 : Fin 5).succAbove (0 : Fin 4) = 1 by decide,
    show (0 : Fin 5).succAbove (1 : Fin 4) = 2 by decide,
    show (0 : Fin 5).succAbove (2 : Fin 4) = 3 by decide,
    show (0 : Fin 5).succAbove (3 : Fin 4) = 4 by decide,
    show (1 : Fin 5).succAbove (0 : Fin 4) = 0 by decide,
    show (1 : Fin 5).succAbove (1 : Fin 4) = 2 by decide,
    show (1 : Fin 5).succAbove (2 : Fin 4) = 3 by decide,
    show (1 : Fin 5).succAbove (3 : Fin 4) = 4 by decide,
    show (2 : Fin 5).succAbove (0 : Fin 4) = 0 by decide,
    show (2 : Fin 5).succAbove (1 : Fin 4) = 1 by decide,
    show (2 : Fin 5).succAbove (2 : Fin 4) = 3 by decide,
    show (2 : Fin 5).succAbove (3 : Fin 4) = 4 by decide,
    show (3 : Fin 5).succAbove (0 : Fin 4) = 0 by decide,
    show (3 : Fin 5).succAbove (1 : Fin 4) = 1 by decide,
    show (3 : Fin 5).succAbove (2 : Fin 4) = 2 by decide,
    show (3 : Fin 5).succAbove (3 : Fin 4) = 4 by decide,
    show (4 : Fin 5).succAbove (0 : Fin 4) = 0 by decide,
    show (4 : Fin 5).succAbove (1 : Fin 4) = 1 by decide,
    show (4 : Fin 5).succAbove (2 : Fin 4) = 2 by decide,
    show (4 : Fin 5).succAbove (3 : Fin 4) = 3 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  linear_combination -(g (σ.restrictVertices ![3, 4])) * hA

namespace BoxCochain

variable {N : ℕ}

/-- The plane of the coordinates `i` and `j`, with the centre as origin. -/
def centredPair (i j : Fin N) : C(Fin N → ℝ, ℂ) :=
  ⟨fun w => ⟨w i - 1 / 2, w j - 1 / 2⟩, by
    have : (fun w : Fin N → ℝ => (⟨w i - 1 / 2, w j - 1 / 2⟩ : ℂ)) =
        fun w => ((w i - 1 / 2 : ℝ) : ℂ) + ((w j - 1 / 2 : ℝ) : ℂ) * Complex.I :=
      funext fun w => (Complex.re_add_im _).symm
    rw [this]
    fun_prop⟩

/-- The first pair of coordinates of four-space about the centre, zero on the core of a box. -/
abbrev offCorePair : C(Fin 4 → ℝ, ℂ) := centredPair 0 1

/-- The last pair of coordinates of four-space about the centre, zero on the cocore of a box. -/
abbrev offCocorePair : C(Fin 4 → ℝ, ℂ) := centredPair 2 3

/-- An argument in turns with the cut along the positive axis. -/
def positiveCutTurns (z : ℂ) : ℝ :=
  (-z).arg / (2 * π) + 1 / 2

/-- Beside the centre the turns are the change of the argument and the crossings of its cut. -/
theorem planeTurns_centredPair {i j : Fin N} {e : SingularSimplex (Fin N → ℝ) 1}
    (h : IsBeside e i ∨ IsBeside e j) :
    planeTurns (centredPair i j) e =
      positiveCutTurns (centredPair i j (e (simplexVertex 1))) -
        positiveCutTurns (centredPair i j (e (simplexVertex 0))) +
      step (e (simplexVertex 0) i) * (step (e (simplexVertex 1) j) - step (e (simplexVertex 0) j)) := by
  rcases h with (hi | hi) | hj
  · rw [step, if_neg (hi _).le.not_gt, zero_mul, add_zero,
      planeTurns_eq_arg (ζ := -1) (by norm_num) fun t => Or.inl (by
        have := hi t
        simp [centredPair]; linarith)]
    simp only [neg_one_mul, positiveCutTurns]
    ring
  · have hu : ∀ t, positiveCutTurns (centredPair i j (e t)) =
        (centredPair i j (e t)).arg / (2 * π) + 1 - step (e t j) := fun t => by
      have hre : 0 < (centredPair i j (e t)).re := by
        have := hi t
        simp [centredPair]; linarith
      rcases le_or_gt (e t j) (1 / 2) with hle | hgt
      · rw [step, if_neg hle.not_gt, positiveCutTurns,
          Complex.arg_neg_eq_arg_add_pi_iff.2]
        · field_simp
          ring
        · rcases hle.lt_or_eq with hlt | heq
          · exact Or.inl (by simp [centredPair]; linarith)
          · exact Or.inr ⟨by simp [centredPair, heq], hre⟩
      · rw [step, if_pos hgt, positiveCutTurns, Complex.arg_neg_eq_arg_sub_pi_iff.2]
        · field_simp
          ring
        · exact Or.inl (by simp [centredPair]; linarith)
    rw [step, if_pos (hi _), one_mul, hu, hu, planeTurns_eq_arg one_ne_zero fun t => Or.inl (by
      have := hi t
      simp [centredPair]; linarith)]
    simp only [one_mul]
    ring
  · rw [hj.step_eq (simplexVertex 1) (simplexVertex 0), sub_self, mul_zero, add_zero,
      planeTurns_eq_arg (ζ := -1) (by norm_num) fun t => Or.inr (by
        rcases hj with h | h <;> have := h t <;> simp [centredPair] <;> linarith)]
    simp only [neg_one_mul, positiveCutTurns]
    ring

/-- What the cocycle of a plane differs by from the product of the steps: zero on the edges beside
the centre. -/
def turnDefect (i j : Fin N) (e : SingularSimplex (Fin N → ℝ) 1) : ℝ :=
  planeTurns (centredPair i j) e -
    (positiveCutTurns (centredPair i j (e (simplexVertex 1))) -
        positiveCutTurns (centredPair i j (e (simplexVertex 0))) +
      step (e (simplexVertex 0) i) * (step (e (simplexVertex 1) j) - step (e (simplexVertex 0) j)))

theorem planeCocycle_centredPair_sub (i j : Fin N) (σ : SingularSimplex (Fin N → ℝ) 2) :
    planeCocycle (centredPair i j) σ - pairCochain i j σ =
      turnDefect i j (σ.face 0) - turnDefect i j (σ.face 1) + turnDefect i j (σ.face 2) := by
  have h : ∀ (f : Fin 3) (k : Fin 2),
      (σ.face f) (simplexVertex k) = σ (simplexVertex (f.succAbove k)) := fun f k =>
    congrArg σ (stdSimplex.map_vertex f.succAbove k)
  simp only [planeCocycle, pairCochain, turnDefect, h]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem turnDefect_eq_zero {i j : Fin N} {e : SingularSimplex (Fin N → ℝ) 1}
    (h : IsBeside e i ∨ IsBeside e j) : turnDefect i j e = 0 :=
  sub_eq_zero.2 (planeTurns_centredPair h)

theorem IsBeside.comp {n m : ℕ} {σ : SingularSimplex (Fin N → ℝ) n} {j : Fin N}
    (h : IsBeside σ j) (f : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)))) :
    IsBeside (σ.comp f) j :=
  h.imp (fun h t => h (f t)) fun h t => h (f t)

theorem centredPair_ne_zero {n : ℕ} {i j : Fin N} {σ : SingularSimplex (Fin N → ℝ) n}
    (h : IsBeside σ i ∨ IsBeside σ j) (t : stdSimplex ℝ (Fin (n + 1))) :
    centredPair i j (σ t) ≠ 0 := fun h0 => by
  have hi := congrArg Complex.re h0
  have hj := congrArg Complex.im h0
  simp [centredPair] at hi hj
  rcases h with (h | h) | (h | h) <;> have := h t <;> linarith

/-- On the subdivided chains of the cube the product of the cocycles of the two planes is one. -/
theorem cupEvaluation_planeCocycle (r : ℕ) :
    cupEvaluation ((subdivideChain (Fin 4 → ℝ) 4)^[r] (cubeChain 4))
      (planeCocycle (centredPair 0 1)) (planeCocycle (centredPair 2 3)) = 1 := by
  set c := (subdivideChain (Fin 4 → ℝ) 4)^[r] (cubeChain 4)
  have hP : ∀ i j : Fin 4, planeCocycle (centredPair i j) ∈ relativeTwoCocycles ∅ := fun i j =>
    planeCocycle_mem_relativeTwoCocycles _ fun p hp => absurd hp (notMem_empty p)
  have hb : singularBoundary (Fin 4 → ℝ) 3 c ∈
      chainsOf fun τ : SingularSimplex (Fin 4 → ℝ) 3 => ∃ i, IsBeside τ i := by
    apply singularBoundary_iterate_cubeChain_mem
  have h1 : (fun σ => planeCocycle (centredPair (0 : Fin 4) 1) σ) =
      pairCochain 0 1 + coboundaryOne (turnDefect 0 1) := funext fun σ => by
    have := planeCocycle_centredPair_sub (0 : Fin 4) 1 σ
    simp only [Pi.add_apply, coboundaryOne]
    linarith
  have h2 : (fun σ => planeCocycle (centredPair (2 : Fin 4) 3) σ) =
      pairCochain 2 3 + coboundaryOne (turnDefect 2 3) := funext fun σ => by
    have := planeCocycle_centredPair_sub (2 : Fin 4) 3 σ
    simp only [Pi.add_apply, coboundaryOne]
    linarith
  rw [show planeCocycle (centredPair (0 : Fin 4) 1) = _ from h1, map_add, LinearMap.add_apply,
    cupEvaluation_coboundary_left _ (hP 2 3),
    evalChain_eq_zero_of_mem (fun τ ⟨i, hi⟩ => ?_) hb, add_zero,
    show planeCocycle (centredPair (2 : Fin 4) 3) = _ from h2, map_add,
    cupEvaluation_coboundary_right (pairCochain_mem_relativeTwoCocycles 0 1),
    evalChain_eq_zero_of_mem (fun τ ⟨i, hi⟩ => ?_) hb, add_zero,
    cupEvaluation_iterate_subdivideChain_cubeChain]
  · fin_cases i
    · exact mul_eq_zero_of_left (pairCochain_eq_zero_left _ (hi.comp _)) _
    · exact mul_eq_zero_of_left (pairCochain_eq_zero_right _ (hi.comp _)) _
    · exact mul_eq_zero_of_right _ (turnDefect_eq_zero (Or.inl (hi.comp _)))
    · exact mul_eq_zero_of_right _ (turnDefect_eq_zero (Or.inr (hi.comp _)))
  · fin_cases i
    · exact mul_eq_zero_of_left (turnDefect_eq_zero (Or.inl (hi.comp _))) _
    · exact mul_eq_zero_of_left (turnDefect_eq_zero (Or.inr (hi.comp _))) _
    · exact mul_eq_zero_of_right _
        (planeCocycle_eq_zero (centredPair_ne_zero (Or.inl (hi.comp _))))
    · exact mul_eq_zero_of_right _
        (planeCocycle_eq_zero (centredPair_ne_zero (Or.inr (hi.comp _))))

end BoxCochain

end Canon

end
