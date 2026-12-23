/-
Composites of twist flows on tuples of `SU(2)` and their velocities.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.TwistClass
import Canon.Lemmas.SU2Rep.WordFamily
import Canon.Lemmas.SU2Rep.SliceMap

/-!
# Words of twist flows

A word of twist curves and times acts on the tuples of `SU(2)` by the composite of the twist
flows, the first letter first.  Its entries are smooth in the times and the tuple.  Around a
tuple `x` tuples are written `SU2Rep.genFamily x ξ` with inverse `SU2Rep.tupleChart x`, so that
velocities of curves of tuples through `x` are parameters `ξ : (Fin g × Fin 2) × Fin 3 → ℝ`.

## Main definitions

* `FarTopology.InstantonClosed.Casson.layerWord`: the composite of the twist flows of a word.
* `FarTopology.InstantonClosed.Casson.layerPush`: the differential at a tuple of the composite
  with fixed times.

## Main results

* `FarTopology.InstantonClosed.Casson.contDiffOn_layerWord`
* `FarTopology.InstantonClosed.Casson.hasDerivAt_layerPush`
-/

open Matrix WittenVolume SU2Rep Filter Topology
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {g N M : ℕ}

/-- The composite of the twist flows along the curves `T i` for the times `s i`, with `i = 0`
first. -/
def layerWord (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ :=
  (List.ofFn fun i => (T i, s i)).foldl (fun y p => twistFlow p.1 p.2 y) x

/-- The empty word acts as the identity. -/
@[simp]
theorem layerWord_nil (T : Fin 0 → TwistCurve g) (s : Fin 0 → ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) : layerWord T s x = x := by
  simp [layerWord]

/-- The first letter acts first. -/
theorem layerWord_succ (T : Fin (N + 1) → TwistCurve g) (s : Fin (N + 1) → ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    layerWord T s x = layerWord (fun i => T i.succ) (fun i => s i.succ)
      (twistFlow (T 0) (s 0) x) := by
  simp [layerWord, List.ofFn_succ]

/-- The word of one letter. -/
theorem layerWord_single (T : TwistCurve g) (t : ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    layerWord ![T] ![t] x = twistFlow T t x := by
  simp [layerWord_succ]

/-- Concatenated words act one after the other. -/
theorem layerWord_append (T : Fin N → TwistCurve g) (T' : Fin M → TwistCurve g)
    (s : Fin N → ℝ) (s' : Fin M → ℝ) (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    layerWord (Fin.append T T') (Fin.append s s') x = layerWord T' s' (layerWord T s x) := by
  have h : (fun i => (Fin.append T T' i, Fin.append s s' i)) =
      Fin.append (fun i => (T i, s i)) (fun i => (T' i, s' i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [layerWord, h, List.ofFn_fin_append, List.foldl_append]
  rfl

/-- With all times `0` a word acts as the identity. -/
theorem layerWord_zero (T : Fin N → TwistCurve g)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) : layerWord T 0 x = x := by
  induction N generalizing x with
  | zero => exact layerWord_nil _ _ _
  | succ N ih =>
    rw [layerWord_succ, Pi.zero_apply, twistFlow_zero]
    exact ih _ x

/-- Words keep the product of the commutators. -/
theorem relator_layerWord (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    relator (layerWord T s x) g = relator x g := by
  induction N generalizing x with
  | zero => rw [layerWord_nil]
  | succ N ih => rw [layerWord_succ, ih, relator_twistFlow]

/-- Words commute with conjugation. -/
theorem layerWord_conj (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    (p : specialUnitaryGroup (Fin 2) ℂ) (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    layerWord T s (fun q => p * x q * p⁻¹) = fun q => p * layerWord T s x q * p⁻¹ := by
  induction N generalizing x with
  | zero => simp
  | succ N ih => rw [layerWord_succ, twistFlow_conj, ih, ← layerWord_succ]

/-- The reversed word with negated times undoes a word. -/
theorem layerWord_rev (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    layerWord (T ∘ Fin.rev) (-(s ∘ Fin.rev)) (layerWord T s x) = x := by
  have key : ∀ (L : List (TwistCurve g × ℝ)) (y : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ),
      (L.reverse.map fun p => (p.1, -p.2)).foldl (fun y p => twistFlow p.1 p.2 y)
        (L.foldl (fun y p => twistFlow p.1 p.2 y) y) = y := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro y
      simp only [List.reverse_cons, List.map_append, List.foldl_append, List.foldl_cons,
        List.map_cons, List.map_nil, List.foldl_nil]
      rw [ih, ← twistFlow_add, neg_add_cancel, twistFlow_zero]
  have h : (List.ofFn fun i => ((T ∘ Fin.rev) i, (-(s ∘ Fin.rev)) i)) =
      (List.ofFn fun i => (T i, s i)).reverse.map fun p => (p.1, -p.2) := by
    refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
    simp [Fin.rev, List.getElem_reverse]
    exact ⟨congrArg T (Fin.ext (show N - (n + 1) = N - 1 - n by omega)),
      congrArg s (Fin.ext (show N - (n + 1) = N - 1 - n by omega))⟩
  rw [layerWord, h]
  exact key _ x

/-- Tuples joined by twist flows are joined by a word. -/
theorem exists_layerWord_eq {x y : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (h : TwistReach x y) :
    ∃ (N : ℕ) (T : Fin N → TwistCurve g) (s : Fin N → ℝ), layerWord T s x = y := by
  induction h with
  | refl => exact ⟨0, Fin.elim0, Fin.elim0, layerWord_nil _ _ _⟩
  | tail _ h' ih =>
    obtain ⟨N, T, s, rfl⟩ := ih
    obtain ⟨T', t, rfl⟩ := h'
    exact ⟨N + 1, Fin.append T ![T'], Fin.append s ![t], by
      rw [layerWord_append, layerWord_single]⟩

/-! ### Smoothness -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- A twist flow is smooth in the time and the tuple. -/
theorem contDiffOn_twistFlow (T : TwistCurve g) {τ : E → ℝ} (hτ : ContDiffOn ℝ ∞ τ S)
    {X : E → Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (hX : ∀ r p q, ContDiffOn ℝ ∞ (fun e => (X e r).1 p q) S) (r : Fin g × Fin 2) (p q : Fin 2) :
    ContDiffOn ℝ ∞ (fun e => (twistFlow T (τ e) (X e) r).1 p q) S := by
  cases T with
  | first i =>
    have hci := contDiffOn_su2_inv (contDiffOn_twistPower hτ (hX (i, 0)))
    simp only [twistFlow, twistMove, curveValue, Function.update_apply]
    split_ifs
    exacts [contDiffOn_su2_mul (hX _) hci p q, hX _ p q]
  | second i =>
    have hci := contDiffOn_su2_inv (contDiffOn_twistPower hτ (hX (i, 1)))
    simp only [twistFlow, twistMove, curveValue, Function.update_apply]
    split_ifs
    exacts [contDiffOn_su2_mul (hX _) hci p q, hX _ p q]
  | mix i j hij =>
    have hc := contDiffOn_twistPower hτ (contDiffOn_su2_mul (contDiffOn_su2_inv (hX (i, 1)))
      (contDiffOn_su2_mul (contDiffOn_su2_mul (hX (j, 0)) (hX (j, 1)))
        (contDiffOn_su2_inv (hX (j, 0)))))
    have hci := contDiffOn_su2_inv hc
    simp only [twistFlow, twistMove, curveValue, mixValue, Function.update_apply]
    split_ifs
    exacts [contDiffOn_su2_mul hc (hX _) p q,
      contDiffOn_su2_mul (contDiffOn_su2_mul hc (hX _)) hci p q,
      contDiffOn_su2_mul (hX _) hci p q, hX _ p q]

/-- A word of twist flows is smooth in the times and the tuple. -/
theorem contDiffOn_layerWord (T : Fin N → TwistCurve g) {s : E → Fin N → ℝ}
    (hs : ContDiffOn ℝ ∞ s S) {X : E → Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (hX : ∀ r p q, ContDiffOn ℝ ∞ (fun e => (X e r).1 p q) S) (r : Fin g × Fin 2) (p q : Fin 2) :
    ContDiffOn ℝ ∞ (fun e => (layerWord T (s e) (X e) r).1 p q) S := by
  induction N generalizing X with
  | zero => simpa using hX r p q
  | succ N ih =>
    simp only [layerWord_succ]
    exact ih (fun i => T i.succ) (contDiffOn_pi.2 fun i => contDiffOn_pi.1 hs i.succ)
      (contDiffOn_twistFlow (T 0) (contDiffOn_pi.1 hs 0) hX)

/-- The entries of the tuples around a tuple are smooth in the parameter. -/
theorem contDiffOn_genFamily {ι : Type*} [Fintype ι] (x : ι → specialUnitaryGroup (Fin 2) ℂ)
    {ξ : E → ι × Fin 3 → ℝ} (hξ : ContDiffOn ℝ ∞ ξ S) (r : ι) (p q : Fin 2) :
    ContDiffOn ℝ ∞ (fun e => (genFamily x (ξ e) r).1 p q) S := by
  have hv : ContDiff ℝ ∞ (fun v : ι × Fin 3 → ℝ => fun t : Fin 3 => v (r, t)) :=
    contDiff_pi.2 fun t => contDiff_apply ℝ ℝ (r, t)
  have h : ContDiff ℝ ∞ (fun v : ι × Fin 3 → ℝ => (genFamily x v r).1 p q) :=
    contDiffOn_univ.1 (contDiffOn_su2_mul
      (fun p q => (contDiff_su2Curve_one_comp hv p q).contDiffOn)
      (fun p q => contDiffOn_const) p q)
  exact h.comp_contDiffOn hξ

/-- The inverse chart around a tuple is smooth where it is defined. -/
theorem contDiffAt_tupleChart {ι : Type*} [Fintype ι] (x : ι → specialUnitaryGroup (Fin 2) ℂ)
    {X : E → ι → specialUnitaryGroup (Fin 2) ℂ} {e₀ : E}
    (hX : ∀ r p q, ContDiff ℝ ∞ (fun e => (X e r).1 p q))
    (h0 : ∀ r, ((X e₀ r * (x r)⁻¹).1 0 0).re ≠ 0) :
    ContDiffAt ℝ ∞ (fun e => tupleChart x (X e)) e₀ := by
  have hU : ∀ r p q, ContDiff ℝ ∞ (fun e => (X e r * (x r)⁻¹).1 p q) := fun r p q =>
    contDiffOn_univ.1 (contDiffOn_su2_mul (fun p q => (hX r p q).contDiffOn)
      (fun p q => contDiffOn_const) p q)
  refine contDiffAt_pi.2 fun k => ?_
  exact (contDiff_pi.1 (contDiff_su2Coord_comp (hU k.1)) k.2).contDiffAt.div
    (Complex.reCLM.contDiff.comp (hU k.1 0 0)).contDiffAt (h0 k.1)

end Smooth

/-! ### Velocities -/

/-- A curve of tuples whose entries have derivatives has the coordinates of these, translated to
the identity, as velocity. -/
theorem hasDerivAt_tupleChart {ι : Type*} [Fintype ι]
    {c : ℝ → ι → specialUnitaryGroup (Fin 2) ℂ} {D : ι → Matrix (Fin 2) (Fin 2) ℂ}
    (hD : ∀ r p q, HasDerivAt (fun t => (c t r).1 p q) (D r p q) 0) :
    HasDerivAt (fun t => tupleChart (c 0) (c t))
      (fun k : ι × Fin 3 => su2Coord (D k.1 * ((c 0 k.1)⁻¹).1) k.2) 0 := by
  refine hasDerivAt_pi.2 fun k => ?_
  have hU : ∀ p q, HasDerivAt (fun t => (c t k.1 * (c 0 k.1)⁻¹).1 p q)
      ((D k.1 * ((c 0 k.1)⁻¹).1) p q) 0 := fun p q => by
    have h := hasDerivAt_mul_apply (hD k.1)
      (h := fun _ => (c 0 k.1)⁻¹) (E := 0) (fun i j => hasDerivAt_const _ _) p q
    simpa using h
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hU 0 0)
  have hco := hasDerivAt_pi.1 (hasDerivAt_su2Coord hU) k.2
  have h := hco.div hre
    (show ((c 0 k.1 * (c 0 k.1)⁻¹).1 0 0).re ≠ 0 by rw [mul_inv_cancel]; simp)
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, mul_inv_cancel, OneMemClass.coe_one]
  have h1 : su2Coord (1 : Matrix (Fin 2) (Fin 2) ℂ) k.2 = 0 := by
    obtain ⟨r, t⟩ := k
    fin_cases t <;> simp [su2Coord]
  simp [h1]

/-- Along a curve of parameters through `0` with velocity `ξ`, the image of a word of the free
group moves with the velocity of the crossed homomorphism with values `ξ`. -/
theorem hasDerivAt_lift_genFamily {ι : Type*} [Fintype ι]
    (x : ι → specialUnitaryGroup (Fin 2) ℂ) {γ : ℝ → ι × Fin 3 → ℝ} {ξ : ι × Fin 3 → ℝ}
    (hγ : HasDerivAt γ ξ 0) (h0 : γ 0 = 0) (w : FreeGroup ι) (p q : Fin 2) :
    HasDerivAt (fun t => (wordFamily x (γ t) w).1 p q)
      ((freeCocycle (FreeGroup.lift x) (su2Family ι ξ) w * (FreeGroup.lift x w).1) p q) 0 := by
  set F := fun v : ι × Fin 3 → ℝ => (wordFamily x v w).1 p q
  have hF : DifferentiableAt ℝ F (γ 0) :=
    (contDiff_wordFamily x w p q).differentiable (by simp) _
  have hline : HasDerivAt (fun t : ℝ => F (t • ξ)) (fderiv ℝ F 0 ξ) 0 := by
    have h := hF.hasFDerivAt
    rw [h0, ← zero_smul ℝ ξ] at h
    simpa [Function.comp_def] using h.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const ξ)
  have hx : (fun k => FreeGroup.lift x (FreeGroup.of k)) = x := by simp
  have hd := hasDerivAt_wordFamily_smul (FreeGroup.lift x) ξ w p q
  rw [hx] at hd
  rw [← hline.unique hd, ← h0]
  exact hF.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ

/-- The differential at `x` of the word `T` with the times `s`, in the parameters around `x` and
around its image. -/
def layerPush (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    ((Fin g × Fin 2) × Fin 3 → ℝ) →L[ℝ] ((Fin g × Fin 2) × Fin 3 → ℝ) :=
  fderiv ℝ (fun ξ => tupleChart (layerWord T s x) (layerWord T s (genFamily x ξ))) 0

/-- Near a tuple the parameter of a curve describes it. -/
theorem genFamily_tupleChart_eventually {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {c : X → ι → specialUnitaryGroup (Fin 2) ℂ} {e₀ : X} (hc : ContinuousAt c e₀) :
    ∀ᶠ e in 𝓝 e₀, genFamily (c e₀) (tupleChart (c e₀) (c e)) = c e := by
  refine (hc.eventually ((isOpen_setOf_forall_re_pos (c e₀)).eventually_mem ?_)).mono
    fun e he => genFamily_tupleChart _ he
  intro k
  simp

/-- The parameter of a tuple at itself is `0`. -/
theorem tupleChart_self {ι : Type*} (x : ι → specialUnitaryGroup (Fin 2) ℂ) :
    tupleChart x x = 0 := by
  conv_lhs => arg 2; rw [← genFamily_zero x]
  exact tupleChart_genFamily x 0

/-- A word with fixed times carries velocities by its differential. -/
theorem hasDerivAt_layerPush (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    {c : ℝ → Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    {ξ : (Fin g × Fin 2) × Fin 3 → ℝ} (hc : ContinuousAt c 0)
    (hξ : HasDerivAt (fun t => tupleChart (c 0) (c t)) ξ 0) :
    HasDerivAt (fun t => tupleChart (layerWord T s (c 0)) (layerWord T s (c t)))
      (layerPush T s (c 0) ξ) 0 := by
  have hX := contDiffOn_genFamily (E := (Fin g × Fin 2) × Fin 3 → ℝ) (S := Set.univ) (c 0)
    contDiffOn_id
  have hF : HasFDerivAt
      (fun v => tupleChart (layerWord T s (c 0)) (layerWord T s (genFamily (c 0) v)))
      (layerPush T s (c 0)) (tupleChart (c 0) (c 0)) := by
    rw [tupleChart_self]
    exact ((contDiffAt_tupleChart _
      (fun r p q => contDiffOn_univ.1 (contDiffOn_layerWord T contDiffOn_const hX r p q))
      (fun r => by simp [genFamily_zero])).differentiableAt (by simp)).hasFDerivAt
  exact (hF.comp_hasDerivAt (0 : ℝ) hξ).congr_of_eventuallyEq
    ((genFamily_tupleChart_eventually hc).mono fun t ht => by simp only [Function.comp, ht])

end FarTopology.InstantonClosed.Casson

end
