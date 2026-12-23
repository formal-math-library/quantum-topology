/-
The velocities at a tuple given by identity words of twist flows.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistWord

/-!
# Velocities of words of twist flows

At a tuple `x`, the velocities of the curves `t ↦ layerWord T (s₀ + t • σ) x`, for words `T` and
times `s₀` with which the word acts as the identity, form a submodule: concatenation adds them.
The differential of a word carries this submodule into the one at the image.

## Main definitions

* `FarTopology.InstantonClosed.Casson.cocycleAt`: the differential at a tuple of the value of a
  word of the free group.
* `FarTopology.InstantonClosed.Casson.twistVelocities`: the submodule of velocities.
* `FarTopology.InstantonClosed.Casson.flowVelocity`: the velocity of one twist flow.

## Main results

* `FarTopology.InstantonClosed.Casson.layerPush_mem_twistVelocities`
* `FarTopology.InstantonClosed.Casson.flowVelocity_mem_twistVelocities`
-/

open Matrix WittenVolume SU2Rep Filter Topology
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {g N : ℕ}

/-- The differential at `x` of the value of the word `w`, read on the right, as a function of
the parameter. -/
def cocycleAt (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
    (w : FreeGroup (Fin g × Fin 2)) :
    ((Fin g × Fin 2) × Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (freeCocycleLin (FreeGroup.lift x) w).comp (su2Family (Fin g × Fin 2))

/-- The value of the differential. -/
theorem cocycleAt_apply (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
    (w : FreeGroup (Fin g × Fin 2)) (ξ : (Fin g × Fin 2) × Fin 3 → ℝ) :
    cocycleAt x w ξ = freeCocycle (FreeGroup.lift x) (su2Family _ ξ) w := rfl

/-- The value of a handle of letters at a tuple is the handle of the tuple. -/
theorem lift_handle (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) (i : Fin g) :
    FreeGroup.lift x (handle FreeGroup.of i) = handle x i := by
  simp [handle]

/-- The value of the relator of the letters at a tuple is the relator of the tuple. -/
theorem lift_relator (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) (k : ℕ) :
    FreeGroup.lift x (relator FreeGroup.of k) = relator x k := by
  rw [relator, relator, map_list_prod, List.map_take, List.map_ofFn]
  exact congrArg (fun f => ((List.ofFn f).take k).prod) (funext fun i => lift_handle x i)

/-- A family of tuples with smooth entries is continuous. -/
theorem continuous_tuple {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → ι → specialUnitaryGroup (Fin 2) ℂ}
    (hX : ∀ r p q, ContDiff ℝ ∞ (fun e => (X e r).1 p q)) : Continuous X :=
  continuous_pi fun r => Continuous.subtype_mk
    (continuous_matrix fun p q => (hX r p q).continuous) _

/-- The straight curve of parameters through a tuple is continuous. -/
theorem continuous_genFamily_line (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
    (ξ : (Fin g × Fin 2) × Fin 3 → ℝ) : Continuous fun t : ℝ => genFamily x (t • ξ) :=
  continuous_tuple fun r p q => contDiffOn_univ.1
    (contDiffOn_genFamily x (contDiff_id.smul contDiff_const).contDiffOn r p q)

/-- The straight curve of parameters has the given velocity. -/
theorem hasDerivAt_genFamily_line (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
    (ξ : (Fin g × Fin 2) × Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => tupleChart x (genFamily x (t • ξ))) ξ 0 := by
  simp only [tupleChart_genFamily]
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ

/-- The value of a word along a curve of tuples moves with the differential of the word. -/
theorem hasDerivAt_lift_curve {c : ℝ → Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    {x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ} (h0 : c 0 = x)
    {ξ : (Fin g × Fin 2) × Fin 3 → ℝ} (hc : ContinuousAt c 0)
    (hξ : HasDerivAt (fun t => tupleChart x (c t)) ξ 0) (w : FreeGroup (Fin g × Fin 2))
    (p q : Fin 2) :
    HasDerivAt (fun t => (FreeGroup.lift (c t) w).1 p q)
      ((cocycleAt x w ξ * (FreeGroup.lift x w).1) p q) 0 := by
  subst h0
  refine (hasDerivAt_lift_genFamily (c 0) hξ (tupleChart_self _) w p q).congr_of_eventuallyEq
    ((genFamily_tupleChart_eventually hc).mono fun t ht => ?_)
  simp only [wordFamily, ht]

/-- Matrices agreeing after multiplication by an element of `SU(2)` agree. -/
theorem eq_of_mul_coe_eq {A B : Matrix (Fin 2) (Fin 2) ℂ} {U : specialUnitaryGroup (Fin 2) ℂ}
    (h : A * U.1 = B * U.1) : A = B := by
  have hU : U.1 * (U⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel U)
  simpa [mul_assoc, hU] using congrArg (fun M => M * (U⁻¹).1) h

/-- The differential of a word vanishes on the velocity of a curve along which it is constant. -/
theorem cocycleAt_eq_zero {c : ℝ → Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    {x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ} (h0 : c 0 = x)
    {ξ : (Fin g × Fin 2) × Fin 3 → ℝ} (hc : ContinuousAt c 0)
    (hξ : HasDerivAt (fun t => tupleChart x (c t)) ξ 0) {w : FreeGroup (Fin g × Fin 2)}
    (hw : ∀ t, FreeGroup.lift (c t) w = FreeGroup.lift x w) : cocycleAt x w ξ = 0 := by
  refine eq_of_mul_coe_eq (U := FreeGroup.lift x w) ?_
  rw [zero_mul]
  ext p q
  have h := hasDerivAt_lift_curve h0 hc hξ w p q
  simp only [hw] at h
  exact h.unique (hasDerivAt_const _ _)

/-- A word of twist flows which keeps the value of a word of the free group respects its
differential. -/
theorem cocycleAt_layerPush (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) {w : FreeGroup (Fin g × Fin 2)}
    (hw : ∀ X, FreeGroup.lift (layerWord T s X) w = FreeGroup.lift X w)
    (ξ : (Fin g × Fin 2) × Fin 3 → ℝ) :
    cocycleAt (layerWord T s x) w (layerPush T s x ξ) = cocycleAt x w ξ := by
  set c := fun t : ℝ => genFamily x (t • ξ)
  have h0 : c 0 = x := by simp [c, genFamily_zero]
  have hc : ContinuousAt c 0 := (continuous_genFamily_line x ξ).continuousAt
  have hξ : HasDerivAt (fun t => tupleChart x (c t)) ξ 0 := hasDerivAt_genFamily_line x ξ
  have hd := hasDerivAt_layerPush T s hc (ξ := ξ) (by rwa [h0])
  rw [h0] at hd
  have hs : Continuous fun t => layerWord T s (c t) := continuous_tuple fun r p q =>
    contDiffOn_univ.1 (contDiffOn_layerWord T contDiffOn_const
      (fun r p q => contDiffOn_genFamily x (contDiff_id.smul contDiff_const).contDiffOn r p q)
      r p q)
  refine eq_of_mul_coe_eq (U := FreeGroup.lift x w) ?_
  ext p q
  have h1 := hasDerivAt_lift_curve (c := fun t => layerWord T s (c t))
    (congrArg (layerWord T s) h0) hs.continuousAt hd w p q
  simp only [hw] at h1
  exact h1.unique (hasDerivAt_lift_curve h0 hc hξ w p q)

/-- The reversed word also undoes a word on the other side. -/
theorem layerWord_rev' (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    layerWord T s (layerWord (T ∘ Fin.rev) (-(s ∘ Fin.rev)) x) = x := by
  convert layerWord_rev (T ∘ Fin.rev) (-(s ∘ Fin.rev)) x using 2 <;> funext i <;> simp

/-- The differentials of a word and of the reversed word compose to the identity. -/
theorem layerPush_rev (T : Fin N → TwistCurve g) (s : Fin N → ℝ)
    {x y : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ} (hy : layerWord T s x = y)
    (ξ : (Fin g × Fin 2) × Fin 3 → ℝ) :
    layerPush T s x (layerPush (T ∘ Fin.rev) (-(s ∘ Fin.rev)) y ξ) = ξ := by
  subst hy
  set y := layerWord T s x
  set c := fun t : ℝ => genFamily y (t • ξ)
  set T' := T ∘ Fin.rev
  set s' := -(s ∘ Fin.rev)
  have h0 : c 0 = y := by simp [c, genFamily_zero]
  have hy' : layerWord T' s' y = x := layerWord_rev T s x
  have hd := hasDerivAt_layerPush T' s' (c := c) (ξ := ξ)
    (continuous_genFamily_line y ξ).continuousAt (by rw [h0]; exact hasDerivAt_genFamily_line y ξ)
  rw [h0, hy'] at hd
  have hs : Continuous fun t => layerWord T' s' (c t) := continuous_tuple fun r p q =>
    contDiffOn_univ.1 (contDiffOn_layerWord T' contDiffOn_const
      (fun r p q => contDiffOn_genFamily y (contDiff_id.smul contDiff_const).contDiffOn r p q)
      r p q)
  have h1 := hasDerivAt_layerPush T s (c := fun t => layerWord T' s' (c t)) hs.continuousAt
    (ξ := layerPush T' s' y ξ) (by simpa only [h0, hy'] using hd)
  simp only [h0, hy', T', s', layerWord_rev'] at h1
  exact h1.unique (hasDerivAt_genFamily_line y ξ)

/-- The times along a line of concatenated words. -/
theorem append_add_smul {A B : ℕ} (a c : Fin A → ℝ) (b d : Fin B → ℝ) (t : ℝ) :
    Fin.append a b + t • Fin.append c d = Fin.append (a + t • c) (b + t • d) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- A word is continuous along a line of times. -/
theorem continuous_layerWord_line (T : Fin N → TwistCurve g) (s σ : Fin N → ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    Continuous fun t : ℝ => layerWord T (s + t • σ) x :=
  continuous_tuple fun r p q => contDiffOn_univ.1 (contDiffOn_layerWord T
    (X := fun _ => x)
    ((contDiff_const (c := s)).add (contDiff_id.smul (contDiff_const (c := σ)))).contDiffOn
    (fun _ _ _ => contDiffOn_const) r p q)

/-- Scalar multiples of concatenated times. -/
theorem smul_append {A B : ℕ} (k : ℝ) (a : Fin A → ℝ) (b : Fin B → ℝ) :
    k • Fin.append a b = Fin.append (k • a) (k • b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- The velocities at `x` of lines of times through times `s` such that the word acts as the
identity with all the times `k • s`. -/
def twistVelocities (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    Submodule ℝ ((Fin g × Fin 2) × Fin 3 → ℝ) where
  carrier := {ξ | ∃ (N : ℕ) (T : Fin N → TwistCurve g) (s σ : Fin N → ℝ),
    (∀ (k : ℝ) y, layerWord T (k • s) y = y) ∧
      HasDerivAt (fun t : ℝ => tupleChart x (layerWord T (s + t • σ) x)) ξ 0}
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ y => layerWord_nil _ _ y, by
    simp only [layerWord_nil, tupleChart_self]
    exact hasDerivAt_const _ _⟩
  smul_mem' := by
    rintro r ξ ⟨N, T, s, σ, hid, hξ⟩
    refine ⟨N, T, s, r • σ, hid, ?_⟩
    have h := HasDerivAt.scomp_of_eq (0 : ℝ) hξ ((hasDerivAt_id (0 : ℝ)).const_mul r)
      (by simp)
    simpa [Function.comp_def, smul_smul, mul_comm] using h
  add_mem' := by
    rintro ξ ξ' ⟨N, T, s, σ, hidk, hξ⟩ ⟨N', T', s', σ', hidk', hξ'⟩
    have hid : ∀ y, layerWord T s y = y := fun y => by simpa using hidk 1 y
    have hid' : ∀ y, layerWord T' s' y = y := fun y => by simpa using hidk' 1 y
    refine ⟨N + N', Fin.append T T', Fin.append s s', Fin.append σ σ', fun k y => ?_, ?_⟩
    · rw [smul_append, layerWord_append, hidk, hidk']
    simp only [append_add_smul, layerWord_append]
    set c := fun t : ℝ => layerWord T (s + t • σ) x
    have h0 : c 0 = x := by simp [c, hid]
    set G := fun z : ℝ × ((Fin g × Fin 2) × Fin 3 → ℝ) =>
      tupleChart x (layerWord T' (s' + z.1 • σ') (genFamily x z.2))
    have hG : HasFDerivAt G (fderiv ℝ G 0) (0 : ℝ × ((Fin g × Fin 2) × Fin 3 → ℝ)) := by
      refine ((contDiffAt_tupleChart (E := ℝ × ((Fin g × Fin 2) × Fin 3 → ℝ)) x
        (fun r p q => contDiffOn_univ.1 (contDiffOn_layerWord T'
          (contDiff_const.add (contDiff_fst.smul contDiff_const)).contDiffOn
          (fun r p q => contDiffOn_genFamily x contDiff_snd.contDiffOn r p q) r p q))
        fun r => ?_).differentiableAt (by simp)).hasFDerivAt
      simp [genFamily_zero, hid']
    have e1 : fderiv ℝ G 0 (1, 0) = ξ' := by
      have h := hG.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ)
          (0 : (Fin g × Fin 2) × Fin 3 → ℝ))) (Prod.ext (by simp) (by simp))
      simp only [Function.comp_def, G, id_eq, genFamily_zero] at h
      exact h.unique hξ'
    have e2 : fderiv ℝ G 0 (0, ξ) = ξ := by
      have h := hG.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_id (0 : ℝ)).smul_const ξ)) (Prod.ext (by simp) (by simp))
      simp only [Function.comp_def, G, id_eq, zero_smul, add_zero, one_smul, hid'] at h
      exact h.unique (hasDerivAt_genFamily_line x ξ)
    have h := hG.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk hξ)
      (Prod.ext (by simp) (by simp [hid, tupleChart_self]))
    rw [show ((1 : ℝ), ξ) = (1, 0) + (0, ξ) by simp, map_add, e1, e2, add_comm] at h
    refine h.congr_of_eventuallyEq
      ((genFamily_tupleChart_eventually (continuous_layerWord_line T s σ x).continuousAt).mono
        fun t ht => ?_)
    simp only [zero_smul, add_zero, hid] at ht
    simp only [Function.comp_def, G, id_eq, ht]

/-- The differential of a word carries velocities to velocities. -/
theorem layerPush_mem_twistVelocities {M : ℕ} (R : Fin M → TwistCurve g) (r : Fin M → ℝ)
    {x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    {ξ : (Fin g × Fin 2) × Fin 3 → ℝ} (hξ : ξ ∈ twistVelocities x) :
    layerPush R r x ξ ∈ twistVelocities (layerWord R r x) := by
  obtain ⟨N, T, s, σ, hidk, hξ⟩ := hξ
  have hid : ∀ y, layerWord T s y = y := fun y => by simpa using hidk 1 y
  refine ⟨M + N + M, Fin.append (Fin.append (R ∘ Fin.rev) T) R,
    Fin.append (Fin.append (-(r ∘ Fin.rev)) s) r, Fin.append (Fin.append 0 σ) 0, fun k y => ?_, ?_⟩
  · rw [smul_append, smul_append, layerWord_append, layerWord_append, hidk, smul_neg]
    exact layerWord_rev' R (k • r) y
  simp only [append_add_smul, layerWord_append, smul_zero, add_zero, layerWord_rev]
  set c := fun t : ℝ => layerWord T (s + t • σ) x
  have h0 : c 0 = x := by simp [c, hid]
  have h := hasDerivAt_layerPush R r (c := c) (continuous_layerWord_line T s σ x).continuousAt
    (by rwa [h0])
  rwa [h0] at h

/-! ### The velocity of one flow -/

/-- The part in `su(2)` of an element of `SU(2)`. -/
def imPart (γ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2Mat (su2Coord γ.1 0) (su2Coord γ.1 1) (su2Coord γ.1 2)

/-- The parameter with given matrices of `su(2)`. -/
def coordOf {ι : Type*} (V : ι → Matrix (Fin 2) (Fin 2) ℂ) : ι × Fin 3 → ℝ :=
  fun k => su2Coord (V k.1) k.2

/-- The matrices of the parameter with given matrices. -/
theorem su2Family_coordOf {ι : Type*} {V : ι → Matrix (Fin 2) (Fin 2) ℂ} (hV : ∀ i, V i ∈ su2) :
    su2Family ι (coordOf V) = V :=
  funext fun i => su2Mat_su2Coord (hV i)

/-- The velocity of the one-parameter subgroup of an element. -/
theorem hasDerivAt_twistPower (γ : specialUnitaryGroup (Fin 2) ℂ) (p q : Fin 2) :
    HasDerivAt (fun t => (twistPower t γ).1 p q) (imPart γ p q) 0 := by
  let := Matrix.linftyOpNormedRing (n := Fin 2) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin 2) (α := ℂ)
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℝ _
  have e : (fun t : ℝ => (twistPower t γ).1) = fun t => NormedSpace.exp (t • imPart γ) := by
    funext t
    show NormedSpace.exp ((t / 2 : ℝ) • (γ.1 - star γ.1)) = _
    have hγ : γ.1 = (γ.1 0 0).re • 1 + imPart γ := coe_eq_smul_one_add γ
    rw [← coe_inv_su2, coe_inv_eq_smul_one_sub]
    congr 1
    change (t / 2) • (γ.1 - ((γ.1 0 0).re • 1 - imPart γ)) = _
    linear_combination (norm := module) (t / 2) • hγ
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (imPart γ) (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have h' : HasDerivAt (fun t : ℝ => (twistPower t γ).1) (imPart γ) 0 := by
    rw [e]
    exact h
  exact (LinearMap.toContinuousLinearMap
    ({ toFun := fun M => M p q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h'

/-- The velocity of the inverse one-parameter subgroup. -/
theorem hasDerivAt_twistPower_inv (γ : specialUnitaryGroup (Fin 2) ℂ) (p q : Fin 2) :
    HasDerivAt (fun t => ((twistPower t γ)⁻¹).1 p q) ((-imPart γ) p q) 0 := by
  have h := hasDerivAt_inv_apply (hasDerivAt_twistPower γ) p q
  have e : star (imPart γ) = -imPart γ := (su2Mat_mem _ _ _).1
  rwa [e] at h

/-- The velocity, read on the right, of a twist flow. -/
def flowVelocity : TwistCurve g → (Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) →
    Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | .first i, x => Pi.single (i, 1) (-((x (i, 1)).1 * imPart (x (i, 0)) * (x (i, 1))⁻¹.1))
  | .second i, x => Pi.single (i, 0) (-((x (i, 0)).1 * imPart (x (i, 1)) * (x (i, 0))⁻¹.1))
  | .mix i j _, x =>
    Pi.single (i, 0) (-((x (i, 0)).1 * imPart (mixValue i j x) * (x (i, 0))⁻¹.1)) +
      Pi.single (i, 1) (imPart (mixValue i j x) -
        (x (i, 1)).1 * imPart (mixValue i j x) * (x (i, 1))⁻¹.1) +
      Pi.single (j, 0) (imPart (mixValue i j x))

/-- The velocity of a twist flow lies in `su(2)`. -/
theorem flowVelocity_mem (T : TwistCurve g)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) (r : Fin g × Fin 2) :
    flowVelocity T x r ∈ su2 := by
  have hm : ∀ γ, imPart γ ∈ su2 := fun _ => su2Mat_mem _ _ _
  have hs : ∀ (k : Fin g × Fin 2) (M : Matrix (Fin 2) (Fin 2) ℂ), M ∈ su2 →
      (Pi.single k M : Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) r ∈ su2 := fun k M hM => by
    rcases eq_or_ne r k with rfl | h
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact su2.zero_mem
  cases T with
  | first i => exact hs _ _ (su2.neg_mem (conj_mem_su2 _ (hm _)))
  | second i => exact hs _ _ (su2.neg_mem (conj_mem_su2 _ (hm _)))
  | mix i j hij =>
    exact su2.add_mem (su2.add_mem (hs _ _ (su2.neg_mem (conj_mem_su2 _ (hm _))))
      (hs _ _ (su2.sub_mem (hm _) (conj_mem_su2 _ (hm _))))) (hs _ _ (hm _))

/-- A twist flow gives its velocity as a velocity of an identity word. -/
theorem flowVelocity_mem_twistVelocities (T : TwistCurve g)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    coordOf (flowVelocity T x) ∈ twistVelocities x := by
  refine ⟨1, ![T], ![0], ![1], fun k y => by simp [layerWord_single, twistFlow_zero], ?_⟩
  have e : ∀ t : ℝ, layerWord ![T] (![0] + t • ![1]) x = twistFlow T t x := fun t => by
    rw [show (![0] + t • ![1] : Fin 1 → ℝ) = ![t] by funext i; fin_cases i; simp, layerWord_single]
  simp only [e]
  have hD : ∀ r p q, HasDerivAt (fun t => (twistFlow T t x r).1 p q)
      ((flowVelocity T x r * (x r).1) p q) 0 := by
    intro r p q
    have hk : ∀ (k : specialUnitaryGroup (Fin 2) ℂ) (i j : Fin 2),
        HasDerivAt (fun _ : ℝ => k.1 i j) ((0 : Matrix (Fin 2) (Fin 2) ℂ) i j) 0 :=
      fun k i j => hasDerivAt_const _ _
    have hr : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (u : specialUnitaryGroup (Fin 2) ℂ),
        A * (u⁻¹).1 * u.1 = A := fun A u => by rw [mul_assoc, coe_inv_mul_self, mul_one]
    have right : ∀ (γ u : specialUnitaryGroup (Fin 2) ℂ),
        HasDerivAt (fun t => (u * (twistPower t γ)⁻¹).1 p q)
          ((-(u.1 * imPart γ * (u⁻¹).1) * u.1) p q) 0 := fun γ u => by
      refine (hasDerivAt_mul_apply (hk u) (hasDerivAt_twistPower_inv γ) p q).congr_deriv
        (congrFun (congrFun ?_ p) q)
      simp [neg_mul, hr]
      rfl
    have other : ∀ k : specialUnitaryGroup (Fin 2) ℂ,
        HasDerivAt (fun _ : ℝ => k.1 p q) (((0 : Matrix (Fin 2) (Fin 2) ℂ) * k.1) p q) 0 :=
      fun k => by simpa using hk k p q
    cases T with
    | first i =>
      simp only [twistFlow, twistMove, curveValue, flowVelocity]
      rcases eq_or_ne r (i, 1) with rfl | h
      · simpa only [Function.update_self, Pi.single_eq_same] using right _ _
      · simpa only [Function.update_of_ne h, Pi.single_eq_of_ne h] using other (x r)
    | second i =>
      simp only [twistFlow, twistMove, curveValue, flowVelocity]
      rcases eq_or_ne r (i, 0) with rfl | h
      · simpa only [Function.update_self, Pi.single_eq_same] using right _ _
      · simpa only [Function.update_of_ne h, Pi.single_eq_of_ne h] using other (x r)
    | mix i j hij =>
      have hne : i ≠ j := TwistCurve.ne_of_mix hij
      have e01 : ((i, 0) : Fin g × Fin 2) ≠ (i, 1) := by simp
      have ej0 : ((j, 0) : Fin g × Fin 2) ≠ (i, 0) := by simp [hne.symm]
      have ej1 : ((j, 0) : Fin g × Fin 2) ≠ (i, 1) := by simp [hne.symm]
      simp only [twistFlow, twistMove, curveValue, flowVelocity, Pi.add_apply]
      set γ := mixValue i j x
      rcases eq_or_ne r (j, 0) with rfl | hj
      · simp only [Function.update_self, Pi.single_eq_of_ne ej0, Pi.single_eq_of_ne ej1,
          Pi.single_eq_same, zero_add]
        refine (hasDerivAt_mul_apply (hasDerivAt_twistPower γ) (hk _) p q).congr_deriv
          (congrFun (congrFun ?_ p) q)
        simp
        rfl
      simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj, add_zero]
      rcases eq_or_ne r (i, 1) with rfl | h1
      · simp only [Function.update_self, Pi.single_eq_of_ne e01.symm, Pi.single_eq_same, zero_add]
        refine (hasDerivAt_mul_apply
          (hasDerivAt_mul_apply (hasDerivAt_twistPower γ) (hk (x (i, 1))))
          (hasDerivAt_twistPower_inv γ) p q).congr_deriv (congrFun (congrFun ?_ p) q)
        simp [twistPower_zero, sub_mul, hr, ← sub_eq_add_neg]
        rfl
      simp only [Function.update_of_ne h1, Pi.single_eq_of_ne h1, add_zero]
      rcases eq_or_ne r (i, 0) with rfl | h0
      · simpa only [Function.update_self, Pi.single_eq_same] using right _ _
      · simpa only [Function.update_of_ne h0, Pi.single_eq_of_ne h0] using other (x r)
  have h := hasDerivAt_tupleChart (c := fun t => twistFlow T t x) hD
  simp only [twistFlow_zero] at h
  refine h.congr_deriv (funext fun k => ?_)
  have hu : (x k.1).1 * ((x k.1)⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel (x k.1))
  show su2Coord (flowVelocity T x k.1 * (x k.1).1 * ((x k.1)⁻¹).1) k.2 = _
  rw [mul_assoc, hu, mul_one]
  rfl

end FarTopology.InstantonClosed.Casson

end
