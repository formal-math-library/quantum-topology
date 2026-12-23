/-
Contracted forms on a manifold with a nondegenerate holomorphic two-form, and their classes.
-/
import Canon.Lemmas.RozanskyWitten.ContractedForms
import Canon.Lemmas.Manifold.Dolbeault.Ring

/-!
# Contracted forms on a holomorphic symplectic manifold

* `RozanskyWitten.contractField σ r e s φ`: the global form given by contracting the one-forms
  `φ i` with the bivector of `σ`.
* It is smooth, of type `(0, q)` and killed by `∂̄` for slots with symmetric conjugate derivative;
  replacing a slot by `∂̄` of a tensor field gives an exact form.
* The form of a diagram is, up to its sign, such a contraction, and changing the representative of
  `Θ` changes it by an exact form.
-/

open scoped ContDiff Topology Manifold
open Manifold Set
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

variable {m q : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J]

/-- The value of a form at a point, as an alternating form on coordinate space. -/
def formValue (η : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin q]→L[ℝ] ℂ) (x : X) :
    Coord m [⋀^Fin q]→L[ℝ] ℂ := η x

omit [IsManifold 𝓘(ℂ, Coord m) ω X] in
/-- Forms with the same values are equal. -/
theorem form_ext {η θ : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : ∀ x v, formValue η x v = formValue θ x v) : η = θ :=
  funext fun x => ContinuousAlternatingMap.ext (M := Coord m) fun v => h x v

omit [IsManifold 𝓘(ℂ, Coord m) ω X] in
theorem formValue_smul (c : ℂ) (η : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin q]→L[ℝ] ℂ)
    (x : X) (v : Fin q → Coord m) : formValue (c • η) x v = c * formValue η x v := rfl

omit [IsManifold 𝓘(ℂ, Coord m) ω X] in
theorem formValue_zsmul (c : ℤ) (η : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin q]→L[ℝ] ℂ)
    (x : X) (v : Fin q → Coord m) : formValue (c • η) x v = c • formValue η x v := rfl

variable (σ) in
/-- The form contracting the one-forms `φ i` with the bivector of `σ`. -/
def contractField (r : Fin q → ℕ) (e : J × Fin 2 → H) (s : (i : Fin q) → Fin (r i) → H)
    (φ : (i : Fin q) → X → Coord m →L[ℝ] CovariantTensor (Coord m) (r i)) :
    (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin q]→L[ℝ] ℂ := fun x =>
  show Coord m [⋀^Fin q]→L[ℝ] ℂ from
    contractForm r (bivectorInChart σ x (extChartAt 𝓘(ℂ, Coord m) x x)) e s fun i => φ i x

variable (σ) in
/-- The form contracting the tensor field `ψ` in slot `p` and one-forms in the others. -/
def insertField (r : Fin (q + 1) → ℕ) (e : J × Fin 2 → H)
    (s : (i : Fin (q + 1)) → Fin (r i) → H) (p : Fin (q + 1))
    (ψ : X → CovariantTensor (Coord m) (r p))
    (φ : (j : Fin q) → X → Coord m →L[ℝ] CovariantTensor (Coord m) (r (p.succAbove j))) :
    (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin q]→L[ℝ] ℂ := fun x =>
  show Coord m [⋀^Fin q]→L[ℝ] ℂ from
    contractInsert r (bivectorInChart σ x (extChartAt 𝓘(ℂ, Coord m) x x)) e s p (ψ x)
      fun j => φ j x

/-- A tensor valued one-form of type `(0, 1)`, smooth and with symmetric conjugate derivative. -/
structure IsClosedSlot {r : ℕ} (φ : X → Coord m →L[ℝ] CovariantTensor (Coord m) r) : Prop where
  smooth : ∀ a : X, ContDiffOn ℝ ∞ (slotFormInChart a φ) (extChartAt 𝓘(ℂ, Coord m) a).target
  map_I : ∀ x u, φ x (I • u) = -(I • φ x u)
  symm : ∀ x u w, dbarAt (slotFormInChart x φ) (extChartAt 𝓘(ℂ, Coord m) x x) u w =
    dbarAt (slotFormInChart x φ) (extChartAt 𝓘(ℂ, Coord m) x x) w u

theorem IsClosedSlot.map_I_inChart {r : ℕ} {φ : X → Coord m →L[ℝ] CovariantTensor (Coord m) r}
    (h : IsClosedSlot φ) (a : X) (z u : Coord m) :
    slotFormInChart a φ z (I • u) = -(I • slotFormInChart a φ z u) := by
  ext v
  simp only [slotFormInChart_apply, map_smul, h.map_I]
  rfl

theorem isClosedSlot_theta (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m} (hΓ : IsConnectionOneZero Γ) :
    IsClosedSlot fun x => thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) where
  smooth := contDiffOn_slotFormInChart_theta hσ hΓ
  map_I x u := thetaInChart_I_smul x _ u
  symm x u w := by
    rw [Filter.EventuallyEq.dbarAt_eq (Filter.eventually_of_mem
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) x).mem_nhds (mem_extChartAt_target x))
      fun _ hy => slotFormInChart_theta hΓ hy)]
    exact dbarAt_thetaInChart_symm hσ hΓ (mem_extChartAt_target x) u w

theorem bivectorInChart_to_center (hσ : IsNondegenerateHolomorphicTwoForm σ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    coordMatrix (chartChangeDeriv a ((extChartAt 𝓘(ℂ, Coord m) a).symm z) z) *
      Matrix.of (bivectorInChart σ a z) *
        (coordMatrix (chartChangeDeriv a ((extChartAt 𝓘(ℂ, Coord m) a).symm z) z)).transpose =
      Matrix.of (bivectorInChart σ ((extChartAt 𝓘(ℂ, Coord m) a).symm z)
        (extChartAt 𝓘(ℂ, Coord m) ((extChartAt 𝓘(ℂ, Coord m) a).symm z)
          ((extChartAt 𝓘(ℂ, Coord m) a).symm z))) :=
  bivectorInChart_eq_chartChange hσ (mem_chartOverlap_self hz)

variable {r : Fin q → ℕ} {r' : Fin (q + 1) → ℕ} {e : J × Fin 2 → H}
  {s : (i : Fin q) → Fin (r i) → H} {s' : (i : Fin (q + 1)) → Fin (r' i) → H} {p : Fin (q + 1)}

/-- The contracted form read in a chart. -/
theorem formInChartB_contractField (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (he : Function.Bijective e) (hs : Function.Bijective fun i : Σ i, Fin (r i) => s i.1 i.2)
    (φ : (i : Fin q) → X → Coord m →L[ℝ] CovariantTensor (Coord m) (r i)) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    formInChartB 𝓘(ℝ, Coord m) a (contractField σ r e s φ) z =
      contractForm r (bivectorInChart σ a z) e s fun i => slotFormInChart a (φ i) z := by
  have hJ := Manifold.tangentCoordChange_real (E := Coord m)
    ((extChartAt 𝓘(ℂ, Coord m) a).map_target hz)
    (mem_extChartAt_source ((extChartAt 𝓘(ℂ, Coord m) a).symm z))
  refine ContinuousAlternatingMap.ext fun v => ?_
  show contractForm r _ e s _ (fun i => tangentCoordChange 𝓘(ℝ, Coord m) a
    ((extChartAt 𝓘(ℂ, Coord m) a).symm z) ((extChartAt 𝓘(ℂ, Coord m) a).symm z) (v i)) = _
  rw [hJ, contractForm_apply, contractForm_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  refine Eq.trans ?_ (contraction_tensorPullback r _ he hs _ _).symm
  rw [bivectorInChart_to_center hσ hz]
  rfl

/-- A contraction with a tensor field in one slot read in a chart. -/
theorem formInChartB_insertField (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (he : Function.Bijective e) (hs : Function.Bijective fun i : Σ i, Fin (r' i) => s' i.1 i.2)
    (ψ : X → CovariantTensor (Coord m) (r' p))
    (φ : (j : Fin q) → X → Coord m →L[ℝ] CovariantTensor (Coord m) (r' (p.succAbove j)))
    {a : X} {z : Coord m} (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    formInChartB 𝓘(ℝ, Coord m) a (insertField σ r' e s' p ψ φ) z =
      contractInsert r' (bivectorInChart σ a z) e s' p (tensorFieldInChart a ψ z)
        fun j => slotFormInChart a (φ j) z := by
  have hJ := Manifold.tangentCoordChange_real (E := Coord m)
    ((extChartAt 𝓘(ℂ, Coord m) a).map_target hz)
    (mem_extChartAt_source ((extChartAt 𝓘(ℂ, Coord m) a).symm z))
  refine ContinuousAlternatingMap.ext fun v => ?_
  show contractInsert r' _ e s' p _ _ (fun i => tangentCoordChange 𝓘(ℝ, Coord m) a
    ((extChartAt 𝓘(ℂ, Coord m) a).symm z) ((extChartAt 𝓘(ℂ, Coord m) a).symm z) (v i)) = _
  rw [hJ, contractInsert_apply, contractInsert_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  have e1 : (insertTensor p (tensorFieldInChart a ψ z) fun j =>
      slotFormInChart a (φ j) z (v (g j))) = fun i =>
      tensorPullback (r' i) (chartChangeDeriv a ((extChartAt 𝓘(ℂ, Coord m) a).symm z) z)
        (insertTensor p (ψ ((extChartAt 𝓘(ℂ, Coord m) a).symm z)) (fun j =>
          φ j ((extChartAt 𝓘(ℂ, Coord m) a).symm z)
            (chartChangeDeriv a ((extChartAt 𝓘(ℂ, Coord m) a).symm z) z (v (g j)))) i) := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩
    · simp only [insertTensor_same]
      rfl
    · simp only [insertTensor_succAbove]
      rfl
  rw [e1, contraction_tensorPullback r' _ he hs, bivectorInChart_to_center hσ hz]
  rfl

theorem contDiffOn_bivectorInChart (hσ : IsNondegenerateHolomorphicTwoForm σ) (a : X) :
    ContDiffOn ℝ ∞ (bivectorInChart σ a) (extChartAt 𝓘(ℂ, Coord m) a).target := fun _ hz =>
  (((contDiffAt_bivectorInChart hσ hz).restrict_scalars ℝ).of_le le_top).contDiffWithinAt

theorem contractField_mem_antilinearForms (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (he : Function.Bijective e) (hs : Function.Bijective fun i : Σ i, Fin (r i) => s i.1 i.2)
    {φ : (i : Fin q) → X → Coord m →L[ℝ] CovariantTensor (Coord m) (r i)}
    (hφ : ∀ i, IsClosedSlot (φ i)) :
    contractField σ r e s φ ∈ antilinearForms (Coord m) X q :=
  ⟨fun a => ContDiffOn.congr
      (contDiffOn_contractForm (contDiffOn_bivectorInChart hσ a) fun i => (hφ i).smooth a)
      fun _ hz => formInChartB_contractField hσ he hs φ hz,
    fun x => isAntilinearForm_contractForm fun i u => (hφ i).map_I x u⟩

theorem insertField_mem_antilinearForms (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (he : Function.Bijective e) (hs : Function.Bijective fun i : Σ i, Fin (r' i) => s' i.1 i.2)
    {ψ : X → CovariantTensor (Coord m) (r' p)}
    (hψ : ∀ a : X, ContDiffOn ℝ ∞ (tensorFieldInChart a ψ) (extChartAt 𝓘(ℂ, Coord m) a).target)
    {φ : (j : Fin q) → X → Coord m →L[ℝ] CovariantTensor (Coord m) (r' (p.succAbove j))}
    (hφ : ∀ j, IsClosedSlot (φ j)) :
    insertField σ r' e s' p ψ φ ∈ antilinearForms (Coord m) X q :=
  ⟨fun a => ContDiffOn.congr
      (contDiffOn_contractInsert (contDiffOn_bivectorInChart hσ a) (hψ a)
        fun j => (hφ j).smooth a)
      fun _ hz => formInChartB_insertField hσ he hs ψ φ hz,
    fun x => isAntilinearForm_contractInsert fun j u => (hφ j).map_I x u⟩

theorem dolbeault_apply_eq {η : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin q]→L[ℝ] ℂ}
    (hη : η ∈ antilinearForms (Coord m) X q) (x : X)
    {F : Coord m → Coord m [⋀^Fin q]→L[ℝ] ℂ}
    (h : ∀ z ∈ (extChartAt 𝓘(ℂ, Coord m) x).target,
      formInChartB 𝓘(ℝ, Coord m) x η z = F z) :
    dolbeault η x = antilinearPart (_root_.extDeriv F (extChartAt 𝓘(ℂ, Coord m) x x)) := by
  refine (dolbeault_eq_antilinearPart hη.1 hη.2 x).trans ?_
  show antilinearPart (extDerivWithin (formInChartB 𝓘(ℝ, Coord m) x η) _ _) = _
  rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
  congr 1
  exact Filter.EventuallyEq.extDeriv_eq (Filter.eventually_of_mem
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)) h)

/-- A contraction of closed slots is killed by `∂̄`. -/
theorem dolbeault_contractField (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (he : Function.Bijective e) (hs : Function.Bijective fun i : Σ i, Fin (r i) => s i.1 i.2)
    {φ : (i : Fin q) → X → Coord m →L[ℝ] CovariantTensor (Coord m) (r i)}
    (hφ : ∀ i, IsClosedSlot (φ i)) : dolbeault (contractField σ r e s φ) = 0 := by
  funext x
  rw [dolbeault_apply_eq (contractField_mem_antilinearForms hσ he hs hφ) x
    fun z hz => formInChartB_contractField hσ he hs φ hz]
  exact antilinearPart_extDeriv_contractForm_eq_zero (isOpen_extChartAt_target x)
    (mem_extChartAt_target x) (contDiffOn_bivectorInChart hσ x)
    ((contDiffAt_bivectorInChart hσ (mem_extChartAt_target x)).differentiableAt (by simp))
    (fun i => (hφ i).smooth x) (fun i y _ u => (hφ i).map_I_inChart x y u) fun i => (hφ i).symm x

/-- A contraction with `∂̄` of a tensor field in one slot is exact. -/
theorem contractField_mem_exact (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (he : Function.Bijective e) (hs : Function.Bijective fun i : Σ i, Fin (r' i) => s' i.1 i.2)
    {ψ : X → CovariantTensor (Coord m) (r' p)}
    (hψ : ∀ a : X, ContDiffOn ℝ ∞ (tensorFieldInChart a ψ) (extChartAt 𝓘(ℂ, Coord m) a).target)
    {Φ : (i : Fin (q + 1)) → X → Coord m →L[ℝ] CovariantTensor (Coord m) (r' i)}
    (hp : ∀ x, Φ p x = dbarAt (tensorFieldInChart x ψ) (extChartAt 𝓘(ℂ, Coord m) x x))
    (hΦ : ∀ j, IsClosedSlot (Φ (p.succAbove j))) :
    contractField σ r' e s' Φ ∈ dolbeaultExactForms (Coord m) X (q + 1) := by
  refine ⟨((-1 : ℂ) ^ (p : ℕ)) • ⟨insertField σ r' e s' p ψ fun j => Φ (p.succAbove j),
    insertField_mem_antilinearForms hσ he hs hψ hΦ⟩, ?_⟩
  rw [map_smul]
  funext x
  show (-1 : ℂ) ^ (p : ℕ) • dolbeault (insertField σ r' e s' p ψ fun j => Φ (p.succAbove j)) x = _
  rw [dolbeault_apply_eq (insertField_mem_antilinearForms hσ he hs hψ hΦ) x
    fun z hz => formInChartB_insertField hσ he hs ψ _ hz,
    antilinearPart_extDeriv_contractInsert (isOpen_extChartAt_target x)
      (mem_extChartAt_target x) (contDiffOn_bivectorInChart hσ x)
      ((contDiffAt_bivectorInChart hσ (mem_extChartAt_target x)).differentiableAt (by simp))
      (hψ x) (fun j => (hΦ j).smooth x) (fun j y _ u => (hΦ j).map_I_inChart x y u)
      (fun j => (hΦ j).symm x) (fun i => Φ i x) (hp x)
      fun j => (slotFormInChart_center (Φ (p.succAbove j)) x).symm]
  refine ContinuousAlternatingMap.ext (M := Coord m) fun v => ?_
  show (-1 : ℂ) ^ (p : ℕ) • (((-1 : ℤ) ^ (p : ℕ)) • contractForm r' _ e s' (fun i => Φ i x) v) =
    contractForm r' _ e s' (fun i => Φ i x) v
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  push_cast
  rw [← mul_pow]
  simp

/-- Linearity of a contraction in one slot. -/
theorem contractField_update_sub
    (φ : (i : Fin q) → X → Coord m →L[ℝ] CovariantTensor (Coord m) (r i)) (i : Fin q)
    (a b : X → Coord m →L[ℝ] CovariantTensor (Coord m) (r i)) :
    contractField σ r e s (Function.update φ i a) - contractField σ r e s (Function.update φ i b) =
      contractField σ r e s (Function.update φ i (a - b)) := by
  funext x
  refine ContinuousAlternatingMap.ext (M := Coord m) fun v => ?_
  show contractForm r _ e s _ v - contractForm r _ e s _ v = contractForm r _ e s _ v
  rw [contractForm_apply, contractForm_apply, contractForm_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← smul_sub]
  congr 1
  have key : ∀ c : X → Coord m →L[ℝ] CovariantTensor (Coord m) (r i),
      (fun l => Function.update φ i c l x (v (g l))) =
        Function.update (fun l => φ l x (v (g l))) i (c x (v (g i))) := fun c => by
    funext l
    rcases eq_or_ne l i with rfl | hl
    · simp
    · simp [hl]
  rw [key, key, key]
  exact ((contraction r _ e s).map_update_sub _ i _ _).symm

/-- The one-form of a tensor valued form of degree one. -/
def slotOfForm {r : ℕ}
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) r) :
    X → Coord m →L[ℝ] CovariantTensor (Coord m) r := fun x =>
  (ContinuousAlternatingMap.ofSubsingleton ℝ (Coord m) (CovariantTensor (Coord m) r)
    (0 : Fin 1)).symm (show Coord m [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) r from Φ x)

omit [IsManifold 𝓘(ℂ, Coord m) ω X] in
theorem slotOfForm_oneTensorForm {r : ℕ} (φ : X → Coord m →L[ℝ] CovariantTensor (Coord m) r) :
    slotOfForm (oneTensorForm φ) = φ :=
  funext fun x => (ContinuousAlternatingMap.ofSubsingleton ℝ (Coord m)
    (CovariantTensor (Coord m) r) (0 : Fin 1)).symm_apply_apply (φ x)

theorem slotOfForm_thetaForm (Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m) :
    slotOfForm (thetaForm σ Γ) = fun x => thetaInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) := by
  rw [thetaForm_eq, slotOfForm_oneTensorForm]

theorem IsThetaRepresentative.isClosedSlot (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {Φ : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}
    (h : IsThetaRepresentative σ Φ) : IsClosedSlot (slotOfForm Φ) := by
  obtain ⟨Γ, hΓ, rfl⟩ := (isThetaRepresentative_iff hσ).1 h
  rw [slotOfForm_thetaForm]
  exact isClosedSlot_theta hσ hΓ

/-- Two representatives differ by `∂̄` of a smooth tensor field. -/
theorem IsThetaRepresentative.exists_primitive (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {Φ Φ' : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}
    (h : IsThetaRepresentative σ Φ) (h' : IsThetaRepresentative σ Φ') :
    ∃ ψ : X → CovariantTensor (Coord m) 3,
      (∀ a : X, ContDiffOn ℝ ∞ (tensorFieldInChart a ψ) (extChartAt 𝓘(ℂ, Coord m) a).target) ∧
      ∀ x, slotOfForm Φ' x - slotOfForm Φ x =
        dbarAt (tensorFieldInChart x ψ) (extChartAt 𝓘(ℂ, Coord m) x x) := by
  obtain ⟨Γ, hΓ, rfl⟩ := (isThetaRepresentative_iff hσ).1 h
  obtain ⟨Γ', hΓ', rfl⟩ := (isThetaRepresentative_iff hσ).1 h'
  exact ⟨connectionDiff σ Γ Γ', contDiffOn_connectionDiff hσ hΓ hΓ', fun x => by
    rw [slotOfForm_thetaForm, slotOfForm_thetaForm,
      dbarAt_connectionDiff hσ hΓ hΓ' (mem_extChartAt_target x)]⟩

theorem contractField_sub_mem_exact (hσ : IsNondegenerateHolomorphicTwoForm σ) {r₀ : ℕ}
    {s₀ : (i : Fin q) → Fin r₀ → H} (he : Function.Bijective e)
    (hs : Function.Bijective fun i : Σ _ : Fin q, Fin r₀ => s₀ i.1 i.2)
    {φ φ' : X → Coord m →L[ℝ] CovariantTensor (Coord m) r₀} (hφ : IsClosedSlot φ)
    (hφ' : IsClosedSlot φ') {ψ : X → CovariantTensor (Coord m) r₀}
    (hψ : ∀ a : X, ContDiffOn ℝ ∞ (tensorFieldInChart a ψ) (extChartAt 𝓘(ℂ, Coord m) a).target)
    (hd : ∀ x, φ' x - φ x = dbarAt (tensorFieldInChart x ψ) (extChartAt 𝓘(ℂ, Coord m) x x)) :
    contractField σ (fun _ => r₀) e s₀ (fun _ => φ') -
      contractField σ (fun _ => r₀) e s₀ (fun _ => φ) ∈
      dolbeaultExactForms (Coord m) X q := by
  classical
  suffices h : ∀ A : Finset (Fin q),
      contractField σ (fun _ => r₀) e s₀ (fun i => if i ∈ A then φ' else φ) -
        contractField σ (fun _ => r₀) e s₀ (fun _ => φ) ∈ dolbeaultExactForms (Coord m) X q by
    simpa using h Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    let ψ' : Fin q → X → Coord m →L[ℝ] CovariantTensor (Coord m) r₀ := fun j =>
      if j ∈ A then φ' else φ
    have e1 : (fun j => if j ∈ insert i A then φ' else φ) = Function.update ψ' i φ' := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [ψ', hj]
    have e2 : ψ' = Function.update ψ' i φ := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [ψ', hi]
      · simp [hj]
    have e3 : contractField σ (fun _ => r₀) e s₀ (Function.update ψ' i φ') -
        contractField σ (fun _ => r₀) e s₀ (fun _ => φ) =
        contractField σ (fun _ => r₀) e s₀ (Function.update ψ' i (φ' - φ)) +
          (contractField σ (fun _ => r₀) e s₀ ψ' -
            contractField σ (fun _ => r₀) e s₀ (fun _ => φ)) := by
      rw [← contractField_update_sub ψ' i φ' φ, ← e2]
      abel
    rw [e1, e3]
    refine add_mem ?_ ih
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := i.isLt; omega⟩
    refine contractField_mem_exact (p := i) hσ he hs hψ (fun x => ?_) fun j => ?_
    · simp [hd]
    · rw [Function.update_of_ne (Fin.succAbove_ne i j)]
      by_cases hj : i.succAbove j ∈ A
      · simp only [ψ', if_pos hj]; exact hφ'
      · simp only [ψ', if_neg hj]; exact hφ

end RozanskyWitten

end
