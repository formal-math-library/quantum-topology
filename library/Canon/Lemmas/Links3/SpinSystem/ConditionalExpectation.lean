/-
Laws of the conditional expectations of the local observables of a quantum spin system.
-/
import Canon.Lemmas.Links3.SpinSystem.Elementary
import Canon.Published3.SpinSystem.ConditionalExpectation

/-!
# Laws of the conditional expectations

The conditional expectation onto the algebra of a finite set of sites is a bimodule map that fixes
this algebra and keeps the star and the trace, and these properties determine it. The expectations
onto the algebras of two sets of sites commute.

* `Published3.LocalObservables.condExp_elementary`: the value at a product of matrices.
* `Published3.LocalObservables.condExp_mul_left`, `Published3.LocalObservables.condExp_mul_right`:
  elements of the subalgebra can be taken out.
* `Published3.LocalObservables.eq_condExp_iff`: the trace pairings determine the value.
* `Published3.LocalObservables.condExp_condExp`: commuting squares.
-/

open Quantum Quantum.Lattice Published3.SpinSystem
open scoped ComplexOrder Matrix

namespace Published3.LocalObservables

variable {V : Type*} [DecidableEq V] {d : V → ℕ} [∀ x, NeZero (d x)] {X Y : Finset V}

/-- On a product of matrices of the sites in `Y` the factors outside `X` are replaced by their
normalised traces. -/
theorem condExp_of_productOp (X Y : Finset V) (u : ∀ x : Y, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    condExp X (of Y (productOp u)) = of Y (productOp fun x =>
      if (x : V) ∈ X then u x else ((d x : ℂ)⁻¹ * (u x).trace) • 1) :=
  (tensorMap_of_productOp _ _ Y u).trans <|
    congrArg (fun w => of Y (productOp w)) <| funext fun x => by
      by_cases h : (x : V) ∈ X <;> simp [h]

/-- On a product the factors outside `X` are replaced by their normalised traces. -/
theorem condExp_elementary (X Y : Finset V) (u : ∀ x : V, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    condExp X (elementary Y u) =
      elementary Y fun x => if x ∈ X then u x else ((d x : ℂ)⁻¹ * (u x).trace) • 1 :=
  condExp_of_productOp X Y fun x => u x

/-- The value at an operator of a finite set `Y` of sites is its partial trace over the sites
outside `X`, tensored with the identity and divided by the dimension of the space of these sites. -/
theorem condExp_of (X Y : Finset V) (a : VolumeOp d Y) :
    condExp X (of Y a) = (∏ x ∈ Y \ X, (d x : ℂ))⁻¹ •
      of Y (localOpOn {x : Y | (x : V) ∈ X} (partialTraceOut {x : Y | (x : V) ∈ X} a)) := by
  let f : VolumeOp d Y →ₗ[ℂ] VolumeOp d Y :=
    { toFun := fun a => localOpOn {x : Y | (x : V) ∈ X} (partialTraceOut {x : Y | (x : V) ∈ X} a)
      map_add' := localOpOn_partialTraceOut_add _
      map_smul' := localOpOn_partialTraceOut_smul _ }
  refine LinearMap.congr_fun (f := condExp X ∘ₗ (of Y).toAlgHom.toLinearMap)
    (g := (∏ x ∈ Y \ X, (d x : ℂ))⁻¹ • (of Y).toAlgHom.toLinearMap ∘ₗ f)
    (ext_productOp fun u => ?_) a
  have hc : (∏ x ∈ Y \ X, (d x : ℂ))⁻¹ = ∏ x : Y, if (x : V) ∈ X then (1 : ℂ) else (d x : ℂ)⁻¹ := by
    rw [Finset.prod_coe_sort Y fun x => if x ∈ X then (1 : ℂ) else (d x : ℂ)⁻¹, Finset.prod_ite,
      Finset.prod_const_one, one_mul, Finset.prod_inv_distrib, Finset.filter_notMem_eq_sdiff]
  change condExp X (of Y (productOp u)) = (∏ x ∈ Y \ X, (d x : ℂ))⁻¹ • of Y (localOpOn
    {x : Y | (x : V) ∈ X} (partialTraceOut {x : Y | (x : V) ∈ X} (productOp u)))
  rw [condExp_of_productOp, localOpOn_partialTraceOut_productOp, hc, ← map_smul, ← productOp_smul]
  refine congrArg (fun w => of Y (productOp w)) (funext fun x => ?_)
  by_cases hx : (x : V) ∈ X <;> simp [hx, smul_smul]

/-- On a product the map is `id ⊗ τ` for the normalised trace `τ` of the sites outside `X`. -/
theorem condExp_elementary_of_subset (h : X ⊆ Y) (u : ∀ x : V, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    condExp X (elementary Y u) = (∏ x ∈ Y \ X, (d x : ℂ)⁻¹ * (u x).trace) • elementary X u := by
  rw [condExp_elementary, elementary_of_subset u h, Finset.prod_subset_one_on_sdiff
    (g := fun x => if x ∈ X then (1 : ℂ) else (d x : ℂ)⁻¹ * (u x).trace) Finset.sdiff_subset
    (fun x hx => if_pos (by simp at hx; exact hx.2))
    (fun x hx => (if_neg (Finset.mem_sdiff.1 hx).2).symm), ← elementary_smul]
  exact elementary_congr fun x _ => by split_ifs <;> simp

/-- The values lie in the algebra of `X`. -/
theorem condExp_mem (X : Finset V) (a : LocalObservables d) : condExp X a ∈ supportedOn X := by
  have key : (supportedOn X).toSubalgebra.toSubmodule.mkQ ∘ₗ condExp (d := d) X = 0 := by
    refine ext_elementary X fun Y u h => (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [condExp_elementary_of_subset h]
    exact Submodule.smul_mem _ _ (elementary_mem u X)
  exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun key a)

/-- The elements of the algebra of `X` are fixed. -/
theorem condExp_of_mem {a : LocalObservables d} (ha : a ∈ supportedOn X) : condExp X a = a :=
  ext_supportedOn (f := condExp X) (g := LinearMap.id) (fun u => by
    rw [condExp_elementary_of_subset subset_rfl, Finset.sdiff_self, Finset.prod_empty, one_smul]
    rfl) ha

/-- Elements of the algebra of `X` can be taken out on the left. -/
theorem condExp_mul_left {b : LocalObservables d} (hb : b ∈ supportedOn X)
    (a : LocalObservables d) : condExp X (b * a) = b * condExp X a := by
  refine ext_supportedOn (f := condExp X ∘ₗ LinearMap.mulRight ℂ a)
    (g := LinearMap.mulRight ℂ (condExp X a)) (fun v => ?_) hb
  refine LinearMap.congr_fun (f := condExp X ∘ₗ LinearMap.mulLeft ℂ (elementary X v))
    (g := LinearMap.mulLeft ℂ (elementary X v) ∘ₗ condExp X) (ext_elementary X fun Y u h => ?_) a
  change condExp X (elementary X v * elementary Y u) = elementary X v * condExp X (elementary Y u)
  rw [condExp_elementary_of_subset h, mul_smul_comm, elementary_mul, elementary_of_subset v h,
    elementary_mul, condExp_elementary_of_subset h]
  refine congrArg₂ _ (Finset.prod_congr rfl fun x hx => ?_) (elementary_congr fun x hx => ?_)
  · rw [if_neg (Finset.mem_sdiff.1 hx).2, one_mul]
  · rw [if_pos hx]

/-- The star is kept. -/
theorem condExp_star (X : Finset V) (a : LocalObservables d) :
    condExp X (star a) = star (condExp X a) := by
  let f : LocalObservables d →ₗ[ℂ] LocalObservables d :=
    { toFun := fun a => star (condExp X (star a))
      map_add' := fun a b => by rw [star_add, map_add, star_add]
      map_smul' := fun c a => by rw [star_smul, map_smul, star_smul, star_star, RingHom.id_apply] }
  have key : f = condExp X := ext_elementary X fun Y u h => by
    change star (condExp X (star (elementary Y u))) = _
    rw [star_elementary, condExp_elementary_of_subset h, condExp_elementary_of_subset h, star_smul,
      star_elementary]
    refine congrArg₂ _ ?_ (elementary_congr fun x _ => star_star _)
    simp [star_prod, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  rw [← star_star (condExp X (star a))]
  exact congrArg star (LinearMap.congr_fun key a)

/-- Elements of the algebra of `X` can be taken out on the right. -/
theorem condExp_mul_right {b : LocalObservables d} (hb : b ∈ supportedOn X)
    (a : LocalObservables d) : condExp X (a * b) = condExp X a * b := by
  have h := congrArg star (condExp_mul_left (star_mem hb) (star a))
  rwa [← star_mul, condExp_star, star_star, star_mul, star_star, condExp_star, star_star] at h

/-- The trace is kept. -/
theorem normalizedTrace_condExp (X : Finset V) (a : LocalObservables d) :
    normalizedTrace (condExp X a) = normalizedTrace a := by
  refine LinearMap.congr_fun (f := normalizedTrace ∘ₗ condExp X) (g := normalizedTrace)
    (ext_elementary X fun Y u h => ?_) a
  change normalizedTrace (condExp X (elementary Y u)) = _
  rw [condExp_elementary_of_subset h, map_smul, normalizedTrace_elementary,
    normalizedTrace_elementary, smul_eq_mul, Finset.prod_sdiff h]

/-- The trace is faithful on the local observables. -/
theorem eq_zero_of_normalizedTrace_mul_star {a : LocalObservables d}
    (h : normalizedTrace (a * star a) = 0) : a = 0 := by
  obtain ⟨X, b, rfl⟩ := exists_of a
  have h2 : opMatrix (b * star b) = opMatrix b * (opMatrix b)ᴴ :=
    (map_mul (Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ)).symm b (star b)).trans
      (congrArg _ ((Matrix.toEuclideanCLM (n := ∀ x : X, Fin (d x)) (𝕜 := ℂ)).symm.map_star' b))
  rw [← map_star, ← map_mul, normalizedTrace_of, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero), h2] at h
  have h3 : opMatrix b = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 h
  rw [opMatrix_injective (h3.trans (map_zero _).symm), map_zero]

/-- The value at `a` is the only element of the algebra of `X` with the same trace pairings with
this algebra as `a`. -/
theorem eq_condExp_iff (a b : LocalObservables d) :
    b = condExp X a ↔ b ∈ supportedOn X ∧
      ∀ c ∈ supportedOn X, normalizedTrace (b * c) = normalizedTrace (a * c) := by
  have key : ∀ c ∈ supportedOn X, normalizedTrace (condExp X a * c) = normalizedTrace (a * c) :=
    fun c hc => by rw [← condExp_mul_right hc, normalizedTrace_condExp]
  refine ⟨?_, fun ⟨hb, h⟩ => ?_⟩
  · rintro rfl
    exact ⟨condExp_mem X a, key⟩
  · have hw := sub_mem hb (condExp_mem X a)
    refine sub_eq_zero.1 (eq_zero_of_normalizedTrace_mul_star ?_)
    rw [sub_mul, map_sub, h _ (star_mem hw), key _ (star_mem hw), sub_self]

/-- The expectations onto the algebras of `X` and `Y` make a commuting square. -/
theorem condExp_condExp (X Y : Finset V) (a : LocalObservables d) :
    condExp X (condExp Y a) = condExp (X ∩ Y) a := by
  refine LinearMap.congr_fun (f := condExp X ∘ₗ condExp Y) (g := condExp (X ∩ Y))
    (ext_elementary ∅ fun Z u _ => ?_) a
  change condExp X (condExp Y (elementary Z u)) = _
  rw [condExp_elementary, condExp_elementary, condExp_elementary]
  refine elementary_congr fun x _ => ?_
  by_cases hX : x ∈ X <;> by_cases hY : x ∈ Y <;>
    simp [hX, hY, NeZero.ne (d x), mul_comm (d x : ℂ)⁻¹]

/-- The expectation onto the scalars is the trace. -/
theorem condExp_empty (a : LocalObservables d) : condExp ∅ a = normalizedTrace a • 1 := by
  refine LinearMap.congr_fun (f := condExp ∅)
    (g := LinearMap.toSpanSingleton ℂ _ 1 ∘ₗ normalizedTrace) (ext_elementary ∅ fun Y u h => ?_) a
  rw [condExp_elementary_of_subset h, LinearMap.comp_apply, normalizedTrace_elementary,
    LinearMap.toSpanSingleton_apply, Finset.sdiff_empty, ← elementary_one ∅]
  exact congrArg _ (elementary_congr fun x hx => absurd hx (Finset.notMem_empty x))

end Published3.LocalObservables
