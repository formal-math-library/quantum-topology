import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.HighestWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.SingularVectors
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Leading coefficients of singular vectors

Let `L` be simple of highest weight `l` and `U` a weight representation. The coefficient of the
highest weight vector of `L` maps the singular vectors of weight `l + μ` in `L ⊗ U` injectively
into the weight space of `μ` in `U`, and onto it when `l` exceeds the differences of the weights
of `U`.

## Main definitions

* `Canon.WeightRepresentation.slice`: contraction of `L ⊗ U` with a functional on `L`.
* `Canon.WeightRepresentation.descend`: the anti-action of the half by `-K i⁻¹ E i`.
* `Canon.WeightRepresentation.IsBig`: the weight exceeds the differences of the weights.
* `Canon.WeightRepresentation.IsHighest.singularEquiv`: the bijection by leading coefficients.
-/

noncomputable section

open Finsupp CategoryTheory MulOpposite
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

open QuantumGroup RootDatum.TriangularModel

section Slice

variable {L U : WeightRepresentation D.weightLattice q}

variable (U) in
/-- The contraction of `L ⊗ U` with a functional on `L`. -/
def slice (χ : L.space →ₗ[k] k) : L.space ⊗[k] U.space →ₗ[k] U.space :=
  (TensorProduct.lid k U.space).toLinearMap ∘ₗ χ.rTensor U.space

/-- The value of the contraction on a pure tensor. -/
@[simp]
theorem slice_tmul (χ : L.space →ₗ[k] k) (a : L.space) (b : U.space) :
    slice U χ (a ⊗ₜ b) = χ a • b := by
  simp [slice]

/-- A contraction of the action of `E i` on the tensor product. -/
theorem slice_tensorE (χ : L.space →ₗ[k] k) (i : I) (x : L.space ⊗[k] U.space) :
    slice U χ (L.tensorE U i x) = U.K i (slice U (χ ∘ₗ L.E i) x) + U.E i (slice U χ x) :=
  LinearMap.congr_fun (f := slice U χ ∘ₗ L.tensorE U i)
    (g := U.K i ∘ₗ slice U (χ ∘ₗ L.E i) + U.E i ∘ₗ slice U χ)
    (TensorProduct.ext' fun a b => by simp [tensorE_tmul]) x

/-- Contractions commute with maps of the second factor. -/
theorem slice_lTensor {W : WeightRepresentation D.weightLattice q} (χ : L.space →ₗ[k] k)
    (f : U.space →ₗ[k] W.space) (x : L.space ⊗[k] U.space) :
    slice W χ (f.lTensor L.space x) = f (slice U χ x) :=
  LinearMap.congr_fun (f := slice W χ ∘ₗ f.lTensor L.space) (g := f ∘ₗ slice U χ)
    (TensorProduct.ext' fun a b => by simp) x

variable (U) in
/-- The anti-action of the half in which `θ i` is `-K i⁻¹ E i`. -/
def descend : Pos D q →ₐ[k] (Module.End k U.space)ᵐᵒᵖ :=
  Pos.lift (fun i => op (-(U.Kinv i * U.E i))) fun i j h => by
    have e : (fun a => -(U.Kinv a * U.E a)) = fun a =>
        (-((((q ^ D.d a) ^ (-D.a a a) : kˣ) : k))) • (U.E a * U.Kinv a) := funext fun a => by
      rw [U.Kinv_mul_E, neg_smul]
    obtain ⟨z, m, hz⟩ := D.exists_quantumSerre_mul q U.E U.Kinv i j
      (U.Kinv_mul_E i i) (U.Kinv_mul_E i j)
      (by rw [U.Kinv_mul_E j i, zpow_neg, zpow_neg, KValue_symm j i]) (U.Kinv_comm i j)
    rw [D.quantumSerre_op, e, D.quantumSerre_smul_family, hz, U.serre_E i j h]
    simp

/-- The anti-action at a generator of the half. -/
theorem unop_descend_theta (i : I) :
    (descend U (theta D q i)).unop = -(U.Kinv i * U.E i) := by
  simp [descend, Pos.lift_theta]

/-- The anti-action of an element of degree `η` raises weights by `η`. -/
theorem descend_mem {η : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q η) {μ : I → ℤ}
    {v : U.space} (hv : v ∈ U.weightSpace μ) :
    (descend U y).unop v ∈ U.weightSpace (μ + D.weightLattice.rootHom η) := by
  induction hy using Submodule.span_induction generalizing μ v with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w generalizing μ v with
    | nil => simpa using hv
    | cons i w ih =>
      have hmem : -(U.Kinv i (U.E i v)) ∈ U.weightSpace (μ + D.weightLattice.root i) := by
        have := U.E_mem i μ v hv
        rw [U.Kinv_apply i this]
        exact neg_mem (Submodule.smul_mem _ _ this)
      have := ih hmem
      simpa [unop_descend_theta, add_assoc] using this
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem (ha hv) (hb hv)
  | smul c a _ ha => simpa using Submodule.smul_mem _ c (ha hv)

/-- On vectors killed by the `E i` the contractions follow the anti-action. -/
theorem slice_raise_of_singular (φ : L.space →ₗ[k] k) {x : L.space ⊗[k] U.space}
    (hx : ∀ i, L.tensorE U i x = 0) (y : Pos D q) :
    slice U (φ ∘ₗ L.raise y) x = (descend U y).unop (slice U φ x) := by
  suffices h : ∀ y₀, slice U (φ ∘ₗ L.raise (y₀ * y)) x =
      (descend U y).unop (slice U (φ ∘ₗ L.raise y₀) x) by
    simpa [Module.End.one_eq_id] using h 1
  induction y using Pos.induction with
  | algebraMap r =>
    intro y₀
    rw [← Algebra.commutes r y₀, ← Algebra.smul_def, map_smul, AlgHom.commutes, LinearMap.comp_smul]
    simp [slice, LinearMap.rTensor_smul, Module.algebraMap_end_apply]
  | theta i =>
    intro y₀
    have h := slice_tensorE (U := U) (φ ∘ₗ L.raise y₀) i x
    rw [hx, map_zero] at h
    have h' := congrArg (U.Kinv i) (eq_neg_of_add_eq_zero_left h.symm)
    rw [← Module.End.mul_apply, U.Kinv_mul_K, Module.End.one_apply, map_neg] at h'
    rw [map_mul, raise_theta, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h',
      unop_descend_theta]
    rfl
  | mul a b ha hb =>
    intro y₀
    rw [← mul_assoc, hb, ha, map_mul, unop_mul, Module.End.mul_apply]
  | add a b ha hb =>
    intro y₀
    have e : φ ∘ₗ L.raise (y₀ * (a + b)) = φ ∘ₗ L.raise (y₀ * a) + φ ∘ₗ L.raise (y₀ * b) := by
      rw [mul_add, map_add, LinearMap.comp_add]
    simp only [e, slice, LinearMap.rTensor_add, LinearMap.comp_add, LinearMap.add_apply,
      map_add, unop_add]
    exact congrArg₂ (· + ·) (ha y₀) (hb y₀)

end Slice

/-- `l` exceeds every difference of two weights of `U`, measured in simple roots. -/
def IsBig (U : WeightRepresentation D.weightLattice q) (l : I → ℤ) : Prop :=
  ∀ η μ, U.weightSpace μ ≠ ⊥ → U.weightSpace (μ + D.weightLattice.rootHom η) ≠ ⊥ →
    ∀ i, η i ≤ l i

/-- Every weight above some bound exceeds the differences of the weights of `U`. -/
theorem exists_isBig (hD : D.IsFiniteType) (U : WeightRepresentation D.weightLattice q) :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ l : I → ℤ, (∀ i, N ≤ l i) → IsBig U l := by
  classical
  have := hD.1
  cases nonempty_fintype I
  obtain ⟨s, hs⟩ := U.exists_weights
  let f : (I → ℤ) × (I → ℤ) → ℕ := fun p =>
    if h : ∃ η, p.2 = p.1 + D.weightLattice.rootHom η then ∑ i, (h.choose i).natAbs else 0
  refine ⟨((s ×ˢ s).sup f : ℕ), Int.natCast_nonneg _, fun l hl η μ hμ hμη i => ?_⟩
  have h₁ : μ ∈ s := by_contra fun h => hμ (hs _ h)
  have h₂ : μ + D.weightLattice.rootHom η ∈ s := by_contra fun h => hμη (hs _ h)
  have h : ∃ η', μ + D.weightLattice.rootHom η = μ + D.weightLattice.rootHom η' := ⟨η, rfl⟩
  have e : h.choose = η := hD.rootHom_injective (add_left_cancel h.choose_spec).symm
  have hle := Finset.le_sup (f := f) (Finset.mem_product.2 ⟨h₁, h₂⟩ :
    (μ, μ + D.weightLattice.rootHom η) ∈ s ×ˢ s)
  have hi : (η i).natAbs ≤ ∑ j, (η j).natAbs :=
    Finset.single_le_sum (f := fun j => (η j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hf : f (μ, μ + D.weightLattice.rootHom η) = ∑ j, (η j).natAbs := by
    simp only [f, dif_pos h, e]
  rw [hf] at hle
  have := hl i
  omega

namespace IsHighest

variable {L U : WeightRepresentation D.weightLattice q} {l : I → ℤ} {v : L.space}
  {φ : L.space →ₗ[k] k} (h : IsHighest L l v φ)

include h

/-- The elements of degree `η` see only the weight `l - η`. -/
theorem apply_raise_of_ne {η : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q η) {μ : I → ℤ}
    (hμ : μ ≠ l - D.weightLattice.rootHom η) {x : L.space} (hx : x ∈ L.weightSpace μ) :
    φ (L.raise y x) = 0 :=
  h.apply_of_ne _ (fun e => hμ (eq_sub_of_add_eq e)) _ (L.raise_mem hy hx)

/-- All weights are below the highest one. -/
theorem weights_below {μ : I → ℤ} (hμ : L.weightSpace μ ≠ ⊥) :
    ∃ η, 0 ≤ η ∧ μ = l - D.weightLattice.rootHom η := by
  by_contra! hne
  refine hμ (eq_bot_iff.2 fun x hx => h.separating x fun y => ?_)
  obtain ⟨T, hT⟩ := Pos.exists_sum_degreeProj y
  rw [← hT, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun η _ => ?_
  by_cases hη : 0 ≤ η
  · exact h.apply_raise_of_ne (Pos.degreeProj_mem η y) (hne η hη) hx
  · have := Pos.degreeProj_mem η y
    rw [Pos.degreePart_eq_bot hη, Submodule.mem_bot] at this
    simp [this]

/-- The functional of the highest weight kills the image of every `F i`. -/
theorem apply_F (hD : D.IsFiniteType) (i : I) (x : L.space) : φ (L.F i x) = 0 := by
  classical
  refine LinearMap.congr_fun (L.ext_weight (f := φ ∘ₗ L.F i) (g := 0) fun μ z hz => ?_) x
  rcases eq_or_ne (μ - D.weightLattice.root i) l with e | e
  · suffices hbot : L.weightSpace μ = ⊥ by
      rw [hbot, Submodule.mem_bot] at hz
      simp [hz]
    by_contra hμ
    obtain ⟨η, hη, rfl⟩ := h.weights_below hμ
    have h0 : η + single i 1 = 0 := hD.rootHom_injective (by
      rw [map_add, RootDatum.rootHom_single, one_smul, map_zero]
      linear_combination (norm := module) -e)
    have h1 := congrArg (fun z : I →₀ ℤ => z i) h0
    have h2 : 0 ≤ η i := hη i
    simp at h1
    omega
  · exact h.apply_of_ne _ e _ (L.F_mem i μ z hz)

/-- A vector of `L ⊗ U` with all contractions zero is zero. -/
theorem eq_zero_of_slice {x : L.space ⊗[k] U.space}
    (hx : ∀ y, slice U (φ ∘ₗ L.raise y) x = 0) : x = 0 := by
  classical
  let b := Module.Free.chooseBasis k U.space
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun c => ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine h.separating _ fun y => ?_
  have e : φ (L.raise y (TensorProduct.equivFinsuppOfBasisRight b x c)) =
      b.coord c (slice U (φ ∘ₗ L.raise y) x) :=
    LinearMap.congr_fun
      (f := φ ∘ₗ L.raise y ∘ₗ Finsupp.lapply c ∘ₗ
        (TensorProduct.equivFinsuppOfBasisRight b).toLinearMap)
      (g := b.coord c ∘ₗ slice U (φ ∘ₗ L.raise y))
      (TensorProduct.ext' fun a u => by simp [mul_comm]) x
  rw [e, hx, map_zero]

/-- A vector killed by the `E i` is determined by its leading coefficient. -/
theorem eq_of_lead {x x' : L.space ⊗[k] U.space} (hx : ∀ i, L.tensorE U i x = 0)
    (hx' : ∀ i, L.tensorE U i x' = 0) (e : slice U φ x = slice U φ x') : x = x' := by
  refine sub_eq_zero.1 (h.eq_zero_of_slice fun y => ?_)
  rw [slice_raise_of_singular φ (fun i => by rw [map_sub, hx, hx', sub_self]), map_sub, e,
    sub_self, map_zero]

/-- The leading coefficient of a vector of weight `l + μ` has weight `μ`. -/
theorem lead_mem {μ : I → ℤ} {x : L.space ⊗[k] U.space}
    (hx : x ∈ L.tensorWeightSpace U (l + μ)) : slice U φ x ∈ U.weightSpace μ := by
  refine L.tensorWeightSpace_le U (N := (U.weightSpace μ).comap (slice U φ))
    (fun ρ ν e a ha b hb => ?_) hx
  rw [Submodule.mem_comap, slice_tmul]
  rcases eq_or_ne ρ l with rfl | hρ
  · rw [add_left_cancel e] at hb
    exact Submodule.smul_mem _ _ hb
  · simp [h.apply_of_ne ρ hρ a ha]

/-- Every vector of weight `μ` leads a singular vector when `l` is big. -/
theorem exists_singular (hD : D.IsFiniteType) (hU : IsBig U l) {μ : I → ℤ} {u : U.space}
    (hu : u ∈ U.weightSpace μ) :
    ∃ x ∈ singular (L.tensor U) (l + μ), slice U φ x = u := by
  classical
  let Φ : Pos D q →ₗ[k] Module.Dual k L.space :=
    (LinearMap.compRight k φ) ∘ₗ L.raise.toLinearMap
  have hΦ : ∀ y z, Φ y z = φ (L.raise y z) := fun _ _ => rfl
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top,
      ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range Φ)]
    have e : (LinearMap.range Φ).dualCoannihilator = ⊥ := eq_bot_iff.2 fun z hz =>
      (Submodule.mem_bot k).2 (h.separating z fun y =>
        (Submodule.mem_dualCoannihilator z).1 hz _ ⟨y, rfl⟩)
    rw [e, Submodule.dualAnnihilator_bot]
  have hker : ∀ y, Φ y = 0 → (descend U y).unop u = 0 := fun y hy => by
    obtain ⟨T, hT⟩ := Pos.exists_sum_degreeProj y
    rw [← hT, map_sum, Finset.unop_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun η _ => ?_
    have hη := Pos.degreeProj_mem η y
    by_cases hle : ∀ i, η i ≤ l i
    · rw [h.nondegenerate η _ hη hle fun z => ?_]
      · simp
      have key : φ (L.raise (Pos.degreeProj D q η y) z) =
          Φ y (L.weightProj (l - D.weightLattice.rootHom η) z) := by
        refine LinearMap.congr_fun (L.ext_weight (f := φ ∘ₗ L.raise (Pos.degreeProj D q η y))
          (g := Φ y ∘ₗ L.weightProj (l - D.weightLattice.rootHom η)) fun ρ x hx => ?_) z
        rcases eq_or_ne ρ (l - D.weightLattice.rootHom η) with rfl | hρ
        · obtain ⟨T', hT'⟩ := Pos.exists_sum_degreeProj y
          simp only [LinearMap.comp_apply, L.weightProj_self hx, hΦ]
          conv_rhs => rw [← hT', map_sum, LinearMap.sum_apply, map_sum]
          rw [Finset.sum_eq_single η]
          · intro η' _ hne
            refine h.apply_raise_of_ne (Pos.degreeProj_mem η' y) (fun e => hne ?_) hx
            rw [sub_right_inj] at e
            exact (hD.rootHom_injective e).symm
          · intro hmem
            have h0 : Pos.degreeProj D q η y = 0 := by
              conv_lhs => rw [← hT', map_sum]
              refine Finset.sum_eq_zero fun η' hη' => ?_
              exact Pos.degreeProj_of_mem_ne (Pos.degreeProj_mem η' y) fun e => hmem (e ▸ hη')
            simp [h0]
        · simp [L.weightProj_ne hρ hx, h.apply_raise_of_ne hη hρ hx]
      rw [key, hy, LinearMap.zero_apply]
    · by_contra hne
      refine hle (hU η μ ((Submodule.ne_bot_iff _).2 ⟨u, hu, fun e => hne (by simp [e])⟩) ?_)
      exact (Submodule.ne_bot_iff _).2 ⟨_, descend_mem hη hu, hne⟩
  let b := Module.Free.chooseBasis k L.space
  choose Y hY using fun c => hsurj (b.coord c)
  let x : L.space ⊗[k] U.space := ∑ c, b c ⊗ₜ (descend U (Y c)).unop u
  have hslice : ∀ y, slice U (φ ∘ₗ L.raise y) x = (descend U y).unop u := fun y => by
    have e : Φ (y - ∑ c, φ (L.raise y (b c)) • Y c) = 0 := by
      refine b.ext fun c' => ?_
      simp [hY, hΦ, Finsupp.single_apply]
    have := hker _ e
    rw [map_sub, map_sum, unop_sub, Finset.unop_sum, LinearMap.sub_apply, sub_eq_zero] at this
    rw [this]
    simp [x]
  have hE : ∀ i, L.tensorE U i x = 0 := fun i => h.eq_zero_of_slice fun y => by
    rw [slice_tensorE, LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← raise_theta, ← map_mul,
      hslice, hslice, map_mul, unop_mul, unop_descend_theta, Module.End.mul_apply,
      LinearMap.neg_apply, map_neg, Module.End.mul_apply, ← Module.End.mul_apply (U.K i),
      U.K_mul_Kinv, Module.End.one_apply, neg_add_cancel]
  have hlead : slice U φ x = u := by simpa [Module.End.one_eq_id] using hslice 1
  refine ⟨(L.tensor U).weightProj (l + μ) x,
    mem_singular.2 ⟨(L.tensor U).weightProj_mem _ x, fun i => ?_⟩, ?_⟩
  · have hc : (L.tensor U).E i * (L.tensor U).weightProj (l + μ) =
        (L.tensor U).weightProj (l + μ + D.weightLattice.root i) * (L.tensor U).E i :=
      (L.tensor U).ext_weight fun ρ z hz => by
        rcases eq_or_ne ρ (l + μ) with rfl | hρ
        · simp [(L.tensor U).weightProj_self hz,
            (L.tensor U).weightProj_self ((L.tensor U).E_mem i _ z hz)]
        · simp [(L.tensor U).weightProj_ne hρ hz,
            (L.tensor U).weightProj_ne (fun e => hρ (add_right_cancel e))
              ((L.tensor U).E_mem i _ z hz)]
    have := LinearMap.congr_fun hc x
    rw [Module.End.mul_apply, Module.End.mul_apply] at this
    rw [this]
    exact (congrArg _ (hE i)).trans (map_zero _)
  · have hp : slice U φ ∘ₗ (L.tensor U).weightProj (l + μ) = U.weightProj μ ∘ₗ slice U φ :=
      L.ext_tensor U fun ρ ν a ha b hb => by
        have hab := L.tmul_mem_tensorWeightSpace U ha hb
        rcases eq_or_ne ρ l with rfl | hρ
        · rcases eq_or_ne ν μ with rfl | hν
          · simp [(L.tensor U).weightProj_self (μ := ρ + ν) hab, U.weightProj_self hb]
          · simp [(L.tensor U).weightProj_ne (fun e => hν (add_left_cancel e)) hab,
              U.weightProj_ne hν hb]
        · rcases eq_or_ne (ρ + ν) (l + μ) with e | e
          · rw [e] at hab
            simp [(L.tensor U).weightProj_self hab, h.apply_of_ne ρ hρ a ha]
          · simp [(L.tensor U).weightProj_ne e hab, h.apply_of_ne ρ hρ a ha]
    have := LinearMap.congr_fun hp x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hlead, U.weightProj_self hu] at this
    exact this

/-- Leading coefficients identify the singular vectors of weight `l + μ` in `L ⊗ U` with the
weight space of `μ` in `U`. -/
def singularEquiv (hD : D.IsFiniteType) (hU : IsBig U l) (μ : I → ℤ) :
    singular (L.tensor U) (l + μ) ≃ₗ[k] U.weightSpace μ :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict _ (slice U φ ∘ₗ (singular (L.tensor U) (l + μ)).subtype)
      fun x => h.lead_mem (mem_singular.1 x.2).1)
    ⟨fun x x' e => Subtype.ext (h.eq_of_lead (mem_singular.1 x.2).2 (mem_singular.1 x'.2).2
        (congrArg Subtype.val e)),
      fun u => by
        obtain ⟨x, hx, e⟩ := h.exists_singular hD hU u.2
        exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩

/-- The leading coefficient turns the action of `F i` on `L ⊗ U` into a multiple of that on
`U`. -/
theorem lead_tensorF (hD : D.IsFiniteType) (i : I) (x : L.space ⊗[k] U.space) :
    slice U φ (L.tensorF U i x) =
      (((q ^ D.d i) ^ (-l i) : kˣ) : k) • U.F i (slice U φ x) :=
  LinearMap.congr_fun (f := slice U φ ∘ₗ L.tensorF U i)
    (g := (((q ^ D.d i) ^ (-l i) : kˣ) : k) • (U.F i ∘ₗ slice U φ))
    (L.ext_tensor U fun ρ ν a ha b hb => by
      simp only [LinearMap.comp_apply, tensorF_tmul, map_add, slice_tmul, h.apply_F hD,
        zero_smul, zero_add, L.Kinv_apply i ha, map_smul, smul_eq_mul, LinearMap.smul_apply,
        smul_smul]
      rcases eq_or_ne ρ l with rfl | hρ
      · simp [KValue, zpow_neg, CartanDatum.weightLattice]
      · simp [h.apply_of_ne ρ hρ a ha]) x

end IsHighest

end WeightRepresentation

end Canon
