/-
The Hopf algebra structure of the specialised form with the torus of a lattice.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeCharacters
import Canon.Lemmas.QuantumGroup.DCK.LatticeHom
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationAntipode
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul

/-!
# The Hopf algebra of a lattice datum

At a good value of the parameter the specialised form of a lattice datum is a Hopf algebra, with
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` and `Δ K_x = K_x ⊗ K_x`.

## Main definitions

* `Uq.latticeSpecialization.hopfAlgebra`: the Hopf algebra.

## Main results

* `Uq.latticeSpecialization.hom_ext`: the values at the generators determine a homomorphism.
* `Uq.latticeSpecialization.comul_E`, `comul_F`, `comul_K`: the coproduct at the generators.
* `Uq.latticeSpecialization.surjective_antipode`: the antipode is surjective.
* `Uq.latticeSpecialization.antipode_antipode`: its square is a conjugation.
-/

noncomputable section

open MulOpposite TensorProduct

namespace QuantumGroup.Uq.latticeSpecialization

variable {I Λ k : Type*} [AddCommGroup Λ] {C : CartanDatum I} [Field k] {R : LatticeDatum C Λ}
  {ζ : kˣ}

/-- Homomorphisms with the same values at the generators are equal. -/
theorem hom_ext {B : Type*} [Ring B] [Algebra k B] {φ ψ : latticeSpecialization k R ζ →ₐ[k] B}
    (hE : ∀ i, φ (E k R ζ i) = ψ (E k R ζ i)) (hF : ∀ i, φ (F k R ζ i) = ψ (F k R ζ i))
    (hK : ∀ x, φ (K k R ζ x) = ψ (K k R ζ x)) : φ = ψ := by
  refine AlgHom.ext_of_adjoin_eq_top adjoin_eq_top ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩)
  exacts [hE i, hF i, hK x]

variable (hR : Function.Injective (rootSum R))

variable (ζ) in
include hR in
/-- The counit. -/
theorem exists_counit : ∃ ε : latticeSpecialization k R ζ →ₐ[k] k,
    (∀ i, ε (E k R ζ i) = 0) ∧ (∀ i, ε (F k R ζ i) = 0) ∧ ∀ x, ε (K k R ζ x) = 1 := by
  obtain ⟨ε, ⟨h, hK⟩, -⟩ :=
    existsUnique_algHom hR (counitSpec k C ζ) 1 (by simp) (by simp) (by simp)
  refine ⟨ε, fun i => ?_, fun i => ?_, hK⟩
  · simpa using DFunLike.congr_fun h (deConciniKacSpecialization.E k C ζ i)
  · simpa using DFunLike.congr_fun h (deConciniKacSpecialization.F k C ζ i)

variable (ζ) in
include hR in
/-- The antipode. -/
theorem exists_antipode :
    ∃ S : latticeSpecialization k R ζ →ₐ[k] (latticeSpecialization k R ζ)ᵐᵒᵖ,
      (∀ i, S (E k R ζ i) = op (-(E k R ζ i * K k R ζ (-R.root i)))) ∧
      (∀ i, S (F k R ζ i) = op (-(K k R ζ (R.root i) * F k R ζ i))) ∧
      ∀ x, S (K k R ζ x) = op (K k R ζ (-x)) := by
  obtain ⟨S, hE, hF, hK⟩ := deConciniKacSpecialization.exists_antipode k C ζ
  have h1 (i) : rootSum R (Finsupp.single i 1) = R.root i := rootSum_root R i
  obtain ⟨S', ⟨h, hK'⟩, -⟩ := existsUnique_algHom hR ((AlgHom.op (ofRootLattice R)).comp S)
    { toFun := fun x => op (K k R ζ (-x.toAdd))
      map_one' := by simp [K_zero]
      map_mul' := fun x y => by simp [← op_mul, K_mul_K, add_comm] } (by simp [hK])
    (fun x i => unop_injective <| by
      have h0 : (ζ : k) ^ R.pairing i x ≠ 0 := zpow_ne_zero _ ζ.ne_zero
      have h (y) : E k R ζ i * K k R ζ y * K k R ζ (-x) = E k R ζ i * K k R ζ (-x) * K k R ζ y := by
        rw [mul_assoc, mul_assoc, K_mul_K, K_mul_K, add_comm]
      simp [hE, ← mul_assoc, K_mul_E, h, h0])
    (fun x i => unop_injective <| by
      have h0 : (ζ : k) ^ R.pairing i x ≠ 0 := zpow_ne_zero _ ζ.ne_zero
      have h (y) : K k R ζ (-x) * (K k R ζ y * F k R ζ i) =
          K k R ζ y * (K k R ζ (-x) * F k R ζ i) := by
        rw [← mul_assoc, ← mul_assoc, K_mul_K, K_mul_K, add_comm]
      simp only [AlgHom.comp_apply, hF, MonoidHom.coe_mk, OneHom.coe_mk]
      simp [h, K_mul_F (R := R) (-x) i, h0, mul_assoc])
  refine ⟨S', fun i => ?_, fun i => ?_, hK'⟩
  · simpa [hE, h1] using DFunLike.congr_fun h (deConciniKacSpecialization.E k C ζ i)
  · simpa [hF, h1] using DFunLike.congr_fun h (deConciniKacSpecialization.F k C ζ i)

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)

include hR hC hζ in
/-- The coproduct. -/
theorem exists_comul : ∃ Δ : latticeSpecialization k R ζ →ₐ[k]
      latticeSpecialization k R ζ ⊗[k] latticeSpecialization k R ζ,
    (∀ i, Δ (E k R ζ i) = E k R ζ i ⊗ₜ K k R ζ (R.root i) + 1 ⊗ₜ E k R ζ i) ∧
    (∀ i, Δ (F k R ζ i) = F k R ζ i ⊗ₜ 1 + K k R ζ (-R.root i) ⊗ₜ F k R ζ i) ∧
    ∀ x, Δ (K k R ζ x) = K k R ζ x ⊗ₜ K k R ζ x := by
  have h1 (i) : rootSum R (Finsupp.single i 1) = R.root i := rootSum_root R i
  obtain ⟨Δ, ⟨h, hK⟩, -⟩ := existsUnique_algHom hR
    ((Algebra.TensorProduct.map (ofRootLattice R) (ofRootLattice R)).comp (comulSpec hC hζ))
    { toFun := fun x => K k R ζ x.toAdd ⊗ₜ K k R ζ x.toAdd
      map_one' := by simp [K_zero, Algebra.TensorProduct.one_def]
      map_mul' := fun x y => by simp [K_mul_K] } (by simp)
    (fun x i => by simp [mul_add, add_mul, K_mul_E, K_mul_K, add_comm, smul_tmul'])
    (fun x i => by simp [mul_add, add_mul, K_mul_F, K_mul_K, add_comm, smul_tmul'])
  refine ⟨Δ, fun i => ?_, fun i => ?_, hK⟩
  · simpa [h1] using DFunLike.congr_fun h (deConciniKacSpecialization.E k C ζ i)
  · simpa [h1] using DFunLike.congr_fun h (deConciniKacSpecialization.F k C ζ i)

/-- The laws of the antipode. -/
theorem mul_antipode_comul (a : latticeSpecialization k R ζ) :
    LinearMap.mul' k _ ((Hopf.antiHomLinear (exists_antipode ζ hR).choose).rTensor _
        ((exists_comul hR hC hζ).choose a)) = algebraMap k _ ((exists_counit ζ hR).choose a) ∧
      LinearMap.mul' k _ ((Hopf.antiHomLinear (exists_antipode ζ hR).choose).lTensor _
        ((exists_comul hR hC hζ).choose a)) = algebraMap k _ ((exists_counit ζ hR).choose a) := by
  obtain ⟨hE, hF, hK⟩ := (exists_comul hR hC hζ).choose_spec
  obtain ⟨hE', hF', hK'⟩ := (exists_counit ζ hR).choose_spec
  obtain ⟨hE'', hF'', hK''⟩ := (exists_antipode ζ hR).choose_spec
  have ha : a ∈ (⊤ : Subalgebra k (latticeSpecialization k R ζ)) := trivial
  rw [← adjoin_eq_top] at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩ := hx
    · simp [hE, hE', hE'', hK'', mul_assoc, K_mul_K, K_zero, Hopf.antiHomLinear]
    · simp [hF, hF', hF'', hK'', ← mul_assoc, K_mul_K, K_zero, Hopf.antiHomLinear]
    · simp [hK, hK', hK'', K_mul_K, K_zero, Hopf.antiHomLinear]
  | algebraMap r =>
    exact ⟨Hopf.antipode_left_algebraMap _ _ _ r, Hopf.antipode_right_algebraMap _ _ _ r⟩
  | add x y _ _ hx hy => simp only [map_add, hx, hy, and_self]
  | mul x y _ _ hx hy =>
    exact ⟨Hopf.antipode_left_mul _ _ _ hx.1 hy.1, Hopf.antipode_right_mul _ _ _ hx.2 hy.2⟩

/-- **The Hopf algebra** of a lattice datum at a good value of the parameter. -/
@[implicit_reducible]
def hopfAlgebra : HopfAlgebra k (latticeSpecialization k R ζ) :=
  { Bialgebra.ofAlgHom (exists_comul hR hC hζ).choose (exists_counit ζ hR).choose
      (by
        obtain ⟨hE, hF, hK⟩ := (exists_comul hR hC hζ).choose_spec
        refine hom_ext (fun i => ?_) (fun i => ?_) fun x => ?_
        · simp [hE, hK, add_tmul, tmul_add, Algebra.TensorProduct.one_def, add_assoc]
        · simp [hF, hK, add_tmul, tmul_add, Algebra.TensorProduct.one_def, add_assoc]
        · simp [hK])
      (by
        obtain ⟨hE, hF, hK⟩ := (exists_comul hR hC hζ).choose_spec
        obtain ⟨hE', hF', hK'⟩ := (exists_counit ζ hR).choose_spec
        refine hom_ext (fun i => ?_) (fun i => ?_) fun x => ?_
        · simp [hE, hE']
        · simp [hF, hF', hK']
        · simp [hK, hK'])
      (by
        obtain ⟨hE, hF, hK⟩ := (exists_comul hR hC hζ).choose_spec
        obtain ⟨hE', hF', hK'⟩ := (exists_counit ζ hR).choose_spec
        refine hom_ext (fun i => ?_) (fun i => ?_) fun x => ?_
        · simp [hE, hE', hK']
        · simp [hF, hF']
        · simp [hK, hK']) with
    antipode := Hopf.antiHomLinear (exists_antipode ζ hR).choose
    mul_antipode_rTensor_comul := LinearMap.ext fun a => (mul_antipode_comul hR hC hζ a).1
    mul_antipode_lTensor_comul := LinearMap.ext fun a => (mul_antipode_comul hR hC hζ a).2 }

/-- `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem comul_E (i : I) :
    letI := hopfAlgebra hR hC hζ
    Coalgebra.comul (R := k) (E k R ζ i) = E k R ζ i ⊗ₜ K k R ζ (R.root i) + 1 ⊗ₜ E k R ζ i :=
  (exists_comul hR hC hζ).choose_spec.1 i

/-- `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem comul_F (i : I) :
    letI := hopfAlgebra hR hC hζ
    Coalgebra.comul (R := k) (F k R ζ i) = F k R ζ i ⊗ₜ 1 + K k R ζ (-R.root i) ⊗ₜ F k R ζ i :=
  (exists_comul hR hC hζ).choose_spec.2.1 i

/-- `Δ K_x = K_x ⊗ K_x`. -/
theorem comul_K (x : Λ) :
    letI := hopfAlgebra hR hC hζ
    Coalgebra.comul (R := k) (K k R ζ x) = K k R ζ x ⊗ₜ K k R ζ x :=
  (exists_comul hR hC hζ).choose_spec.2.2 x

/-- **The antipode is surjective.** -/
theorem surjective_antipode :
    letI := hopfAlgebra hR hC hζ
    Function.Surjective (HopfAlgebra.antipode k (A := latticeSpecialization k R ζ)) := by
  obtain ⟨hE, hF, hK⟩ := (exists_antipode ζ hR).choose_spec
  set S := (exists_antipode ζ hR).choose
  suffices h : ∀ y, op y ∈ S.range by
    intro y
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, congrArg unop hx⟩
  have h1 (x) : op (K k R ζ x) ∈ S.range := ⟨K k R ζ (-x), by simp [hK]⟩
  have h2 (y) : S y ∈ S.range := ⟨y, rfl⟩
  intro y
  have hy : y ∈ (⊤ : Subalgebra k (latticeSpecialization k R ζ)) := trivial
  rw [← adjoin_eq_top] at hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩ := hy
    · have h := mul_mem (h1 (R.root i)) (h2 (-E k R ζ i))
      simpa [hE, ← op_mul, mul_assoc, K_mul_K, K_zero] using h
    · have h := mul_mem (h2 (-F k R ζ i)) (h1 (-R.root i))
      simpa [hF, ← op_mul, ← mul_assoc, K_mul_K, K_zero] using h
    · exact h1 x
  | algebraMap r => exact S.range.algebraMap_mem r
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hz hy

/-- **The square of the antipode** is the conjugation with `K_μ` if `B(μ, α_i) = B(α_i, α_i)` for
all simple roots. -/
theorem antipode_antipode {μ : Λ} (hμ : ∀ i, R.pairing i μ = R.pairing i (R.root i))
    (u : latticeSpecialization k R ζ) :
    letI := hopfAlgebra hR hC hζ
    HopfAlgebra.antipode k (HopfAlgebra.antipode k u) = K k R ζ μ * u * K k R ζ (-μ) := by
  obtain ⟨hE, hF, hK⟩ := (exists_antipode ζ hR).choose_spec
  set S := (exists_antipode ζ hR).choose
  change unop (S (unop (S u))) = _
  have h0 : K k R ζ (-μ) * K k R ζ μ = 1 := by rw [K_mul_K, neg_add_cancel, K_zero]
  have h1 : K k R ζ μ * K k R ζ (-μ) = 1 := by rw [K_mul_K, add_neg_cancel, K_zero]
  have hu : u ∈ (⊤ : Subalgebra k (latticeSpecialization k R ζ)) := trivial
  rw [← adjoin_eq_top] at hu
  induction hu using Algebra.adjoin_induction with
  | mem y hy =>
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩ := hy
    · simp [hE, hK, K_mul_E, hμ, mul_assoc, K_mul_K, K_zero]
    · have h2 : (ζ : k) ^ R.pairing i (R.root i) ≠ 0 := zpow_ne_zero _ ζ.ne_zero
      simp [hF, hK, K_mul_F, hμ, mul_assoc, K_mul_K, K_zero, h2]
    · simp [hK, K_mul_K]
  | algebraMap r => simp [← Algebra.commutes r, mul_assoc, h1]
  | add y z _ _ hy hz => simp [mul_add, add_mul, hy, hz]
  | mul y z _ _ hy hz =>
    rw [map_mul, unop_mul, map_mul, unop_mul, hy, hz]
    simp only [mul_assoc]
    rw [← mul_assoc (K k R ζ (-μ)), h0, one_mul]

end QuantumGroup.Uq.latticeSpecialization

end
