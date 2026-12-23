/-
The generic fibre of a module of Lusztig's integral form of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.QuantumGroup.RepFd.ROperator
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# The generic fibre of a module of the integral form

Let `k` be a commutative ring with a unit `q`, and `L` a field over `k` in which the image `q_L`
of `q` satisfies `q_L ^ d_i ≠ q_L ^ (-d_i)` for all `i` (for example the field of fractions of
a domain `k` in which `q` is not a root of unity).  Over `L` the divided powers are multiples of
powers, so a module of the restricted quantum group over `k` gives, after extension of scalars,
a module of the quantum group `U_(q_L)` over `L` given by generators and relations.

## Main definitions

* `RestrictedUq.fractionLift`: the algebra map `U_(q_L) → T` of an algebra map from the
  restricted quantum group over `k` to an `L`-algebra `T`.
* `RestrictedUq.fractionRep`: the action of `U_(q_L)` on `L ⊗ V`, for a module `V` of the
  restricted quantum group over `k`.
* `LusztigRep.fractionWeight`: the grading of `L ⊗ V` for an object `V` of `Rep_q(G)`.

## Main results

* `RestrictedUq.fractionRep_E_pow`, `RestrictedUq.fractionRep_F_pow`: the powers of `E_i` and
  `F_i` act on the generic fibre by `[n]!` times the divided powers.
* `RestrictedUq.baseChange_comp_fractionRep`: the generic fibre is functorial.
* `RestrictedUq.distribBaseChange_comp_fractionRep`: the generic fibre of a tensor product is the
  tensor product of the generic fibres.
* `LusztigRep.isWeightRep_fractionRep`: the generic fibre of an object of `Rep_q(G)` is a weight
  module.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  {k : Type*} [CommRing k] (q : kˣ) {L : Type*} [Field L] [Algebra k L] {qL : Lˣ}
  (hqL : (qL : L) = algebraMap k L q)

include hqL in
/-- The image of a power of the parameter in a field over the ring of scalars is the power of
the image of the parameter. -/
theorem algebraMap_val_zpow (n : ℤ) :
    algebraMap k L ((q ^ n : kˣ) : k) = ((qL ^ n : Lˣ) : L) := by
  have h : qL = Units.map (algebraMap k L : k →* L) q := Units.ext hqL
  rw [h, ← map_zpow]
  rfl

include hqL in
/-- The quantum Serre element of two elements of an algebra over a field `L` over the ring of
scalars, at a power of the parameter, is the quantum Serre element at the power of the image of
the parameter. -/
theorem qSerre_eq_of_tower {T : Type*} [Ring T] [Algebra k T] [Algebra L T] [IsScalarTower k L T]
    (d n : ℕ) (x y : T) : qSerre k (q ^ d) n x y = qSerre L (qL ^ d) n x y := by
  have h : qL ^ d = Units.map (algebraMap k L : k →* L) (q ^ d) := by
    rw [map_pow]
    exact congrArg (· ^ d) (Units.ext hqL)
  unfold qSerre
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← algebraMap_smul L, map_mul, map_pow, map_neg, map_one, map_qBinomial, h]

variable {T : Type*} [Ring T] [Algebra k T] [Algebra L T] [IsScalarTower k L T]

/-- **The generic fibre of a representation of the integral form.**  Let `L` be a field over
the ring of scalars `k` in which the image `q_L` of the parameter satisfies
`q_L ^ d_i ≠ q_L ^ (-d_i)` for all `i`.  An algebra map from the restricted quantum group over
`k` to an `L`-algebra gives an algebra map from the quantum group `U_(q_L)` over `L`, which
sends `E_i`, `F_i` to the images of the first divided powers and `K_μ` to the image of
`K_μ`. -/
noncomputable def fractionLift
    (hq : ∀ i, ((qL ^ C.d i : Lˣ) : L) - (((qL ^ C.d i)⁻¹ : Lˣ) : L) ≠ 0)
    (φ : RestrictedUq R k q →ₐ[k] T) : Uq L qL R →ₐ[L] T :=
  Uq.lift (fun i => φ (E R k q i 1)) (fun i => φ (F R k q i 1)) (fun μ => φ (K R k q μ))
    (by rw [K_zero, map_one])
    (fun μ ν => by rw [← map_mul, K_mul_K])
    (fun μ i => by
      rw [← map_mul, K_mul_E, pow_one, map_smul, map_mul, ← algebraMap_smul L,
        algebraMap_val_zpow q hqL])
    (fun μ i => by
      rw [← map_mul, K_mul_F, pow_one, map_smul, map_mul, ← algebraMap_smul L,
        algebraMap_val_zpow q hqL])
    (fun i => by
      have h := congrArg φ (sub_inv_smul_kBinomial_one R k q i 0)
      rw [← E_mul_F_sub] at h
      simp only [map_sub, map_smul, map_mul, zpow_zero, neg_zero, Units.val_one, one_smul] at h
      rw [← algebraMap_smul L, map_sub] at h
      rw [eq_inv_smul_iff₀ (hq i), ← h]
      congr 1
      have h1 := algebraMap_val_zpow q hqL (C.d i)
      have h2 := algebraMap_val_zpow q hqL (-(C.d i : ℤ))
      simp only [zpow_natCast, zpow_neg] at h1 h2
      rw [← h1, ← h2])
    (fun i j hij => by rw [← map_mul, E_mul_F_comm R k q hij, map_mul])
    (fun i j hij => by
      rw [← qSerre_eq_of_tower q hqL, ← map_qSerre, qSerre_E R k q hij, map_zero])
    (fun i j hij => by
      rw [← qSerre_eq_of_tower q hqL, ← map_qSerre, qSerre_F R k q hij, map_zero])

variable (hq : ∀ i, ((qL ^ C.d i : Lˣ) : L) - (((qL ^ C.d i)⁻¹ : Lˣ) : L) ≠ 0)
  (φ : RestrictedUq R k q →ₐ[k] T)

/-- The generic fibre sends `E_i` to the image of `E_i^(1)`. -/
@[simp]
theorem fractionLift_E (i : I) : fractionLift R q hqL hq φ (Uq.E L qL R i) = φ (E R k q i 1) :=
  Uq.lift_E _ _ _ _ _ _ _ _ _ _ _ i

/-- The generic fibre sends `F_i` to the image of `F_i^(1)`. -/
@[simp]
theorem fractionLift_F (i : I) : fractionLift R q hqL hq φ (Uq.F L qL R i) = φ (F R k q i 1) :=
  Uq.lift_F _ _ _ _ _ _ _ _ _ _ _ i

/-- The generic fibre sends `K_μ` to the image of `K_μ`. -/
@[simp]
theorem fractionLift_K (μ : Λ) : fractionLift R q hqL hq φ (Uq.K L qL R μ) = φ (K R k q μ) :=
  Uq.lift_K _ _ _ _ _ _ _ _ _ _ _ μ

include hqL in
/-- The powers of the image of `E_i` under the generic fibre are the quantum factorial multiples
of the images of the divided powers. -/
theorem fractionLift_E_pow (i : I) (n : ℕ) :
    fractionLift R q hqL hq φ (Uq.E L qL R i) ^ n =
      qFactorial (qL ^ C.d i) n • φ (E R k q i n) := by
  have h : qL ^ C.d i = Units.map (algebraMap k L : k →* L) (q ^ C.d i) := by
    rw [map_pow]
    exact congrArg (· ^ C.d i) (Units.ext hqL)
  rw [fractionLift_E, ← map_pow, E_one_pow, map_smul, ← algebraMap_smul L, map_qFactorial, h]

include hqL in
/-- The powers of the image of `F_i` under the generic fibre are the quantum factorial multiples
of the images of the divided powers. -/
theorem fractionLift_F_pow (i : I) (n : ℕ) :
    fractionLift R q hqL hq φ (Uq.F L qL R i) ^ n =
      qFactorial (qL ^ C.d i) n • φ (F R k q i n) := by
  have h : qL ^ C.d i = Units.map (algebraMap k L : k →* L) (q ^ C.d i) := by
    rw [map_pow]
    exact congrArg (· ^ C.d i) (Units.ext hqL)
  rw [fractionLift_F, ← map_pow, F_one_pow, map_smul, ← algebraMap_smul L, map_qFactorial, h]

section rep

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : RestrictedUq R k q →ₐ[k] Module.End k V) (σ : RestrictedUq R k q →ₐ[k] Module.End k W)

/-- **The generic fibre of a module of the integral form.**  For a module `V` of the restricted
quantum group over `k` and a field `L` over `k`, the quantum group `U_(q_L)` over `L` acts on
`L ⊗ V`: `E_i`, `F_i` and `K_μ` act by the extensions of scalars of the actions of `E_i^(1)`,
`F_i^(1)` and `K_μ`. -/
noncomputable def fractionRep : Uq L qL R →ₐ[L] Module.End L (L ⊗[k] V) :=
  fractionLift (T := Module.End L (L ⊗[k] V)) R q hqL hq
    ((Module.End.baseChangeHom k L V).comp ρ)

/-- `E_i` acts on the generic fibre by the extension of scalars of `E_i^(1)`. -/
theorem fractionRep_E (i : I) :
    fractionRep R q hqL hq ρ (Uq.E L qL R i) = (ρ (E R k q i 1)).baseChange L :=
  fractionLift_E (T := Module.End L (L ⊗[k] V)) R q hqL hq _ i

/-- `F_i` acts on the generic fibre by the extension of scalars of `F_i^(1)`. -/
theorem fractionRep_F (i : I) :
    fractionRep R q hqL hq ρ (Uq.F L qL R i) = (ρ (F R k q i 1)).baseChange L :=
  fractionLift_F (T := Module.End L (L ⊗[k] V)) R q hqL hq _ i

/-- `K_μ` acts on the generic fibre by the extension of scalars of `K_μ`. -/
theorem fractionRep_K (μ : Λ) :
    fractionRep R q hqL hq ρ (Uq.K L qL R μ) = (ρ (K R k q μ)).baseChange L :=
  fractionLift_K (T := Module.End L (L ⊗[k] V)) R q hqL hq _ μ

/-- The `n`-th power of `E_i` acts on the generic fibre by `[n]!` times the extension of
scalars of the divided power `E_i^(n)`. -/
theorem fractionRep_E_pow (i : I) (n : ℕ) :
    fractionRep R q hqL hq ρ (Uq.E L qL R i) ^ n =
      qFactorial (qL ^ C.d i) n • (ρ (E R k q i n)).baseChange L :=
  fractionLift_E_pow (T := Module.End L (L ⊗[k] V)) R q hqL hq _ i n

/-- The `n`-th power of `F_i` acts on the generic fibre by `[n]!` times the extension of
scalars of the divided power `F_i^(n)`. -/
theorem fractionRep_F_pow (i : I) (n : ℕ) :
    fractionRep R q hqL hq ρ (Uq.F L qL R i) ^ n =
      qFactorial (qL ^ C.d i) n • (ρ (F R k q i n)).baseChange L :=
  fractionLift_F_pow (T := Module.End L (L ⊗[k] V)) R q hqL hq _ i n

/-- **The generic fibre is functorial**: the extension of scalars of a linear map that commutes
with the actions of the `E_i^(1)`, the `F_i^(1)` and the `K_μ` commutes with the actions of the
quantum group on the generic fibres. -/
theorem baseChange_comp_fractionRep (f : V →ₗ[k] W)
    (hE : ∀ i, f ∘ₗ ρ (E R k q i 1) = σ (E R k q i 1) ∘ₗ f)
    (hF : ∀ i, f ∘ₗ ρ (F R k q i 1) = σ (F R k q i 1) ∘ₗ f)
    (hK : ∀ μ, f ∘ₗ ρ (K R k q μ) = σ (K R k q μ) ∘ₗ f) (u : Uq L qL R) :
    f.baseChange L ∘ₗ fractionRep R q hqL hq ρ u =
      fractionRep R q hqL hq σ u ∘ₗ f.baseChange L := by
  induction u using Uq.induction_on with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, LinearMap.comp_smul, LinearMap.smul_comp]
    rfl
  | E i =>
    rw [fractionRep_E, fractionRep_E, ← LinearMap.baseChange_comp, hE,
      LinearMap.baseChange_comp]
  | F i =>
    rw [fractionRep_F, fractionRep_F, ← LinearMap.baseChange_comp, hF,
      LinearMap.baseChange_comp]
  | K μ =>
    rw [fractionRep_K, fractionRep_K, ← LinearMap.baseChange_comp, hK,
      LinearMap.baseChange_comp]
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]

/-- **The generic fibre of a tensor product.**  Let `τ` be an action of the restricted quantum
group on `V ⊗ W` in which `E_i^(1)`, `F_i^(1)` and `K_μ` act through the coproduct
`E_i ⊗ K_i + 1 ⊗ E_i`, `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, `K_μ ⊗ K_μ`.  Then the isomorphism
`L ⊗ (V ⊗ W) ≃ (L ⊗ V) ⊗ (L ⊗ W)` carries the generic fibre of `τ` to the tensor product of
the generic fibres of `V` and `W`. -/
theorem distribBaseChange_comp_fractionRep
    (τ : RestrictedUq R k q →ₐ[k] Module.End k (V ⊗[k] W))
    (hE : ∀ i, τ (E R k q i 1) = TensorProduct.map (ρ (E R k q i 1)) (σ (K R k q (R.root i))) +
      TensorProduct.map LinearMap.id (σ (E R k q i 1)))
    (hF : ∀ i, τ (F R k q i 1) = TensorProduct.map (ρ (F R k q i 1)) LinearMap.id +
      TensorProduct.map (ρ (K R k q (-R.root i))) (σ (F R k q i 1)))
    (hK : ∀ μ, τ (K R k q μ) = TensorProduct.map (ρ (K R k q μ)) (σ (K R k q μ)))
    (u : Uq L qL R) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange k L V W).toLinearMap ∘ₗ
        fractionRep R q hqL hq τ u =
      Uq.tensorRep (fractionRep R q hqL hq ρ) (fractionRep R q hqL hq σ) u ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange k L V W).toLinearMap := by
  induction u using Uq.induction_on with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, LinearMap.comp_smul, LinearMap.smul_comp]
    rfl
  | E i =>
    rw [fractionRep_E, Uq.tensorRep_E, hE]
    ext v w
    simp [fractionRep_E, fractionRep_K]
  | F i =>
    rw [fractionRep_F, Uq.tensorRep_F, hF]
    ext v w
    simp [fractionRep_F, fractionRep_K]
  | K μ =>
    rw [fractionRep_K, Uq.tensorRep_K, hK]
    ext v w
    simp [fractionRep_K]
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]

end rep

end RestrictedUq

namespace LusztigRep


variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (V : LusztigRep G k q) (L : Type*) [Field L] [Algebra k L]

/-- The grading of the generic fibre `L ⊗ V` of an object of `Rep_q(G)`: the piece of degree `x`
is spanned over `L` by the vectors `1 ⊗ v` with `v` of degree `x`. -/
def fractionWeight (x : Λ) : Submodule L (L ⊗[k] V.V) :=
  (V.weight x).baseChange L

variable {L}

/-- A linear map on the generic fibre maps the piece of degree `x` into a submodule as soon as
it maps the vectors `1 ⊗ v`, `v` of degree `x`, into it. -/
theorem fractionWeight_le_comap {M : Type*} [AddCommGroup M] [Module L M]
    (f : L ⊗[k] V.V →ₗ[L] M) (P : Submodule L M) {x : Λ}
    (h : ∀ v ∈ V.weight x, f (1 ⊗ₜ[k] v) ∈ P) : V.fractionWeight L x ≤ P.comap f := by
  rw [fractionWeight, Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact h v hv

/-- Two linear maps on the generic fibre agree on the piece of degree `x` as soon as they agree
on the vectors `1 ⊗ v`, `v` of degree `x`. -/
theorem eq_of_mem_fractionWeight {M : Type*} [AddCommGroup M] [Module L M]
    {f g : L ⊗[k] V.V →ₗ[L] M} {x : Λ} (h : ∀ v ∈ V.weight x, f (1 ⊗ₜ[k] v) = g (1 ⊗ₜ[k] v))
    {t : L ⊗[k] V.V} (ht : t ∈ V.fractionWeight L x) : f t = g t := by
  have hle := V.fractionWeight_le_comap (f - g) ⊥ (x := x) fun v hv => by
    rw [Submodule.mem_bot, LinearMap.sub_apply, h v hv, sub_self]
  have h0 := hle ht
  rw [Submodule.mem_comap, Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h0
  exact h0

/-- The extension of scalars of the projection onto the graded piece of degree `x` fixes the
piece of degree `x` of the generic fibre. -/
theorem baseChange_proj_of_mem {x : Λ} {t : L ⊗[k] V.V} (ht : t ∈ V.fractionWeight L x) :
    (V.proj x).baseChange L t = t :=
  V.eq_of_mem_fractionWeight (f := (V.proj x).baseChange L) (g := LinearMap.id)
    (fun v hv => by
      rw [LinearMap.baseChange_tmul, V.proj_of_mem hv, LinearMap.id_apply]) ht

/-- The extension of scalars of the projection onto the graded piece of degree `x` kills the
pieces of the other degrees of the generic fibre. -/
theorem baseChange_proj_of_mem_of_ne {x y : Λ} (h : y ≠ x) {t : L ⊗[k] V.V}
    (ht : t ∈ V.fractionWeight L y) : (V.proj x).baseChange L t = 0 :=
  V.eq_of_mem_fractionWeight (f := (V.proj x).baseChange L) (g := 0)
    (fun v hv => by
      rw [LinearMap.baseChange_tmul, V.proj_of_mem_of_ne hv h, TensorProduct.tmul_zero,
        LinearMap.zero_apply]) ht

variable (L)

/-- The graded pieces of the generic fibre are independent. -/
theorem iSupIndep_fractionWeight : iSupIndep (V.fractionWeight L) := by
  intro x
  rw [Submodule.disjoint_def]
  intro t ht ht'
  have hle : (⨆ (y) (_ : y ≠ x), V.fractionWeight L y) ≤
      LinearMap.ker ((V.proj x).baseChange L) :=
    iSup₂_le fun y hy s hs => LinearMap.mem_ker.2 (V.baseChange_proj_of_mem_of_ne hy hs)
  rw [← V.baseChange_proj_of_mem ht]
  exact LinearMap.mem_ker.1 (hle ht')

/-- The graded pieces of the generic fibre span it. -/
theorem iSup_fractionWeight : ⨆ x, V.fractionWeight L x = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro t -
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a v =>
    have hv : v ∈ ⨆ x, V.weight x := by
      rw [V.iSup_weight]
      exact Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun v => a ⊗ₜ[k] v ∈ ⨆ x, V.fractionWeight L x)
      V.weight hv (fun x w hw => ?_) ?_ (fun w w' hw hw' => ?_)
    · exact Submodule.mem_iSup_of_mem x (Submodule.tmul_mem_baseChange_of_mem a hw)
    · rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    · rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hw hw'
  | add s t hs ht => exact Submodule.add_mem _ hs ht

/-- The generic fibre is the direct sum of its graded pieces. -/
theorem isInternal_fractionWeight [DecidableEq Λ] : DirectSum.IsInternal (V.fractionWeight L) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨V.iSupIndep_fractionWeight L, V.iSup_fractionWeight L⟩

variable {L} {qL : Lˣ} (hqL : (qL : L) = algebraMap k L q)
  (hq : ∀ i, ((qL ^ G.cartan.d i : Lˣ) : L) - (((qL ^ G.cartan.d i)⁻¹ : Lˣ) : L) ≠ 0)

/-- **The generic fibre of an object of `Rep_q(G)` is a weight module** of the quantum group
over the field `L`, for the grading by the extensions of scalars of the graded pieces. -/
theorem isWeightRep_fractionRep [DecidableEq Λ] :
    Uq.IsWeightRep (RestrictedUq.fractionRep G.latticeDatum q hqL hq V.ρ)
      (V.fractionWeight L) where
  isInternal := V.isInternal_fractionWeight L
  K_apply μ x t ht := by
    refine V.eq_of_mem_fractionWeight (f := RestrictedUq.fractionRep G.latticeDatum q hqL hq V.ρ
      (Uq.K L qL G.latticeDatum μ)) (g := ((qL ^ μ x : Lˣ) : L) • LinearMap.id)
      (fun v hv => ?_) ht
    rw [RestrictedUq.fractionRep_K, LinearMap.baseChange_tmul, V.K_apply μ x v hv,
      LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.tmul_smul,
      ← RestrictedUq.algebraMap_val_zpow q hqL, algebraMap_smul]
  E_mem i x t ht := by
    refine V.fractionWeight_le_comap (RestrictedUq.fractionRep G.latticeDatum q hqL hq V.ρ
      (Uq.E L qL G.latticeDatum i)) (V.fractionWeight L (x + G.root i)) (fun v hv => ?_) ht
    rw [RestrictedUq.fractionRep_E, LinearMap.baseChange_tmul]
    have h := V.E_mem i 1 x v hv
    rw [one_nsmul] at h
    exact Submodule.tmul_mem_baseChange_of_mem 1 h
  F_mem i x t ht := by
    refine V.fractionWeight_le_comap (RestrictedUq.fractionRep G.latticeDatum q hqL hq V.ρ
      (Uq.F L qL G.latticeDatum i)) (V.fractionWeight L (x - G.root i)) (fun v hv => ?_) ht
    rw [RestrictedUq.fractionRep_F, LinearMap.baseChange_tmul]
    have h := V.F_mem i 1 x v hv
    rw [one_nsmul] at h
    exact Submodule.tmul_mem_baseChange_of_mem 1 h

end LusztigRep

end QuantumGroup
