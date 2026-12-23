import Canon.Lemmas.Subfactor.EvenRank
import Canon.Lemmas.Subfactor.Haagerup.FusionSquare

/-!
# The right rank of the even bimodules is multiplicative

Let `N` be a subalgebra with centre `ℂ` of a complex algebra `M` with a map `E : M → N` of
bimodules over `N`, a finite dual basis `b`, `bs` and a linear functional `tr` with
`tr (x * y) = tr (y * x)` that `E` preserves. For a bimodule `Y` over `N` with a right dual basis
`y i`, `φ i` and an endomorphism `e` of `Y`, the functional `a ↦ ∑ i, tr (φ i (a (e (y i))))` of
`N` is a multiple of `tr` when `Y` is even: this holds for the unit bimodule, as the centre of
`N` is `ℂ`, it passes to direct sums and retracts, and it passes from `Y` to `Y ⊗_N M`, as
`∑ j, (id ⊗ E) (e (y ⊗ b j) bs j)` is again an endomorphism of the bimodule `Y`.

So for the product of two dual bases the value of `tr` is the product of the two values: the
right rank over `N` is multiplicative on the even bimodules, with no hypothesis of finite depth.

## Main definitions

* `FarTopology.Subfactor.HasProportionalCharacter τ Y`: all the functionals above are multiples
  of `τ`.

## Main results

* `FarTopology.Subfactor.hasProportionalCharacter_of_isEvenBimodule`
* `FarTopology.Subfactor.rightRank_tensor`: the rank of `A ⊗_N B` is the product of the ranks.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite
open Subfactor

universe u

namespace FarTopology.Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- The linear map of a morphism of bimodules over `N`. -/
abbrev linMap {X Y : BimodCatB ℂ ↥N} (f : X ⟶ Y) :
    X.toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y.toModuleCat :=
  @ModuleCat.Hom.hom _ _ X.toModuleCat Y.toModuleCat f

/-- The bimodule `Y` over `N` has a finite right dual basis `y i`, `φ i` such that, for every
endomorphism `e` of `Y`, the functional `a ↦ ∑ i, τ (φ i (a (e (y i))))` of `N` is a multiple
of `τ`. -/
def HasProportionalCharacter (τ : ↥N →+ ℂ) (Y : BimodCatB ℂ ↥N) : Prop :=
  ∃ (n : ℕ) (y : Fin n → Y.toModuleCat) (φ : Fin n → Y.toModuleCat →+ ↥N),
    IsRightDualBasis (A := ↥N) N le_rfl y φ ∧ ∀ e : Y ⟶ Y, ∃ c : ℂ, ∀ a : ↥N,
      ∑ i, τ (φ i ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • linMap e (y i))) = c * τ a

variable {τ : ↥N →+ ℂ}

/-- A right dual basis indexed by any finite type may be used. -/
theorem HasProportionalCharacter.of_basis {Y : BimodCatB ℂ ↥N} {σ : Type*} [Fintype σ]
    {y : σ → Y.toModuleCat} {φ : σ → Y.toModuleCat →+ ↥N}
    (h : IsRightDualBasis (A := ↥N) N le_rfl y φ)
    (he : ∀ e : Y ⟶ Y, ∃ c : ℂ, ∀ a : ↥N,
      ∑ i, τ (φ i ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • linMap e (y i))) = c * τ a) :
    HasProportionalCharacter τ Y := by
  let ε := (Fintype.equivFin σ).symm
  refine ⟨Fintype.card σ, y ∘ ε, φ ∘ ε, ⟨fun i n x => h.1 _ n x, fun x => ?_⟩, fun e => ?_⟩
  · exact (ε.sum_comp fun i =>
      ((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion le_rfl (φ i x)) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y i).trans
        (h.2 x)
  · obtain ⟨c, hc⟩ := he e
    exact ⟨c, fun a => (ε.sum_comp fun i =>
      τ (φ i ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • linMap e (y i)))).trans (hc a)⟩

/-- The property passes to retracts. -/
theorem HasProportionalCharacter.of_retract {X Y : BimodCatB ℂ ↥N}
    (h : HasProportionalCharacter τ Y) (r : Retract X Y) : HasProportionalCharacter τ X := by
  obtain ⟨n, y, φ, hb, he⟩ := h
  let I : X.toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y.toModuleCat :=
    @ModuleCat.Hom.hom _ _ X.toModuleCat Y.toModuleCat r.i
  let Q : Y.toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] X.toModuleCat :=
    @ModuleCat.Hom.hom _ _ Y.toModuleCat X.toModuleCat r.r
  have hQI : ∀ x, Q (I x) = x := fun x =>
    congrArg (fun f => @ModuleCat.Hom.hom _ _ X.toModuleCat X.toModuleCat f x) r.retract
  refine ⟨n, fun i => Q (y i), fun i => (φ i).comp I.toAddMonoidHom, ⟨fun i m x => ?_, fun x => ?_⟩,
    fun e => ?_⟩
  · show φ i (I (_ • x)) = φ i (I x) * m
    rw [map_smul, hb.1]
  · show ∑ i, ((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion le_rfl (φ i (I x))) :
      ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • Q (y i) = x
    simp_rw [← map_smul]
    rw [← map_sum, hb.2, hQI]
  · obtain ⟨c, hc⟩ := he (r.r ≫ e ≫ r.i)
    refine ⟨c, fun a => ?_⟩
    rw [← hc a]
    refine Finset.sum_congr rfl fun i _ => congrArg τ ?_
    show φ i (I ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • linMap e (Q (y i)))) = φ i _
    rw [map_smul]
    rfl

/-- The property passes to a finite direct sum, given by its inclusions and projections. -/
theorem HasProportionalCharacter.of_split {J : Type*} [Fintype J] {S : J → BimodCatB ℂ ↥N}
    {X : BimodCatB ℂ ↥N} (i : ∀ j, S j ⟶ X) (p : ∀ j, X ⟶ S j)
    (htot : ∑ j, p j ≫ i j = 𝟙 X)
    (h : ∀ j, HasProportionalCharacter τ (S j)) : HasProportionalCharacter τ X := by
  choose n y φ hb he using h
  let I : ∀ j, (S j).toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] X.toModuleCat := fun j =>
    @ModuleCat.Hom.hom _ _ (S j).toModuleCat X.toModuleCat (i j)
  let P : ∀ j, X.toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] (S j).toModuleCat := fun j =>
    @ModuleCat.Hom.hom _ _ X.toModuleCat (S j).toModuleCat (p j)
  have hPI : ∀ x, ∑ j, I j (P j x) = x := fun x => by
    have h2 := congrArg (fun f : X ⟶ X =>
      (@ModuleCat.Hom.hom _ _ X.toModuleCat X.toModuleCat f) x) htot
    exact (BimodCatB.sum_hom_apply Finset.univ (fun j => p j ≫ i j) x).symm.trans h2
  refine .of_basis (y := fun q : Σ j, Fin (n j) => I q.1 (y q.1 q.2))
    (φ := fun q => (φ q.1 q.2).comp (P q.1).toAddMonoidHom) ⟨fun q a x => ?_, fun x => ?_⟩
    fun e => ?_
  · show φ q.1 q.2 (P q.1 (_ • x)) = φ q.1 q.2 (P q.1 x) * a
    rw [map_smul, (hb q.1).1]
  · rw [Fintype.sum_sigma]
    have h1 : ∀ j, ∑ a, ((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N)
        (φ j a (P j x))) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • I j (y j a) = I j (P j x) := fun j => by
      simp_rw [← map_smul]
      rw [← map_sum, (hb j).2]
    exact (Finset.sum_congr rfl fun j _ => h1 j).trans (hPI x)
  · choose c hc using fun j => he j (i j ≫ e ≫ p j)
    refine ⟨∑ j, c j, fun a => ?_⟩
    rw [Fintype.sum_sigma, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hc j a]
    refine Finset.sum_congr rfl fun l _ => congrArg τ ?_
    show φ j l (P j ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • linMap e (I j (y j l)))) = φ j l _
    rw [map_smul]
    rfl

/-- The unit bimodule has the property when the centre of `N` is `ℂ`. -/
theorem hasProportionalCharacter_unit
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    (hτc : ∀ (c : ℂ) (a : ↥N), τ (c • a) = c * τ a) :
    HasProportionalCharacter τ (𝟙_ (BimodCatB ℂ ↥N)) := by
  let ε := regularBimod.equiv ℂ ↥N
  refine .of_basis (σ := Unit) (y := fun _ => ε 1) (φ := fun _ => ε.symm.toAddMonoidHom)
    ⟨fun _ a x => ?_, fun x => ?_⟩ fun e => ?_
  · show ε.symm (_ • x) = ε.symm x * a
    rw [regularBimod.equiv_symm_smul, one_mul]
    rfl
  · rw [Fintype.sum_unique]
    show ((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) (ε.symm x)) :
      ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • ε 1 = x
    rw [regularBimod.smul_equiv, one_mul, one_mul, unop_op]
    exact ε.apply_symm_apply x
  · let f : regularBimod ℂ ↥N →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] regularBimod ℂ ↥N :=
      @ModuleCat.Hom.hom _ _ (regularBimod ℂ ↥N) (regularBimod ℂ ↥N) e
    let z : ↥N := ε.symm (f (ε 1))
    have hl : ∀ a : ↥N, ε.symm (f (ε a)) = a * z := fun a => by
      have h1 : ε a = (a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • ε 1 := by
        rw [regularBimod.smul_equiv, mul_one, unop_one, mul_one]
      rw [h1, map_smul, regularBimod.equiv_symm_smul, unop_one, mul_one]
    have hr : ∀ a : ↥N, ε.symm (f (ε a)) = z * a := fun a => by
      have h1 : ε a = ((1 : ↥N) ⊗ₜ[ℂ] op a) • ε 1 := by
        rw [regularBimod.smul_equiv, mul_one, unop_op, one_mul]
      rw [h1, map_smul, regularBimod.equiv_symm_smul, unop_op, one_mul]
    obtain ⟨c, hz⟩ := hc z fun a => (hl a).symm.trans (hr a)
    refine ⟨c, fun a => ?_⟩
    rw [Fintype.sum_unique]
    show τ (ε.symm ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • f (ε 1))) = _
    rw [regularBimod.equiv_symm_smul, unop_one, mul_one]
    show τ (a * z) = _
    rw [hz, mul_smul_comm, mul_one, hτc]

/-! ### Dual bases of tensor products -/

section Coord

variable {X Y : BimodCatB ℂ ↥N}

/-- The map `x ⊗ y ↦ φ x • y` of `X ⊗_N Y` to `Y`, for a right linear map `φ : X → N`. -/
noncomputable def leftCoord (φ : X.toModuleCat →+ ↥N)
    (hφ : ∀ (a : ↥N) (x : X.toModuleCat),
      φ (((1 : ↥N) ⊗ₜ[ℂ] op a : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) = φ x * a) :
    (bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) X.toModuleCat Y.toModuleCat) →+ Y.toModuleCat :=
  bimodTensor.liftAddHom
    (AddMonoidHom.mk'
      (fun x => AddMonoidHom.mk' (fun y => (φ x ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • y)
        fun y y' => smul_add _ _ _)
      fun x x' => AddMonoidHom.ext fun y => by
        show (φ (x + x') ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • y = _
        rw [map_add, TensorProduct.add_tmul, add_smul]
        rfl)
    (bimodTensor.base_smul_balanced _ fun x a y => by
      show (φ (_ • x) ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • y = (φ x ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • _ • y
      rw [hφ, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one])
    (fun x a y => by
      show (φ (_ • x) ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • y = (φ x ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • _ • y
      rw [hφ, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one])

variable (φ : X.toModuleCat →+ ↥N)
  (hφ : ∀ (a : ↥N) (x : X.toModuleCat),
    φ (((1 : ↥N) ⊗ₜ[ℂ] op a : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) = φ x * a)

/-- The value of `leftCoord` on a pure tensor. -/
theorem leftCoord_tmul (x : X.toModuleCat) (y : Y.toModuleCat) :
    leftCoord φ hφ (bimodTensor.tmul x y) = (φ x ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • y :=
  bimodTensor.liftAddHom_tmul _ _ _ x y

/-- `leftCoord` commutes with the right action. -/
theorem leftCoord_smul (a : ↥N)
    (t : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) X.toModuleCat Y.toModuleCat) :
    leftCoord φ hφ (((1 : ↥N) ⊗ₜ[ℂ] op a) • t) = ((1 : ↥N) ⊗ₜ[ℂ] op a) • leftCoord φ hφ t := by
  induction t using bimodTensor.induction with
  | h x y =>
    rw [bimodTensor.right_smul_tmul, leftCoord_tmul, leftCoord_tmul, ← mul_smul, ← mul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

end Coord

/-- The products of two right dual bases form a right dual basis of the tensor product. -/
theorem isRightDualBasis_tensor {X Y : BimodCatB ℂ ↥N} {σ σ' : Type*} [Fintype σ]
    [Fintype σ'] {x : σ → X.toModuleCat} {φ : σ → X.toModuleCat →+ ↥N}
    (hx : IsRightDualBasis (A := ↥N) N le_rfl x φ) {y : σ' → Y.toModuleCat}
    {ψ : σ' → Y.toModuleCat →+ ↥N} (hy : IsRightDualBasis (A := ↥N) N le_rfl y ψ) :
    IsRightDualBasis (A := ↥N) N le_rfl
      (Y := bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) X.toModuleCat Y.toModuleCat)
      (fun q : σ × σ' => bimodTensor.tmul (x q.1) (y q.2))
      (fun q => (ψ q.2).comp (leftCoord (φ q.1) (hx.1 q.1))) := by
  refine ⟨fun q a t => ?_, fun t => ?_⟩
  · show ψ q.2 (leftCoord (φ q.1) _ (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion le_rfl a)) • t)) =
      _ * a
    exact (congrArg (ψ q.2) (leftCoord_smul (φ q.1) (hx.1 q.1) a t)).trans (hy.1 q.2 a _)
  · induction t using bimodTensor.induction with
    | h u v =>
      rw [Fintype.sum_prod_type]
      have h1 : ∀ i, ∑ j, (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N)
          ((ψ j).comp (leftCoord (φ i) (hx.1 i)) (bimodTensor.tmul u v))) :
          ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • (bimodTensor.tmul (x i) (y j) :
            bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) X.toModuleCat Y.toModuleCat)) =
          bimodTensor.tmul (((1 : ↥N) ⊗ₜ[ℂ] op (φ i u) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x i) v := fun i => by
        rw [bimodTensor.tmul_balanced]
        conv_rhs => rw [← hy.2 ((φ i u ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • v), bimodTensor.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [AddMonoidHom.comp_apply]
        erw [leftCoord_tmul]
        exact bimodTensor.right_smul_tmul _ _ _
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← bimodTensor.sum_tmul]
      exact congrArg (fun z => bimodTensor.tmul z v) (hx.2 u)
    | hadd s t hs ht =>
      simp only [map_add, MulOpposite.op_add, TensorProduct.tmul_add, add_smul,
        Finset.sum_add_distrib]
      rw [hs, ht]

/-- **The rank of a tensor product** is the product of the ranks, when the second factor has the
property and `τ 1 = 1`. -/
theorem HasProportionalCharacter.hasRightRank_tensor {X Y : BimodCatB ℂ ↥N}
    (hτ : ∀ a b : ↥N, τ (a * b) = τ (b * a)) (h1 : τ 1 = 1)
    (hY : HasProportionalCharacter τ Y) {ρ σ : ℂ}
    (hX : HasRightRank (A := ↥N) N le_rfl τ X.toModuleCat ρ)
    (hσ : HasRightRank (A := ↥N) N le_rfl τ Y.toModuleCat σ) :
    HasRightRank (A := ↥N) N le_rfl τ (X ⊗ Y).toModuleCat (ρ * σ) := by
  obtain ⟨n, x, φ, hx, rfl⟩ := hX
  obtain ⟨m, y, ψ, hy, he⟩ := hY
  obtain ⟨c, hc⟩ := he (𝟙 Y)
  have hcσ : c = σ := by
    have hr := hy.hasRightRank τ
    have e : ∑ j, τ (ψ j (y j)) = c := by
      rw [← mul_one c, ← h1, ← hc 1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Algebra.TensorProduct.one_def, one_smul]
      rfl
    rw [e] at hr
    exact hr.unique hτ hσ
  have h := (isRightDualBasis_tensor hx hy).hasRightRank τ
  have e : ∑ q : Fin n × Fin m, τ (((ψ q.2).comp (leftCoord (φ q.1) (hx.1 q.1)))
      (bimodTensor.tmul (x q.1) (y q.2))) = (∑ i, τ (φ i (x i))) * σ := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hcσ, mul_comm, ← hc (φ i (x i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AddMonoidHom.comp_apply]
    erw [leftCoord_tmul]
    rfl
  rw [e] at h
  exact h

/-! ### Tensoring with `M` -/

section Inclusion

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)

include hEl in
/-- The pairing `(y, m) ↦ y E (m * c)` is balanced over `N`. -/
theorem expectCoord_balanced (Y : BimodCatB ℂ ↥N) (c : M) (y : Y.toModuleCat) (a : ↥N)
    (m : (inclusionBimodule N).toModuleCat) :
    ((1 : ↥N) ⊗ₜ[ℂ] op (⟨E ((inclusionBimodule.equiv N).symm m * c), hEN _⟩ : ↥N)) •
        ((1 : ↥N) ⊗ₜ[ℂ] op a) • y =
      ((1 : ↥N) ⊗ₜ[ℂ] op (⟨E ((inclusionBimodule.equiv N).symm
        ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • m) * c), hEN _⟩ : ↥N)) • y := by
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← MulOpposite.op_mul]
  congr 3
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul]
  show _ = E _
  rw [inclusionBimodule.equiv_symm_smul, unop_one, OneMemClass.coe_one, mul_one, mul_assoc]
  exact (hEl a a.2 _).symm

/-- The map `y ⊗ m ↦ y E (m * c)` of `Y ⊗_N M` to `Y`. -/
noncomputable def expectCoord (Y : BimodCatB ℂ ↥N) (c : M) :
    (bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat (inclusionBimodule N).toModuleCat) →+
      Y.toModuleCat :=
  bimodTensor.liftAddHom
    (AddMonoidHom.mk'
      (fun y => AddMonoidHom.mk'
        (fun m => ((1 : ↥N) ⊗ₜ[ℂ]
          op (⟨E ((inclusionBimodule.equiv N).symm m * c), hEN _⟩ : ↥N)) • y)
        fun m m' => by
          rw [← add_smul, ← TensorProduct.tmul_add, ← MulOpposite.op_add]
          congr 3
          exact Subtype.ext (by simp [add_mul]))
      fun y y' => AddMonoidHom.ext fun m => smul_add _ _ _)
    (bimodTensor.base_smul_balanced _ (expectCoord_balanced hEN hEl Y c))
    (expectCoord_balanced hEN hEl Y c)

variable {hEN hEl}

/-- The value of `expectCoord` on a pure tensor. -/
theorem expectCoord_tmul (Y : BimodCatB ℂ ↥N) (c : M) (y : Y.toModuleCat) (m : M) :
    expectCoord hEN hEl Y c (bimodTensor.tmul y (inclusionBimodule.equiv N m)) =
      ((1 : ↥N) ⊗ₜ[ℂ] op (⟨E (m * c), hEN _⟩ : ↥N)) • y := by
  refine (bimodTensor.liftAddHom_tmul _ _ _ _ _).trans ?_
  simp

/-- `expectCoord` is additive in the element of `M`. -/
theorem expectCoord_sum (Y : BimodCatB ℂ ↥N) {κ : Type*} [Fintype κ] (c : κ → M)
    (t : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat
      (inclusionBimodule N).toModuleCat) :
    ∑ k, expectCoord hEN hEl Y (c k) t = expectCoord hEN hEl Y (∑ k, c k) t := by
  induction t using bimodTensor.induction with
  | h y m =>
    obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective m
    simp only [expectCoord_tmul]
    rw [← Finset.sum_smul, ← TensorProduct.tmul_sum, ← Finset.op_sum]
    congr 3
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    show ∑ k, E (m * c k) = E (m * ∑ k, c k)
    rw [Finset.mul_sum, map_sum]
  | hadd s t hs ht => simp only [map_add, Finset.sum_add_distrib, hs, ht]

/-- `expectCoord` commutes with the left action. -/
theorem expectCoord_left (Y : BimodCatB ℂ ↥N) (c : M) (a : ↥N)
    (t : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat
      (inclusionBimodule N).toModuleCat) :
    expectCoord hEN hEl Y c ((a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • t) =
      (a ⊗ₜ[ℂ] (1 : (↥N)ᵐᵒᵖ)) • expectCoord hEN hEl Y c t := by
  induction t using bimodTensor.induction with
  | h y m =>
    obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective m
    rw [bimodTensor.left_smul_tmul, expectCoord_tmul, expectCoord_tmul, ← mul_smul, ← mul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

/-- The right action on `Y ⊗_N M` goes into the element of `M`. -/
theorem expectCoord_right (Y : BimodCatB ℂ ↥N) (c : M) (a : ↥N)
    (t : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat
      (inclusionBimodule N).toModuleCat) :
    expectCoord hEN hEl Y c (((1 : ↥N) ⊗ₜ[ℂ] op a) • t) =
      expectCoord hEN hEl Y ((a : M) * c) t := by
  induction t using bimodTensor.induction with
  | h y m =>
    obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective m
    rw [bimodTensor.right_smul_tmul, inclusionBimodule.smul_equiv, expectCoord_tmul,
      expectCoord_tmul]
    congr 3
    refine Subtype.ext ?_
    simp [mul_assoc]
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add]

variable (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)

include hEr in
/-- An element of `N` on the right of the element of `M` goes out to the right. -/
theorem expectCoord_mul (Y : BimodCatB ℂ ↥N) (c : M) (a : ↥N)
    (t : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat
      (inclusionBimodule N).toModuleCat) :
    expectCoord hEN hEl Y (c * (a : M)) t =
      ((1 : ↥N) ⊗ₜ[ℂ] op a) • expectCoord hEN hEl Y c t := by
  induction t using bimodTensor.induction with
  | h y m =>
    obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective m
    rw [expectCoord_tmul, expectCoord_tmul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, ← op_mul]
    congr 3
    refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, ← mul_assoc]
    exact hEr a a.2 _
  | hadd s t hs ht => rw [map_add, hs, ht, map_add, smul_add]

variable {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)

include hEN hEl hEr hb hbs in
/-- For an endomorphism `e` of `Y ⊗_N M`, the map `y ↦ ∑ k, (id ⊗ E) (e (y ⊗ b k) bs k)` is an
endomorphism of the bimodule `Y`. -/
theorem exists_hom_expectCoord (Y : BimodCatB ℂ ↥N)
    (e : Y ⊗ inclusionBimodule N ⟶ Y ⊗ inclusionBimodule N) :
    ∃ e' : Y ⟶ Y, ∀ y : Y.toModuleCat, linMap e' y = ∑ k, expectCoord hEN hEl Y (bs k)
      (linMap e (bimodTensor.tmul y (inclusionBimodule.equiv N (b k)))) := by
  let T := bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat
    (inclusionBimodule N).toModuleCat
  let F : T →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T := @ModuleCat.Hom.hom _ _ T T e
  let f : Y.toModuleCat →+ Y.toModuleCat := AddMonoidHom.mk'
    (fun y => ∑ k, expectCoord hEN hEl Y (bs k)
      (F (bimodTensor.tmul y (inclusionBimodule.equiv N (b k)))))
    fun y y' => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [bimodTensor.add_tmul, map_add, map_add]
  have hl : ∀ (a : ↥N) (y : Y.toModuleCat), f ((a ⊗ₜ[ℂ] op (1 : ↥N)) • y) =
      (a ⊗ₜ[ℂ] op (1 : ↥N)) • f y := fun a y => by
    show ∑ k, _ = _ • ∑ k, _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [op_one, ← bimodTensor.left_smul_tmul, map_smul, expectCoord_left]
  have hr : ∀ (a : ↥N) (y : Y.toModuleCat), f (((1 : ↥N) ⊗ₜ[ℂ] op a) • y) =
      ((1 : ↥N) ⊗ₜ[ℂ] op a) • f y := fun a y => by
    let n : ι → ι → ↥N := fun l k => ⟨E (bs l * ((a : M) * b k)), hEN _⟩
    have h1 : ∀ k, (bimodTensor.tmul (((1 : ↥N) ⊗ₜ[ℂ] op a) • y)
        (inclusionBimodule.equiv N (b k)) : T) = ∑ l, ((1 : ↥N) ⊗ₜ[ℂ] op (n l k)) •
          (bimodTensor.tmul y (inclusionBimodule.equiv N (b l)) : T) := fun k => by
      rw [bimodTensor.tmul_balanced, inclusionBimodule.smul_equiv, unop_one, OneMemClass.coe_one,
        mul_one]
      conv_lhs => rw [← hb ((a : M) * b k), map_sum, bimodTensor.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [bimodTensor.right_smul_tmul, inclusionBimodule.smul_equiv, unop_op, OneMemClass.coe_one,
        one_mul]
    show ∑ k, _ = _ • ∑ k, _
    have h2 : ∀ k, expectCoord hEN hEl Y (bs k) (F (bimodTensor.tmul
        (((1 : ↥N) ⊗ₜ[ℂ] op a) • y) (inclusionBimodule.equiv N (b k)))) =
        ∑ l, expectCoord hEN hEl Y ((n l k : M) * bs k)
          (F (bimodTensor.tmul y (inclusionBimodule.equiv N (b l)))) := fun k => by
      rw [h1 k, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, expectCoord_right]
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [expectCoord_sum, ← expectCoord_mul hEr]
    refine congrArg (fun c => expectCoord hEN hEl Y c _) ?_
    show ∑ k, E (bs l * ((a : M) * b k)) * bs k = bs l * a
    rw [← hbs (bs l * a)]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
  let g : Y.toModuleCat →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] Y.toModuleCat :=
    { toFun := f, map_add' := map_add f, map_smul' := map_smul_of_tmul f hl hr }
  exact ⟨@ModuleCat.ofHom (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) _ Y.toModuleCat Y.toModuleCat _ _ _ _ g,
    fun _ => rfl⟩

include hEN hEl hEr hb hbs htr htrE in
/-- **The property passes from `Y` to `Y ⊗_N M`.** -/
theorem HasProportionalCharacter.tensor_inclusionBimodule (Y : BimodCatB ℂ ↥N)
    (hY : HasProportionalCharacter (TensorPowerSucc.traceRestrict N tr) Y) :
    HasProportionalCharacter (TensorPowerSucc.traceRestrict N tr) (Y ⊗ inclusionBimodule N) := by
  obtain ⟨n, y, φ, hy, he⟩ := hY
  let ε := inclusionBimodule.equiv N
  let ψ : ι → (inclusionBimodule N).toModuleCat →+ ↥N := fun j =>
    AddMonoidHom.mk' (fun m => ⟨E (bs j * ε.symm m), hEN _⟩)
      fun m m' => Subtype.ext (by simp [mul_add])
  have hM : IsRightDualBasis (A := ↥N) N le_rfl (fun j => ε (b j)) ψ := by
    refine ⟨fun j a m => Subtype.ext ?_, fun m => ?_⟩
    · show E (bs j * ε.symm (_ • m)) = E (bs j * ε.symm m) * (a : M)
      rw [inclusionBimodule.equiv_symm_smul, OneMemClass.coe_one, one_mul, unop_op,
        ← mul_assoc]
      exact hEr a a.2 _
    · obtain ⟨m, rfl⟩ := ε.surjective m
      conv_rhs => rw [← hb m, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inclusionBimodule.smul_equiv, OneMemClass.coe_one, one_mul, unop_op]
      show ε (b j * E (bs j * ε.symm (ε m))) = _
      rw [AddEquiv.symm_apply_apply]
  refine .of_basis (isRightDualBasis_tensor hy hM) fun e => ?_
  obtain ⟨e', he'⟩ := exists_hom_expectCoord hEr b bs hb hbs Y e (hEN := hEN) (hEl := hEl)
  obtain ⟨c, hc⟩ := he e'
  refine ⟨c, fun a => ?_⟩
  rw [← hc a, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ (j : ι) (t : bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) Y.toModuleCat
      (inclusionBimodule N).toModuleCat),
      TensorPowerSucc.traceRestrict N tr (ψ j (leftCoord (φ i) (hy.1 i) t)) =
        TensorPowerSucc.traceRestrict N tr (φ i (expectCoord hEN hEl Y (bs j) t)) := fun j t => by
    induction t using bimodTensor.induction with
    | h x m =>
      obtain ⟨m, rfl⟩ := ε.surjective m
      erw [leftCoord_tmul, expectCoord_tmul]
      have h1 : ∀ (z : ↥N) (x : Y.toModuleCat),
          φ i (((1 : ↥N) ⊗ₜ[ℂ] op z : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) = φ i x * z := hy.1 i
      rw [h1]
      rw [TensorPowerSucc.traceRestrict_apply, TensorPowerSucc.traceRestrict_apply,
        Subalgebra.coe_mul]
      show tr (E (bs j * ε.symm (_ • ε m))) = tr (↑(φ i x) * E (m * bs j))
      rw [inclusionBimodule.equiv_symm_smul, AddEquiv.symm_apply_apply, unop_one,
        OneMemClass.coe_one, mul_one, htrE, ← hEl _ (φ i x).2, htrE, htr, mul_assoc]
    | hadd s t hs ht => simp only [map_add, hs, ht]
  rw [he' (y i), Finset.smul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show TensorPowerSucc.traceRestrict N tr (ψ j (leftCoord (φ i) (hy.1 i) _)) = _
  rw [key, expectCoord_left]

end Inclusion

/-! ### The even bimodules -/

/-- The left and the right tensor powers of an object are isomorphic. -/
theorem nonempty_iterate_iso {C : Type*} [Category C] [MonoidalCategory C] (G : C) (a : ℕ) :
    Nonempty ((fun Y : C => G ⊗ Y)^[a] (𝟙_ C) ≅ (fun Y : C => Y ⊗ G)^[a] (𝟙_ C)) := by
  suffices h : ∀ a, Nonempty (G ⊗ (fun Y : C => Y ⊗ G)^[a] (𝟙_ C) ≅
      (fun Y : C => Y ⊗ G)^[a + 1] (𝟙_ C)) by
    induction a with
    | zero => exact ⟨Iso.refl _⟩
    | succ a ih =>
      obtain ⟨i⟩ := ih
      obtain ⟨j⟩ := h a
      rw [Function.iterate_succ_apply']
      exact ⟨whiskerLeftIso G i ≪≫ j⟩
  intro a
  induction a with
  | zero => exact ⟨ρ_ G ≪≫ (λ_ G).symm⟩
  | succ a ih =>
    obtain ⟨j⟩ := ih
    rw [Function.iterate_succ_apply' _ (a + 1)]
    refine ⟨?_ ≪≫ whiskerRightIso j G⟩
    rw [Function.iterate_succ_apply']
    exact (α_ _ _ _).symm

section Even

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
  (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)
  (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))

attribute [local instance] Abelian.hasFiniteBiproducts

include hEN hEl hEr hb hbs htr htrE hc in
/-- Every even bimodule has proportional characters. -/
theorem hasProportionalCharacter_of_isEvenBimodule {Y : BimodCatB ℂ ↥N}
    (hY : IsEvenBimodule N Y) :
    HasProportionalCharacter (TensorPowerSucc.traceRestrict N tr) Y := by
  obtain ⟨J, _, a, ⟨R⟩⟩ := (isEvenBimodule_iff_retract N Y).1 hY
  have hpow : ∀ a : ℕ, HasProportionalCharacter (TensorPowerSucc.traceRestrict N tr)
      ((fun Z : BimodCatB ℂ ↥N => Z ⊗ inclusionBimodule N)^[a] (𝟙_ _)) := fun a => by
    induction a with
    | zero =>
      refine hasProportionalCharacter_unit hc fun c x => ?_
      rw [TensorPowerSucc.traceRestrict_apply, TensorPowerSucc.traceRestrict_apply,
        Subalgebra.coe_smul, map_smul, smul_eq_mul]
    | succ a ih =>
      rw [Function.iterate_succ_apply']
      exact ih.tensor_inclusionBimodule hEr b bs hb hbs tr htr htrE (hEN := hEN) (hEl := hEl)
  refine HasProportionalCharacter.of_retract ?_ R
  refine HasProportionalCharacter.of_split (fun j => biproduct.ι _ j) (fun j => biproduct.π _ j)
    (biproduct.total) fun j => ?_
  obtain ⟨i⟩ := nonempty_iterate_iso (inclusionBimodule N) (a j)
  exact (hpow (a j)).of_retract (Retract.ofIso i)

variable (htr1 : tr 1 = 1)
  (hX : ∀ k : ℕ, IsRankedSemisimple N le_rfl (TensorPowerSucc.traceRestrict N tr)
    (TensorPowerSucc N k))

include hEN hEl hEr hb hbs htr htrE hc htr1 hX in
/-- **The right rank is multiplicative on the even bimodules.** -/
theorem rightRank_tensor {A B : BimodCatB ℂ ↥N} (hA : IsEvenBimodule N A)
    (hB : IsEvenBimodule N B) :
    rightRank (TensorPowerSucc.traceRestrict N tr) (A ⊗ B) =
      rightRank (TensorPowerSucc.traceRestrict N tr) A *
        rightRank (TensorPowerSucc.traceRestrict N tr) B := by
  have hτ : ∀ a b : ↥N, TensorPowerSucc.traceRestrict N tr (a * b) =
      TensorPowerSucc.traceRestrict N tr (b * a) := fun a b => htr _ _
  obtain ⟨p, hp, -, -⟩ := hA.exists_hasRightRank hX
  obtain ⟨q, hq, -, -⟩ := hB.exists_hasRightRank hX
  have h := (hasProportionalCharacter_of_isEvenBimodule hEN hEl hEr b bs hb hbs tr htr htrE hc
    hB).hasRightRank_tensor hτ (by rw [TensorPowerSucc.traceRestrict_apply]; exact htr1) hp hq
  rw [rightRank_eq hτ h, rightRank_eq hτ hp, rightRank_eq hτ hq]
  simp

end Even

end FarTopology.Subfactor
