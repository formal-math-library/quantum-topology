import Canon.NumberTheory.ModularForms.ModularSymbols.WeightK
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower

open Matrix MvPolynomial CongruenceSubgroup
open scoped MatrixGroups TensorProduct

noncomputable section

/-- A Hecke pair `(Γ, Δ)`: `Γ` a finite index subgroup of `SL(2, ℤ)` and `Δ ⊆ GL(2, ℚ)` with
`Γ Δ = Δ Γ = Δ` (stated as `Γ Δ ⊆ Δ`, `Δ Γ ⊆ Δ`, equivalent as `1 ∈ Γ`) and `Γ \ Δ` finite.
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, unnumbered, p. 128.
Catalogue: nt-def-hecke-pair. -/
structure ModularSymbols.IsHeckePair (Γ : Subgroup SL(2, ℤ)) (Δ : Set (GL (Fin 2) ℚ)) : Prop where
  finiteIndex : Γ.FiniteIndex
  mul_mem_left : ∀ γ ∈ Γ, ∀ δ ∈ Δ, SpecialLinearGroup.mapGL ℚ γ * δ ∈ Δ
  mul_mem_right : ∀ δ ∈ Δ, ∀ γ ∈ Γ, δ * SpecialLinearGroup.mapGL ℚ γ ∈ Δ
  finite_cosets : (Quotient.mk'' '' Δ :
    Set (Quotient (QuotientGroup.rightRel (Γ.map (SpecialLinearGroup.mapGL ℚ))))).Finite

/-- The left action of `GL(2, R)` on `R[X,Y]_n` through the adjugate: for `δ = (a b; c d)`,
`(δ P)(X, Y) = P(d X - b Y, -c X + a Y) = (P ∘ δ̃)(X, Y)`. See more: `R = ℚ`, `n = k - 2`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, unnumbered, p. 130.
Catalogue: nt-con-action-of-gl2-q-on-modular-symbols-2. -/
def ModularSymbols.glPolyRep (R : Type*) [CommRing R] (n : ℕ) :
    Representation R (GL (Fin 2) R) (homogeneousSubmodule (Fin 2) R n) :=
  let sub : GL (Fin 2) R → Fin 2 → MvPolynomial (Fin 2) R := fun g i =>
    ∑ j, C (adjugate (g : Matrix (Fin 2) (Fin 2) R) i j) * X j
  let ρ : Representation R (GL (Fin 2) R) (MvPolynomial (Fin 2) R) :=
    { toFun := fun g => (aeval (sub g)).toLinearMap
      map_one' := LinearMap.ext fun p => by
        have h : sub 1 = X := funext fun i => by
          fin_cases i <;>
            simp only [sub, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Units.val_one,
              adjugate_one, one_apply_eq, one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
              not_false_eq_true, C_0, C_1, one_mul, zero_mul, add_zero, zero_add, Nat.reduceAdd]
        change aeval (sub 1) p = p
        rw [h, aeval_X_left_apply]
      map_mul' := fun g h => by
        change (aeval _).toLinearMap = (aeval _).toLinearMap * (aeval _).toLinearMap
        rw [Module.End.mul_eq_comp, ← AlgHom.comp_toLinearMap, comp_aeval]
        congr 2
        funext i
        simp only [sub, Units.val_mul, adjugate_mul_distrib, mul_apply, Fin.sum_univ_two, map_add,
          map_mul, aeval_X, aeval_C, algebraMap_eq]
        ring }
  ρ.subrepresentation _ fun g p hp => by
    rw [Submodule.mem_comap, mem_homogeneousSubmodule, ← one_mul n]
    exact ((mem_homogeneousSubmodule n p).1 hp).aeval _ fun i =>
      IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j

/-- `M_k ⊗ ℚ`, realised as `ℚ[X,Y]_{k-2} ⊗_ℤ M₂` (canonically `(ℤ[X,Y]_{k-2} ⊗ M₂) ⊗ ℚ`), a
`ℚ`-vector space through the left factor.
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, unnumbered, p. 130.
Catalogue: nt-con-action-of-gl2-q-on-modular-symbols-2. -/
abbrev WeightModularSymbols.OverRat (k : ℕ) : Type :=
  homogeneousSubmodule (Fin 2) ℚ (k - 2) ⊗[ℤ] ModularSymbols

/-- The left action of `GL(2, ℚ)` on `M_k ⊗ ℚ`, `δ (P {α, β}) = (δ P) {δ α, δ β}` with
`(δ P)(X, Y) = P(d X - b Y, -c X + a Y)` and `δ` acting on `ℙ¹(ℚ)` by linear fractional maps.
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, unnumbered, p. 130.
Catalogue: nt-con-action-of-gl2-q-on-modular-symbols-2. -/
def WeightModularSymbols.ratRep (k : ℕ) :
    Representation ℚ (GL (Fin 2) ℚ) (WeightModularSymbols.OverRat k) where
  toFun g := TensorProduct.AlgebraTensorModule.map (ModularSymbols.glPolyRep ℚ (k - 2) g)
    (ModularSymbols.glRep g)
  map_one' := by
    rw [map_one, map_one, Module.End.one_eq_id, Module.End.one_eq_id]
    exact TensorProduct.AlgebraTensorModule.map_id
  map_mul' g h := by
    simp only [map_mul, Module.End.mul_eq_comp]
    exact TensorProduct.AlgebraTensorModule.map_comp _ _ _ _

/-- The base change `M_k → M_k ⊗ ℚ`, `P {α, β} ↦ P {α, β}` with `P ∈ ℤ[X,Y]_{k-2}` read in
`ℚ[X,Y]_{k-2}` (induced by `ℤ[X,Y]_{k-2} → ℚ[X,Y]_{k-2}`).
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, unnumbered, p. 130.
Catalogue: nt-con-hecke-operator-10. -/
def WeightModularSymbols.toOverRat (k : ℕ) :
    WeightModularSymbols k →ₗ[ℤ] WeightModularSymbols.OverRat k :=
  TensorProduct.map
    { toFun := fun P => ⟨MvPolynomial.map (Int.castRingHom ℚ) P,
        (mem_homogeneousSubmodule _ _).2 (((mem_homogeneousSubmodule _ _).1 P.2).map _)⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun n P => Subtype.ext (map_zsmul _ n (P : MvPolynomial (Fin 2) ℤ)) }
    LinearMap.id

namespace SubgroupModularSymbols

/-- `M_k(Γ; ℚ)`, the `Γ`-coinvariants of `M_k ⊗ ℚ` (`Γ` acting through `SL(2, ℤ) → GL(2, ℚ)`).
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, unnumbered, p. 130.
Catalogue: nt-con-hecke-operator-10. -/
abbrev RatCoinvariants (k : ℕ) (Γ : Subgroup SL(2, ℤ)) : Type :=
  Representation.Coinvariants
    ((WeightModularSymbols.ratRep k).comp (Γ.map (SpecialLinearGroup.mapGL ℚ)).subtype)

/-- The Hecke operator `T_Δ` of a Hecke pair `(Γ, Δ)` on `M_k(Γ; ℚ)`: `T_Δ x = ∑_{δ ∈ R} δ x` for
`R` a set of representatives of `Γ \ Δ`, as a sum over the right cosets `Γ δ ⊆ Δ`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, unnumbered, p. 130.
Catalogue: nt-con-hecke-operator-10. -/
def heckeOperator (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (Δ : Set (GL (Fin 2) ℚ))
    (h : ModularSymbols.IsHeckePair Γ Δ) : Module.End ℚ (RatCoinvariants k Γ) :=
  let Γ' := Γ.map (SpecialLinearGroup.mapGL ℚ)
  let ρ := WeightModularSymbols.ratRep k
  let f : Quotient (QuotientGroup.rightRel Γ') → (_ →ₗ[ℚ] RatCoinvariants k Γ) :=
    Quotient.lift (fun g => Representation.Coinvariants.mk _ ∘ₗ ρ g) fun a b hab =>
      LinearMap.ext fun x => by
        have e := Representation.Coinvariants.mk_self_apply (ρ.comp Γ'.subtype)
          ⟨b * a⁻¹, QuotientGroup.rightRel_apply.1 hab⟩ (ρ a x)
        change Representation.Coinvariants.mk _ (ρ a x) = Representation.Coinvariants.mk _ (ρ b x)
        rw [← e, show ρ b x = ρ (b * a⁻¹) (ρ a x) by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]]
        rfl
  let r : Γ' → Quotient (QuotientGroup.rightRel Γ') → Quotient (QuotientGroup.rightRel Γ') :=
    fun γ => Quotient.map' (· * (γ : GL (Fin 2) ℚ)) fun a b hab =>
      (QuotientGroup.rightRel_apply (s := Γ')).2 (by
        simpa only [_root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left] using
          (QuotientGroup.rightRel_apply (s := Γ') (x := a) (y := b)).1 hab)
  have hr (γ : Γ') c (hc : c ∈ h.finite_cosets.toFinset) : r γ c ∈ h.finite_cosets.toFinset := by
    obtain ⟨γ0, hγ0, hγ⟩ := Subgroup.mem_map.1 γ.2
    obtain ⟨δ, hδ, rfl⟩ := h.finite_cosets.mem_toFinset.1 hc
    exact h.finite_cosets.mem_toFinset.2 ⟨_, hγ ▸ h.mul_mem_right δ hδ γ0 hγ0, rfl⟩
  Representation.Coinvariants.lift _ (∑ c ∈ h.finite_cosets.toFinset, f c) fun γ =>
    LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply]
      refine Finset.sum_nbij' (r γ) (r γ⁻¹) (hr γ) (hr γ⁻¹) ?_ ?_ ?_
      all_goals intro c _; obtain ⟨g, rfl⟩ := Quotient.mk''_surjective c
      · change Quotient.mk'' (g * γ * (γ⁻¹ : Γ')) = Quotient.mk'' g
        rw [Subgroup.coe_inv, mul_inv_cancel_right]
      · change Quotient.mk'' (g * (γ⁻¹ : Γ') * γ) = Quotient.mk'' g
        rw [Subgroup.coe_inv, inv_mul_cancel_right]
      · change Representation.Coinvariants.mk _ (ρ g (ρ γ x)) =
          Representation.Coinvariants.mk _ (ρ (g * γ) x)
        rw [map_mul, Module.End.mul_apply]

/-- The comparison map `M_k(Γ) → M_k(Γ; ℚ)`, the class of `x ∈ M_k` going to the class of its base
change `x ∈ M_k ⊗ ℚ` (well defined: `M_k → M_k ⊗ ℚ` intertwines `SL(2, ℤ) → GL(2, ℚ)`, and
`M_k(Γ; ℚ)` has no `ℤ`-torsion).
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, unnumbered, p. 130.
Catalogue: nt-con-hecke-operator-10. -/
def toRatCoinvariants (k : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    SubgroupModularSymbols k Γ →ₗ[ℤ] RatCoinvariants k Γ :=
  let φ := WeightModularSymbols.toOverRat k
  let f : WeightModularSymbols k →ₗ[ℤ] RatCoinvariants k Γ :=
    (Representation.Coinvariants.mk _).restrictScalars ℤ ∘ₗ φ
  have hφ (g : SL(2, ℤ)) (x : WeightModularSymbols k) :
      φ (WeightModularSymbols.rep k g x) =
        WeightModularSymbols.ratRep k (SpecialLinearGroup.mapGL ℚ g) (φ x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul P s =>
      have h1 (Q : homogeneousSubmodule (Fin 2) ℤ (k - 2)) (t : ModularSymbols) :
          φ (Q ⊗ₜ t) = ⟨MvPolynomial.map (Int.castRingHom ℚ) Q, (mem_homogeneousSubmodule _ _).2
            (((mem_homogeneousSubmodule _ _).1 Q.2).map _)⟩ ⊗ₜ t :=
        rfl
      have h2 : WeightModularSymbols.rep k g (P ⊗ₜ s) = ModularSymbols.polyRep ℤ (k - 2) g P ⊗ₜ
          ModularSymbols.glRep (SpecialLinearGroup.mapGL ℚ g) s :=
        rfl
      have h3 (h : GL (Fin 2) ℚ) (Q : homogeneousSubmodule (Fin 2) ℚ (k - 2)) (t : ModularSymbols) :
          WeightModularSymbols.ratRep k h (Q ⊗ₜ t) =
            ModularSymbols.glPolyRep ℚ (k - 2) h Q ⊗ₜ ModularSymbols.glRep h t :=
        rfl
      rw [h2, h1, h1, h3]
      congr 1
      apply Subtype.ext
      change MvPolynomial.map _ (aeval _ (P : MvPolynomial (Fin 2) ℤ)) =
        aeval _ (MvPolynomial.map _ _)
      rw [← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom (aeval _), ← RingHom.comp_apply,
        ← RingHom.comp_apply]
      congr 1
      refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
      · simp only [Int.cast_eq, eq_intCast, aeval_eq_bind₁, map_intCast]
      · fin_cases i <;>
          simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Int.cast_eq, eq_intCast,
            Int.cast_neg, neg_mul, aeval_eq_bind₁, Fin.zero_eta, Fin.mk_one, RingHom.coe_comp,
            RingHom.coe_coe, Function.comp_apply, bind₁_X_right, cons_val_zero, cons_val_one,
            cons_val_fin_one, map_add, map_mul, map_intCast, map_X, map_neg,
            SpecialLinearGroup.mapGL_coe_matrix, algebraMap_int_eq,
            SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Int.coe_castRingHom,
            adjugate_fin_two, map_apply, of_apply, cons_val', Fin.sum_univ_two]
  have hf (γ : Γ) : f ∘ₗ (WeightModularSymbols.rep k).comp Γ.subtype γ = f :=
    LinearMap.ext fun x => by
      change Representation.Coinvariants.mk _ (φ (WeightModularSymbols.rep k γ x)) =
        Representation.Coinvariants.mk _ _
      rw [hφ]
      exact Representation.Coinvariants.mk_self_apply
        ((WeightModularSymbols.ratRep k).comp (Γ.map (SpecialLinearGroup.mapGL ℚ)).subtype)
        ⟨_, Subgroup.mem_map_of_mem _ γ.2⟩ _
  Submodule.liftQ _ (Representation.Coinvariants.lift _ f hf) fun y hy => by
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff y).1 hy
    have hz : (a : ℤ) • Representation.Coinvariants.lift _ f hf y = 0 := by
      rw [← LinearMap.map_smul]
      exact (congrArg _ ha).trans (map_zero _)
    rw [← Int.cast_smul_eq_zsmul ℚ] at hz
    change Representation.Coinvariants.lift _ f hf y = 0
    rw [← one_smul ℚ (Representation.Coinvariants.lift _ f hf y),
      ← inv_mul_cancel₀ (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero a)), mul_smul, hz,
      smul_zero]

/-- The comparison map `M_k(Γ; ℚ) = ℚ ⊗ M_k(Γ) → ℚ`-coinvariants of `M_k ⊗ ℚ`, the `ℚ`-linear
extension of `toRatCoinvariants` (`M_k(Γ; ℚ)` in the source's two descriptions).
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, unnumbered, p. 130.
Catalogue: nt-con-hecke-operator-10. -/
def OverRing.toRatCoinvariants (k : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    OverRing k Γ ℚ →ₗ[ℚ] RatCoinvariants k Γ :=
  LinearMap.liftBaseChange ℚ (SubgroupModularSymbols.toRatCoinvariants k Γ)

open scoped Classical in
/-- `R_p = {(1 r; 0 p) : 0 ≤ r < p} ∪ {(p 0; 0 1)}`, the last matrix omitted when `p ∣ N`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.3, unnumbered, prose, p. 128.
Catalogue: nt-def-hecke-operator-6. -/
def heckeRepsPrime (N p : ℕ) (hp : p.Prime) : Finset (GL (Fin 2) ℚ) :=
  (Finset.range p).image (fun r : ℕ => GeneralLinearGroup.mkOfDetNeZero !![1, (r : ℚ); 0, (p : ℚ)]
    (by simp only [det_fin_two_of, one_mul, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero,
      hp.ne_zero, not_false_eq_true])) ∪
  if p ∣ N then ∅ else
    {GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), 0; 0, 1] (by simp only [det_fin_two_of, mul_one,
      mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero, hp.ne_zero, not_false_eq_true])}

/-- The Hecke operator `T_p x = ∑_{g ∈ R_p} g x` on `M_k(Γ; ℚ)`, `Γ` of level `N`; `h` is the
`Γ`-invariance making the sum well defined on `Γ`-coinvariants.
See more: Stein, *Modular Forms: A Computational Approach*, §8.3, unnumbered, prose, p. 128.
Catalogue: nt-def-hecke-operator-6. -/
def heckeOperatorPrime (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (N p : ℕ) (hp : p.Prime)
    (h : ∀ γ : Γ.map (SpecialLinearGroup.mapGL ℚ), (∑ g ∈ heckeRepsPrime N p hp,
      (Representation.Coinvariants.mk _ : _ →ₗ[ℚ] RatCoinvariants k Γ) ∘ₗ
        WeightModularSymbols.ratRep k g) ∘ₗ WeightModularSymbols.ratRep k (γ : GL (Fin 2) ℚ) =
      ∑ g ∈ heckeRepsPrime N p hp, (Representation.Coinvariants.mk _ : _ →ₗ[ℚ] RatCoinvariants k Γ)
        ∘ₗ WeightModularSymbols.ratRep k g) :
    Module.End ℚ (RatCoinvariants k Γ) :=
  Representation.Coinvariants.lift _ _ h

end SubgroupModularSymbols

/-- `Δ_n` for `Γ₁(N)`: the `(a b; c d) ∈ Mat₂(ℤ)` with `a d - b c = n` and `(a b; c d) ≡ (1 *; 0 n)`
mod `N`, i.e. `a ≡ 1`, `c ≡ 0` (then `d ≡ n` follows from the determinant).
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, unnumbered, p. 128.
Catalogue: nt-con-the-set-delta-n-for-gamma1-n. -/
def CongruenceSubgroup.gamma1HeckeSet (N n : ℕ) : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
  {M | M.det = n ∧ ((M 0 0 : ℤ) : ZMod N) = 1 ∧ ((M 1 0 : ℤ) : ZMod N) = 0}

/-- `Δ_n ⊆ GL(2, ℚ)`: the image of `gamma1HeckeSet N n` (empty for `n = 0`).
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, unnumbered, p. 128.
Catalogue: nt-con-the-set-delta-n-for-gamma1-n. -/
def CongruenceSubgroup.gamma1HeckeSetGL (N n : ℕ) : Set (GL (Fin 2) ℚ) :=
  {g | ∃ M ∈ gamma1HeckeSet N n, (g : Matrix (Fin 2) (Fin 2) ℚ) = M.map (Int.cast)}

namespace SubgroupModularSymbols

/-- The `n`th Hecke operator `T_n = T_{Δ_n}` on `M_k(Γ₁(N); ℚ)`; `h` is the Hecke-pair property
of `(Γ₁(N), Δ_n)` (the source's Lemma 8.7).
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.1, unnumbered, p. 130.
Catalogue: nt-def-hecke-operator-5. -/
def heckeT (k N n : ℕ) (h : ModularSymbols.IsHeckePair (Gamma1 N) (gamma1HeckeSetGL N n)) :
    Module.End ℚ (RatCoinvariants k (Gamma1 N)) :=
  heckeOperator k (Gamma1 N) (gamma1HeckeSetGL N n) h

/-- The Hecke algebra `𝕋 = ℤ[T₁, T₂, …] ⊆ End(M_k(Γ; ℚ))`, `Γ` of level `N`: the subring generated
by the `T_n = T_{Γ Δ_n}`, `n ≥ 1`, for which `(Γ, Γ Δ_n)` is a Hecke pair.
See more: Stein, *Modular Forms: A Computational Approach*, §8.3, unnumbered, prose, p. 128.
Catalogue: nt-con-hecke-algebra. -/
def heckeAlgebra (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (N : ℕ) :
    Subring (Module.End ℚ (RatCoinvariants k Γ)) :=
  Subring.closure {T | ∃ (n : ℕ) (h : ModularSymbols.IsHeckePair Γ
    {g | ∃ γ ∈ Γ, ∃ δ ∈ gamma1HeckeSetGL N n, g = SpecialLinearGroup.mapGL ℚ γ * δ}),
      0 < n ∧ T = heckeOperator k Γ _ h}

/-- Basmaji's trick: the map `Ψ : 𝕋 → V^r`, `t ↦ (t x₁, …, t x_r)`, `V = M_k(Γ; ℚ)`; when it is
injective, `Ψ(T_n) = ∑ a_j Ψ(T_j)` gives `T_n = ∑ a_j T_j`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.3.4, unnumbered, p. 133.
Catalogue: nt-con-basmaji-s-trick-for-computing-t-n-for-large-n. -/
def basmajiMap (k : ℕ) (Γ : Subgroup SL(2, ℤ)) (N : ℕ) {r : ℕ} (x : Fin r → RatCoinvariants k Γ) :
    heckeAlgebra k Γ N →+ (Fin r → RatCoinvariants k Γ) where
  toFun t i := (t : Module.End ℚ (RatCoinvariants k Γ)) (x i)
  map_zero' := by ext; simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply, Pi.zero_apply]
  map_add' s t := by ext; simp only [Subring.coe_add, LinearMap.add_apply, Pi.add_apply]

end SubgroupModularSymbols
