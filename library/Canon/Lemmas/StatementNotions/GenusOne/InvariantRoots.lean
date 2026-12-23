/-
Roots of a point of a torus from the values of the invariants.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusOrbits
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Roots of a point of a torus

A finite group `W` acts on the characters `Λ` of a torus.  Let `τ` be a point with values in a field
`L`, and let the order of each element of `W` that fixes `τ` divide a number prime to `l`.  If the
invariant functions have values in an extension `F` of `L` whose pullbacks by the `l`-th power map
are the values at `τ`, then `τ` has an `l`-th root with values in `F`
(`StatementNotions.GenusOne.exists_monoidHom_pow_eq`).
-/

open AddMonoidAlgebra Multiplicative

namespace StatementNotions.GenusOne

/-- Homomorphisms to an algebraically closed field extend along integral extensions. -/
private theorem exists_comp_algebraMap_eq {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [FaithfulSMul A B] [Field M] [IsAlgClosed M] (h : A →+* M) :
    ∃ g : B →+* M, g.comp (algebraMap A B) = h := by
  have : (RingHom.ker h).IsPrime := RingHom.ker_isPrime h
  obtain ⟨⟨P, _, _⟩⟩ := (RingHom.ker h).nonempty_primesOver (S := B)
  let _ : Algebra (A ⧸ RingHom.ker h) M := h.kerLift.toAlgebra
  have : FaithfulSMul (A ⧸ RingHom.ker h) M :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 h.kerLift_injective
  let g : B ⧸ P →ₐ[A ⧸ RingHom.ker h] M := IsAlgClosed.lift
  exact ⟨(g : B ⧸ P →+* M).comp (Ideal.Quotient.mk P),
    RingHom.ext fun a => g.commutes (Ideal.Quotient.mk _ a)⟩

section

variable {k M Λ : Type*} [Field k] [Field M] [Algebra k M] [AddCommGroup Λ]

/-- Points at which the invariants over a subfield have the same values are conjugate. -/
theorem exists_movePoint_eq_of_lift [CharZero k] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W]
    {c d : Multiplicative Λ →* Mˣ} (h : ∀ f ∈ torusInvariants k W,
      AddMonoidAlgebra.lift k M Λ ((Units.coeHom M).comp c) f =
        AddMonoidAlgebra.lift k M Λ ((Units.coeHom M).comp d) f) :
    ∃ w ∈ W, movePoint w c = d := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  let := Fintype.ofFinite W
  have h1 (x : Λ) : ∑ w : W, (c (ofAdd (w.1 x)) : M) = ∑ w : W, (d (ofAdd (w.1 x)) : M) := by
    have h2 := h _ (torusAverage_mem W (single x 1))
    simpa [torusAverage] using h2
  have h2 (f : AddMonoidAlgebra M Λ) :
      torusValue c (torusAverage W f) = torusValue d (torusAverage W f) := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | single x a => simp [torusAverage, torusValue_single, ← Finset.mul_sum, h1]
  refine exists_movePoint_eq fun f hf h0 => ?_
  rw [← h0, ← torusAverage_of_mem W hf, h2]

/-- The value of the pullback of a function by a power map at a point over an extension. -/
private theorem lift_torusPower (c : Multiplicative Λ →* Mˣ) (l : ℕ) (f : AddMonoidAlgebra k Λ) :
    AddMonoidAlgebra.lift k M Λ ((Units.coeHom M).comp c) (torusPower k Λ l f) =
      AddMonoidAlgebra.lift k M Λ ((Units.coeHom M).comp (c ^ l)) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single x a => simp [torusPower_single]

/-- The value of a function at the image of a point under a homomorphism of fields. -/
private theorem lift_map {L : Type*} [Field L] [Algebra k L] (φ : L →ₐ[k] M)
    (c : Multiplicative Λ →* Lˣ) (f : AddMonoidAlgebra k Λ) :
    AddMonoidAlgebra.lift k M Λ ((Units.coeHom M).comp ((Units.map (φ : L →* M)).comp c)) f =
      φ (AddMonoidAlgebra.lift k L Λ ((Units.coeHom L).comp c) f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single x a => simp

/-- A point is rational if each automorphism of the closure moves it by an element of order prime to
`l` and fixes its `l`-th power. -/
private theorem apply_eq_of_movePoint {l : ℕ} [NeZero l] {ζ : k} (hζ : IsPrimitiveRoot ζ l)
    {c : Multiplicative Λ →* Mˣ} (g : M →ₐ[k] M) (hg : ∀ x, g (c x ^ l : M) = c x ^ l)
    {w : Λ ≃ₗ[ℤ] Λ} {N : ℕ} (hN : N.Coprime l) (hw : w ^ N = 1)
    (hc : ∀ x, g (c x) = movePoint w c x) (x : Multiplicative Λ) : g (c x) = c x := by
  have h0 : (c x : M) ≠ 0 := (c x).ne_zero
  obtain ⟨ξ, hξ⟩ : ∃ ξ, g (c x) = ξ * c x := ⟨_, (div_mul_cancel₀ _ h0).symm⟩
  have h1 : ξ ^ l = 1 := by
    have h := hg x
    rwa [map_pow, hξ, mul_pow, mul_eq_right₀ (pow_ne_zero _ h0)] at h
  obtain ⟨i, -, rfl⟩ :=
    (hζ.map_of_injective (algebraMap k M).injective).eq_pow_of_pow_eq_one h1
  rw [← map_pow] at hξ h1
  have h2 (n : ℕ) : (g ^ n) (c x) = algebraMap k M (ζ ^ i) ^ n * c x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgHom.mul_apply, ih, map_mul, map_pow, AlgHom.commutes, hξ,
        pow_succ, mul_assoc]
  have h3 (n : ℕ) (y) : (g ^ n) (c y) = movePoint (w ^ n) c y := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, AlgHom.mul_apply, hc, pow_succ', movePoint_mul]
      exact ih _
  have h4 := (h2 N).symm.trans (h3 N x)
  rw [hw, movePoint_one, mul_eq_right₀ h0] at h4
  have h5 := pow_gcd_eq_one.2 ⟨h4, h1⟩
  rw [hN, pow_one] at h5
  rw [hξ, h5, one_mul]

end

/-- **Roots of a point of a torus.**  Let the elements of `W` that fix the point `τ` have orders
prime to `l`.  If the invariant functions have values in `F` whose pullbacks by the `l`-th power map
are the values at `τ`, then `τ` has an `l`-th root with values in `F`. -/
theorem exists_monoidHom_pow_eq {k L F Λ : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]
    [Field F] [Algebra k F] [Algebra L F] [IsScalarTower k L F] [AddCommGroup Λ]
    [Module.Finite ℤ Λ] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {l : ℕ} [NeZero l] {ζ : k}
    (hζ : IsPrimitiveRoot ζ l) {τ : Multiplicative Λ →* Lˣ}
    (hτ : ∀ w ∈ W, movePoint w τ = τ → ∃ N : ℕ, N.Coprime l ∧ w ^ N = 1)
    (h : torusInvariants k W →ₐ[k] F)
    (hh : ∀ f, h (powerInvariants W l f) = algebraMap L F
      (AddMonoidAlgebra.lift k L Λ ((Units.coeHom L).comp τ) f)) :
    ∃ c : Multiplicative Λ →* Fˣ, ∀ x, (c x : F) ^ l = algebraMap L F (τ x) := by
  let M := AlgebraicClosure F
  have := finite_torusInvariants (k := k) W
  obtain ⟨χ, hχ⟩ := exists_comp_algebraMap_eq (B := AddMonoidAlgebra k Λ)
    ((algebraMap F M).comp (h : torusInvariants k W →+* F))
  have h1 (f : torusInvariants k W) : χ f = algebraMap F M (h f) := RingHom.congr_fun hχ f
  let ψ : AddMonoidAlgebra k Λ →ₐ[k] M :=
    { χ with commutes' a := (h1 (algebraMap k _ a)).trans (by
        rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]) }
  let c₀ : Multiplicative Λ →* Mˣ := ((ψ : AddMonoidAlgebra k Λ →* M).comp
    (AddMonoidAlgebra.of k Λ)).toHomUnits
  have h2 : AddMonoidAlgebra.lift k M Λ ((Units.coeHom M).comp c₀) = ψ :=
    (AddMonoidAlgebra.lift k M Λ).apply_symm_apply ψ
  let φ : L →ₐ[k] M := (IsScalarTower.toAlgHom k F M).comp (IsScalarTower.toAlgHom k L F)
  obtain ⟨w, hw, h3⟩ := exists_movePoint_eq_of_lift (k := k) (W := W) (c := c₀ ^ l)
    (d := (Units.map (φ : L →* M)).comp τ) fun f hf => by
      rw [← lift_torusPower, h2, lift_map]
      exact (h1 (powerInvariants W l ⟨f, hf⟩)).trans (congrArg (algebraMap F M) (hh ⟨f, hf⟩))
  rw [movePoint_pow] at h3
  have h4 (x) : (movePoint w c₀ x : M) ^ l = φ (τ x) :=
    congrArg Units.val (DFunLike.congr_fun h3 x)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have h5 (x) : (movePoint w c₀ x : M) ∈ Set.range (algebraMap F M) := by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun g => ?_
    let γ : M →ₐ[k] M := (g : M →ₐ[F] M).restrictScalars k
    obtain ⟨v, hv, h6⟩ := exists_movePoint_eq_of_lift (k := k) (W := W) (c := c₀)
      (d := (Units.map (γ : M →* M)).comp c₀) fun f hf => by
        rw [lift_map, h2]
        exact ((h1 ⟨f, hf⟩).trans (g.commutes _).symm).trans (congrArg g (h1 ⟨f, hf⟩).symm)
    have h7 : movePoint (w * v * w⁻¹) (movePoint w c₀) =
        (Units.map (γ : M →* M)).comp (movePoint w c₀) := by
      rw [← movePoint_mul, inv_mul_cancel_right, movePoint_mul, h6]
      rfl
    have h8 (x) : (movePoint (w * v * w⁻¹) (movePoint w c₀) x : M) = γ (movePoint w c₀ x) :=
      congrArg Units.val (DFunLike.congr_fun h7 x)
    have h9 (x) : γ (φ (τ x)) = φ (τ x) := g.commutes _
    obtain ⟨N, hN, h10⟩ := hτ (w * v * w⁻¹) (W.mul_mem (W.mul_mem hw hv) (W.inv_mem hw)) <|
      MonoidHom.ext fun x => Units.ext <| φ.toRingHom.injective <| by
        refine (h4 _).symm.trans ((congrArg (· ^ l) (h8 x)).trans ?_)
        exact (map_pow γ _ l).symm.trans ((congrArg γ (h4 x)).trans (h9 x))
    exact apply_eq_of_movePoint hζ γ (fun x => by rw [h4, h9]) hN h10 (fun x => (h8 x).symm) x
  choose c hc using h5
  have h6 (x) : c x ≠ 0 := fun h => (movePoint w c₀ x).ne_zero (by rw [← hc, h, map_zero])
  refine ⟨{ toFun x := Units.mk0 (c x) (h6 x), map_one' := ?_, map_mul' x y := ?_ }, fun x => ?_⟩
  · exact Units.ext ((algebraMap F M).injective (by simp [hc]))
  · exact Units.ext ((algebraMap F M).injective (by simp [hc]))
  · exact (algebraMap F M).injective (by rw [map_pow]; exact (congrArg (· ^ l) (hc x)).trans (h4 x))

end StatementNotions.GenusOne
