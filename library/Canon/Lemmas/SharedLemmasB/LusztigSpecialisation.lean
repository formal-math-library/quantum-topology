/-
The two constructions of the quantum group with divided powers at a parameter agree.
-/
import Canon.Lemmas.KLR.CategorificationHom
import Canon.Lemmas.QuantumGroup.SpecialisationToRestricted
import Canon.Lemmas.QuantumGroup.UhIntegral.FieldChange
import Canon.Lemmas.QuantumGroup.UqAtEquiv
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Core

/-!
# The quantum group with divided powers at a parameter

The quantum group with divided powers at a unit `ζ` of a field `k` has two constructions:
`QuantumGroup.LusztigAt` is the quotient by `v = ζ` of the form over `k[v, v⁻¹]` inside the quantum
group over `k(v)`, and `QuantumGroup.RestrictedUq` is the base change along `v ↦ ζ` of the form
over `ℤ[v, v⁻¹]` inside the quantum group over `ℚ(v)`.  In finite type and characteristic zero the
two are isomorphic: the form over the integers is free, with a basis that stays independent over
`k(v)`, so the form over `k[v, v⁻¹]` is its base change.

## Main results

* `SharedLemmasB.exists_algEquiv_restrictedUq`: the isomorphism, on the divided powers.
* `SharedLemmasB.LusztigSpecialisation.algHom_ext`: maps out of `QuantumGroup.LusztigAt` are
  determined by their values on the divided powers.
-/

open QuantumGroup TensorProduct

noncomputable section

universe u

namespace SharedLemmasB

namespace LusztigSpecialisation

variable (k : Type u) [Field k] {I : Type} (C : CartanDatum I)

/-- No `q_i` of the generic parameter equals its inverse. -/
theorem pow_d_sub_inv_ne_zero (i : I) : ((ratParam k ^ C.d i : (RatFunc k)ˣ) : RatFunc k) -
    (((ratParam k ^ C.d i)⁻¹ : (RatFunc k)ˣ) : RatFunc k) ≠ 0 := fun h => by
  have h1 : ratParam k ^ C.d i = (ratParam k ^ C.d i)⁻¹ := Units.ext (sub_eq_zero.1 h)
  refine Uq.pow_pow_ne_one_of_eq_X (ratParam k) rfl (C.d_pos i).ne' 2 two_ne_zero ?_
  rw [pow_two, ← mul_inv_cancel (ratParam k ^ C.d i), ← h1]

/-- The map from the generic quantum group over `ℚ(v)` to the one over `k(v)`. -/
theorem exists_toUvrat {φ : RatFunc ℚ →+* RatFunc k} (hφ : φ (genericParameter ℚ) = ratParam k) :
    ∃ h : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+* Uvrat k C.cartan C.d,
      (∀ c x, h (c • x) = φ c • h x) ∧
      ∀ i, h (Uq.E _ _ _ i) = UqAt.gen C.cartan C.d (ratParam k) (.E i) ∧
        h (Uq.F _ _ _ i) = UqAt.gen C.cartan C.d (ratParam k) (.F i) ∧
        h (Uq.K _ _ _ (Finsupp.single i 1)) = UqAt.gen C.cartan C.d (ratParam k) (.K i) ∧
        h (Uq.K _ _ _ (-Finsupp.single i 1)) = UqAt.gen C.cartan C.d (ratParam k) (.Kinv i) := by
  obtain ⟨g, hg⟩ := Uq.exists_algHom_to_uqAt C (ratParam k) (pow_d_sub_inv_ne_zero k C)
  have hq : Units.map (φ : RatFunc ℚ →* RatFunc k) (genericParameter ℚ) = ratParam k :=
    Units.ext hφ
  refine ⟨g.toRingHom.comp (Uq.fieldChange φ _ _ (RootDatum.rootLattice C) hq),
    fun c x => ?_, fun i => ?_⟩
  · refine (congrArg g (Uq.fieldChange_smul hq c x)).trans (map_smul g _ _)
  · obtain ⟨hE, hF, hK, hK'⟩ := hg i
    exact ⟨(congrArg g (Uq.fieldChange_E hq i)).trans hE,
      (congrArg g (Uq.fieldChange_F hq i)).trans hF,
      (congrArg g (Uq.fieldChange_K hq _)).trans hK,
      (congrArg g (Uq.fieldChange_K hq _)).trans hK'⟩

/-- A ring map to an algebra over `k` that agrees with `A → k` on the scalars extends to the base
change. -/
theorem exists_baseChangeLift {A k M L : Type*} [CommRing A] [CommRing k] [Algebra A k] [Ring M]
    [Algebra A M] [Semiring L] [Algebra k L] (g : M →+* L)
    (hg : ∀ a, g (algebraMap A M a) = algebraMap k L (algebraMap A k a)) :
    ∃ Ψ : k ⊗[A] M →ₐ[k] L, ∀ m, Ψ (1 ⊗ₜ m) = g m := by
  let _ : Algebra A L := ((algebraMap k L).comp (algebraMap A k)).toAlgebra' fun c x =>
    Algebra.commutes (algebraMap A k c) x
  have : IsScalarTower A k L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g' : M →ₐ[A] L := { g with commutes' := hg }
  exact ⟨Algebra.TensorProduct.lift (Algebra.ofId k L) g' fun c m => Algebra.commutes c (g' m),
    fun m => (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
      ((congrArg (· * g' m) (map_one _)).trans (one_mul _))⟩

variable {k C}

/-- The Laurent polynomials lie in the form with divided powers. -/
theorem algebraMap_mem {φ : RatFunc ℚ →+* RatFunc k} (hφ : φ (genericParameter ℚ) = ratParam k)
    {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ) :
    algebraMap (RatFunc k) (Uvrat k C.cartan C.d) (φ a) ∈
      QuantumGroup.lusztigForm k C.cartan C.d := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [hφ]
      exact Algebra.subset_adjoin (Or.inl (Or.inl rfl))
    · rw [Units.val_inv_eq_inv_val, map_inv₀, hφ]
      exact Algebra.subset_adjoin (Or.inl (Or.inr rfl))
  | algebraMap r =>
    rw [eq_intCast, map_intCast, map_intCast]
    exact intCast_mem _ r
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul]
    exact mul_mem hx hy

section Map

variable {φ : RatFunc ℚ →+* RatFunc k}
  {h : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+* Uvrat k C.cartan C.d}
  (hφ : φ (genericParameter ℚ) = ratParam k) (hs : ∀ c x, h (c • x) = φ c • h x)
include hφ hs

omit hφ in
/-- The scalars go to the scalars. -/
theorem map_algebraMap (a : laurentSubalgebra ℤ ℚ) :
    h (algebraMap (laurentSubalgebra ℤ ℚ) _ a) = algebraMap (RatFunc k) _ (φ a) := by
  rw [Algebra.algebraMap_eq_smul_one (φ a), ← map_one h, ← hs]
  exact congrArg h (Algebra.algebraMap_eq_smul_one a)

/-- The divided powers over the two fields. -/
theorem map_dividedPowerB (d n : ℕ)
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    h (dividedPowerB (genericParameter ℚ ^ d) x n) =
      (balancedFactorial (ratParam k ^ d) n)⁻¹ • h x ^ n := by
  have hq : Units.map (φ : RatFunc ℚ →* RatFunc k) (genericParameter ℚ ^ d) = ratParam k ^ d := by
    rw [map_pow]
    exact congrArg (· ^ d) (Units.ext hφ)
  rw [dividedPowerB, hs, map_pow, Ring.inverse_eq_inv', map_inv₀, map_qFactorial, hq]
  rfl

variable (hg : ∀ i, h (Uq.E _ _ _ i) = UqAt.gen C.cartan C.d (ratParam k) (.E i) ∧
  h (Uq.F _ _ _ i) = UqAt.gen C.cartan C.d (ratParam k) (.F i) ∧
  h (Uq.K _ _ _ (Finsupp.single i 1)) = UqAt.gen C.cartan C.d (ratParam k) (.K i) ∧
  h (Uq.K _ _ _ (-Finsupp.single i 1)) = UqAt.gen C.cartan C.d (ratParam k) (.Kinv i))
include hg

/-- The form over the Laurent polynomials with integer coefficients is carried to the form over
the field. -/
theorem map_mem_lusztigForm {m : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (hm : m ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    h m ∈ QuantumGroup.lusztigForm k C.cartan C.d := by
  have hgen (p : Gen I × ℕ) :
      Uvrat.dividedPower k C.cartan C.d p.1 p.2 ∈ QuantumGroup.lusztigForm k C.cartan C.d :=
    Algebra.subset_adjoin (Or.inr ⟨p, rfl⟩)
  induction hm using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩
    · rw [map_dividedPowerB hφ hs, (hg i).1]
      exact hgen (.E i, n)
    · rw [map_dividedPowerB hφ hs, (hg i).2.1]
      exact hgen (.F i, n)
    · suffices H : h (Uq.K _ _ _ μ) ∈ QuantumGroup.lusztigForm k C.cartan C.d ∧
          h (Uq.K _ _ _ (-μ)) ∈ QuantumGroup.lusztigForm k C.cartan C.d from H.1
      have hμ : μ ∈ AddSubgroup.closure (Set.range fun i => Finsupp.single i (1 : ℤ)) := by
        rw [addSubgroup_closure_range_single_one]
        trivial
      induction hμ using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        rw [(hg i).2.2.1, (hg i).2.2.2, ← pow_one (UqAt.gen _ _ _ (.K i)),
          ← pow_one (UqAt.gen _ _ _ (.Kinv i))]
        exact ⟨hgen (.K i, 1), hgen (.Kinv i, 1)⟩
      | zero =>
        rw [neg_zero, Uq.K_zero, map_one]
        exact ⟨one_mem _, one_mem _⟩
      | add x y _ _ hx hy =>
        rw [neg_add, ← Uq.K_mul_K, ← Uq.K_mul_K, map_mul, map_mul]
        exact ⟨mul_mem hx.1 hy.1, mul_mem hx.2 hy.2⟩
      | neg x _ hx => exact ⟨hx.2, by rw [neg_neg]; exact hx.1⟩
  | algebraMap r =>
    exact (congrArg (· ∈ QuantumGroup.lusztigForm k C.cartan C.d) (map_algebraMap hs r)).mpr
      (algebraMap_mem hφ r.2)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- The map from the base change of the form with integer coefficients. -/
theorem exists_ofRestricted (ζ : kˣ) :
    ∃ Ψ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] LusztigAt k C.cartan C.d ζ,
      ∀ (m : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
        (x : QuantumGroup.lusztigForm k C.cartan C.d), h m = x →
          Ψ (RestrictedUq.ofLusztigForm _ k ζ m) = RingQuot.mkAlgHom k _ x := by
  let mk : QuantumGroup.lusztigForm k C.cartan C.d →ₐ[k] LusztigAt k C.cartan C.d ζ :=
    RingQuot.mkAlgHom k _
  let j : laurentSubalgebra ℤ ℚ →+* QuantumGroup.lusztigForm k C.cartan C.d :=
    (((algebraMap (RatFunc k) (Uvrat k C.cartan C.d)).comp φ).comp
      (laurentSubalgebra ℤ ℚ).val.toRingHom).codRestrict (QuantumGroup.lusztigForm k C.cartan C.d)
        fun a => algebraMap_mem hφ a.2
  let g : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) →+*
      QuantumGroup.lusztigForm k C.cartan C.d :=
    (h.comp (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)).val.toRingHom).codRestrict
      (QuantumGroup.lusztigForm k C.cartan C.d) fun m => map_mem_lusztigForm hφ hs hg m.2
  have hj (a) : mk (j a) = algebraMap k _ (RestrictedUq.specializationHom k ζ a) := by
    refine DFunLike.congr_fun (ringHom_laurentSubalgebra_ext
      (φ := (mk : _ →+* LusztigAt k C.cartan C.d ζ).comp j)
      (ψ := (algebraMap k _).comp (RestrictedUq.specializationHom k ζ)) ?_) a
    refine (RingQuot.mkAlgHom_rel k (s := _)
      (x := j ⟨RatFunc.X, X_mem_laurentSubalgebra ℤ⟩) (y := algebraMap k _ (ζ : k)) ?_).trans ?_
    · exact ⟨congrArg (algebraMap (RatFunc k) _) hφ, rfl⟩
    · refine (AlgHom.commutes mk _).trans (congrArg (algebraMap k _) ?_)
      exact (adjoinUnitEval_unit _ transcendental_int_ratFunc_X ζ).symm
  let _ := specializationAlgebra k ζ
  obtain ⟨Ψ, hΨ⟩ := exists_baseChangeLift (k := k) (L := LusztigAt k C.cartan C.d ζ)
    ((mk : _ →+* LusztigAt k C.cartan C.d ζ).comp g) fun a => by
      refine Eq.trans (congrArg mk (Subtype.ext ?_)) (hj a)
      exact map_algebraMap hs a
  exact ⟨Ψ, fun m x hx => (hΨ m).trans (congrArg mk (Subtype.ext hx))⟩

end Map

/-- Powers and scalars in a base change. -/
theorem inv_algebraMap_smul_tmul_pow {k₀ L U : Type*} [Field k₀] [Field L] [Algebra k₀ L] [Ring U]
    [Algebra k₀ U] (c : k₀) (x : U) (n : ℕ) :
    (algebraMap k₀ L c)⁻¹ • ((1 : L) ⊗ₜ[k₀] x) ^ n = 1 ⊗ₜ (c⁻¹ • x ^ n) := by
  rw [Algebra.TensorProduct.tmul_pow, one_pow, TensorProduct.tmul_smul,
    ← algebraMap_smul L c⁻¹ ((1 : L) ⊗ₜ[k₀] (x ^ n)), map_inv₀]

/-- Let `M` be a lattice over `A` in a `k₀`-algebra `U` and `B` a `k`-subalgebra of an extension
`L` of `k₀`, with a map `ev : B → k`.  A `k`-algebra generated by a set that maps into `B ⊗ M`
inside `L ⊗ U` maps to `k ⊗ M`, by `c ⊗ m ↦ ev c ⊗ m`. -/
theorem exists_specialise {k A k₀ L U X : Type*} [Field k] [CommRing A] [Field k₀] [Field L]
    [Algebra k L] [Algebra A k₀] [Algebra k₀ L] [Algebra A L] [IsScalarTower A k₀ L]
    (B : Subalgebra k L) [Algebra A B] [IsScalarTower A B L] [Ring U] [Algebra k₀ U] [Algebra A U]
    [IsScalarTower A k₀ U] (M : Subalgebra A U) {ι : Type*} (b : Module.Basis ι A M)
    (hb : LinearIndependent k₀ fun i => (b i : U)) [Algebra A k] (ev : B →ₐ[k] k)
    (hev : ∀ a, ev (algebraMap A B a) = algebraMap A k a) [Ring X] [Algebra k X]
    (G : X →+* L ⊗[k₀] U) (hG : ∀ r, G (algebraMap k X r) = algebraMap k L r ⊗ₜ 1) {s : Set X}
    (hs : ∀ x ∈ s, ∃ (c : B) (m : M), G x = (c : L) ⊗ₜ (m : U)) :
    ∃ q : Algebra.adjoin k s →ₐ[k] k ⊗[A] M, ∀ (x : Algebra.adjoin k s) (c : B) (m : M),
      G x = (c : L) ⊗ₜ (m : U) → q x = ev c ⊗ₜ m := by
  obtain ⟨Θ, hΘ, hΘt⟩ := exists_injective_baseChange_subalgebra (B := B) (L := L) M b hb
  have hmem : ∀ x : Algebra.adjoin k s, ∃ y, Θ y = G x := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, m, h⟩ := hs x hx
      exact ⟨c ⊗ₜ m, (hΘt c m).trans h.symm⟩
    | algebraMap r => exact ⟨algebraMap k B r ⊗ₜ 1, (hΘt _ _).trans (hG r).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [map_add, hx, hy]; exact (map_add G x y).symm⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' * y', by rw [map_mul, hx, hy]; exact (map_mul G x y).symm⟩
  obtain ⟨pre, hpre⟩ := exists_ringHom_comp_eq hΘ (G.comp (Algebra.adjoin k s).val.toRingHom) hmem
  let ev' : B →ₐ[A] k := { (ev : B →+* k) with commutes' := hev }
  let p : B ⊗[A] M →+* k ⊗[A] M := (Algebra.TensorProduct.map ev' (AlgHom.id A M)).toRingHom
  have hq (x : Algebra.adjoin k s) (c : B) (m : M) (h : G x = (c : L) ⊗ₜ (m : U)) :
      p (pre x) = ev c ⊗ₜ m :=
    (congrArg p (hΘ ((DFunLike.congr_fun hpre x).trans (h.trans (hΘt c m).symm)))).trans
      (Algebra.TensorProduct.map_tmul ev' _ c m)
  exact ⟨{ p.comp pre with
    commutes' := fun r => (hq _ (algebraMap k B r) 1 (hG r)).trans
      (congrArg (· ⊗ₜ 1) (ev.commutes r)) }, hq⟩

variable (C) in
/-- The divided powers of the generators, in the form with integer coefficients. -/
def genPower : Gen I × ℕ → Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)
  | (.E i, n) => ⟨dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.E _ _ _ i) n,
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  | (.F i, n) => ⟨dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F _ _ _ i) n,
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  | (.K i, n) => ⟨Uq.K _ _ _ (n • Finsupp.single i 1), Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩
  | (.Kinv i, n) =>
    ⟨Uq.K _ _ _ (n • -Finsupp.single i 1), Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩

/-- The quantum group over `k(v)` maps to the extension of scalars of the one over `ℚ(v)`, by the
divided powers of the generators. -/
theorem exists_toTensor [Algebra (RatFunc ℚ) (RatFunc k)]
    (h₁ : algebraMap (RatFunc ℚ) (RatFunc k) (genericParameter ℚ) = ratParam k) :
    ∃ G : Uvrat k C.cartan C.d →ₐ[RatFunc k] RatFunc k ⊗[RatFunc ℚ]
        Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C),
      ∀ p : Gen I × ℕ, G (Uvrat.dividedPower k C.cartan C.d p.1 p.2) =
        1 ⊗ₜ (genPower C p : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) := by
  obtain ⟨g, gE, gF, gK⟩ := Uq.exists_toBaseChange (genericParameter ℚ) (ratParam k) h₁.symm
    (RootDatum.rootLattice C)
  obtain ⟨f, hf⟩ := Uq.exists_algHom_of_uqAt C (ratParam k) (pow_d_sub_inv_ne_zero k C)
  have hpow (d n : ℕ) (x : Uvrat k C.cartan C.d) (y) (h : g (f x) = 1 ⊗ₜ y) :
      g (f ((balancedFactorial (ratParam k ^ d) n)⁻¹ • x ^ n)) =
        1 ⊗ₜ dividedPowerB (genericParameter ℚ ^ d) y n := by
    have hq : Units.map (algebraMap (RatFunc ℚ) (RatFunc k) : RatFunc ℚ →* RatFunc k)
        (genericParameter ℚ ^ d) = ratParam k ^ d := by
      rw [map_pow]
      exact congrArg (· ^ d) (Units.ext h₁)
    have hc : algebraMap (RatFunc ℚ) (RatFunc k)
        (QuantumGroup.qFactorial (genericParameter ℚ ^ d) n) =
          balancedFactorial (ratParam k ^ d) n :=
      (map_qFactorial _ _ n).trans (congrArg (QuantumGroup.qFactorial · n) hq)
    rw [map_smul, map_smul, map_pow, map_pow, h, ← hc, inv_algebraMap_smul_tmul_pow,
      dividedPowerB, Ring.inverse_eq_inv']
  have hK (n : ℕ) (x : Uvrat k C.cartan C.d) (μ) (h : g (f x) = 1 ⊗ₜ Uq.K _ _ _ μ) :
      g (f (x ^ n)) = 1 ⊗ₜ Uq.K _ _ _ (n • μ) := by
    rw [map_pow, map_pow, h, Algebra.TensorProduct.tmul_pow, one_pow, Uq.K_nsmul]
  refine ⟨g.comp f, fun p => ?_⟩
  obtain ⟨i | i | i | i, n⟩ := p
  · exact hpow _ n _ _ ((congrArg g (hf i).1).trans (gE i))
  · exact hpow _ n _ _ ((congrArg g (hf i).2.1).trans (gF i))
  · exact hK n _ _ ((congrArg g (hf i).2.2.1).trans (gK _))
  · exact hK n _ _ ((congrArg g (hf i).2.2.2).trans (gK _))

/-- The map from the form over the field, by the divided powers of the generators. -/
theorem exists_toRestricted [CharZero k] [Fintype I] (hC : C.IsFiniteType) (ζ : kˣ) :
    ∃ Φ : LusztigAt k C.cartan C.d ζ →ₐ[k] RestrictedUq (RootDatum.rootLattice C) k ζ,
      ∀ p : Gen I × ℕ, Φ (LusztigAt.gen k C.cartan C.d ζ p.1 p.2) =
        RestrictedUq.ofLusztigForm _ k ζ (genPower C p) := by
  obtain ⟨φ, h₁, h₂⟩ := Uq.exists_ratFuncHom k
  obtain ⟨ψ, hψ, hψev⟩ := Uq.exists_laurentHom k ζ φ h₁ h₂
  let _ : Algebra (RatFunc ℚ) (RatFunc k) := φ.toAlgebra
  let _ : Algebra (laurentSubalgebra ℤ ℚ) (laurentSubalgebra k k) := ψ.toAlgebra
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) (laurentSubalgebra k k) (RatFunc k) :=
    IsScalarTower.of_algebraMap_eq fun a => (hψ a).symm
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
      (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :=
    Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  let _ := specializationAlgebra k ζ
  obtain ⟨ι, b, hb, hspan⟩ :=
      Uq.exists_linearIndependent_span_eq_lusztigForm hC (RootDatum.rootLattice C)
  let bA : Module.Basis ι (laurentSubalgebra ℤ ℚ)
      (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :=
    (Module.Basis.span (LinearIndependent.restrict_scalars' (laurentSubalgebra ℤ ℚ) hb)).map
      ((LinearEquiv.ofEq _ _ hspan.symm).trans (Subalgebra.toSubmoduleEquiv _))
  have hbA : (fun i => ((bA i : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
      Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))) = b :=
    funext fun i => by simp [bA, Module.Basis.span_apply]; rfl
  obtain ⟨G, hG⟩ := exists_toTensor (k := k) (C := C) h₁
  let v : laurentSubalgebra k k := ⟨RatFunc.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  obtain ⟨q, hq⟩ := exists_specialise (laurentSubalgebra k k)
    (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) bA (by rw [hbA]; exact hb)
    (Uq.deConciniKacSpecialization.evalAt k ζ) hψev
    (G : Uvrat k C.cartan C.d →+* _) (fun r => G.commutes (algebraMap k (RatFunc k) r))
    (s := {algebraMap _ _ (RatFunc.X : RatFunc k), algebraMap _ _ (RatFunc.X⁻¹ : RatFunc k)} ∪
      Set.range fun p : Gen I × ℕ => Uvrat.dividedPower k C.cartan C.d p.1 p.2) (by
    rintro x ((rfl | rfl) | ⟨p, rfl⟩)
    · exact ⟨v, 1, G.commutes _⟩
    · exact ⟨⟨RatFunc.X⁻¹, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩, 1, G.commutes _⟩
    · exact ⟨1, genPower C p, hG p⟩)
  refine ⟨RingQuot.liftAlgHom k ⟨q, fun x y ⟨hx, hy⟩ => ?_⟩, fun p => ?_⟩
  · refine (hq x v 1 ((congrArg G hx).trans (G.commutes _))).trans (Eq.trans ?_
      ((congrArg q (Subtype.ext hy)).trans (q.commutes (ζ : k))).symm)
    exact congrArg (· ⊗ₜ 1) (adjoinUnitEval_unit _ RatFunc.transcendental_X ζ)
  · refine (RingQuot.liftAlgHom_mkAlgHom_apply k q _ _).trans ?_
    exact (hq (lusztigGen k C.cartan C.d p.1 p.2) 1 (genPower C p) (hG p)).trans
      (congrArg (· ⊗ₜ _) (map_one _))

/-- Two algebra maps out of the quantum group with divided powers that agree on the generators
are equal. -/
theorem algHom_ext {D : Type*} [Semiring D] [Algebra k D] {ζ : kˣ}
    {f g : LusztigAt k C.cartan C.d ζ →ₐ[k] D}
    (h : ∀ p : Gen I × ℕ, f (LusztigAt.gen k C.cartan C.d ζ p.1 p.2) =
      g (LusztigAt.gen k C.cartan C.d ζ p.1 p.2)) : f = g := by
  refine RingQuot.ringQuot_ext' _ _ _ (AlgHom.ext_of_adjoin_eq_top
    Algebra.adjoin_adjoin_coe_preimage fun x hx => ?_)
  let mk : QuantumGroup.lusztigForm k C.cartan C.d →ₐ[k] LusztigAt k C.cartan C.d ζ :=
    RingQuot.mkAlgHom k _
  have hv : mk (lusztigParam k C.cartan C.d) = algebraMap k _ (ζ : k) :=
    (RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩).trans (AlgHom.commutes mk _)
  obtain ⟨x, hx'⟩ := x
  rcases (hx : x ∈ ({_, _} ∪ Set.range _ : Set (Uvrat k C.cartan C.d))) with (rfl | rfl) | ⟨p, rfl⟩
  · exact (congrArg f hv).trans ((f.commutes _).trans ((congrArg g hv).trans (g.commutes _)).symm)
  · have hw : mk ⟨_, hx'⟩ = algebraMap k _ (ζ : k)⁻¹ := by
      refine (left_inv_eq_right_inv (a := algebraMap k _ (ζ : k)) ?_ ?_).symm
      · rw [← map_mul, inv_mul_cancel₀ ζ.ne_zero, map_one]
      · rw [← hv, ← map_mul, ← map_one mk]
        refine congrArg mk (Subtype.ext ((map_mul (algebraMap (RatFunc k) _) _ _).symm.trans ?_))
        rw [mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
        rfl
    exact (congrArg f hw).trans ((f.commutes _).trans ((congrArg g hw).trans (g.commutes _)).symm)
  · exact h p

end LusztigSpecialisation

open LusztigSpecialisation

/-- **The two constructions of the quantum group with divided powers agree.**  For a Cartan datum
of finite type and a unit `ζ` of a field `k` of characteristic zero, the specialisation at `v = ζ`
of the form over `k[v, v⁻¹]` inside the quantum group over `k(v)` is the base change along `v ↦ ζ`
of the form over `ℤ[v, v⁻¹]` inside the quantum group over `ℚ(v)`.  The isomorphism is the identity
on the divided powers of the `E_i` and `F_i`, and sends `K_i ^ n` to `K_(n α_i)`. -/
theorem exists_algEquiv_restrictedUq {k : Type u} [Field k] [CharZero k] {I : Type} [Fintype I]
    {C : CartanDatum I} (hC : C.IsFiniteType) (ζ : kˣ) :
    ∃ e : LusztigAt k C.cartan C.d ζ ≃ₐ[k] RestrictedUq (RootDatum.rootLattice C) k ζ, ∀ i n,
      e (LusztigAt.gen k C.cartan C.d ζ (.E i) n) = RestrictedUq.E _ k ζ i n ∧
      e (LusztigAt.gen k C.cartan C.d ζ (.F i) n) = RestrictedUq.F _ k ζ i n ∧
      e (LusztigAt.gen k C.cartan C.d ζ (.K i) n) =
        RestrictedUq.K _ k ζ (n • Finsupp.single i 1) := by
  obtain ⟨φ, hφ, -⟩ := Uq.exists_ratFuncHom k
  obtain ⟨h, hs, hg⟩ := exists_toUvrat k C hφ
  obtain ⟨Ψ, hΨ⟩ := exists_ofRestricted hφ hs hg ζ
  obtain ⟨Φ, hΦ⟩ := exists_toRestricted hC ζ
  have hΨ' (p : Gen I × ℕ) : Ψ (RestrictedUq.ofLusztigForm _ k ζ (genPower C p)) =
      LusztigAt.gen k C.cartan C.d ζ p.1 p.2 := by
    refine hΨ _ (lusztigGen k C.cartan C.d p.1 p.2) ?_
    obtain ⟨i | i | i | i, n⟩ := p
    · exact (map_dividedPowerB hφ hs _ n _).trans (congrArg (_ • · ^ n) (hg i).1)
    · exact (map_dividedPowerB hφ hs _ n _).trans (congrArg (_ • · ^ n) (hg i).2.1)
    · exact (congrArg h (Uq.K_nsmul n _)).trans
        ((map_pow h _ n).trans (congrArg (· ^ n) (hg i).2.2.1))
    · exact (congrArg h (Uq.K_nsmul n _)).trans
        ((map_pow h _ n).trans (congrArg (· ^ n) (hg i).2.2.2))
  have h₁ : Φ.comp Ψ = AlgHom.id k _ := by
    refine RestrictedUq.algHom_ext _ _ _ (fun i n => ?_) (fun i n => ?_) fun μ => ?_
    · exact (congrArg Φ (hΨ' (.E i, n))).trans (hΦ (.E i, n))
    · exact (congrArg Φ (hΨ' (.F i, n))).trans (hΦ (.F i, n))
    · induction μ using Finsupp.induction_linear with
      | zero => rw [RestrictedUq.K_zero, map_one, map_one]
      | add μ ν hμ hν => rw [← RestrictedUq.K_mul_K, map_mul, map_mul, hμ, hν]
      | single i z =>
        obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
        · rw [← nsmul_one n, ← Finsupp.smul_single]
          exact (congrArg Φ (hΨ' (.K i, n))).trans (hΦ (.K i, n))
        · rw [← nsmul_one n, ← smul_neg, ← Finsupp.smul_single, Finsupp.single_neg]
          exact (congrArg Φ (hΨ' (.Kinv i, n))).trans (hΦ (.Kinv i, n))
  have h₂ : Ψ.comp Φ = AlgHom.id k _ :=
    algHom_ext fun p => (congrArg Ψ (hΦ p)).trans (hΨ' p)
  exact ⟨AlgEquiv.ofAlgHom Φ Ψ h₁ h₂, fun i n => ⟨hΦ (.E i, n), hΦ (.F i, n), hΦ (.K i, n)⟩⟩

end SharedLemmasB
