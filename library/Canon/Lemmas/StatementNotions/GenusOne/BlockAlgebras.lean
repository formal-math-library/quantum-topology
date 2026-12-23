import Canon.Lemmas.Hopf.EtaleDimension
import Canon.Lemmas.StatementNotions.GenusOne.CentralBlocks
import Canon.Lemmas.StatementNotions.GenusOne.TorusBlocks
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# The blocks of an extended Hopf algebra

Let `U` be a Hopf algebra over `k` with a ring `Z` of central elements, and let the functions `f` on
a torus that a finite group `W` fixes map to central elements `h f` of `U`, such that the pullback
of `f` by the `l`-th power maps to `Z`.  An étale algebra `R` over `Z` to which the germs at a point
`s` map splits `R ⊗ U` into blocks, one for each orbit of points with the `l`-th power `s`.  They
inherit the finiteness, the symmetric form and the homological dimensions of `U`.

## Main results

* `StatementNotions.GenusOne.exists_blockCentre`: the rings of central elements of the blocks.
* `StatementNotions.GenusOne.exists_blocks`: the blocks and their properties.
-/

noncomputable section

open TensorProduct Multiplicative

universe u

namespace StatementNotions.GenusOne

section Pushout

variable {k B B' C Z R U : Type u} {ι : Type*} [CommRing k] [CommRing B] [CommRing B'] [CommRing C]
  [CommRing Z] [CommRing R] [Ring U] [Algebra B B'] [Algebra B C] [Algebra B Z] [Algebra B R]
  [Algebra C R] [Algebra Z R] [IsScalarTower B C R] [IsScalarTower B Z R] [Algebra B U]
  [Algebra Z U] [IsScalarTower B Z U] [Algebra k Z] [Algebra k R] [IsScalarTower k Z R]
  [Algebra k U] [IsScalarTower k Z U] [Finite ι] {C' : ι → Type u} [∀ i, CommRing (C' i)]
  [∀ i, Algebra C (C' i)]

/-- A product decomposition of a pushout `C ⊗[B] B'` decomposes the central elements that `R`, `Z`
and `B'` give in `R ⊗ U`. -/
private theorem exists_central_algebra (e : C ⊗[B] B' ≃ₐ[C] Π i, C' i) (h : B' →ₐ[B] U)
    (hh : ∀ b u, h b * u = u * h b) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra Z A) (_ : Algebra A U)
      (_ : IsScalarTower k A U) (_ : IsScalarTower Z A U) (R' : ι → Type u)
      (_ : ∀ i, CommRing (R' i)) (_ : ∀ i, Algebra k (R' i)) (_ : ∀ i, Algebra Z (R' i))
      (_ : ∀ i, Algebra A (R' i)) (_ : ∀ i, Algebra R (R' i)) (_ : ∀ i, IsScalarTower k A (R' i))
      (_ : ∀ i, IsScalarTower Z A (R' i)) (_ : ∀ i, IsScalarTower Z R (R' i))
      (_ : ∀ i, IsScalarTower k R (R' i))
      (Φ : R ⊗[Z] A ≃ₐ[R] Π i, R' i) (g : ∀ i, C' i →+* R' i),
      (∀ a i, Φ (1 ⊗ₜ a) i = algebraMap A (R' i) a) ∧
      (∀ i y, g i (algebraMap C (C' i) y) = algebraMap R (R' i) (algebraMap C R y)) ∧
      ∀ b, ∃ a : A, algebraMap A U a = h b ∧ ∀ i, algebraMap A (R' i) a = g i (e (1 ⊗ₜ b) i) := by
  classical
  have := Fintype.ofFinite ι
  let A := Z ⊗[B] B'
  let Φ : R ⊗[Z] A ≃ₐ[R] Π i, R ⊗[C] C' i :=
    (Algebra.TensorProduct.cancelBaseChange B Z R R B').trans
      ((Algebra.TensorProduct.cancelBaseChange B C R R B').symm.trans
        ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans
          (Algebra.TensorProduct.piRight C R R C')))
  let u : A →ₐ[Z] U := Algebra.TensorProduct.lift (Algebra.ofId Z U) h fun z b =>
    Algebra.commutes z (h b)
  have hu1 (z : Z) (b : B') : u (z ⊗ₜ b) = algebraMap Z U z * h b :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hu (a : A) (x : U) : u a * x = x * u a := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a a' h h' => rw [map_add, add_mul, mul_add, h, h']
    | tmul z b => rw [hu1, mul_assoc, hh, Algebra.left_comm]
  let f (i : ι) : A →ₐ[Z] R ⊗[C] C' i :=
    ((Pi.evalAlgHom R (fun i => R ⊗[C] C' i) i).comp Φ.toAlgHom).restrictScalars Z |>.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[Z] R ⊗[Z] A)
  let _ : Algebra A U := u.toRingHom.toAlgebra' hu
  let _ (i : ι) : Algebra A (R ⊗[C] C' i) := (f i).toRingHom.toAlgebra
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_,
    fun i => R ⊗[C] C' i, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, ?_, ?_, fun i => inferInstance, Φ,
    fun i => (Algebra.TensorProduct.includeRight : C' i →ₐ[C] R ⊗[C] C' i).toRingHom,
    ?_, ?_, ?_⟩
  · refine .of_algebraMap_eq fun r => ?_
    rw [IsScalarTower.algebraMap_apply k Z U]
    exact (u.commutes _).symm
  · exact .of_algebraMap_eq fun z => (u.commutes z).symm
  · refine fun i => .of_algebraMap_eq fun r => ?_
    rw [IsScalarTower.algebraMap_apply k Z (R ⊗[C] C' i)]
    exact ((f i).commutes _).symm
  · exact fun i => .of_algebraMap_eq fun z => ((f i).commutes z).symm
  · exact fun i => inferInstance
  · exact fun a i => rfl
  · intro i y
    exact (Algebra.TensorProduct.includeRight : C' i →ₐ[C] R ⊗[C] C' i).commutes y
  · refine fun b => ⟨1 ⊗ₜ b, ?_, fun i => ?_⟩
    · exact (hu1 1 b).trans (by rw [map_one, one_mul])
    · change ((1 : Z) • (1 : R)) ⊗ₜ[C] e (1 ⊗ₜ b) i = _
      rw [one_smul]
      rfl

end Pushout

section Torus

variable {k Λ : Type u} [Field k] [AddCommGroup Λ] (W : Subgroup (Λ ≃ₗ[ℤ] Λ))

/-- The invariant functions over the functions of the `l`-th powers. -/
private def RootInvariants (_ : ℕ) : Type u := torusInvariants k W

private instance (l : ℕ) : CommRing (RootInvariants (k := k) W l) :=
  inferInstanceAs (CommRing (torusInvariants k W))

private instance (l : ℕ) : Algebra (torusInvariants k W) (RootInvariants (k := k) W l) :=
  (powerInvariants (k := k) W l).toRingHom.toAlgebra

variable {W} [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Finite W] [CharZero k] [IsAlgClosed k]
  {s : Multiplicative Λ →* kˣ} {l m : ℕ} (hl : l ≠ 0) (hm : m ≠ 0) {ι : Type*}
  {c : ι → Multiplicative Λ →* kˣ} (hc : ∀ i, c i ^ l = s)
  (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
  (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)

include hl hm hinj hsurj in
private theorem exists_equiv_pi_stableGerms :
    letI : Algebra (torusInvariants k W) (stableGerms W s) :=
      (expandInvariants W s (l * m)).toRingHom.toAlgebra
    letI (i : ι) : Algebra (stableGerms W s) (stableGerms W (c i)) :=
      (Subalgebra.inclusion (stableGerms_le W (hc i))).toRingHom.toAlgebra
    ∃ e : stableGerms W s ⊗[torusInvariants k W] RootInvariants (k := k) W l ≃ₐ[stableGerms W s]
        Π i, stableGerms W (c i),
      ∀ (f : torusInvariants k W) i, e (1 ⊗ₜ f) i = expandInvariants W (c i) m f := by
  let _ : Algebra (torusInvariants k W) (stableGerms W s) :=
    (expandInvariants W s (l * m)).toRingHom.toAlgebra
  let _ (i : ι) : Algebra (stableGerms W s) (stableGerms W (c i)) :=
    (Subalgebra.inclusion (stableGerms_le W (hc i))).toRingHom.toAlgebra
  let P := Π i, stableGerms W (c i)
  let _ : Algebra (torusInvariants k W) P :=
    ((algebraMap (stableGerms W s) P).comp (algebraMap (torusInvariants k W) _)).toAlgebra
  have : IsScalarTower (torusInvariants k W) (stableGerms W s) P := .of_algebraMap_eq fun _ => rfl
  let g₀ : torusInvariants k W →+* P := RingHom.pi fun i => (expandInvariants W (c i) m).toRingHom
  let g : RootInvariants (k := k) W l →ₐ[torusInvariants k W] P :=
    { g₀ with
      commutes' := fun f => funext fun i => Subtype.ext <| by
        change torusGerm.expand (c i) m (torusPower k Λ l f) =
          torusGerm.expand s (l * m) (f : AddMonoidAlgebra k Λ)
        rw [torusGerm.expand_torusPower, hc] }
  let φ : stableGerms W s ⊗[torusInvariants k W] RootInvariants W l →ₐ[stableGerms W s] P :=
    Algebra.TensorProduct.lift (Algebra.ofId (stableGerms W s) P) g fun _ _ => .all _ _
  have hφ1 (y : stableGerms W s) : φ (y ⊗ₜ 1) = algebraMap _ P y := φ.commutes y
  have hφ2 (f : torusInvariants k W) : φ (1 ⊗ₜ f) = g f :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul])
  obtain ⟨γ, ⟨h1, h2⟩, -⟩ := existsUnique_ringHom_pi hl hm hc hinj hsurj
    (algebraMap (stableGerms W s) (stableGerms W s ⊗[torusInvariants k W] RootInvariants W l))
    (Algebra.TensorProduct.includeRight : RootInvariants (k := k) W l →ₐ[torusInvariants k W]
      stableGerms W s ⊗[torusInvariants k W] RootInvariants W l).toRingHom fun f =>
        ((Algebra.TensorProduct.includeRight : RootInvariants (k := k) W l →ₐ[torusInvariants k W]
          stableGerms W s ⊗[torusInvariants k W] RootInvariants W l).commutes f).symm
  have h3 := (existsUnique_ringHom_pi hl hm hc hinj hsurj (algebraMap (stableGerms W s) P)
    g₀ fun f => (g.commutes f).symm).unique (y₁ := (φ : _ →+* P).comp γ) (y₂ := .id P)
      ⟨fun y => (congrArg φ (h1 y)).trans (hφ1 y), fun f => (congrArg φ (h2 f)).trans (hφ2 f)⟩
      ⟨fun y => rfl, fun f => rfl⟩
  have h4 (x) : γ (φ x) = x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul y f =>
      refine (congrArg γ (Algebra.TensorProduct.lift_tmul _ _ _ _ _)).trans ?_
      refine (map_mul γ _ _).trans ((congrArg₂ (· * ·) (h1 y) (h2 f)).trans ?_)
      exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul]; rfl)
  exact ⟨AlgEquiv.ofBijective φ ⟨Function.LeftInverse.injective h4, fun x =>
    ⟨γ x, RingHom.congr_fun h3 x⟩⟩, fun f i => congrFun (hφ2 f) i⟩

variable {Z R U : Type u} [CommRing Z] [CommRing R] [Ring U] [Algebra k Z] [Algebra k R]
  [Algebra Z R] [IsScalarTower k Z R] [Algebra k U] [Algebra Z U] [IsScalarTower k Z U]
  {χ : torusInvariants k W →+* Z} {κ : stableGerms W s →+* R}
  (hκ : ∀ f, κ (expandInvariants W s (l * m) f) = algebraMap Z R (χ f))
  {h : torusInvariants k W →+* U} (hh : ∀ f u, h f * u = u * h f)
  (hχ : ∀ f, h (powerInvariants W l f) = algebraMap Z U (χ f))

include hl hm hc hinj hsurj hκ hh hχ in
/-- **Central elements of the blocks.** The elements of `Z` and the `h f` generate an algebra `A` of
central elements, and `R ⊗[Z] A` is the product of algebras over the rings of germs at the points
whose `l`-th power is `s`. -/
theorem exists_blockCentre :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra Z A) (_ : Algebra A U)
      (_ : IsScalarTower k A U) (_ : IsScalarTower Z A U) (R' : ι → Type u)
      (_ : ∀ i, CommRing (R' i)) (_ : ∀ i, Algebra k (R' i)) (_ : ∀ i, Algebra Z (R' i))
      (_ : ∀ i, Algebra A (R' i)) (_ : ∀ i, Algebra R (R' i)) (_ : ∀ i, IsScalarTower k A (R' i))
      (_ : ∀ i, IsScalarTower Z A (R' i)) (_ : ∀ i, IsScalarTower Z R (R' i))
      (_ : ∀ i, IsScalarTower k R (R' i))
      (Φ : R ⊗[Z] A ≃ₐ[R] Π i, R' i) (g : ∀ i, stableGerms W (c i) →+* R' i),
      (∀ a i, Φ (1 ⊗ₜ a) i = algebraMap A (R' i) a) ∧
      (∀ i y, g i (Subalgebra.inclusion (stableGerms_le W (hc i)) y) = algebraMap R (R' i) (κ y)) ∧
      ∀ f, ∃ a : A, algebraMap A U a = h f ∧
        ∀ i, algebraMap A (R' i) a = g i (expandInvariants W (c i) m f) := by
  let _ : Algebra (torusInvariants k W) (stableGerms W s) :=
    (expandInvariants W s (l * m)).toRingHom.toAlgebra
  let _ (i : ι) : Algebra (stableGerms W s) (stableGerms W (c i)) :=
    (Subalgebra.inclusion (stableGerms_le W (hc i))).toRingHom.toAlgebra
  let _ : Algebra (torusInvariants k W) Z := χ.toAlgebra
  let _ : Algebra (stableGerms W s) R := κ.toAlgebra
  let _ : Algebra (torusInvariants k W) R := ((algebraMap Z R).comp χ).toAlgebra
  let _ : Algebra (torusInvariants k W) U := ((algebraMap Z U).comp χ).toAlgebra' fun f u =>
    Algebra.commutes (χ f) u
  have : IsScalarTower (torusInvariants k W) Z R := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (torusInvariants k W) Z U := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (torusInvariants k W) (stableGerms W s) R :=
    .of_algebraMap_eq fun f => (hκ f).symm
  have : Finite ι := by
    have := (finite_setOf_pow_eq hl s).to_subtype
    exact Finite.of_injective (fun i => (⟨c i, hc i⟩ : {c | c ^ l = s})) fun i j h =>
      hinj i j 1 W.one_mem (congrArg Subtype.val h)
  let h' : RootInvariants (k := k) W l →ₐ[torusInvariants k W] U :=
    { (show torusInvariants k W →+* U from h) with commutes' := hχ }
  obtain ⟨e, he⟩ := exists_equiv_pi_stableGerms hl hm hc hinj hsurj
  obtain ⟨A, a1, a2, a3, a4, a5, a6, R', b1, b2, b3, b4, b5, b6, b7, b8, b9, Φ, g, h1, h2, h3⟩ :=
    exists_central_algebra (k := k) (Z := Z) (R := R) e h' hh
  refine ⟨A, a1, a2, a3, a4, a5, a6, R', b1, b2, b3, b4, b5, b6, b7, b8, b9, Φ, g, h1, h2,
    fun f => ?_⟩
  obtain ⟨a, ha, ha'⟩ := h3 f
  exact ⟨a, ha, fun i => (ha' i).trans (congrArg (g i) (he f i))⟩

end Torus

section Hopf

open CategoryTheory

attribute [local instance] TensorProduct.Algebra.module

variable {k Λ : Type u} [Field k] [AddCommGroup Λ] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [Finite W] [CharZero k] [IsAlgClosed k] {s : Multiplicative Λ →* kˣ} {l m : ℕ}
  {ι : Type*} [DecidableEq ι] {c : ι → Multiplicative Λ →* kˣ}

/-- **The blocks of an extended Hopf algebra** over a point of a torus. -/
theorem exists_blocks (hl : l ≠ 0) (hm : m ≠ 0) (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    {Z R U : Type u} [CommRing Z] [CommRing R] [Ring U] [Algebra k Z] [Algebra k R] [Algebra Z R]
    [IsScalarTower k Z R] [HopfAlgebra k U] [Algebra Z U] [IsScalarTower k Z U] [Module.Flat Z R]
    [Algebra.FormallyUnramified Z R] [Algebra.EssFiniteType Z R]
    {χ : torusInvariants k W →+* Z} {κ : stableGerms W s →+* R}
    (hκ : ∀ f, κ (expandInvariants W s (l * m) f) = algebraMap Z R (χ f))
    {h : torusInvariants k W →+* U} (hh : ∀ f u, h f * u = u * h f)
    (hχ : ∀ f, h (powerInvariants W l f) = algebraMap Z U (χ f))
    [Module.Finite R (R ⊗[Z] U)] [Module.Projective R (R ⊗[Z] U)] {α : R ⊗[Z] U →ₗ[R] R}
    (hα : ∀ a b, α (a * b) = α (b * a))
    (hα' : ∀ f : R ⊗[Z] U →ₗ[R] R, ∃! d, ∀ b, f b = α (b * d)) {n : ℕ}
    (hn : HasProjectiveDimensionLT (Bialgebra.counitAlgHom k U).augmentationModule (n + 1))
    (σ : U ≃+* Uᵐᵒᵖ) :
    ∃ (F : ι → Type u) (_ : ∀ i, Ring (F i)) (_ : ∀ i, Algebra k (F i)) (_ : ∀ i, Algebra R (F i))
      (_ : ∀ i, IsScalarTower k R (F i)) (_ : ∀ i, Algebra (stableGerms W (c i)) (F i))
      (p : ∀ i, R ⊗[Z] U →ₐ[R] F i)
      (γ : (∀ i, stableGerms W (c i)) →+* Subring.center (R ⊗[Z] U)),
      (∀ i, Function.Surjective (p i)) ∧
      (∀ i a, p i a = 0 ↔ (γ (Pi.single i 1) : R ⊗[Z] U) * a = 0) ∧
      (∀ i z, p i (γ z) = algebraMap (stableGerms W (c i)) (F i) (z i)) ∧
      (∀ y, (γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y : R ⊗[Z] U) =
        κ y ⊗ₜ 1) ∧
      (∀ f, (γ fun i => expandInvariants W (c i) m f : R ⊗[Z] U) = 1 ⊗ₜ h f) ∧
      ∀ i, Module.Finite R (F i) ∧ Module.Projective R (F i) ∧
        (∃ β : F i →ₗ[R] R, (∀ a b, β (a * b) = β (b * a)) ∧
          ∀ f : F i →ₗ[R] R, ∃! d, ∀ b, f b = β (b * d)) ∧
        (∀ M : ModuleCat.{u} (F i), HasProjectiveDimensionLT M (n + 1)) ∧
        HasProjectiveDimensionLT (ModuleCat.of (F i ⊗[k] (F i)ᵐᵒᵖ) (F i)) (n + 1) ∧
        ∀ M : ModuleCat.{u} (F i ⊗[k] (F i)ᵐᵒᵖ), HasProjectiveDimensionLT M (n + n + 1) := by
  obtain ⟨A, a1, a2, a3, a4, a5, a6, R', b1, b2, b3, b4, b5, b6, b7, b8, b9, Φ, g, h1, h2, h3⟩ :=
    exists_blockCentre hl hm hc hinj hsurj hκ hh hχ
  have : Finite ι := by
    have := (finite_setOf_pow_eq hl s).to_subtype
    exact Finite.of_injective (fun i => (⟨c i, hc i⟩ : {c | c ^ l = s})) fun i j h =>
      hinj i j 1 W.one_mem (congrArg Subtype.val h)
  let _ (i : ι) : Algebra (stableGerms W (c i)) (R' i ⊗[A] U) :=
    ((algebraMap (R' i) _).comp (g i)).toAlgebra' fun z x => Algebra.commutes (g i z) x
  let γ₀ : (∀ i, stableGerms W (c i)) →+* R ⊗[Z] U :=
    (scalarMap Z A R U : R ⊗[Z] A →+* R ⊗[Z] U).comp ((Φ.symm : _ →+* R ⊗[Z] A).comp
      (RingHom.pi fun i => (g i).comp (Pi.evalRingHom _ i)))
  let γ : (∀ i, stableGerms W (c i)) →+* Subring.center (R ⊗[Z] U) := γ₀.codRestrict _ fun z =>
    Subring.mem_center_iff.2 fun a => (scalarMap_mul_comm _ a).symm
  refine ⟨fun i => R' i ⊗[A] U, inferInstance, inferInstance, inferInstance, fun i => inferInstance,
    inferInstance, blockMap Z A R U R', γ, blockMap_surjective h1, fun i a => ?_, fun i z => ?_,
    fun y => ?_, fun f => ?_, fun i => ?_⟩
  · let δ : ∀ j, stableGerms W (c j) := Pi.single i 1
    have h4 : (fun j => g j (δ j)) = Pi.single i 1 := funext fun j =>
      (Pi.apply_single (fun j => g j) (fun j => map_zero _) i 1 j).trans (by rw [map_one])
    rw [blockMap_eq_zero_iff h1, blockUnit, ← h4]
    rfl
  · refine (blockMap_scalarMap h1 i _).trans ?_
    refine congrArg (· ⊗ₜ[A] (1 : U)) (congrFun (Φ.apply_symm_apply _) i)
  · refine (congrArg (fun x => scalarMap Z A R U (Φ.symm x)) (funext fun i => h2 i y)).trans ?_
    exact (congrArg _ (Φ.symm.commutes (κ y))).trans ((scalarMap Z A R U).commutes _)
  · obtain ⟨a, ha, ha'⟩ := h3 f
    change scalarMap Z A R U (Φ.symm fun i => g i (expandInvariants W (c i) m f)) = _
    rw [← funext ha', ← funext (h1 a), Φ.symm_apply_apply, ← ha]
    rfl
  · obtain ⟨h4, h5, h6⟩ := essentiallyUnramified_block h1 i
    refine ⟨finite_block h1 i, projective_block h1 i, exists_form_of_block (fun a => ?_) ?_
      (blockMap_surjective h1 i) (fun a => blockMap_eq_zero_iff h1 i a) hα hα',
      Hopf.hasProjectiveDimensionLT_etale hn, Hopf.hasProjectiveDimensionLT_etaleDiagonal hn,
      Hopf.hasProjectiveDimensionLT_etaleBimodule hn σ⟩
    · exact blockUnit_mul_comm Φ i a
    · rw [blockUnit_mul, if_pos rfl]

end Hopf

end StatementNotions.GenusOne
