/-
A block of a quantum group over the functions on the pairs of a point and an eigenvalue.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusBlocks
import Mathlib.RingTheory.IsTensorProduct

/-!
# A block over the germs of the torus

Lemmas only.  The central elements of an algebra `U` are functions on a quotient of a torus.  Near a
point of the torus, `U` becomes an algebra over the germs of the functions on the torus itself.  It
is an extension of a block of `U`.

## Main results

* `StatementNotions.GenusOne.exists_flagCentre`: the algebra of the central elements.
* `StatementNotions.GenusOne.exists_algHom_of_expandInvariants`: homomorphisms of a block.
* `StatementNotions.GenusOne.exists_flagAlgebra`: the extension of the block.
-/

open TensorProduct

universe u

namespace StatementNotions.GenusOne

/-- Central elements of `U` with values in `H` generate a commutative algebra with maps to both. -/
theorem exists_flagCentre {k Z U H : Type u} {X : Type*} [CommRing k] [CommRing Z] [Ring U]
    [CommRing H] [Algebra k Z] [Algebra k U] [Algebra Z U] [IsScalarTower k Z U] [Algebra k H]
    [Algebra Z H] [IsScalarTower k Z H] {h : X → U} (hh : ∀ f u, h f * u = u * h f) (g : X → H) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra Z A) (_ : IsScalarTower k Z A)
      (_ : Algebra A U) (_ : IsScalarTower k A U) (_ : IsScalarTower Z A U) (_ : Algebra A H)
      (_ : IsScalarTower k A H) (_ : IsScalarTower Z A H) (a : X → A),
      (∀ f, algebraMap A U (a f) = h f ∧ algebraMap A H (a f) = g f) ∧
        Algebra.adjoin Z (Set.range a) = ⊤ := by
  let C := Subalgebra.center Z U
  let x (f : X) : C × H := (⟨h f, Subalgebra.mem_center_iff.2 fun u => (hh f u).symm⟩, g f)
  let A := Algebra.adjoin Z (Set.range x)
  let u : A →+* U := (C.val.toRingHom.comp (RingHom.fst C H)).comp A.val.toRingHom
  let v : A →+* H := (RingHom.snd C H).comp A.val.toRingHom
  let _ : Algebra A U := u.toAlgebra' fun a y => (Subalgebra.mem_center_iff.1 a.1.1.2 y).symm
  let _ : Algebra A H := v.toAlgebra
  let _ : Algebra k A := ((algebraMap Z A).comp (algebraMap k Z)).toAlgebra
  have : IsScalarTower k Z A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Z A U := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Z A H := .of_algebraMap_eq fun _ => rfl
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    .of_algebraMap_eq fun r => ?_, inferInstance, inferInstance, .of_algebraMap_eq fun r => ?_,
    inferInstance, fun f => ⟨x f, Algebra.subset_adjoin ⟨f, rfl⟩⟩, fun f => ⟨rfl, rfl⟩, ?_⟩
  · rw [IsScalarTower.algebraMap_apply k Z U]
    rfl
  · rw [IsScalarTower.algebraMap_apply k Z H]
    rfl
  · refine (congrArg (Algebra.adjoin Z) (Set.ext fun a => ⟨?_, ?_⟩)).trans
      (Algebra.adjoin_adjoin_coe_preimage (R := Z) (s := Set.range x))
    · rintro ⟨f, rfl⟩
      exact ⟨f, rfl⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, Subtype.ext hf⟩

/-- **The relations of an extended quotient**: let `B` be a quotient of `R ⊗[Z] U`, and let `A` be
generated over `Z` by elements `a f` that become elements `b f` of `B`.  Then `H ⊗[A] U` is the
quotient of `H ⊗[R] B` in which the `b f` are the elements `a f` of `H`. -/
theorem mem_span_of_lift_eq_zero {Z R U A H B X : Type*} [CommRing Z] [CommRing R] [Ring U]
    [CommRing A] [CommRing H] [Ring B] [Algebra Z R] [Algebra Z U] [Algebra Z A] [Algebra A U]
    [IsScalarTower Z A U] [Algebra A H] [Algebra R H] [Algebra Z H] [IsScalarTower Z A H]
    [IsScalarTower Z R H] [Algebra R B] {p : R ⊗[Z] U →ₐ[R] B} (hp : Function.Surjective p)
    {a : X → A} (ha : Algebra.adjoin Z (Set.range a) = ⊤) {b : X → B} (hb : ∀ f y, b f * y = y * b f)
    (hab : ∀ f, p (1 ⊗ₜ algebraMap A U (a f)) = b f) {φ : B →ₐ[R] H ⊗[A] U}
    (hφ : ∀ r u, φ (p (r ⊗ₜ u)) = algebraMap R H r ⊗ₜ u) {x : H ⊗[R] B}
    (hx : Algebra.TensorProduct.lift (Algebra.ofId H (H ⊗[A] U)) φ
      (fun h _ => Algebra.commute_algebraMap_left h _) x = 0) :
    x ∈ Ideal.span (Set.range fun f => 1 ⊗ₜ[R] b f - algebraMap A H (a f) ⊗ₜ 1) := by
  let J : Ideal (H ⊗[R] B) :=
    Ideal.span (Set.range fun f => 1 ⊗ₜ[R] b f - algebraMap A H (a f) ⊗ₜ 1)
  let q : H ⊗[R] B →ₗ[H] (H ⊗[R] B) ⧸ J := J.mkQ.restrictScalars H
  have hJ (f : X) (y : B) : q (1 ⊗ₜ (b f * y)) = algebraMap A H (a f) • q (1 ⊗ₜ y) := by
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    refine (Submodule.Quotient.eq J).2 ?_
    have h1 := J.mul_mem_left (1 ⊗ₜ y) (Ideal.subset_span ⟨f, rfl⟩)
    rwa [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      one_mul, mul_one, ← hb] at h1
  have hR (r : R) (y : B) : q (1 ⊗ₜ (r • y)) = algebraMap R H r • q (1 ⊗ₜ y) := by
    rw [← TensorProduct.smul_tmul, ← map_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
      smul_eq_mul, mul_one]
  have hA (a' : A) (u : U) : q (1 ⊗ₜ p (1 ⊗ₜ (a' • u))) = a' • q (1 ⊗ₜ p (1 ⊗ₜ u)) := by
    have ha' : a' ∈ Algebra.adjoin Z (Set.range a) := ha ▸ Algebra.mem_top
    induction ha' using Algebra.adjoin_induction generalizing u with
    | mem a' h =>
      obtain ⟨f, rfl⟩ := h
      have h : (1 : R) ⊗ₜ[Z] (a f • u) = 1 ⊗ₜ algebraMap A U (a f) * 1 ⊗ₜ u := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.smul_def]
      rw [h, map_mul, hab, hJ, algebraMap_smul]
    | algebraMap z =>
      rw [algebraMap_smul, TensorProduct.tmul_smul, ← algebraMap_smul R z (1 ⊗ₜ u : R ⊗[Z] U),
        map_smul, hR, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply Z A H,
        algebraMap_smul]
    | add a₁ a₂ _ _ h₁ h₂ =>
      rw [add_smul, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add, h₁, h₂,
        add_smul]
    | mul a₁ a₂ _ _ h₁ h₂ => rw [mul_smul, h₁, h₂, mul_smul]
  let g : U →ₗ[A] (H ⊗[R] B) ⧸ J :=
    { toFun u := q (1 ⊗ₜ p (1 ⊗ₜ u))
      map_add' u v := by rw [TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add]
      map_smul' := hA }
  let F : H ⊗[A] U →ₗ[H] (H ⊗[R] B) ⧸ J := (TensorProduct.isBaseChange A U H).lift g
  have hF (h u) : F (h ⊗ₜ u) = h • g u := by
    have h1 := map_smul F h (1 ⊗ₜ u)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h1
    exact h1.trans (congrArg _ ((TensorProduct.isBaseChange A U H).lift_eq g u))
  have key (x : H ⊗[R] B) : F (Algebra.TensorProduct.lift (Algebra.ofId H (H ⊗[A] U)) φ
      (fun h _ => Algebra.commute_algebraMap_left h _) x) = q x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul h y =>
      obtain ⟨y, rfl⟩ := hp y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | add x y hx hy => rw [map_add, TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy]
      | tmul r u =>
        have h1 : Algebra.TensorProduct.lift (Algebra.ofId H (H ⊗[A] U)) φ
            (fun h _ => Algebra.commute_algebraMap_left h _) (h ⊗ₜ p (r ⊗ₜ u)) =
              (h * algebraMap R H r) ⊗ₜ u := by
          refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
          rw [hφ]
          exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [one_mul]; rfl)
        have h2 : r ⊗ₜ[Z] u = r • 1 ⊗ₜ u := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have h3 (y : B) : q (h ⊗ₜ y) = h • q (1 ⊗ₜ y) := by
          rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, hF, h3, h2, map_smul, hR, mul_smul]
        rfl
  exact (Submodule.Quotient.mk_eq_zero J).1 ((key x).symm.trans (by rw [hx, map_zero]))

variable {k Λ : Type u} [Field k] [CharZero k] [IsAlgClosed k] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {s : Multiplicative Λ →* kˣ} {l m : ℕ}
  (hl : l ≠ 0) (hm : m ≠ 0) {κ : Type*} [DecidableEq κ] {c : κ → Multiplicative Λ →* kˣ}
  (hc : ∀ i, c i ^ l = s) (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
  (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)

include hl hm hinj hsurj

/-- **Homomorphisms of a block**: a homomorphism of an algebra under which the invariant functions
take their values at the point `c b` is one of the block of `c b`. -/
theorem exists_algHom_of_expandInvariants {R F B H D : Type*} [CommRing R] [Ring F] [Algebra R F]
    {γ : (∀ i, stableGerms W (c i)) →+* Subring.center F} {b : κ} [Ring B] [Algebra R B]
    [Algebra (stableGerms W (c b)) B] {p : F →ₐ[R] B} (hp : Function.Surjective p)
    (hpγ : ∀ a, p a = 0 ↔ (γ (Pi.single b 1) : F) * a = 0)
    (hγ : ∀ z, p (γ z) = algebraMap (stableGerms W (c b)) B (z b)) [CommRing H]
    [Algebra (torusGerm k Λ) H] [Ring D] [Algebra R D] [Algebra H D] {φ : F →ₐ[R] D}
    (hφ : Submodule.span H (Set.range φ) = ⊤)
    (hs : ∀ y, φ (γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) =
      algebraMap H D (algebraMap (torusGerm k Λ) H y))
    (hh : ∀ f, φ (γ fun i => expandInvariants W (c i) m f) =
      algebraMap H D (algebraMap (torusGerm k Λ) H (expandInvariants W (c b) m f))) :
    ∃ φ' : B →ₐ[R] D, (∀ x, φ' (p x) = φ x) ∧ ∀ z : stableGerms W (c b),
      φ' (algebraMap _ B z) = algebraMap H D (algebraMap (torusGerm k Λ) H z) := by
  have hcen (x : Subring.center F) : φ x ∈ Subring.center D := by
    refine Subring.mem_center_iff.2 fun y => ?_
    have hy : y ∈ Submodule.span H (Set.range φ) := hφ ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | zero => rw [zero_mul, mul_zero]
    | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
    | mem y hy =>
      obtain ⟨y, rfl⟩ := hy
      rw [← map_mul, Subring.mem_center_iff.1 x.2, map_mul]
    | smul a y _ hy => rw [smul_mul_assoc, hy, mul_smul_comm]
  have key (z) : φ (γ z) = algebraMap H D (algebraMap (torusGerm k Λ) H (z b)) := by
    let γ₁ : (∀ i, stableGerms W (c i)) →+* Subring.center D :=
      ((φ : F →+* D).comp ((Subring.center _).subtype.comp γ)).codRestrict _ fun z => hcen (γ z)
    let e : torusGerm k Λ →+* Subring.center D :=
      ((algebraMap H D).comp (algebraMap (torusGerm k Λ) H)).codRestrict _
        fun z => Subring.mem_center_iff.2 fun y => (Algebra.commutes _ y).symm
    let γ₂ : (∀ i, stableGerms W (c i)) →+* Subring.center D :=
      (e.comp (stableGerms W (c b)).val.toRingHom).comp (Pi.evalRingHom _ b)
    have h1 := existsUnique_ringHom_pi hl hm hc hinj hsurj (e.comp (stableGerms W s).val.toRingHom)
      (γ₂.comp (RingHom.pi fun i => (expandInvariants W (c i) m).toRingHom)) fun f => congrArg e <| by
        change torusGerm.expand s (l * m) f.1 = torusGerm.expand (c b) m (torusPower k Λ l f.1)
        rw [torusGerm.expand_torusPower, hc]
    exact congrArg Subtype.val (DFunLike.congr_fun (h1.unique (y₁ := γ₁) (y₂ := γ₂)
      ⟨fun y => Subtype.ext (hs y), fun f => Subtype.ext (hh f)⟩ ⟨fun y => rfl, fun f => rfl⟩) z)
  have hker : RingHom.ker (p : F →+* B) ≤ RingHom.ker (φ : F →+* D) := fun x hx => by
    have h1 := congrArg φ ((hpγ x).1 hx)
    rw [map_mul, key, Pi.single_eq_same, OneMemClass.coe_one, map_one, map_one, map_zero,
      one_mul] at h1
    exact h1
  let φ' : B →+* D := (p : F →+* B).liftOfSurjective hp ⟨φ, hker⟩
  have h1 (x) : φ' (p x) = φ x := (p : F →+* B).liftOfSurjective_comp_apply hp ⟨_, hker⟩ x
  refine ⟨⟨φ', fun r => ?_⟩, h1, fun z => ?_⟩
  · exact (congrArg φ' (p.commutes r)).symm.trans ((h1 _).trans (φ.commutes r))
  · have h2 := key (Pi.single b z)
    rwa [← h1, hγ, Pi.single_eq_same] at h2

/-- **A block over the germs of the torus.**  Let `B` be the block of `c b`.  The quotient of
`H ⊗ B` in which the germs on the block are the functions in `H` is `H ⊗ U` over a ring `A` of
central elements of `U`. -/
theorem exists_flagAlgebra
    -- the algebra over its centre
    {Z R U : Type u} [CommRing Z] [CommRing R] [Ring U] [Algebra k Z] [Algebra k U] [Algebra Z U]
    [IsScalarTower k Z U] [Algebra Z R] {h : torusInvariants k W → U}
    (hh : ∀ f u, h f * u = u * h f)
    {γ : (∀ i, stableGerms W (c i)) →+* Subring.center (R ⊗[Z] U)} {t : stableGerms W s →+* R}
    (hγt : ∀ y, (γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y : R ⊗[Z] U) =
      t y ⊗ₜ 1)
    (hγh : ∀ f, (γ fun i => expandInvariants W (c i) m f : R ⊗[Z] U) = 1 ⊗ₜ h f)
    -- the block
    {b : κ} {B : Type*} [Ring B] [Algebra R B] [Algebra (stableGerms W (c b)) B]
    {p : R ⊗[Z] U →ₐ[R] B} (hp : Function.Surjective p)
    (hpγ : ∀ a, p a = 0 ↔ (γ (Pi.single b 1) : R ⊗[Z] U) * a = 0)
    (hγ : ∀ z, p (γ z) = algebraMap (stableGerms W (c b)) B (z b))
    -- the functions on the pairs
    {H : Type u} [CommRing H] [Algebra k H] [Algebra R H] [Algebra Z H] [IsScalarTower k Z H]
    [IsScalarTower Z R H] [Algebra (torusGerm k Λ) H]
    (ht : ∀ y, algebraMap R H (t y) = algebraMap (torusGerm k Λ) H y) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra Z A) (_ : IsScalarTower k Z A)
      (_ : Algebra A U) (_ : IsScalarTower k A U) (_ : IsScalarTower Z A U) (_ : Algebra A H)
      (_ : IsScalarTower k A H) (_ : IsScalarTower Z A H) (a : torusInvariants k W → A)
      (φ : B →ₐ[R] H ⊗[A] U),
      (∀ f, algebraMap A U (a f) = h f ∧
        algebraMap A H (a f) = algebraMap (torusGerm k Λ) H (expandInvariants W (c b) m f)) ∧
      Algebra.adjoin Z (Set.range a) = ⊤ ∧ (∀ r u, φ (p (r ⊗ₜ u)) = algebraMap R H r ⊗ₜ u) ∧
      (∀ z : stableGerms W (c b), φ (algebraMap _ B z) = algebraMap (torusGerm k Λ) H z ⊗ₜ 1) ∧
      ∀ x : H ⊗[R] B, Algebra.TensorProduct.lift (Algebra.ofId H (H ⊗[A] U)) φ
        (fun h _ => Algebra.commute_algebraMap_left h _) x = 0 →
          x ∈ Ideal.span (Set.range fun z : stableGerms W (c b) =>
            1 ⊗ₜ[R] algebraMap _ B z - algebraMap (torusGerm k Λ) H z ⊗ₜ 1) := by
  obtain ⟨A, _, _, _, _, _, _, _, _, _, _, a, ha, ha'⟩ := exists_flagCentre (k := k) (Z := Z)
    (H := H) hh fun f => algebraMap (torusGerm k Λ) H (expandInvariants W (c b) m f)
  let φ₀ : R ⊗[Z] U →ₐ[R] H ⊗[A] U := Algebra.TensorProduct.lift (Algebra.ofId R (H ⊗[A] U))
    ((Algebra.TensorProduct.includeRight : U →ₐ[A] H ⊗[A] U).restrictScalars Z)
    fun r _ => Algebra.commute_algebraMap_left r _
  have hφ₀ (r u) : φ₀ (r ⊗ₜ u) = algebraMap R H r ⊗ₜ u :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
      ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul]))
  obtain ⟨φ, h1, h2⟩ := exists_algHom_of_expandInvariants hl hm hc hinj hsurj hp hpγ hγ (H := H)
    (φ := φ₀) (top_unique fun x _ => by
      induction x using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
      | tmul a u =>
        have h1 : a ⊗ₜ[A] u = a • φ₀ (1 ⊗ₜ u) := by
          rw [hφ₀, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        exact h1 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (fun y => by rw [hγt, hφ₀, ht]; rfl) fun f => by
      rw [hγh, hφ₀, map_one, ← (ha f).1, ← mul_one (algebraMap A U (a f)), ← Algebra.smul_def,
        ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, (ha f).2]
      rfl
  have h3 (r u) : φ (p (r ⊗ₜ u)) = algebraMap R H r ⊗ₜ u := (h1 _).trans (hφ₀ r u)
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a, φ, ha, ha', h3,
    h2, fun x hx => Ideal.span_mono ?_ (mem_span_of_lift_eq_zero hp ha'
      (b := fun f => algebraMap (stableGerms W (c b)) B (expandInvariants W (c b) m f))
      (fun f y => Algebra.commutes _ y) (fun f => by rw [(ha f).1, ← hγh, hγ]) h3 hx)⟩
  rintro _ ⟨f, rfl⟩
  exact ⟨expandInvariants W (c b) m f, congrArg (1 ⊗ₜ[R] _ - · ⊗ₜ 1) (ha f).2.symm⟩

end StatementNotions.GenusOne
