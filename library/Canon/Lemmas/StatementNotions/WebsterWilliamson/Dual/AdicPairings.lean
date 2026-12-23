import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Pairings
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ProductEigenvalues
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Pairings of adic systems

Let `O` be a complete domain. Let `A` and `B` be projective systems of `O`-modules with an
endomorphism, and let their members have compatible pairings with values in `O / ℓ ^ n`. If `A` is
nearly adic, and the pairings identify the limit of `B` with the maps from `A` to the system of the
`O / ℓ ^ n`, then the limits of `A` and `B` are dual to each other over the fraction field of `O`.

## Main definitions

* `WebsterWilliamson.IsSystemPairing c b`: the pairings of the members.
* `WebsterWilliamson.systemPairing v b`: the pairing of the products of the members, over a field.

## Main results

* `WebsterWilliamson.IsSystemPairing.isDualPairing`: the pairing of the products is perfect on the
  limits.
-/

open CategoryTheory Limits Opposite TensorProduct StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

/-- A finite module over a domain has a dual basis, up to a factor. -/
theorem exists_dualBasis (O M : Type*) [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
    [Module.Finite O M] : ∃ (s : Finset M) (f : s → M →ₗ[O] O) (d : O), d ≠ 0 ∧
      ∀ m, d • m = ∑ i, f i m • i.1 := by
  obtain ⟨s, hs, hs'⟩ := exists_set_linearIndependent_of_isDomain O M
  have hM := Module.rank_lt_aleph0 O M
  lift s to Finset M using Cardinal.lt_aleph0_iff_finite.1 (hs.trans_lt hM)
  let N := Submodule.span O (Set.range ((↑) : s → M))
  let b : Module.Basis s O N := .span (v := ((↑) : s → M)) hs'
  have h : Module.rank O (M ⧸ N) = 0 := by
    have h₁ := rank_quotient_add_rank_of_isDomain N
    rw [rank_span (v := ((↑) : s → M)) hs', Subtype.range_coe, hs] at h₁
    exact Cardinal.eq_of_add_eq_add_right (h₁.trans (zero_add _).symm) hM
  obtain ⟨d, hd, hd'⟩ :=
    Submodule.annihilator_top_inter_nonZeroDivisors (Module.rank_eq_zero_iff_isTorsion.1 h)
  have hd₁ (m : M) : LinearMap.lsmul O M d m ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, LinearMap.lsmul_apply, Submodule.Quotient.mk_smul]
    exact Submodule.mem_annihilator.1 hd _ Submodule.mem_top
  refine ⟨s, fun i ↦ b.coord i ∘ₗ (LinearMap.lsmul O M d).codRestrict _ hd₁, d,
    nonZeroDivisors.ne_zero hd', fun m ↦ ?_⟩
  have h₁ := congrArg N.subtype (b.sum_repr ⟨_, hd₁ m⟩)
  rw [map_sum] at h₁
  refine h₁.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_smul]
  exact congrArg (_ • ·) (Module.Basis.coe_span_apply (v := ((↑) : s → M)) hs' i)

variable {O : Type} [CommRing O] {ℓ : ℕ}

variable (ℓ) in
/-- The element of a quotient that an element of the ring gives. -/
abbrev adicMk (n : ℕᵒᵖ) : O →ₗ[O] (adicQuotients ℓ O).obj n :=
  (Ideal.span {(ℓ : O)} ^ n.unop).mkQ

/-- The multiples of a power of `ℓ`. -/
theorem adicMk_eq_zero {n : ℕᵒᵖ} {r : O} : adicMk ℓ n r = 0 ↔ ∃ s, r = (ℓ : O) ^ n.unop * s := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact Iff.rfl

/-- A linear form on the limit of a nearly adic system gives a map of systems, up to a factor. -/
theorem exists_systemHom {N : ℕᵒᵖ ⥤ ModuleCat.{0} O} {c : ℕ}
    (hc : IsAdicUpTo (ℓ : O) c fun m ↦ (limit.π N (op m)).hom)
    (f : (limit N : ModuleCat O) →ₗ[O] O) :
    ∃ g : N ⟶ adicQuotients ℓ O, ∀ (n : ℕᵒᵖ) (x : N.obj n) (y : (limit N : ModuleCat O)),
      limit.π N n y = (ℓ : O) ^ c • x → g.app n x = adicMk ℓ n ((ℓ : O) ^ c * f y) := by
  choose y hy using fun (n : ℕᵒᵖ) (x : N.obj n) ↦ ((hc n.unop).1 x).2
  have key {n : ℕᵒᵖ} {y₁ y₂ : (limit N : ModuleCat O)} (h : limit.π N n y₁ = limit.π N n y₂) :
      adicMk ℓ n ((ℓ : O) ^ c * f y₁) = adicMk ℓ n ((ℓ : O) ^ c * f y₂) := by
    obtain ⟨z, hz⟩ := (hc n.unop).2 (y₁ - y₂) ((map_sub _ _ _).trans (sub_eq_zero.2 h))
    rw [← sub_eq_zero, ← map_sub, ← mul_sub, ← map_sub]
    refine adicMk_eq_zero.2 ⟨f z, ?_⟩
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, hz]
  let g (n : ℕᵒᵖ) : N.obj n →ₗ[O] (adicQuotients ℓ O).obj n :=
    { toFun x := adicMk ℓ n ((ℓ : O) ^ c * f (y n x))
      map_add' x₁ x₂ := by
        rw [← map_add, ← mul_add, ← map_add]
        refine key ((hy n _).trans ?_)
        rw [map_add]
        exact (smul_add _ _ _).trans (congrArg₂ (· + ·) (hy n x₁) (hy n x₂)).symm
      map_smul' r x := by
        rw [RingHom.id_apply, ← map_smul, smul_eq_mul, mul_left_comm, ← smul_eq_mul (a := r),
          ← map_smul]
        refine key ((hy n _).trans ?_)
        rw [map_smul]
        exact (smul_comm _ _ _).trans (congrArg (r • ·) (hy n x).symm) }
  have hg (n : ℕᵒᵖ) (x : N.obj n) (y' : (limit N : ModuleCat O))
      (h : limit.π N n y' = (ℓ : O) ^ c • x) : g n x = adicMk ℓ n ((ℓ : O) ^ c * f y') :=
    key ((hy n x).trans h.symm)
  refine ⟨{ app n := ModuleCat.ofHom (g n)
            naturality m n i := ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_) }, hg⟩
  refine (hg n (N.map i x) (y m x) ?_).trans rfl
  exact (congr($(limit.w N i) (y m x))).symm.trans ((congrArg (N.map i) (hy m x)).trans
    (map_smul (N.map i).hom _ _))

/-- An element of the limit of the quotients of a complete ring comes from the ring. -/
theorem exists_adicMk_eq [IsAdicComplete (Ideal.span {(ℓ : O)}) O]
    {x : ∀ n, (adicQuotients ℓ O).obj n}
    (hx : ∀ {m n : ℕᵒᵖ} (f : m ⟶ n), (adicQuotients ℓ O).map f (x m) = x n) :
    ∃ r : O, ∀ n, adicMk ℓ n r = x n := by
  choose r hr using fun n ↦ Submodule.mkQ_surjective _ (x n)
  have hI (n : ℕ) : (Ideal.span {(ℓ : O)} ^ n • ⊤ : Submodule O O) = Ideal.span {(ℓ : O)} ^ n :=
    Ideal.mul_top _
  obtain ⟨s, hs⟩ := IsPrecomplete.prec (I := Ideal.span {(ℓ : O)}) (M := O) inferInstance
    (f := fun m ↦ r (op m)) fun hmn ↦ SModEq.def.2 (by
      rw [hI]
      have h₁ := hx (homOfLE hmn).op
      rw [← hr, ← hr] at h₁
      exact h₁.symm)
  refine ⟨s, fun n ↦ (Eq.trans ?_ (hr n))⟩
  have h := SModEq.def.1 (hs n.unop)
  rw [hI] at h
  exact h.symm

variable {K : Type} [Field K] [Algebra O K]

/-- There is a linear form on the product of the quotients of the ring that extends the inclusion of
the ring. -/
theorem exists_productValue [IsHausdorff (Ideal.span {(ℓ : O)}) O] [Module.Flat O K] :
    ∃ v : (∀ n : ULift.{1} ℕ, (adicQuotients ℓ O).obj (op n.down)) →ₗ[O] K,
      ∀ r : O, v (fun _ ↦ adicMk ℓ _ r) = algebraMap O K r := by
  let i : O →ₗ[O] ∀ n : ULift.{1} ℕ, (adicQuotients ℓ O).obj (op n.down) :=
    LinearMap.pi fun n ↦ adicMk ℓ (op n.down)
  have hi : Function.Injective i := (injective_iff_map_eq_zero i).2 fun r hr ↦
    IsHausdorff.haus (I := Ideal.span {(ℓ : O)}) inferInstance r fun n ↦ SModEq.zero.2 (by
      rw [smul_eq_mul, Ideal.mul_top]
      exact (Submodule.Quotient.mk_eq_zero _).1 (congrFun hr ⟨n⟩))
  obtain ⟨ρ, hρ⟩ := (i.baseChange K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Module.Flat.lTensor_preserves_injective_linearMap i hi))
  refine ⟨((TensorProduct.rid O K).toLinearMap ∘ₗ ρ.restrictScalars O) ∘ₗ
    TensorProduct.mk O K _ 1, fun r ↦ ?_⟩
  have h := congr($hρ ((1 : K) ⊗ₜ r))
  refine (congrArg (TensorProduct.rid O K) h).trans ?_
  rw [LinearMap.id_apply, TensorProduct.rid_tmul, Algebra.smul_def, mul_one]

variable {A B : Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} O))}

/-- Pairings of the members of the systems `A` and `B` with values in the quotients of the ring are
compatible with the transition maps, the endomorphisms multiply them by `c`, and they identify the
limit of `B` with the maps from `A` to the system of the quotients. -/
structure IsSystemPairing (c : O) (b : ∀ n : ℕᵒᵖ, B.a.obj n →ₗ[O] A.a.obj n →ₗ[O]
    (adicQuotients ℓ O).obj n) : Prop where
  map_map {m n : ℕᵒᵖ} (f : m ⟶ n) (y : B.a.obj m) (x : A.a.obj m) :
    b n (B.a.map f y) (A.a.map f x) = (adicQuotients ℓ O).map f (b m y x)
  str_str (n : ℕᵒᵖ) (y : B.a.obj n) (x : A.a.obj n) :
    b n (B.str.app n y) (A.str.app n x) = c • b n y x
  eq_zero (y : (limit B.a : ModuleCat O)) (h : ∀ n x, b n (limit.π B.a n y) x = 0) : y = 0
  exists_eq (f : A.a ⟶ adicQuotients ℓ O) :
    ∃ y : (limit B.a : ModuleCat O), ∀ n x, b n (limit.π B.a n y) x = f.app n x

section

variable (v : (∀ n : ULift.{1} ℕ, (adicQuotients ℓ O).obj (op n.down)) →ₗ[O] K)
  (b : ∀ n : ℕᵒᵖ, B.a.obj n →ₗ[O] A.a.obj n →ₗ[O] (adicQuotients ℓ O).obj n)

/-- The pairing of the products of the members. -/
def productPairing : (∀ m : ULift.{1} ℕ, B.a.obj (op m.down)) →ₗ[O]
    (∀ m : ULift.{1} ℕ, A.a.obj (op m.down)) →ₗ[O] K :=
  LinearMap.mk₂ O (fun y x ↦ v fun m ↦ b _ (y m) (x m))
    (fun y y' x ↦ (congrArg v (funext fun m ↦ (b _).map_add₂ (y m) (y' m) (x m))).trans
      (map_add v _ _))
    (fun r y x ↦ (congrArg v (funext fun m ↦ (b _).map_smul₂ r (y m) (x m))).trans (map_smul v _ _))
    (fun y x x' ↦ (congrArg v (funext fun m ↦ map_add (b _ (y m)) (x m) (x' m))).trans
      (map_add v _ _))
    (fun r y x ↦ (congrArg v (funext fun m ↦ map_smul (b _ (y m)) r (x m))).trans (map_smul v _ _))

/-- The pairing of the products of the members, with coefficients in a field. -/
def systemPairing : K ⊗[O] (∀ m : ULift.{1} ℕ, B.a.obj (op m.down)) →ₗ[K]
    K ⊗[O] (∀ m : ULift.{1} ℕ, A.a.obj (op m.down)) →ₗ[K] K :=
  LinearMap.liftBaseChange K ((LinearMap.liftBaseChangeEquiv K).toLinearMap.restrictScalars O ∘ₗ
    productPairing v b)

variable {v b}

/-- The pairing of the products on elementary tensors. -/
theorem systemPairing_tmul (k k' : K) (y : ∀ m : ULift.{1} ℕ, B.a.obj (op m.down))
    (x : ∀ m : ULift.{1} ℕ, A.a.obj (op m.down)) : systemPairing v b (k ⊗ₜ[O] y) (k' ⊗ₜ[O] x) =
      k * (k' * v fun m ↦ b _ (y m) (x m)) :=
  rfl

end

section

variable (K A) in
/-- The elements of the limit, with coefficients in a field. -/
abbrev limitElement : K ⊗[O] (limit A.a : ModuleCat O) →ₗ[K]
    K ⊗[O] (∀ m : ULift.{1} ℕ, A.a.obj (op m.down)) :=
  (limitProduct A).baseChange K

/-- The transition maps fix the elements of the limit. -/
theorem productShift_limitProduct (x : (limit A.a : ModuleCat O)) :
    productShift A (limitProduct A x) = limitProduct A x :=
  sub_eq_zero.1 ((exact_limitProduct _).2 ⟨x, rfl⟩)

/-- The transition maps fix the elements of the limit, with coefficients in a field. -/
theorem extendRep_limitElement (x : K ⊗[O] (limit A.a : ModuleCat O)) :
    ((productRep O ⋙ extendRep O K _).obj A).ρ (1, .ofAdd 1) (limitElement K A x) =
      limitElement K A x := by
  refine (congrArg (fun f ↦ LinearMap.baseChange K f (limitElement K A x)) productRep_ρ.2).trans ?_
  refine (congr($(LinearMap.baseChange_comp (A := K) (f := limitProduct A)
    (g := productShift A)) x)).symm.trans ?_
  exact congrArg (fun f ↦ LinearMap.baseChange K f x) (LinearMap.ext productShift_limitProduct)

/-- The elements that the transition maps fix come from the limit. -/
theorem exists_limitElement_eq [Module.Flat O K] {x : (productRep O ⋙ extendRep O K _).obj A}
    (hx : ((productRep O ⋙ extendRep O K _).obj A).ρ (1, .ofAdd 1) x = x) :
    ∃ y, limitElement K A y = x := by
  replace hx : (productShift A).baseChange K x = x :=
    (congrArg (fun f ↦ LinearMap.baseChange K f x) productRep_ρ.2).symm.trans hx
  refine (Module.Flat.lTensor_exact K exact_limitProduct x).1 ?_
  rw [LinearMap.lTensor_sub]
  exact sub_eq_zero.2 (hx.trans congr($(LinearMap.lTensor_id K _) x).symm)

end

section

variable {v : (∀ n : ULift.{1} ℕ, (adicQuotients ℓ O).obj (op n.down)) →ₗ[O] K}
  {b : ∀ n : ℕᵒᵖ, B.a.obj n →ₗ[O] A.a.obj n →ₗ[O] (adicQuotients ℓ O).obj n} {c : O}

/-- Operators that are adjoint up to a factor. -/
theorem systemPairing_baseChange {f : Module.End O (∀ m : ULift.{1} ℕ, B.a.obj (op m.down))}
    {g g' : Module.End O (∀ m : ULift.{1} ℕ, A.a.obj (op m.down))}
    (h : ∀ y x m, b _ (f y m) (g x m) = c • b (op m.down) (y m) (g' x m)) (y x) :
    systemPairing v b (f.baseChange K y) (g.baseChange K x) =
      algebraMap O K c * systemPairing v b y (g'.baseChange K x) := by
  induction y with
  | zero => simp
  | add y y' hy hy' =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hy, hy', mul_add]
  | tmul k y =>
    induction x with
    | zero => simp
    | add x x' hx hx' => rw [map_add, map_add, map_add, map_add, hx, hx', mul_add]
    | tmul k' x =>
      refine (systemPairing_tmul k k' (f y) (g x)).trans (Eq.trans ?_
        (congrArg (algebraMap O K c * ·) (systemPairing_tmul k k' y (g' x)).symm))
      rw [show (fun m ↦ b (op m.down) (f y m) (g x m)) =
        c • fun m ↦ b (op m.down) (y m) (g' x m) from funext (h y x), map_smul, Algebra.smul_def]
      ring

variable (h : IsSystemPairing c b)

include h

/-- The pairing of two elements of the limits is an element of the ring. -/
theorem IsSystemPairing.exists_value [IsAdicComplete (Ideal.span {(ℓ : O)}) O]
    (y : (limit B.a : ModuleCat O)) (x : (limit A.a : ModuleCat O)) :
    ∃ r : O, ∀ n, adicMk ℓ n r = b n (limit.π B.a n y) (limit.π A.a n x) :=
  exists_adicMk_eq fun {_ n} f ↦ (h.map_map f _ _).symm.trans (congrArg₂ (fun y x ↦ b n y x)
    congr($(limit.w B.a f) y) congr($(limit.w A.a f) x))

/-- Dual families of elements of the limits. -/
theorem IsSystemPairing.exists_dualFamilies [IsDomain O] [IsAdicComplete (Ideal.span {(ℓ : O)}) O]
    (hℓ : (ℓ : O) ≠ 0) (hA : IsNearlyAdic (ℓ : O) A.a) :
    ∃ (s : Finset (limit A.a : ModuleCat O)) (Y : s → (limit B.a : ModuleCat O)) (d : O), d ≠ 0 ∧
      (∀ (x : (limit A.a : ModuleCat O)) (r : s → O),
        (∀ i n, adicMk ℓ n (r i) = b n (limit.π B.a n (Y i)) (limit.π A.a n x)) →
          d • x = ∑ i, r i • i.1) ∧
      ∀ (y : (limit B.a : ModuleCat O)) (r : s → O),
        (∀ i n, adicMk ℓ n (r i) = b n (limit.π B.a n y) (limit.π A.a n i.1)) →
          d • y = ∑ i, r i • Y i := by
  have := hA.finite_limit
  obtain ⟨c, hc⟩ := hA.exists_isAdicUpTo
  obtain ⟨s, f, d, hd, hf⟩ := exists_dualBasis O (limit A.a : ModuleCat O)
  choose g hg using fun i ↦ exists_systemHom hc (f i)
  choose Y hY using fun i ↦ h.exists_eq (g i)
  refine ⟨s, Y, (ℓ : O) ^ c * ((ℓ : O) ^ c * d), by simp [hd, hℓ], fun x r hr ↦ ?_,
    fun y r hr ↦ ?_⟩
  · have h₁ (i : s) : r i = (ℓ : O) ^ c * ((ℓ : O) ^ c * f i x) := by
      refine sub_eq_zero.1 (IsHausdorff.haus (I := Ideal.span {(ℓ : O)}) inferInstance _ fun n ↦
        SModEq.zero.2 ?_)
      rw [smul_eq_mul, Ideal.mul_top]
      refine (Submodule.Quotient.mk_eq_zero _).1 ?_
      refine (map_sub (adicMk ℓ (op n)) _ _).trans (sub_eq_zero.2 ((hr i (op n)).trans
        ((hY i _ _).trans ((hg i _ _ ((ℓ : O) ^ c • x) (map_smul _ _ _)).trans ?_))))
      rw [map_smul, smul_eq_mul]
    rw [mul_smul, mul_smul, hf, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h₁, mul_smul, mul_smul]
  · refine sub_eq_zero.1 (h.eq_zero _ fun n x ↦ ?_)
    obtain ⟨x', hx'⟩ := ((hc n.unop).1 x).2
    let p : (limit B.a : ModuleCat O) →ₗ[O] A.a.obj n →ₗ[O] (adicQuotients ℓ O).obj n :=
      b n ∘ₗ (limit.π B.a n).hom
    let q : (limit A.a : ModuleCat O) →ₗ[O] (adicQuotients ℓ O).obj n :=
      p y ∘ₗ (limit.π A.a n).hom
    have h₁ : d • (ℓ : O) ^ c • p y x = ∑ i, f i x' • adicMk ℓ n (r i) := by
      rw [← map_smul]
      refine (congrArg (fun x ↦ d • p y x) hx').symm.trans ((map_smul q d x').symm.trans ?_)
      rw [hf, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul q _ _).trans (congrArg _ (hr i n).symm)
    have h₂ (i : s) : p (Y i) x = (ℓ : O) ^ c • adicMk ℓ n (f i x') :=
      (hY i n x).trans ((hg i n x x' hx').trans (map_smul (adicMk ℓ n) _ _))
    change p _ x = 0
    rw [map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      mul_smul, mul_comm, mul_smul, h₁, Finset.smul_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, h₂, ← map_smul, ← map_smul, ← map_smul, ← map_smul]
    simp only [smul_eq_mul]
    congr 1
    ring

/-- The pairing of the products is perfect on the elements of the limits. -/
theorem IsSystemPairing.isDualPairing [IsDomain O] [IsAdicComplete (Ideal.span {(ℓ : O)}) O]
    [FaithfulSMul O K] [Module.Flat O K] (hℓ : (ℓ : O) ≠ 0) (hA : IsNearlyAdic (ℓ : O) A.a)
    (hv : ∀ r : O, v (fun _ ↦ adicMk ℓ _ r) = algebraMap O K r) :
    IsDualPairing (algebraMap O K c) (Y := (productRep O ⋙ extendRep O K _).obj B)
      (X := (productRep O ⋙ extendRep O K _).obj A) (systemPairing v b) := by
  obtain ⟨s, Y, d, hd, h₁, h₂⟩ := h.exists_dualFamilies hℓ hA
  have hd' : algebraMap O K d ≠ 0 := by simpa using hd
  have hv' (y : (limit B.a : ModuleCat O)) (x : (limit A.a : ModuleCat O)) (r : O)
      (hr : ∀ n, adicMk ℓ n r = b n (limit.π B.a n y) (limit.π A.a n x)) :
      v (fun m ↦ b _ (limitProduct B y m) (limitProduct A x m)) = algebraMap O K r :=
    (congrArg v (funext fun m ↦ (hr (op m.down)).symm)).trans (hv r)
  refine ⟨?_, fun y x ↦ ?_, fun y hy h' ↦ ?_, fun x hx h' ↦ ?_⟩
  · have := hA.finite_limit
    exact .of_surjective ((limitElement K A).codRestrict (LinearMap.eqLocus
      (((productRep O ⋙ extendRep O K _).obj A).ρ (1, .ofAdd 1)) .id) extendRep_limitElement)
        fun x ↦ (exists_limitElement_eq x.2).imp fun _ h ↦ Subtype.ext h
  · have h₃ := systemPairing_baseChange (v := v) (b := b) (c := c) (f := productEnd B)
      (g := productEnd A) (g' := 1) (fun y x m ↦ h.str_str _ (y m) (x m)) y x
    refine Eq.trans ?_ (h₃.trans ?_)
    · exact congrArg₂ (fun f g ↦ systemPairing v b (LinearMap.baseChange K f y)
        (LinearMap.baseChange K g x)) productRep_ρ.1 productRep_ρ.1
    · exact congrArg (fun x ↦ algebraMap O K c * systemPairing v b y x)
        congr($(LinearMap.baseChange_id (R := O) (A := K)) x)
  · obtain ⟨w, rfl⟩ := exists_limitElement_eq hy
    have key (w : K ⊗[O] (limit B.a : ModuleCat O)) : algebraMap O K d • w = ∑ i, systemPairing v b
        (limitElement K B w) (limitElement K A (1 ⊗ₜ i.1)) • ((1 : K) ⊗ₜ Y i) := by
      induction w with
      | zero => simp
      | add w w' hw hw' => simp only [smul_add, map_add, LinearMap.add_apply, add_smul,
          Finset.sum_add_distrib, hw, hw']
      | tmul k y =>
        choose r hr using fun i : s ↦ h.exists_value y i.1
        have h₃ (i : s) : systemPairing v b (limitElement K B (k ⊗ₜ y))
            (limitElement K A (1 ⊗ₜ i.1)) = k * (1 * algebraMap O K (r i)) :=
          congrArg (fun a ↦ k * (1 * a)) (hv' y i.1 (r i) (hr i))
        rw [algebraMap_smul, ← TensorProduct.tmul_smul, h₂ y r hr, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h₃, one_mul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
    have hw : algebraMap O K d • w = 0 := (key w).trans (Finset.sum_eq_zero fun i _ ↦
      (congrArg (· • _) (h' _ (extendRep_limitElement _))).trans (zero_smul K _))
    exact (congrArg (limitElement K B) ((inv_smul_smul₀ hd' w).symm.trans
      ((congrArg _ hw).trans (smul_zero _)))).trans (map_zero _)
  · obtain ⟨w, rfl⟩ := exists_limitElement_eq hx
    have key (w : K ⊗[O] (limit A.a : ModuleCat O)) : algebraMap O K d • w = ∑ i, systemPairing v b
        (limitElement K B (1 ⊗ₜ Y i)) (limitElement K A w) • ((1 : K) ⊗ₜ i.1) := by
      induction w with
      | zero => simp
      | add w w' hw hw' => simp only [smul_add, map_add, add_smul, Finset.sum_add_distrib, hw, hw']
      | tmul k x =>
        choose r hr using fun i : s ↦ h.exists_value (Y i) x
        have h₃ (i : s) : systemPairing v b (limitElement K B (1 ⊗ₜ Y i))
            (limitElement K A (k ⊗ₜ x)) = 1 * (k * algebraMap O K (r i)) :=
          congrArg (fun a ↦ 1 * (k * a)) (hv' (Y i) x (r i) (hr i))
        rw [algebraMap_smul, ← TensorProduct.tmul_smul, h₁ x r hr, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h₃, one_mul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
    have hw : algebraMap O K d • w = 0 := (key w).trans (Finset.sum_eq_zero fun i _ ↦
      (congrArg (· • _) (h' _ (extendRep_limitElement _))).trans (zero_smul K _))
    exact (congrArg (limitElement K A) ((inv_smul_smul₀ hd' w).symm.trans
      ((congrArg _ hw).trans (smul_zero _)))).trans (map_zero _)

end

end WebsterWilliamson
