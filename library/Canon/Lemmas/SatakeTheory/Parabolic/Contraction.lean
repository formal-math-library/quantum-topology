import Canon.Lemmas.SatakeTheory.Parabolic.Attractor

/-!
# The contraction of an attractor onto the fixed points

On the attractor of a one-parameter group `l` of automorphisms the orbits extend to `t = 0`, so the
affine line acts on the attractor by endomorphisms of groups.  The parameter `0` is a retraction
onto the subgroup of fixed points: for a parabolic subgroup the projection onto its Levi subgroup.

## Main results

* `SatakeTheory.Parabolic.contractionHom`: the universal orbit over the affine line, on functions.
* `SatakeTheory.Parabolic.contract`: the action of the affine line, with `contract_mul`,
  `contract_one_left`, `contract_contract`.
* `SatakeTheory.Parabolic.leviHom`: the retraction, as a homomorphism of Hopf algebras from the
  functions on the fixed points to those on the attractor.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra WithConv
open scoped TensorProduct

namespace SatakeTheory.Parabolic

section BialgHom

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- An algebra map that is multiplicative on points is a map of bialgebras. -/
def bialgHomOfPoints (f : A →ₐ[k] B)
    (hf : ∀ (R : Type u) [CommRing R] [Algebra k R] (p q : Points k B R) (a : A),
      pointHom (p * q) (f a) = pointHom (Points.ofAlgHom k A ((pointHom p).comp f) *
        Points.ofAlgHom k A ((pointHom q).comp f)) a) : A →ₐc[k] B :=
  BialgHom.ofAlgHom f
    (by
      let e : Points k A k := Points.ofAlgHom k A ((pointHom (1 : Points k B k)).comp f)
      have he : ∀ a, pointHom e a = pointHom (1 : Points k B k) (f a) := fun a => rfl
      have h : e = 1 := by
        have hee : e * e = e := by
          refine Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))
          have := hf k 1 1 a
          rw [mul_one] at this
          exact this.symm
        simpa using hee
      refine AlgHom.ext fun a => ?_
      have h' := he a
      rw [h, pointHom_one, pointHom_one] at h'
      exact h'.symm)
    (by
      refine AlgHom.ext fun a => ?_
      have h := hf (B ⊗[k] B) (Points.ofAlgHom k B Algebra.TensorProduct.includeLeft)
        (Points.ofAlgHom k B Algebra.TensorProduct.includeRight) a
      rw [pointHom_mul, pointHom_mul] at h
      have h1 : ∀ z : B ⊗[k] B, Algebra.TensorProduct.lift
          (pointHom (Points.ofAlgHom k B (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B)))
          (pointHom (Points.ofAlgHom k B (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B)))
          (fun _ _ => Commute.all _ _) z = z := fun z =>
        DFunLike.congr_fun (Algebra.TensorProduct.lift_includeLeft_includeRight (R := k)) z
      rw [h1] at h
      change _ = Coalgebra.comul (f a)
      rw [h]
      change Algebra.TensorProduct.map f f (Coalgebra.comul a) = _
      induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
      | zero => simp
      | tmul b c =>
        change f b ⊗ₜ[k] f c = (f b ⊗ₜ[k] (1 : B)) * ((1 : B) ⊗ₜ[k] f c)
        simp
      | add x y hx hy => rw [map_add, map_add, hx, hy])

end BialgHom

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X) (l : X →+ ℤ)

/-- Linear maps on the functions that agree on the homogeneous ones are equal. -/
theorem linearMap_ext_grading {M : Type*} [AddCommGroup M] [Module k M] {f g : H →ₗ[k] M}
    (h : ∀ x, ∀ a ∈ T.grading x, f a = g a) : f = g := by
  refine LinearMap.ext fun a => ?_
  rw [← T.sum_coaction a, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => h x _ (T.coeff_coaction_mem a x)

/-- The polynomials inside the Laurent polynomials. -/
def polynomialEquiv (R : Type u) [CommRing R] [Algebra k R] :
    Polynomial R ≃ₐ[k] ((Polynomial.toLaurentAlg (R := R)).restrictScalars k).range :=
  AlgEquiv.ofInjective _ Polynomial.toLaurent_injective

/-- The universal orbit on the attractor, on functions of the group. -/
def universalOrbit : H →ₐ[k] Polynomial (H ⧸ attractorIdeal T l) :=
  (polynomialEquiv (k := k) (H ⧸ attractorIdeal T l)).symm.toAlgHom.comp
    (AlgHom.codRestrict (pointHom (orbit T l
      (subgroupPoints (attractorIdeal T l) (universalPoint k (H ⧸ attractorIdeal T l))))) _
      ((forall_attractorIdeal_iff T l _).1 fun _ ha =>
        subgroupPoints_vanish (attractorIdeal T l) _ ha))

/-- The universal orbit in the Laurent polynomials. -/
theorem toLaurent_universalOrbit (a : H) :
    Polynomial.toLaurent (universalOrbit T l a) = pointHom (orbit T l
      (subgroupPoints (attractorIdeal T l) (universalPoint k (H ⧸ attractorIdeal T l)))) a :=
  congrArg Subtype.val ((polynomialEquiv (k := k) (H ⧸ attractorIdeal T l)).apply_symm_apply _)

/-- The universal orbit on a homogeneous function of non-negative degree. -/
theorem universalOrbit_of_mem {x : X} {a : H} (ha : a ∈ T.grading x) (hx : 0 ≤ l x) :
    universalOrbit T l a = Polynomial.monomial (l x).toNat (Ideal.Quotient.mk _ a) := by
  refine Polynomial.toLaurent_injective ?_
  rw [toLaurent_universalOrbit, pointHom_orbit_of_mem T l _ ha, Polynomial.toLaurent_C_mul_T,
    Int.toNat_of_nonneg hx]
  rfl

/-- The universal orbit kills the ideal of the attractor. -/
theorem universalOrbit_eq_zero {a : H} (ha : a ∈ attractorIdeal T l) :
    universalOrbit T l a = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x, hx, ha'⟩ := ha
    refine Polynomial.toLaurent_injective ?_
    rw [toLaurent_universalOrbit, pointHom_orbit_of_mem T l _ ha', map_zero,
      show pointHom (subgroupPoints (attractorIdeal T l)
        (universalPoint k (H ⧸ attractorIdeal T l))) a = 0 from
        subgroupPoints_vanish _ _ (Ideal.subset_span ⟨x, hx, ha'⟩), map_zero, zero_mul]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]

/-- The universal orbit on the attractor: the action of the affine line, on functions. -/
def contractionHom : (H ⧸ attractorIdeal T l) →ₐ[k] Polynomial (H ⧸ attractorIdeal T l) :=
  Ideal.Quotient.liftₐ _ (universalOrbit T l) fun _ ha => universalOrbit_eq_zero T l ha

/-- The universal orbit on a homogeneous function of non-negative degree. -/
theorem contractionHom_of_mem {x : X} {a : H} (ha : a ∈ T.grading x) (hx : 0 ≤ l x) :
    contractionHom T l (Ideal.Quotient.mk _ a) =
      Polynomial.monomial (l x).toNat (Ideal.Quotient.mk _ a) :=
  universalOrbit_of_mem T l ha hx

section Points

variable {R : Type u} [CommRing R] [Algebra k R]

/-- A function of negative degree vanishes on the attractor. -/
theorem mk_eq_zero_of_neg {x : X} {a : H} (ha : a ∈ T.grading x) (hx : l x < 0) :
    Ideal.Quotient.mk (attractorIdeal T l) a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨x, hx, ha⟩)

/-- A point of the attractor is given by its values at homogeneous functions of non-negative
degree. -/
theorem attractorPoint_ext {g g' : Points k (H ⧸ attractorIdeal T l) R}
    (h : ∀ x, 0 ≤ l x → ∀ a ∈ T.grading x,
      pointHom g (Ideal.Quotient.mk _ a) = pointHom g' (Ideal.Quotient.mk _ a)) : g = g' := by
  refine Units.ext (WithConv.ext (AlgHom.ext fun b => ?_))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine LinearMap.congr_fun (linearMap_ext_grading T
    (f := (pointHom g).toLinearMap ∘ₗ (Ideal.Quotient.mkₐ k _).toLinearMap)
    (g := (pointHom g').toLinearMap ∘ₗ (Ideal.Quotient.mkₐ k _).toLinearMap) fun x a ha => ?_) a
  rcases lt_or_ge (l x) 0 with hx | hx
  · change pointHom g (Ideal.Quotient.mk _ a) = pointHom g' (Ideal.Quotient.mk _ a)
    rw [mk_eq_zero_of_neg T l ha hx, map_zero, map_zero]
  · exact h x hx a ha

/-- The action of the affine line on the attractor. -/
def contract (s : R) (g : Points k (H ⧸ attractorIdeal T l) R) :
    Points k (H ⧸ attractorIdeal T l) R :=
  Points.ofAlgHom k _ ((Polynomial.eval₂AlgHom (pointHom g) s fun _ => Commute.all _ _).comp
    (contractionHom T l))

/-- The parameter `s` multiplies a function of degree `n` by `s ^ n`. -/
theorem pointHom_contract_of_mem (s : R) (g : Points k (H ⧸ attractorIdeal T l) R) {x : X} {a : H}
    (ha : a ∈ T.grading x) (hx : 0 ≤ l x) :
    pointHom (contract T l s g) (Ideal.Quotient.mk _ a) =
      s ^ (l x).toNat * pointHom g (Ideal.Quotient.mk _ a) := by
  change Polynomial.eval₂ _ s (contractionHom T l (Ideal.Quotient.mk _ a)) = _
  rw [contractionHom_of_mem T l ha hx, Polynomial.eval₂_monomial, mul_comm]
  rfl

/-- The parameter `1` acts trivially. -/
theorem contract_one_left (g : Points k (H ⧸ attractorIdeal T l) R) : contract T l 1 g = g :=
  attractorPoint_ext T l fun x hx a ha => by
    rw [pointHom_contract_of_mem T l 1 g ha hx, one_pow, one_mul]

/-- The parameters act multiplicatively. -/
theorem contract_contract (s s' : R) (g : Points k (H ⧸ attractorIdeal T l) R) :
    contract T l s (contract T l s' g) = contract T l (s * s') g :=
  attractorPoint_ext T l fun x hx a ha => by
    rw [pointHom_contract_of_mem T l _ _ ha hx, pointHom_contract_of_mem T l _ _ ha hx,
      pointHom_contract_of_mem T l _ _ ha hx, mul_pow, mul_assoc]

/-- The action of the affine line is natural. -/
theorem pointsMap_contract {S : Type u} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (s : R)
    (g : Points k (H ⧸ attractorIdeal T l) R) :
    pointsMap k _ φ (contract T l s g) = contract T l (φ s) (pointsMap k _ φ g) :=
  attractorPoint_ext T l fun x hx a ha => by
    rw [pointHom_contract_of_mem T l _ _ ha hx]
    change φ (pointHom (contract T l s g) (Ideal.Quotient.mk _ a)) = _
    rw [pointHom_contract_of_mem T l _ _ ha hx, map_mul, map_pow]
    rfl

/-- The affine line acts by endomorphisms of groups. -/
theorem contract_mul (s : R) (g g' : Points k (H ⧸ attractorIdeal T l) R) :
    contract T l s (g * g') = contract T l s g * contract T l s g' := by
  classical
  refine attractorPoint_ext T l fun x hx a ha => ?_
  have hsub : ∀ (p q : Points k (H ⧸ attractorIdeal T l) R) (b : H),
      pointHom (p * q) (Ideal.Quotient.mk _ b) = Algebra.TensorProduct.lift
        (pointHom (subgroupPoints (attractorIdeal T l) p))
        (pointHom (subgroupPoints (attractorIdeal T l) q)) (fun _ _ => Commute.all _ _)
        (Coalgebra.comul (R := k) b) := fun p q b => by
    rw [← pointHom_mul, ← map_mul]
    rfl
  rw [pointHom_contract_of_mem T l _ _ ha hx, hsub, hsub]
  have hmem := T.comul_mem x ha
  generalize Coalgebra.comul (R := k) a = z at hmem
  induction hmem using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, w, hyw, b, hb, c, hc, rfl⟩ := hz
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    change _ * (pointHom g (Ideal.Quotient.mk _ b) * pointHom g' (Ideal.Quotient.mk _ c)) =
      pointHom (contract T l s g) (Ideal.Quotient.mk _ b) *
        pointHom (contract T l s g') (Ideal.Quotient.mk _ c)
    rcases lt_or_ge (l y) 0 with hy | hy
    · rw [mk_eq_zero_of_neg T l hb hy]
      simp
    rcases lt_or_ge (l w) 0 with hw | hw
    · rw [mk_eq_zero_of_neg T l hc hw]
      simp
    rw [pointHom_contract_of_mem T l _ _ hb hy, pointHom_contract_of_mem T l _ _ hc hw, ← hyw,
      map_add, Int.toNat_add hy hw, pow_add]
    ring
  | zero => simp
  | add z z' _ _ hz hz' => rw [map_add, map_add, mul_add, hz, hz']
  | smul c z _ hz => rw [map_smul, map_smul, mul_smul_comm, hz]

end Points

section Levi

/-- A homomorphism of affine groups with values in a closed subgroup, as one to the subgroup, on
functions. -/
def quotientHom {A : Type u} [CommRing A] [HopfAlgebra k A] {I : Ideal H} [I.IsHopfIdeal k]
    (φ : H →ₐc[k] A) (hφ : ∀ a ∈ I, φ a = 0) : (H ⧸ I) →ₐc[k] A :=
  BialgHom.ofAlgHom (Ideal.Quotient.liftₐ I (φ : H →ₐ[k] A) hφ)
    (Ideal.Quotient.algHom_ext k (AlgHom.ext fun a => CoalgHomClass.counit_comp_apply φ a))
    (Ideal.Quotient.algHom_ext k (AlgHom.ext fun a => by
      refine Eq.trans ?_ (CoalgHomClass.map_comp_comul_apply φ a)
      change Algebra.TensorProduct.map _ _ (TensorProduct.map _ _ (Coalgebra.comul a)) = _
      induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => rfl
      | add x y hx hy => simp only [map_add, hx, hy]))

/-- The inclusion of a closed subgroup into a larger one, on functions. -/
def inclusionHom {I J : Ideal H} [I.IsHopfIdeal k] [J.IsHopfIdeal k] (hIJ : I ≤ J) :
    (H ⧸ I) →ₐc[k] (H ⧸ J) :=
  quotientHom (Bialgebra.Quotient.mkBialgHom (R := k) J) fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hIJ ha)

/-- The inclusion on the class of a function. -/
theorem inclusionHom_mk {I J : Ideal H} [I.IsHopfIdeal k] [J.IsHopfIdeal k] (hIJ : I ≤ J) (a : H) :
    inclusionHom (k := k) hIJ (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J a :=
  rfl

/-- The value of the universal orbit at `t = 0`. -/
def limitHom : H →ₐ[k] H ⧸ attractorIdeal T l :=
  (Polynomial.aeval (R := H ⧸ attractorIdeal T l) 0).restrictScalars k |>.comp (universalOrbit T l)

/-- A function of degree zero keeps its value in the limit. -/
theorem limitHom_of_mem {x : X} {a : H} (ha : a ∈ T.grading x) (hx : l x = 0) :
    limitHom T l a = Ideal.Quotient.mk _ a := by
  change Polynomial.aeval _ (universalOrbit T l a) = _
  rw [universalOrbit_of_mem T l ha hx.ge, hx]
  simp

/-- A function of non-zero degree has the limit zero. -/
theorem limitHom_eq_zero {a : H} (ha : a ∈ fixedIdeal T l) : limitHom T l a = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x, hx, ha⟩ := ha
    change Polynomial.aeval _ (universalOrbit T l a) = _
    rcases lt_or_gt_of_ne hx with hx | hx
    · rw [universalOrbit_eq_zero T l (Ideal.subset_span ⟨x, hx, ha⟩), map_zero]
    · rw [universalOrbit_of_mem T l ha hx.le, Polynomial.aeval_monomial,
        zero_pow (by omega), mul_zero]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]

/-- The limit of the universal point, on the functions of the fixed subgroup. -/
def leviAlgHom : (H ⧸ fixedIdeal T l) →ₐ[k] (H ⧸ attractorIdeal T l) :=
  Ideal.Quotient.liftₐ _ (limitHom T l) fun _ ha => limitHom_eq_zero T l ha

/-- The retraction on points is the action of the parameter `0`. -/
theorem pointHom_leviAlgHom {R : Type u} [CommRing R] [Algebra k R]
    (g : Points k (H ⧸ attractorIdeal T l) R) (a : H) :
    pointHom g (leviAlgHom T l (Ideal.Quotient.mk _ a)) =
      pointHom (contract T l 0 g) (Ideal.Quotient.mk _ a) := by
  refine LinearMap.congr_fun (linearMap_ext_grading T
    (f := (pointHom g).toLinearMap ∘ₗ (limitHom T l).toLinearMap)
    (g := (pointHom (contract T l 0 g)).toLinearMap ∘ₗ (Ideal.Quotient.mkₐ k _).toLinearMap)
    fun x a ha => ?_) a
  change pointHom g (limitHom T l a) = pointHom (contract T l 0 g) (Ideal.Quotient.mk _ a)
  rcases lt_trichotomy (l x) 0 with hx | hx | hx
  · rw [limitHom_eq_zero T l (Ideal.subset_span ⟨x, hx.ne, ha⟩), mk_eq_zero_of_neg T l ha hx,
      map_zero, map_zero]
  · rw [limitHom_of_mem T l ha hx, pointHom_contract_of_mem T l _ _ ha hx.ge, hx]
    simp
  · rw [limitHom_eq_zero T l (Ideal.subset_span ⟨x, hx.ne', ha⟩),
      pointHom_contract_of_mem T l _ _ ha hx.le, zero_pow (by omega), zero_mul, map_zero]

/-- The retraction of the attractor onto the fixed points, on functions: for a parabolic subgroup
the projection onto its Levi subgroup. -/
def leviHom : (H ⧸ fixedIdeal T l) →ₐc[k] (H ⧸ attractorIdeal T l) :=
  bialgHomOfPoints (leviAlgHom T l) fun R _ _ p q b => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hsub : ∀ g : Points k (H ⧸ attractorIdeal T l) R,
        subgroupPoints (fixedIdeal T l) (Points.ofAlgHom k _ ((pointHom g).comp (leviAlgHom T l))) =
          subgroupPoints (attractorIdeal T l) (contract T l 0 g) := fun g =>
      Units.ext (WithConv.ext (AlgHom.ext fun c => pointHom_leviAlgHom T l g c))
    have h := hsub p
    have h' := hsub q
    rw [pointHom_leviAlgHom, contract_mul]
    have key := congrArg (pointHom · a) (congrArg₂ (· * ·) h h')
    simp only [← map_mul] at key
    exact key.symm

/-- The retraction on a homogeneous function of degree zero. -/
theorem leviHom_of_mem {x : X} {a : H} (ha : a ∈ T.grading x) (hx : l x = 0) :
    leviHom T l (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a :=
  limitHom_of_mem T l ha hx

/-- The retraction fixes the fixed points. -/
theorem inclusionHom_leviHom (b : H ⧸ fixedIdeal T l) :
    inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l) (leviHom T l b) = b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine LinearMap.congr_fun (linearMap_ext_grading T
    (f := (AlgHomClass.toAlgHom (R := k)
      (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l))).toLinearMap ∘ₗ
        (limitHom T l).toLinearMap)
    (g := (Ideal.Quotient.mkₐ k _).toLinearMap) fun x a ha => ?_) a
  change inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l) (limitHom T l a) =
    Ideal.Quotient.mk _ a
  by_cases hx : l x = 0
  · rw [limitHom_of_mem T l ha hx, inclusionHom_mk]
  · rw [limitHom_eq_zero T l (Ideal.subset_span ⟨x, hx, ha⟩), map_zero, eq_comm]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨x, hx, ha⟩)

end Levi

end SatakeTheory.Parabolic
