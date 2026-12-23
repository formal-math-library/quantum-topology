/-
Cohomology of a factorization without boundary variables: cocycles of the module itself.
-/
import Canon.MatrixFactorization.CohomologyFunctor
import Canon.MatrixFactorization.Restrict
import Canon.MatrixFactorization.Operations
import Canon.Lemmas.MatrixFactorization.Degree

/-!
# Factorizations regarded over the rational numbers

A graded factorization whose potential involves no variable is, regarded over the polynomial
ring without variables, a 2-periodic complex of graded rational vector spaces, and its cohomology
is that of the module with its differential: the classes of the homogeneous cocycles of the
module, modulo the coboundaries.

## Main definitions

* `MatrixFactorization.GradedFactorization.IsHomogeneous`: an element of the module of a graded
  factorization is homogeneous of a given parity and degree.
* `MatrixFactorization.GradedFactorization.closedClass`: the class of a homogeneous cocycle in
  the cohomology of the factorization regarded over the polynomial ring without variables.
-/

namespace MatrixFactorization

variable {ι κ : Type}

section reduce

variable [IsEmpty κ] {N N' : Type} [AddCommGroup N] [Module (MvPolynomial κ ℚ) N]
  [AddCommGroup N'] [Module (MvPolynomial κ ℚ) N'] {G G' : Type}

/-- The rational coordinates of an element of a free module over the polynomial ring without
variables: the constant terms of its coordinates. -/
noncomputable def rationalCoordinates (b : Module.Basis G (MvPolynomial κ ℚ) N) :
    N ≃+ (G →₀ ℚ) :=
  b.repr.toAddEquiv.trans
    (Finsupp.mapRange.addEquiv (MvPolynomial.isEmptyRingEquiv ℚ κ).toAddEquiv)

/-- The rational coordinates are the constant terms of the coordinates. -/
theorem rationalCoordinates_apply (b : Module.Basis G (MvPolynomial κ ℚ) N) (x : N) (g : G) :
    rationalCoordinates b x g = MvPolynomial.constantCoeff (b.repr x g) := by
  show MvPolynomial.isEmptyRingEquiv ℚ κ (b.repr x g) = _
  rw [MvPolynomial.isEmptyRingEquiv_eq_coeff_zero, MvPolynomial.constantCoeff_eq]

/-- The rational coordinates as the coordinates with the constant terms taken. -/
theorem rationalCoordinates_eq_mapRange (b : Module.Basis G (MvPolynomial κ ℚ) N) (x : N) :
    rationalCoordinates b x = (b.repr x).mapRange MvPolynomial.constantCoeff (map_zero _) :=
  Finsupp.ext fun g => by rw [rationalCoordinates_apply, Finsupp.mapRange_apply]

/-- The rational coordinates of a multiple of an element. -/
theorem rationalCoordinates_smul (b : Module.Basis G (MvPolynomial κ ℚ) N)
    (p : MvPolynomial κ ℚ) (x : N) :
    rationalCoordinates b (p • x) = MvPolynomial.constantCoeff p • rationalCoordinates b x := by
  refine Finsupp.ext fun g => ?_
  rw [rationalCoordinates_apply, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    rationalCoordinates_apply, smul_eq_mul, smul_eq_mul, map_mul]

/-- Over the polynomial ring without variables, the reduction of a linear map modulo the
variables is the map itself, in rational coordinates. -/
theorem reduce_rationalCoordinates (b : Module.Basis G (MvPolynomial κ ℚ) N)
    (c : Module.Basis G' (MvPolynomial κ ℚ) N') (h : N →ₗ[MvPolynomial κ ℚ] N') (x : N) :
    reduce b c h (rationalCoordinates b x) = rationalCoordinates c (h x) := by
  classical
  have key : ∀ v : G →₀ MvPolynomial κ ℚ,
      reduce b c h (rationalCoordinates b (b.repr.symm v))
        = rationalCoordinates c (h (b.repr.symm v)) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, hv, hv']
    | single g p =>
      have e : b.repr.symm (Finsupp.single g p) = p • b g := by
        rw [LinearEquiv.symm_apply_eq, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
          smul_eq_mul, mul_one]
      have e' : rationalCoordinates b (b g) = Finsupp.single g 1 := by
        refine Finsupp.ext fun g' => ?_
        rw [rationalCoordinates_apply, Module.Basis.repr_self, Finsupp.single_apply,
          Finsupp.single_apply]
        split_ifs <;> simp
      rw [e, rationalCoordinates_smul, h.map_smul, rationalCoordinates_smul, e',
        (reduce b c h).map_smul]
      congr 1
      rw [reduce, Finsupp.linearCombination_single, one_smul, rationalCoordinates_eq_mapRange]
  simpa using key (b.repr x)

end reduce

namespace GradedFactorization

variable {n : ℕ}

/-- The element `x` of the module of a graded factorization is homogeneous of parity `ε` and
degree `j`: its coordinates at the basis elements of the other parity vanish, and its coordinate
at a basis element of degree `k` is a homogeneous polynomial of degree `j - k`. -/
def IsHomogeneous {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ)
    (x : M.carrier) : Prop :=
  ∀ g, (M.parity g ≠ ε → M.basis.repr x g = 0) ∧ HasDegree (M.basis.repr x g) (j - M.deg g)

/-- Zero is homogeneous of every parity and degree. -/
theorem IsHomogeneous.zero {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w) (ε : ZMod 2)
    (j : ℤ) : M.IsHomogeneous ε j 0 := fun g => by
  simp [HasDegree.zero]

/-- A sum of homogeneous elements of the same parity and degree is homogeneous. -/
theorem IsHomogeneous.add {w : MvPolynomial ι ℚ} {M : GradedFactorization ι n w} {ε : ZMod 2}
    {j : ℤ} {x y : M.carrier} (hx : M.IsHomogeneous ε j x) (hy : M.IsHomogeneous ε j y) :
    M.IsHomogeneous ε j (x + y) := fun g => by
  refine ⟨fun hne => ?_, ?_⟩
  · rw [map_add, Finsupp.add_apply, (hx g).1 hne, (hy g).1 hne, add_zero]
  · rw [map_add, Finsupp.add_apply]
    exact (hx g).2.add (hy g).2

/-- The negative of a homogeneous element is homogeneous. -/
theorem IsHomogeneous.neg {w : MvPolynomial ι ℚ} {M : GradedFactorization ι n w} {ε : ZMod 2}
    {j : ℤ} {x : M.carrier} (hx : M.IsHomogeneous ε j x) : M.IsHomogeneous ε j (-x) := fun g => by
  refine ⟨fun hne => ?_, ?_⟩
  · rw [map_neg, Finsupp.neg_apply, (hx g).1 hne, neg_zero]
  · rw [map_neg, Finsupp.neg_apply]
    exact (hx g).2.neg

/-- The multiple of a homogeneous element by a homogeneous polynomial of degree `k` is
homogeneous, with the degree raised by `k`. -/
theorem IsHomogeneous.smul {w : MvPolynomial ι ℚ} {M : GradedFactorization ι n w} {ε : ZMod 2}
    {j : ℤ} {x : M.carrier} (hx : M.IsHomogeneous ε j x) {p : MvPolynomial ι ℚ} {k : ℤ}
    (hp : HasDegree p k) : M.IsHomogeneous ε (j + k) (p • x) := fun g => by
  refine ⟨fun hne => ?_, ?_⟩
  · rw [map_smul, Finsupp.smul_apply, (hx g).1 hne, smul_zero]
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have := hp.mul (hx g).2
    convert this using 1
    ring

/-- A graded map of parity shift `ε'` and degree `k` takes homogeneous elements of parity `ε`
and degree `j` to homogeneous elements of parity `ε + ε'` and degree `j + k`. -/
theorem IsHomogeneous.map {w w' : MvPolynomial ι ℚ} {M : GradedFactorization ι n w}
    {N : GradedFactorization ι n w'} {f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier}
    {ε' : ZMod 2} {k : ℤ}
    (hf : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f ε' k) {ε : ZMod 2} {j : ℤ}
    {x : M.carrier} (hx : M.IsHomogeneous ε j x) : N.IsHomogeneous (ε + ε') (j + k) (f x) := by
  intro h
  have key : N.basis.repr (f x) h
      = (M.basis.repr x).sum fun g a => a * N.basis.repr (f (M.basis g)) h := by
    conv_lhs => rw [← M.basis.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum, Finsupp.sum_apply]
    simp
  rw [key]
  refine ⟨fun hne => ?_, ?_⟩
  · refine Finset.sum_eq_zero fun g _ => ?_
    show M.basis.repr x g * N.basis.repr (f (M.basis g)) h = 0
    by_cases hg : M.parity g = ε
    · rw [(hf g h).1 (by rw [hg]; exact hne), mul_zero]
    · rw [(hx g).1 hg, zero_mul]
  · refine HasDegree.finsupp_sum _ _ _ fun g _ => ?_
    have := ((hx g).2).mul ((hf g h).2)
    convert this using 1
    ring

section closed

variable [IsEmpty κ] (f : κ → ι) (hf : Function.Injective f) {w : MvPolynomial κ ℚ}
  (M : GradedFactorization ι n (MvPolynomial.rename f w))

/-- The rational coordinates of an element of the module of a factorization whose potential
involves no variable, with respect to the monomials times the basis elements: the coefficients
of its coordinates. -/
noncomputable def closedCoordinates : M.carrier ≃+ ((M.restrict f hf).Gen →₀ ℚ) :=
  rationalCoordinates (N := RestrictVariables f M.carrier) (restrictBasis hf M.basis)

/-- The rational coordinates are the coefficients of the coordinates. -/
theorem closedCoordinates_apply (x : M.carrier) (g : M.Gen)
    (m : {i // i ∉ Set.range f} →₀ ℕ) :
    M.closedCoordinates f hf x ((g, m) : (M.restrict f hf).Gen)
      = MvPolynomial.coeff (m.mapDomain Subtype.val) (M.basis.repr x g) := by
  have h := rationalCoordinates_apply (N := RestrictVariables f M.carrier)
    (restrictBasis hf M.basis) x (g, m)
  rw [restrictBasis_repr, MvPolynomial.constantCoeff_eq, coeff_splitVariables,
    Finsupp.mapDomain_zero, add_zero] at h
  exact h

/-- The reduced differential of the factorization regarded over the polynomial ring without
variables is the differential, in rational coordinates. -/
theorem dBar_closedCoordinates (x : M.carrier) :
    (M.restrict f hf).dBar (M.closedCoordinates f hf x) = M.closedCoordinates f hf (M.d x) :=
  reduce_rationalCoordinates (N := RestrictVariables f M.carrier)
    (N' := RestrictVariables f M.carrier) (restrictBasis hf M.basis) (restrictBasis hf M.basis)
    (restrictLinearMap f M.d) x

/-- The reduction of the restriction of a homomorphism is the homomorphism, in rational
coordinates. -/
theorem reduce_closedCoordinates {M N : GradedFactorization ι n (MvPolynomial.rename f w)}
    (φ : M ⟶ N) (x : M.carrier) :
    reduce (M.restrict f hf).basis (N.restrict f hf).basis (restrictMap f hf φ).1
        (M.closedCoordinates f hf x)
      = N.closedCoordinates f hf (φ.1 x) :=
  reduce_rationalCoordinates (N := RestrictVariables f M.carrier)
    (N' := RestrictVariables f N.carrier) (restrictBasis hf M.basis) (restrictBasis hf N.basis)
    (restrictLinearMap f φ.1) x

/-- Every monomial is a monomial in the variables outside the image of `f`, as there are no
variables `κ`. -/
theorem exists_mapDomain_eq (d : ι →₀ ℕ) :
    ∃ m : {i // i ∉ Set.range f} →₀ ℕ, m.mapDomain Subtype.val = d := by
  classical
  refine ⟨d.comapDomain Subtype.val Subtype.val_injective.injOn, ?_⟩
  refine Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun i _ => ?_
  exact ⟨⟨i, fun ⟨k, _⟩ => isEmptyElim k⟩, rfl⟩

/-- An element is homogeneous of parity `ε` and degree `j` exactly when its rational coordinates
lie in the part of parity `ε` and degree `j`. -/
theorem closedCoordinates_mem_homogeneousPart_iff (ε : ZMod 2) (j : ℤ) (x : M.carrier) :
    M.closedCoordinates f hf x ∈ (M.restrict f hf).homogeneousPart ε j
      ↔ M.IsHomogeneous ε j x := by
  rw [homogeneousPart, Finsupp.mem_supported]
  constructor
  · intro h g
    have hc : ∀ d : ι →₀ ℕ, MvPolynomial.coeff d (M.basis.repr x g) ≠ 0 →
        M.parity g = ε ∧ M.deg g + 2 * ((Finsupp.degree d : ℕ) : ℤ) = j := by
      intro d hd
      obtain ⟨m, rfl⟩ := exists_mapDomain_eq f d
      have hm : ((g, m) : (M.restrict f hf).Gen) ∈ (M.closedCoordinates f hf x).support :=
        Finsupp.mem_support_iff.2 fun h0 =>
          hd ((closedCoordinates_apply f hf M x g m).symm.trans h0)
      have := h hm
      rw [Finsupp.degree_mapDomain]
      exact this
    refine ⟨fun hne => ?_, ?_⟩
    · refine MvPolynomial.ext _ _ fun d => ?_
      rw [MvPolynomial.coeff_zero]
      by_contra hd
      exact hne (hc d hd).1
    · rw [hasDegree_iff]
      intro d hd
      have := (hc d hd).2
      omega
  · rintro h ⟨g, m⟩ hm
    have hm := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hm)
    rw [closedCoordinates_apply] at hm
    have hg : M.parity g = ε := by
      by_contra hne
      rw [(h g).1 hne, MvPolynomial.coeff_zero] at hm
      exact hm rfl
    have hd := (hasDegree_iff _ _).1 (h g).2 _ hm
    rw [Finsupp.degree_mapDomain] at hd
    exact ⟨hg, by
      show M.deg g + 2 * ((Finsupp.degree m : ℕ) : ℤ) = j
      omega⟩

variable {f hf M}

/-- The class, in the cohomology of the factorization regarded over the polynomial ring without
variables, of a homogeneous cocycle of the module of the factorization. -/
noncomputable def closedClass {ε : ZMod 2} {j : ℤ} (x : M.carrier) (hx : M.IsHomogeneous ε j x)
    (hd : M.d x = 0) : (M.restrict f hf).cohomology ε j :=
  (M.restrict f hf).cohomologyClass ε j ⟨M.closedCoordinates f hf x,
    Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 (by rw [dBar_closedCoordinates, hd, map_zero]),
      (closedCoordinates_mem_homogeneousPart_iff f hf M ε j x).2 hx⟩⟩

/-- Every cohomology class of the factorization regarded over the polynomial ring without
variables is the class of a homogeneous cocycle of the module. -/
theorem exists_closedClass_eq {ε : ZMod 2} {j : ℤ} (c : (M.restrict f hf).cohomology ε j) :
    ∃ (x : M.carrier) (hx : M.IsHomogeneous ε j x) (hd : M.d x = 0), closedClass x hx hd = c := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := (M.restrict f hf).cohomologyClass_surjective ε j c
  have e : M.closedCoordinates f hf ((M.closedCoordinates f hf).symm v) = v :=
    (M.closedCoordinates f hf).apply_symm_apply v
  refine ⟨(M.closedCoordinates f hf).symm v, ?_, ?_, ?_⟩
  · rw [← closedCoordinates_mem_homogeneousPart_iff f hf M, e]
    exact hv.2
  · apply (M.closedCoordinates f hf).injective
    rw [← dBar_closedCoordinates, e, map_zero]
    exact LinearMap.mem_ker.1 hv.1
  · unfold closedClass
    congr 1
    exact Subtype.ext e

/-- The class of a homogeneous cocycle vanishes exactly when the cocycle is a coboundary. -/
theorem closedClass_eq_zero_iff {ε : ZMod 2} {j : ℤ} (x : M.carrier)
    (hx : M.IsHomogeneous ε j x) (hd : M.d x = 0) :
    (closedClass x hx hd : (M.restrict f hf).cohomology ε j) = 0 ↔ ∃ y, M.d y = x := by
  unfold closedClass
  rw [cohomologyClass_eq_zero_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(M.closedCoordinates f hf).symm v, ?_⟩
    apply (M.closedCoordinates f hf).injective
    rw [← dBar_closedCoordinates, AddEquiv.apply_symm_apply]
    exact hv
  · rintro ⟨y, rfl⟩
    exact ⟨M.closedCoordinates f hf y, dBar_closedCoordinates f hf M y⟩

/-- The class of a sum of homogeneous cocycles is the sum of their classes. -/
theorem closedClass_add {ε : ZMod 2} {j : ℤ} (x y : M.carrier) (hx : M.IsHomogeneous ε j x)
    (hy : M.IsHomogeneous ε j y) (hdx : M.d x = 0) (hdy : M.d y = 0) :
    (closedClass (x + y) (hx.add hy) (by simp [hdx, hdy]) :
        (M.restrict f hf).cohomology ε j)
      = closedClass x hx hdx + closedClass y hy hdy := by
  unfold closedClass
  exact (congrArg ((M.restrict f hf).cohomologyClass ε j)
    (Subtype.ext (map_add (M.closedCoordinates f hf) x y))).trans (map_add _ _ _)

/-- The class of a rational multiple of a homogeneous cocycle is the multiple of its class. -/
theorem closedClass_smul {ε : ZMod 2} {j : ℤ} (q : ℚ) (x : M.carrier)
    (hx : M.IsHomogeneous ε j x) (hd : M.d x = 0) :
    (closedClass ((MvPolynomial.C q : MvPolynomial ι ℚ) • x)
        (by simpa using hx.smul (HasDegree.C q)) (by rw [map_smul, hd, smul_zero]) :
        (M.restrict f hf).cohomology ε j)
      = q • closedClass x hx hd := by
  unfold closedClass
  refine (congrArg ((M.restrict f hf).cohomologyClass ε j) (Subtype.ext ?_)).trans
    (map_smul _ q _)
  have h := rationalCoordinates_smul (N := RestrictVariables f M.carrier)
    (restrictBasis hf M.basis) (MvPolynomial.C q) x
  rw [MvPolynomial.constantCoeff_C] at h
  refine Eq.trans ?_ h
  show M.closedCoordinates f hf ((MvPolynomial.C q : MvPolynomial ι ℚ) • x)
    = M.closedCoordinates f hf ((MvPolynomial.rename f (MvPolynomial.C q)) • x)
  rw [MvPolynomial.rename_C]

/-- Two homogeneous cocycles have the same class exactly when they differ by a coboundary. -/
theorem closedClass_eq_iff {ε : ZMod 2} {j : ℤ} (x y : M.carrier) (hx : M.IsHomogeneous ε j x)
    (hy : M.IsHomogeneous ε j y) (hdx : M.d x = 0) (hdy : M.d y = 0) :
    (closedClass x hx hdx : (M.restrict f hf).cohomology ε j) = closedClass y hy hdy
      ↔ ∃ z, M.d z = x - y := by
  have h := closedClass_eq_zero_iff (f := f) (hf := hf) (x - y)
    (by rw [sub_eq_add_neg]; exact hx.add hy.neg) (by simp [hdx, hdy])
  rw [← h, ← sub_eq_zero]
  unfold closedClass
  refine Iff.of_eq (congrArg (fun c => c = 0) ?_)
  exact ((map_sub _ _ _).symm.trans (congrArg ((M.restrict f hf).cohomologyClass ε j)
    (Subtype.ext (map_sub (M.closedCoordinates f hf) x y).symm)))

/-- The map induced on cohomology by the restriction of a homomorphism takes the class of a
homogeneous cocycle to the class of its image. -/
theorem cohomologyMap_closedClass {N : GradedFactorization ι n (MvPolynomial.rename f w)}
    (φ : M ⟶ N) {ε : ZMod 2} {j : ℤ} (x : M.carrier) (hx : M.IsHomogeneous ε j x)
    (hd : M.d x = 0) :
    cohomologyMap (restrictMap f hf φ) ε j (closedClass x hx hd)
      = closedClass (φ.1 x) (by simpa using hx.map φ.2.1)
          (by rw [← LinearMap.comp_apply, ← φ.2.2, LinearMap.comp_apply, hd, map_zero]) := by
  unfold closedClass
  rw [cohomologyMap_cohomologyClass]
  congr 1
  exact Subtype.ext (reduce_closedCoordinates f hf φ x)

end closed

end GradedFactorization

end MatrixFactorization
