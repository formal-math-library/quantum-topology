import Canon.MatrixFactorization.Cohomology
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The cohomology functors of graded matrix factorizations

Reduction modulo the variables is compatible with sums and composites and takes graded maps to
graded maps, so that a homomorphism of graded factorizations induces a map on the cohomology of
each parity and degree. Homotopic homomorphisms induce the same map: the cohomology in parity `ε`
and degree `j` is an additive functor from the homotopy category to rational vector spaces.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type}

section reduce

variable {M N P : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] [AddCommGroup N]
  [Module (MvPolynomial ι ℚ) N] [AddCommGroup P] [Module (MvPolynomial ι ℚ) P] {G H K : Type}

/-- The matrix entries of `reduce b c f` are the constant terms of those of `f`. -/
theorem reduce_single (b : Module.Basis G (MvPolynomial ι ℚ) M)
    (c : Module.Basis H (MvPolynomial ι ℚ) N) (f : M →ₗ[MvPolynomial ι ℚ] N) (g : G) (h : H) :
    reduce b c f (Finsupp.single g 1) h = MvPolynomial.constantCoeff (c.repr (f (b g)) h) := by
  simp [reduce]

/-- Reduction modulo the variables is additive. -/
theorem reduce_add (b : Module.Basis G (MvPolynomial ι ℚ) M)
    (c : Module.Basis H (MvPolynomial ι ℚ) N) (f f' : M →ₗ[MvPolynomial ι ℚ] N) :
    reduce b c (f + f') = reduce b c f + reduce b c f' := by
  refine Finsupp.lhom_ext fun g r => ?_
  ext h
  simp [reduce]
  ring

/-- Reduction modulo the variables takes the identity to the identity. -/
theorem reduce_id (b : Module.Basis G (MvPolynomial ι ℚ) M) :
    reduce b b LinearMap.id = LinearMap.id := by
  classical
  refine Finsupp.lhom_ext fun g r => ?_
  ext h
  simp [reduce, Finsupp.single_apply]

/-- Reduction modulo the variables is compatible with composition. -/
theorem reduce_comp (b : Module.Basis G (MvPolynomial ι ℚ) M)
    (c : Module.Basis H (MvPolynomial ι ℚ) N) (e : Module.Basis K (MvPolynomial ι ℚ) P)
    (f : M →ₗ[MvPolynomial ι ℚ] N) (f' : N →ₗ[MvPolynomial ι ℚ] P) :
    reduce b e (f' ∘ₗ f) = reduce c e f' ∘ₗ reduce b c f := by
  refine Finsupp.lhom_ext fun g r => ?_
  ext l
  have key : e.repr (f' (f (b g))) l
      = (c.repr (f (b g))).sum (fun j a => a * e.repr (f' (c j)) l) := by
    conv_lhs => rw [← c.linearCombination_repr (f (b g))]
    rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum, Finsupp.sum_apply]
    simp
  simp only [reduce, Finsupp.linearCombination_single, LinearMap.comp_apply, Finsupp.smul_apply,
    Finsupp.mapRange_apply, smul_eq_mul, key, map_smul]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.sum_apply,
    map_finsuppSum]
  simp [Finsupp.sum, Finset.mul_sum]

/-- Reduction modulo the variables takes negatives to negatives. -/
theorem reduce_neg (b : Module.Basis G (MvPolynomial ι ℚ) M)
    (c : Module.Basis H (MvPolynomial ι ℚ) N) (f : M →ₗ[MvPolynomial ι ℚ] N) :
    reduce b c (-f) = -reduce b c f := by
  refine Finsupp.lhom_ext fun g r => ?_
  ext h
  simp [reduce]

/-- Reduction modulo the variables is compatible with subtraction. -/
theorem reduce_sub (b : Module.Basis G (MvPolynomial ι ℚ) M)
    (c : Module.Basis H (MvPolynomial ι ℚ) N) (f f' : M →ₗ[MvPolynomial ι ℚ] N) :
    reduce b c (f - f') = reduce b c f - reduce b c f' := by
  rw [sub_eq_add_neg, reduce_add, reduce_neg, sub_eq_add_neg]

/-- A homogeneous polynomial of nonzero degree has zero constant term. -/
theorem constantCoeff_eq_zero_of_hasDegree {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k)
    (hk : k ≠ 0) : MvPolynomial.constantCoeff p = 0 := by
  by_contra h
  apply hk
  have := hp (d := 0) (by simpa [MvPolynomial.constantCoeff_eq] using h)
  simpa using this.symm

/-- The reduction of a graded map of parity shift `ε'` and degree `k` takes the span of the basis
elements of parity `ε` and degree `j` into the span of those of parity `ε + ε'` and degree
`j + k`. -/
theorem reduce_mem_supported {b : Module.Basis G (MvPolynomial ι ℚ) M} {pb : G → ZMod 2}
    {db : G → ℤ} {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2} {dc : H → ℤ}
    {f : M →ₗ[MvPolynomial ι ℚ] N} {ε' : ZMod 2} {k : ℤ}
    (hf : IsGradedMap b pb db c pc dc f ε' k) (ε : ZMod 2) (j : ℤ) (x : G →₀ ℚ)
    (hx : x ∈ Finsupp.supported ℚ ℚ {g | pb g = ε ∧ db g = j}) :
    reduce b c f x ∈ Finsupp.supported ℚ ℚ {h | pc h = ε + ε' ∧ dc h = j + k} := by
  rw [reduce, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_
  have hg' := (Finsupp.mem_supported ℚ x).mp hx hg
  rw [Finsupp.mem_supported]
  intro h hh
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq] at hh
  have h1 : pc h = pb g + ε' := by
    by_contra hne
    exact hh (by rw [(hf g h).1 hne, map_zero])
  have h2 : db g + k - dc h = 0 := by
    by_contra hne
    exact hh (constantCoeff_eq_zero_of_hasDegree (hf g h).2 hne)
  exact ⟨by rw [h1, hg'.1], by rw [← hg'.2]; omega⟩

end reduce

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The reduced differential commutes with the reduction of a homomorphism. -/
theorem reduce_comp_dBar {M N : GradedFactorization ι n w} (f : M ⟶ N) :
    reduce M.basis N.basis f.1 ∘ₗ M.dBar = N.dBar ∘ₗ reduce M.basis N.basis f.1 := by
  rw [dBar, dBar, ← reduce_comp, ← reduce_comp, f.2.2]

/-- The reduction of a homomorphism takes cocycles of parity `ε` and degree `j` to such
cocycles. -/
theorem reduce_mem_cocycles {M N : GradedFactorization ι n w} (f : M ⟶ N) (ε : ZMod 2) (j : ℤ)
    (x : M.Gen →₀ ℚ) (hx : x ∈ LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j) :
    reduce M.basis N.basis f.1 x ∈ LinearMap.ker N.dBar ⊓ N.homogeneousPart ε j := by
  refine ⟨?_, ?_⟩
  · have := LinearMap.congr_fun (reduce_comp_dBar f) x
    simp only [LinearMap.comp_apply] at this
    exact LinearMap.mem_ker.mpr (by rw [← this, LinearMap.mem_ker.mp hx.1, map_zero])
  · have := reduce_mem_supported f.2.1 ε j x hx.2
    simp only [add_zero] at this
    exact this

/-- The map that a homomorphism `f : M → N` of graded factorizations induces on the cohomology
of parity `ε` and degree `j`. -/
noncomputable def cohomologyMap {M N : GradedFactorization ι n w} (f : M ⟶ N) (ε : ZMod 2)
    (j : ℤ) : M.cohomology ε j →ₗ[ℚ] N.cohomology ε j :=
  Submodule.mapQ _ _
    ((reduce M.basis N.basis f.1).restrict (reduce_mem_cocycles f ε j))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨reduce M.basis N.basis f.1 y, ?_⟩
      have := LinearMap.congr_fun (reduce_comp_dBar f) y
      simp only [LinearMap.comp_apply] at this
      simp only [Submodule.coe_subtype] at hy
      simp only [Submodule.coe_subtype, LinearMap.coe_restrict_apply]
      rw [← this, hy])

/-- The class in cohomology of a cocycle of parity `ε` and degree `j`. -/
noncomputable def cohomologyClass (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ) :
    ↥(LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j) →ₗ[ℚ] M.cohomology ε j :=
  Submodule.mkQ _

/-- Every cohomology class is the class of a cocycle. -/
theorem cohomologyClass_surjective (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ) :
    Function.Surjective (M.cohomologyClass ε j) :=
  Submodule.mkQ_surjective _

/-- The class of a cocycle vanishes exactly when the cocycle is a coboundary. -/
theorem cohomologyClass_eq_zero_iff (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ)
    (x : ↥(LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j)) :
    M.cohomologyClass ε j x = 0 ↔ (x : M.Gen →₀ ℚ) ∈ LinearMap.range M.dBar := by
  rw [cohomologyClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

/-- The induced map on cohomology takes the class of a cocycle to the class of its image under
the reduction of the homomorphism. -/
theorem cohomologyMap_cohomologyClass {M N : GradedFactorization ι n w} (f : M ⟶ N) (ε : ZMod 2)
    (j : ℤ) (x : ↥(LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j)) :
    cohomologyMap f ε j (M.cohomologyClass ε j x)
      = N.cohomologyClass ε j ⟨reduce M.basis N.basis f.1 x, reduce_mem_cocycles f ε j x x.2⟩ :=
  rfl

/-- The identity induces the identity on cohomology. -/
theorem cohomologyMap_id (M : GradedFactorization ι n w) (ε : ZMod 2) (j : ℤ) :
    cohomologyMap (𝟙 M) ε j = LinearMap.id := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := M.cohomologyClass_surjective ε j y
  rw [cohomologyMap_cohomologyClass]
  have e : reduce M.basis M.basis (𝟙 M : M ⟶ M).1 (x : M.Gen →₀ ℚ) = x :=
    LinearMap.congr_fun (reduce_id M.basis) (x : M.Gen →₀ ℚ)
  simp only [e, Subtype.coe_eta, LinearMap.id_coe, id_eq]

/-- The map induced on cohomology by a composite is the composite of the induced maps. -/
theorem cohomologyMap_comp {M N P : GradedFactorization ι n w} (f : M ⟶ N) (g : N ⟶ P)
    (ε : ZMod 2) (j : ℤ) :
    cohomologyMap (f ≫ g) ε j = cohomologyMap g ε j ∘ₗ cohomologyMap f ε j := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := M.cohomologyClass_surjective ε j y
  rw [LinearMap.comp_apply, cohomologyMap_cohomologyClass, cohomologyMap_cohomologyClass,
    cohomologyMap_cohomologyClass]
  congr 1
  exact Subtype.ext (LinearMap.congr_fun (reduce_comp M.basis N.basis P.basis f.1 g.1) x)

/-- The map induced on cohomology by a sum is the sum of the induced maps. -/
theorem cohomologyMap_add {M N : GradedFactorization ι n w} (f g : M ⟶ N) (ε : ZMod 2) (j : ℤ) :
    cohomologyMap (f + g) ε j = cohomologyMap f ε j + cohomologyMap g ε j := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := M.cohomologyClass_surjective ε j y
  rw [LinearMap.add_apply, cohomologyMap_cohomologyClass, cohomologyMap_cohomologyClass,
    cohomologyMap_cohomologyClass, ← map_add]
  congr 1
  exact Subtype.ext (LinearMap.congr_fun (reduce_add M.basis N.basis f.1 g.1) x)

/-- Homotopic homomorphisms induce the same map on cohomology. -/
theorem cohomologyMap_eq_of_homotopic {M N : GradedFactorization ι n w} {f g : M ⟶ N}
    (h : Homotopic f g) (ε : ZMod 2) (j : ℤ) : cohomologyMap f ε j = cohomologyMap g ε j := by
  obtain ⟨h, -, e⟩ := h
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := M.cohomologyClass_surjective ε j y
  rw [cohomologyMap_cohomologyClass, cohomologyMap_cohomologyClass, ← sub_eq_zero, ← map_sub,
    cohomologyClass_eq_zero_iff]
  refine ⟨reduce M.basis N.basis h x, ?_⟩
  have e' := congrArg (reduce M.basis N.basis) e
  rw [reduce_sub, reduce_add, reduce_comp M.basis M.basis N.basis,
    reduce_comp M.basis N.basis N.basis] at e'
  have e'' := LinearMap.congr_fun e' x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at e''
  have hx : M.dBar x = 0 := LinearMap.mem_ker.mp x.2.1
  change reduce M.basis M.basis M.d (x : M.Gen →₀ ℚ) = 0 at hx
  rw [hx, map_zero, zero_add] at e''
  exact e''.symm

end GradedFactorization

/-- The cohomology `Hᵋʲ` as a functor from the homotopy category of graded factorizations of `w`
to rational vector spaces: a factorization goes to its cohomology in parity `ε` and degree `j`,
the homotopy class of a homomorphism to the induced map. -/
noncomputable def cohomologyFunctor {n : ℕ} {w : MvPolynomial ι ℚ} (ε : ZMod 2) (j : ℤ) :
    hmfAll ι n w ⥤ ModuleCat ℚ :=
  CategoryTheory.Quotient.lift (homotopyRel ι n w)
    { obj := fun M => ModuleCat.of ℚ (M.cohomology ε j)
      map := fun f => ModuleCat.ofHom (GradedFactorization.cohomologyMap f ε j)
      map_id := fun M => by
        rw [GradedFactorization.cohomologyMap_id]
        rfl
      map_comp := fun f g => by
        rw [GradedFactorization.cohomologyMap_comp]
        rfl }
    (fun _ _ _ _ h => by
      show ModuleCat.ofHom _ = ModuleCat.ofHom _
      rw [GradedFactorization.cohomologyMap_eq_of_homotopic h])

/-- The cohomology functors are additive. -/
instance cohomologyFunctor_additive {n : ℕ} {w : MvPolynomial ι ℚ} (ε : ZMod 2) (j : ℤ) :
    (cohomologyFunctor (ι := ι) (n := n) (w := w) ε j).Additive where
  map_add {M N f g} := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (homotopyRel ι n w)).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (homotopyRel ι n w)).map_surjective g
    exact congrArg ModuleCat.ofHom (GradedFactorization.cohomologyMap_add f g ε j)

end MatrixFactorization
