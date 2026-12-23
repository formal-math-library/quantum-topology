import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Graded matrix factorizations

Graded factorizations of a homogeneous potential over a polynomial ring with rational
coefficients, their homomorphisms and homotopies, and the homotopy category, following
Khovanov and Rozansky, *Matrix factorizations and link homology*, sections 3 and 5.

A factorization `M⁰ → M¹ → M⁰` is stored in its equivalent `ℤ/2`-graded form: one free module
`M = M⁰ ⊕ M¹` with a homogeneous basis, each basis element carrying a parity and a degree, and
one parity-reversing endomorphism `d` with `d ∘ d = w`.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type}

/-- The polynomial `p`, with rational coefficients and in variables `x_i` of the degrees `wt i`,
is homogeneous of degree `k`; the zero polynomial has every degree. When no degrees are given,
every variable has degree `2`. -/
def HasDegree (p : MvPolynomial ι ℚ) (k : ℤ) (wt : ι → ℤ := fun _ => 2) : Prop :=
  MvPolynomial.IsWeightedHomogeneous wt p k

/-- With respect to bases `b` of `M` and `c` of `N`, whose elements carry parities `pb`, `pc` in
`ℤ/2` and degrees `db`, `dc`, the linear map `f` shifts parity by `ε` and degree by `k`: the
coefficient of `c h` in `f (b g)` vanishes unless `pc h = pb g + ε`, and is homogeneous of degree
`db g + k - dc h`, the variable `x_i` having degree `wt i` (degree `2` when no degrees are
given). -/
def IsGradedMap {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] [AddCommGroup N]
    [Module (MvPolynomial ι ℚ) N] {G H : Type} (b : Module.Basis G (MvPolynomial ι ℚ) M)
    (pb : G → ZMod 2) (db : G → ℤ) (c : Module.Basis H (MvPolynomial ι ℚ) N) (pc : H → ZMod 2)
    (dc : H → ℤ) (f : M →ₗ[MvPolynomial ι ℚ] N) (ε : ZMod 2) (k : ℤ)
    (wt : ι → ℤ := fun _ => 2) : Prop :=
  ∀ g h, (pc h ≠ pb g + ε → c.repr (f (b g)) h = 0) ∧
    HasDegree (c.repr (f (b g)) h) (db g + k - dc h) wt

/-- A graded factorization of the potential `w` over `ℚ[x_i : i ∈ ι]`, the variable `x_i` of
degree `wt i`: free graded modules `M⁰`, `M¹` and maps `d⁰ : M⁰ → M¹`, `d¹ : M¹ → M⁰` of degree
`n + 1` with `d¹ d⁰ = w` and `d⁰ d¹ = w`. Here `carrier` is `M⁰ ⊕ M¹`, the basis elements of
parity `0` span `M⁰` and those of parity `1` span `M¹`, and `d = d⁰ + d¹`.

See more: khovanov-rozansky-matrix-factorizations-i p.45
See more: khovanov-rozansky-matrix-factorizations-i p.19
Convention: when no degrees are given, every variable has degree `2`, as the source takes it from its section 6 on; the degrees may be any integers, where the source takes positive ones. -/
structure GradedFactorization (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ)
    (wt : ι → ℤ := fun _ => 2) where
  /-- the module `M⁰ ⊕ M¹` -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module (MvPolynomial ι ℚ) carrier]
  /-- the index set of a homogeneous basis -/
  Gen : Type
  /-- a homogeneous basis of `M⁰ ⊕ M¹` -/
  basis : Module.Basis Gen (MvPolynomial ι ℚ) carrier
  /-- `0` on the basis elements of `M⁰` and `1` on those of `M¹` -/
  parity : Gen → ZMod 2
  /-- the degree of a basis element -/
  deg : Gen → ℤ
  /-- the differential `d⁰ + d¹` -/
  d : carrier →ₗ[MvPolynomial ι ℚ] carrier
  d_graded : IsGradedMap basis parity deg basis parity deg d 1 (n + 1) wt
  d_sq : ∀ m, d (d m) = w • m

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}

instance (M : GradedFactorization ι n w wt) : AddCommGroup M.carrier := M.addCommGroup

instance (M : GradedFactorization ι n w wt) : Module (MvPolynomial ι ℚ) M.carrier := M.module

end GradedFactorization


/-- The zero polynomial is homogeneous of every degree. -/
theorem HasDegree.zero {wt : ι → ℤ} (k : ℤ) : HasDegree (0 : MvPolynomial ι ℚ) k wt :=
  MvPolynomial.isWeightedHomogeneous_zero ℚ _ k

/-- A sum of two polynomials homogeneous of degree `k` is homogeneous of degree `k`. -/
theorem HasDegree.add {wt : ι → ℤ} {p q : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k wt)
    (hq : HasDegree q k wt) : HasDegree (p + q) k wt :=
  MvPolynomial.IsWeightedHomogeneous.add hp hq

/-- The negative of a homogeneous polynomial is homogeneous of the same degree. -/
theorem HasDegree.neg {wt : ι → ℤ} {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k wt) :
    HasDegree (-p) k wt := by
  intro d hd
  apply hp
  intro h
  apply hd
  rw [MvPolynomial.coeff_neg, h, neg_zero]

/-- Degrees add under multiplication of homogeneous polynomials. -/
theorem HasDegree.mul {wt : ι → ℤ} {p q : MvPolynomial ι ℚ} {k l : ℤ} (hp : HasDegree p k wt)
    (hq : HasDegree q l wt) : HasDegree (p * q) (k + l) wt :=
  MvPolynomial.IsWeightedHomogeneous.mul hp hq

/-- The constant polynomial `1` is homogeneous of degree `0`. -/
theorem HasDegree.one {wt : ι → ℤ} : HasDegree (1 : MvPolynomial ι ℚ) 0 wt :=
  MvPolynomial.isWeightedHomogeneous_one ℚ _

/-- A finitely supported sum of polynomials homogeneous of degree `k` is homogeneous of degree
`k`. -/
theorem HasDegree.finsupp_sum {wt : ι → ℤ} {α : Type} (F : α →₀ MvPolynomial ι ℚ)
    (f : α → MvPolynomial ι ℚ → MvPolynomial ι ℚ) (k : ℤ)
    (h : ∀ a ∈ F.support, HasDegree (f a (F a)) k wt) : HasDegree (F.sum f) k wt := by
  unfold Finsupp.sum
  exact MvPolynomial.IsWeightedHomogeneous.sum _ _ _ h

section

variable {M N P : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] [AddCommGroup N]
    [Module (MvPolynomial ι ℚ) N] [AddCommGroup P] [Module (MvPolynomial ι ℚ) P] {G H K : Type}
    {b : Module.Basis G (MvPolynomial ι ℚ) M}
    {pb : G → ZMod 2} {db : G → ℤ} {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2}
    {dc : H → ℤ} {e : Module.Basis K (MvPolynomial ι ℚ) P} {pe : K → ZMod 2}
    {de : K → ℤ} {wt : ι → ℤ}

/-- The zero map is graded of every parity shift and degree. -/
theorem IsGradedMap.zero (ε : ZMod 2) (k : ℤ) : IsGradedMap b pb db c pc dc 0 ε k wt := by
  intro g h
  simp [HasDegree.zero]

/-- A sum of two graded maps of the same parity shift and degree is graded likewise. -/
theorem IsGradedMap.add {f f' : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k : ℤ}
    (hf : IsGradedMap b pb db c pc dc f ε k wt) (hf' : IsGradedMap b pb db c pc dc f' ε k wt) :
    IsGradedMap b pb db c pc dc (f + f') ε k wt := by
  intro g h
  refine ⟨fun hne => ?_, ?_⟩
  · simp [(hf g h).1 hne, (hf' g h).1 hne]
  · simpa using (hf g h).2.add (hf' g h).2

/-- The negative of a graded map is graded of the same parity shift and degree. -/
theorem IsGradedMap.neg {f : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k : ℤ}
    (hf : IsGradedMap b pb db c pc dc f ε k wt) : IsGradedMap b pb db c pc dc (-f) ε k wt := by
  intro g h
  refine ⟨fun hne => ?_, ?_⟩
  · simp [(hf g h).1 hne]
  · simpa using (hf g h).2.neg

/-- The identity map preserves parity and has degree `0`. -/
theorem IsGradedMap.id : IsGradedMap b pb db b pb db LinearMap.id 0 0 wt := by
  classical
  intro g h
  refine ⟨fun hne => ?_, ?_⟩
  · have : g ≠ h := by
      rintro rfl
      simp at hne
    simp [this]
  · simp only [LinearMap.id_coe, id_eq, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with hgh
    · subst hgh
      simpa using HasDegree.one
    · exact HasDegree.zero _

/-- Parity shifts and degrees add under composition of graded maps. -/
theorem IsGradedMap.comp {f : M →ₗ[MvPolynomial ι ℚ] N} {f' : N →ₗ[MvPolynomial ι ℚ] P}
    {ε ε' : ZMod 2} {k k' : ℤ}
    (hf : IsGradedMap b pb db c pc dc f ε k wt) (hf' : IsGradedMap c pc dc e pe de f' ε' k' wt) :
    IsGradedMap b pb db e pe de (f' ∘ₗ f) (ε + ε') (k + k') wt := by
  intro g l
  have key : e.repr (f' (f (b g))) l
      = (c.repr (f (b g))).sum (fun j a => a * e.repr (f' (c j)) l) := by
    conv_lhs => rw [← c.linearCombination_repr (f (b g))]
    rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum, Finsupp.sum_apply]
    simp
  refine ⟨fun hne => ?_, ?_⟩
  · simp only [LinearMap.comp_apply, key]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h1 : pc j = pb g + ε
    · have h2 : pe l ≠ pc j + ε' := by
        rw [h1]
        intro h
        apply hne
        rw [h, add_assoc]
      simp [(hf' j l).1 h2]
    · simp [(hf g j).1 h1]
  · simp only [LinearMap.comp_apply, key]
    apply HasDegree.finsupp_sum
    intro j _
    have := ((hf g j).2).mul ((hf' j l).2)
    convert this using 1
    ring

end

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}

/-- The homomorphisms `M → N` of graded factorizations over `ℚ[x_i : i ∈ ι]`, the variable `x_i`
of degree `wt i`, as a subgroup of the linear maps `M⁰ ⊕ M¹ → N⁰ ⊕ N¹`: those that preserve
parity, have degree `0` and commute with the differentials.

See more: khovanov-rozansky-matrix-factorizations-i p.45
See more: khovanov-rozansky-matrix-factorizations-i p.19
Convention: the degrees of the variables may be any integers, where the source takes positive ones. -/
def homs (M N : GradedFactorization ι n w wt) :
    AddSubgroup (M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) where
  carrier := {f | IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f 0 0 wt ∧
    f ∘ₗ M.d = N.d ∘ₗ f}
  add_mem' hf hg := ⟨hf.1.add hg.1, by rw [LinearMap.add_comp, LinearMap.comp_add, hf.2, hg.2]⟩
  zero_mem' := ⟨IsGradedMap.zero 0 0, by simp⟩
  neg_mem' hf := ⟨hf.1.neg, by rw [LinearMap.neg_comp, LinearMap.comp_neg, hf.2]⟩

noncomputable instance : Category (GradedFactorization ι n w wt) where
  Hom M N := homs M N
  id M := ⟨LinearMap.id, IsGradedMap.id, rfl⟩
  comp f g := ⟨g.1 ∘ₗ f.1, by simpa using f.2.1.comp g.2.1, by
    rw [LinearMap.comp_assoc, f.2.2, ← LinearMap.comp_assoc, g.2.2, LinearMap.comp_assoc]⟩

noncomputable instance : Preadditive (GradedFactorization ι n w wt) where
  homGroup M N := inferInstanceAs (AddCommGroup (homs M N))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

/-- The identity homomorphism is the identity map. -/
@[simp]
theorem id_val (M : GradedFactorization ι n w wt) : (𝟙 M : M ⟶ M).1 = LinearMap.id :=
  rfl

/-- The composite of two homomorphisms is the composite of the maps. -/
@[simp]
theorem comp_val {M N P : GradedFactorization ι n w wt} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).1 = g.1 ∘ₗ f.1 :=
  rfl

/-- The zero homomorphism is the zero map. -/
@[simp]
theorem zero_val (M N : GradedFactorization ι n w wt) : (0 : M ⟶ N).1 = 0 :=
  rfl

/-- The sum of two homomorphisms is the sum of the maps. -/
@[simp]
theorem add_val {M N : GradedFactorization ι n w wt} (f g : M ⟶ N) : (f + g).1 = f.1 + g.1 :=
  rfl

/-- Two homomorphisms `f, g : M → N` of graded factorizations are homotopic: `f - g = h d + d h`
for a linear map `h` that reverses parity and has degree `-(n + 1)`. -/
def Homotopic {M N : GradedFactorization ι n w wt} (f g : M ⟶ N) : Prop :=
  ∃ h : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier,
    IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg h 1 (-(n + 1)) wt ∧
      f.1 - g.1 = h ∘ₗ M.d + N.d ∘ₗ h

/-- Every homomorphism of graded factorizations is homotopic to itself. -/
theorem Homotopic.refl {M N : GradedFactorization ι n w wt} (f : M ⟶ N) : Homotopic f f :=
  ⟨0, IsGradedMap.zero _ _, by simp⟩

/-- The homotopy relation is symmetric. -/
theorem Homotopic.symm {M N : GradedFactorization ι n w wt} {f g : M ⟶ N} (h : Homotopic f g) :
    Homotopic g f := by
  obtain ⟨h, hh, e⟩ := h
  refine ⟨-h, hh.neg, ?_⟩
  rw [LinearMap.neg_comp, LinearMap.comp_neg, ← neg_add, ← e, neg_sub]

/-- The homotopy relation is transitive. -/
theorem Homotopic.trans {M N : GradedFactorization ι n w wt} {f g k : M ⟶ N} (h : Homotopic f g)
    (h' : Homotopic g k) : Homotopic f k := by
  obtain ⟨h, hh, e⟩ := h
  obtain ⟨h', hh', e'⟩ := h'
  refine ⟨h + h', hh.add hh', ?_⟩
  rw [LinearMap.add_comp, LinearMap.comp_add, add_add_add_comm, ← e, ← e', sub_add_sub_cancel]

/-- Sums of homotopic homomorphisms are homotopic. -/
theorem Homotopic.add {M N : GradedFactorization ι n w wt} {f f' g g' : M ⟶ N} (h : Homotopic f f')
    (h' : Homotopic g g') : Homotopic (f + g) (f' + g') := by
  obtain ⟨h, hh, e⟩ := h
  obtain ⟨h', hh', e'⟩ := h'
  refine ⟨h + h', hh.add hh', ?_⟩
  rw [LinearMap.add_comp, LinearMap.comp_add, add_add_add_comm, ← e, ← e']
  show (f.1 + g.1) - (f'.1 + g'.1) = _
  abel

/-- Precomposition with a homomorphism preserves the homotopy relation. -/
theorem Homotopic.comp_left {L M N : GradedFactorization ι n w wt} (k : L ⟶ M) {f g : M ⟶ N}
    (h : Homotopic f g) : Homotopic (k ≫ f) (k ≫ g) := by
  obtain ⟨h, hh, e⟩ := h
  refine ⟨h ∘ₗ k.1, by simpa using k.2.1.comp hh, ?_⟩
  show f.1 ∘ₗ k.1 - g.1 ∘ₗ k.1 = _
  rw [← LinearMap.sub_comp, e, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
    LinearMap.comp_assoc, k.2.2]

/-- Postcomposition with a homomorphism preserves the homotopy relation. -/
theorem Homotopic.comp_right {L M N : GradedFactorization ι n w wt} {f g : L ⟶ M} (k : M ⟶ N)
    (h : Homotopic f g) : Homotopic (f ≫ k) (g ≫ k) := by
  obtain ⟨h, hh, e⟩ := h
  refine ⟨k.1 ∘ₗ h, by simpa using hh.comp k.2.1, ?_⟩
  show k.1 ∘ₗ f.1 - k.1 ∘ₗ g.1 = _
  rw [← LinearMap.comp_sub, e, LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, k.2.2]

end GradedFactorization

/-- The homotopy relation on the homomorphisms of graded factorizations of `w`, the variable `x_i`
of degree `wt i` (degree `2` when no degrees are given). -/
def homotopyRel (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ := fun _ => 2) :
    HomRel (GradedFactorization ι n w wt) :=
  fun _ _ f g => GradedFactorization.Homotopic f g

instance (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) : Congruence (homotopyRel ι n w wt) where
  equivalence := ⟨GradedFactorization.Homotopic.refl, GradedFactorization.Homotopic.symm,
    GradedFactorization.Homotopic.trans⟩
  comp_left k _ _ h := GradedFactorization.Homotopic.comp_left k h
  comp_right k h := GradedFactorization.Homotopic.comp_right k h

/-- The homotopy category of all graded factorizations of the potential `w` over
`ℚ[x_i : i ∈ ι]`, the variable `x_i` of degree `wt i`: the objects are the graded factorizations of
`w`, of any rank, and the morphisms are the homomorphisms modulo homotopy, two homomorphisms `f`,
`g` being homotopic when `f - g = h d + d h` for a map `h` that reverses parity and has degree
`-(n + 1)`.

See more: khovanov-rozansky-matrix-factorizations-i p.45
See more: khovanov-rozansky-matrix-factorizations-i p.22
See more: khovanov-rozansky-matrix-factorizations-i p.21
Convention: when no degrees are given, every variable has degree `2`, as the source takes it from its section 6 on; the degrees may be any integers, where the source takes positive ones. -/
abbrev hmfAll (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ := fun _ => 2) : Type 1 :=
  CategoryTheory.Quotient (homotopyRel ι n w wt)

noncomputable instance (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) : Category (hmfAll ι n w wt) :=
  inferInstanceAs (Category (CategoryTheory.Quotient (homotopyRel ι n w wt)))

noncomputable instance (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) :
    Preadditive (hmfAll ι n w wt) :=
  CategoryTheory.Quotient.preadditive (homotopyRel ι n w wt)
    (fun _ _ _ _ _ _ h h' => GradedFactorization.Homotopic.add h h')

/-- The quotient functor from graded factorizations of `w`, with their homomorphisms, to the
homotopy category `hmfAll`. -/
noncomputable def toHmfAll (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ := fun _ => 2) :
    GradedFactorization ι n w wt ⥤ hmfAll ι n w wt :=
  CategoryTheory.Quotient.functor (homotopyRel ι n w wt)

instance (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) : (toHmfAll ι n w wt).Full :=
  inferInstanceAs (CategoryTheory.Quotient.functor (homotopyRel ι n w wt)).Full

instance (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) : (toHmfAll ι n w wt).EssSurj :=
  inferInstanceAs (CategoryTheory.Quotient.functor (homotopyRel ι n w wt)).EssSurj

instance (n : ℕ) (w : MvPolynomial ι ℚ) (wt : ι → ℤ) : (toHmfAll ι n w wt).Additive :=
  CategoryTheory.Quotient.functor_additive (homotopyRel ι n w wt)
    (fun _ _ _ _ _ _ h h' => GradedFactorization.Homotopic.add h h')

/-- Two homomorphisms of graded factorizations become equal in the homotopy category exactly
when they are homotopic. -/
theorem toHmfAll_map_eq_iff {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
    {M N : GradedFactorization ι n w wt} (f g : M ⟶ N) :
    (toHmfAll ι n w wt).map f = (toHmfAll ι n w wt).map g ↔ GradedFactorization.Homotopic f g :=
  CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel ι n w wt) f g

end MatrixFactorization
