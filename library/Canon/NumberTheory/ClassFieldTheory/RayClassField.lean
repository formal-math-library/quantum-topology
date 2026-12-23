import Canon.NumberTheory.ClassFieldTheory.GlobalInvariant
import Canon.NumberTheory.ClassFieldTheory.Reciprocity
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

noncomputable section

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

universe u

section Galois

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The maximal abelian subextension `L' = L^{G'}` of a Galois extension `L / K`, `G = Gal(L/K)`:
the fixed field of the commutator subgroup `G' = ⁅G, G⁆`; it is the largest subextension of `L`
abelian over `K`, with group `G^{ab}`. `L / K` may be infinite or nonabelian.
Original citation: Milne (2020), Class Field Theory, p. 161.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I, Lecture 21 (Fall
2021).
Catalogue: nt-con-maximal-abelian-subextension. -/
def maximalAbelianSubextension : IntermediateField K L :=
  IntermediateField.fixedField (commutator Gal(L/K))

/-- An abelian extension `L` of a field `K` with constants `k` is geometric if it does not come from
extending constants: `L / K` is abelian Galois and every element of `L` algebraic over `k` lies in
`K` (no constant field extension).
Original citation: Milne (2020), Class Field Theory, p. 260.
See more: Baril Boudreau, Perucca, Kummer theory for function fields, arXiv:2407.10783, §3.3 (Constant
and geometric extensions), before Remark 13; Clark, Algebraic Curves: An Algebraic Approach.
Catalogue: nt-def-geometric-abelian-extension. -/
def FunctionField.IsGeometricAbelianExtension (k : Type*) [Field k] [Algebra k K] [Algebra k L]
    [IsScalarTower k K L] : Prop :=
  IsAbelianGalois K L ∧ ∀ x : L, IsAlgebraic k x → x ∈ (algebraMap K L).range

end Galois

namespace NumberField

section Hilbert

variable (Ω : Type*) [Field Ω] (F : Type*) [Field F] [Algebra F Ω]

/-- The Hilbert class field of `F` inside `Ω`: the composite of the finite abelian extensions
`L ⊆ Ω` of `F` unramified at every nonzero prime of `𝓞 F` (ramification index `1` at every nonzero
prime of `𝓞 L`) and at every infinite place.
Original citation: Milne (2020), Class Field Theory, Remark 3.22.
See more: Sutherland, 18.785 Number theory I, lecture notes, Lecture 22 (Fall 2021), Definition 22.30
and following paragraph (§22.6).
Original citation: Milne, Algebraic Number Theory (course notes), Remark 4.12.
See more: Sutherland, 18.785 Number Theory I, Lecture 22 (Fall 2021), Definition 22.30 and the prose
after it (§22.6); Sharifi, Algebraic Number Theory, Definition 12.4.1.
Catalogue: nt-con-hilbert-class-field-tower. -/
def hilbertClassField : IntermediateField F Ω :=
  ⨆ (L : IntermediateField F Ω) (_ : FiniteDimensional F L) (_ : IsAbelianGalois F L)
    (_ : ∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ → P.ramificationIdx (𝓞 F) = 1)
    (_ : IsUnramifiedAtInfinitePlaces F L), L

variable (K : Type*) [Field K] [NumberField K] [Algebra K Ω]

/-- The Hilbert class field tower `K = K^(0) ⊆ K^(1) ⊆ ⋯ ⊆ Ω`, `K^(n+1)` the Hilbert class field
of `K^(n)` (inside `Ω`).
Original citation: Milne (2020), Class Field Theory, Remark 3.22.
See more: Sutherland, 18.785 Number theory I, lecture notes, Lecture 22 (Fall 2021), Definition 22.30
and following paragraph (§22.6).
Original citation: Milne, Algebraic Number Theory (course notes), Remark 4.12.
See more: Sutherland, 18.785 Number Theory I, Lecture 22 (Fall 2021), Definition 22.30 and the prose
after it (§22.6); Sharifi, Algebraic Number Theory, Definition 12.4.1.
Catalogue: nt-con-hilbert-class-field-tower. -/
def hilbertClassFieldTower : ℕ → IntermediateField K Ω
  | 0 => ⊥
  | n + 1 => (hilbertClassField Ω (hilbertClassFieldTower n)).restrictScalars K

/-- `K_S`, the maximal extension of `K` inside `Ω` unramified outside `S`: the composite of the
finite `L ⊆ Ω` unramified at every finite prime `v ∉ S` and every infinite place of `L` over a
place `∉ T` (`S`, `T` the finite and the infinite primes of `S`).
Original citation: Milne (2020), Class Field Theory.
See more: Schmidt, On the relation between 2 and ∞ in Galois cohomology of number fields,
arXiv:math/0008246, §1 (Introduction), before Theorem 5; Sharifi, Iwasawa Theory, Lemma 1.4.2.
Catalogue: nt-con-k-s-the-maximal-extension-of-k-unramified-outside-s. -/
def maximalUnramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K))) (T : Set (InfinitePlace K)) :
    IntermediateField K Ω :=
  ⨆ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
    (_ : ∀ v ∉ S, ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver v.asIdeal →
      P.ramificationIdx (𝓞 K) = 1)
    (_ : ∀ w : InfinitePlace L, w.comap (algebraMap K L) ∉ T → w.IsUnramified K), L

end Hilbert

variable (K : Type u) [Field K] [NumberField K]

namespace IdeleGroup

/-- The inclusion `I_K → ∏_{v|∞} K_v^× × ∏_{v finite} K_v^×` of the idèles in the full product.
Original citation: Milne (2020), Class Field Theory, p. 179.
See more: Sutherland, 18.785 Number theory I, Lecture 26 (Fall 2021), Definition 26.2; Poonen, A brief
summary of the statements of class field theory, 2.3; Sutherland, 18.785 Number Theory I (Fall
2021), Lecture 28.
Catalogue: nt-def-norm-group-3. -/
def toLocalUnits : IdeleGroup K →*
    (Π v : InfinitePlace K, (v.Completion)ˣ) ×
      Π v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ :=
  (MonoidHom.fst (Π v : InfinitePlace K, (v.Completion)ˣ) (FiniteIdeleGroup K)).prod
    ((MonoidHom.pi fun v : HeightOneSpectrum (𝓞 K) =>
      RestrictedProduct.evalMonoidHom (fun v : HeightOneSpectrum (𝓞 K) => (v.adicCompletion K)ˣ)
        v).comp (MonoidHom.snd (Π v : InfinitePlace K, (v.Completion)ˣ) (FiniteIdeleGroup K)))

variable (L : Type*) [Field L] [NumberField L] [Algebra K L]

/-- The norm group `Nm(C_L) ⊆ C_K = I_K / K^×`: the image of `Nm_{L/K}(I_L)`, the idèles `a` of `K`
with `a_v = ∏_{w|v} Nm_{L_w/K_v}(b_w)` at every place `v`, for one idèle `b` of `L`.
Original citation: Milne (2020), Class Field Theory, p. 179.
See more: Sharifi, Algebraic Number Theory, Definitions 13.2.17, 13.3.1, 13.3.20–13.3.21; Theorem
13.4.14.
Catalogue: nt-def-norm-group-3. -/
def classNormGroup : Subgroup (IdeleGroup K ⧸ (principal K).range) :=
  ((localNorm K L).range.comap (toLocalUnits K)).map (QuotientGroup.mk' _)

end IdeleGroup

/-- `N ⊆ C_K` is a norm group: `N = Nm(C_L)` for some finite abelian extension `L` of `K`.
Original citation: Milne (2020), Class Field Theory, p. 179.
See more: Sharifi, Algebraic Number Theory, Definitions 13.2.17, 13.3.1, 13.3.20–13.3.21; Theorem
13.4.14.
Catalogue: nt-def-norm-group-3. -/
def IsNormGroup (N : Subgroup (IdeleGroup K ⧸ (IdeleGroup.principal K).range)) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
    IsAbelianGalois K L ∧ IdeleGroup.classNormGroup K L = N

variable (Ω : Type*) [Field Ω] [Algebra K Ω]

/-- The class field of `K` belonging to `N ⊆ C_K`, inside `Ω`: the composite of the finite abelian
`L ⊆ Ω` with `N ⊆ Nm(C_L)`; for a norm group `N` it is the `L` with `Nm(C_L) = N`.
Original citation: Milne (2020), Class Field Theory, p. 179.
See more: Sutherland, 18.785 Number theory I, lecture notes, Lecture 28 (Fall 2021), Theorem 28.6.
Catalogue: nt-def-class-field-3. -/
def classField (N : Subgroup (IdeleGroup K ⧸ (IdeleGroup.principal K).range)) :
    IntermediateField K Ω :=
  ⨆ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsAbelianGalois K L)
    (_ : haveI := NumberField.of_module_finite K L; N ≤ IdeleGroup.classNormGroup K L), L

variable {K} in
/-- The ray class field `L_m` modulo `m` inside `Ω`: the class field of `H = i(K_{m,1})`, i.e. of
the image of `W_m` in `C_K` (`C_K / W_m ≅ C_m`); the Artin map gives `C_m ≅ Gal(L_m/K)`.
Original citation: Milne (2020), Class Field Theory, p. 158.
See more: Sutherland, 18.785 Number theory I, lecture notes, Lecture 28 (Fall 2021), §28.4.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 130.
See more: Cohen and Stevenhagen, Computational class field theory, arXiv:0802.3843, §2 (after 2.5) and
Lemma 3.4; Sutherland, 18.785 Number theory I, Lecture 21 (Fall 2021), Definition 21.3.
Catalogue: nt-def-ray-class-field. -/
def Modulus.rayClassField (m : Modulus K) : IntermediateField K Ω :=
  classField K Ω (m.ideleUnitCongrSubgroup.map (QuotientGroup.mk' _))

/-- The data of Milne's Remark 3.20: ideals `a_i` whose classes decompose `Cl(K)` as `⊕_i ⟨[a_i]⟩`
(unique representation `c = ∏_i [a_i]^{e_i}`, `0 ≤ e_i < h_i = ord [a_i]`), generators `α_i` of
`a_i^{h_i}`, and chosen `h_i`-th roots of `α_i` in `Ω`.
Original citation: Milne (2020), Class Field Theory, Remark 3.20.
See more: Sharifi, Algebraic Number Theory, Definition 2.2.20; Sharifi, Abstract Algebra, Definition
11.9.26.
Catalogue: nt-con-an-explicit-extension-of-degree-dividing-h-principalizing-th. -/
structure PrincipalizingRadicals where
  /-- The index set of the cyclic summands. -/
  ι : Type
  /-- There are finitely many summands. -/
  [fintype : Fintype ι]
  /-- The ideals `a_i`. -/
  ideal : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ
  /-- `Cl(K) = ⊕_i ⟨[a_i]⟩`. -/
  existsUnique_repr (c : ClassGroup (𝓞 K)) : ∃! e : ∀ i, Fin (orderOf (ClassGroup.mk K (ideal i))),
    c = ∏ i, ClassGroup.mk K (ideal i) ^ (e i : ℕ)
  /-- The generators `α_i`. -/
  gen : ι → Kˣ
  /-- `a_i^{h_i} = (α_i)`. -/
  pow_eq (i : ι) : ideal i ^ orderOf (ClassGroup.mk K (ideal i)) = toPrincipalIdeal (𝓞 K) K (gen i)
  /-- The chosen roots `α_i^{1/h_i} ∈ Ω`. -/
  root : ι → Ω
  /-- `(α_i^{1/h_i})^{h_i} = α_i`. -/
  root_pow (i : ι) : root i ^ orderOf (ClassGroup.mk K (ideal i)) = algebraMap K Ω (gen i)

attribute [instance] PrincipalizingRadicals.fintype

variable {K Ω} in
/-- The field `L = K(α_i^{1/h_i} : i)` of Remark 3.20, in which every ideal of `K` becomes
principal.
Original citation: Milne (2020), Class Field Theory, Remark 3.20.
See more: Sharifi, Algebraic Number Theory, Definition 2.2.20; Sharifi, Abstract Algebra, Definition
11.9.26.
Catalogue: nt-con-an-explicit-extension-of-degree-dividing-h-principalizing-th. -/
def PrincipalizingRadicals.field (d : PrincipalizingRadicals K Ω) : IntermediateField K Ω :=
  IntermediateField.adjoin K (Set.range d.root)

end NumberField

end
