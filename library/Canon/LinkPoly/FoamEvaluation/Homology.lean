/-
The foam link homology of a drawn diagram.
-/
import Canon.LinkPoly.FoamEvaluation.Complex
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Foam link homology

The complex of a diagram over symmetric polynomials, its specialisation at `x₁ = … = x_N = 0`
with coefficients extended to a `k`-algebra `L`, the bigraded homology of both and homotopy
equivalences that keep the degrees.

## Main definitions

* `GlFoam.DrawnDiagram.complex`, `GlFoam.DrawnDiagram.specialComplex`: the two complexes.
* `GlFoam.DrawnDiagram.foamHomology`, `GlFoam.DrawnDiagram.specialHomology`: their homology.
* `GlFoam.DrawnDiagram.GradedHomotopyEquivalent`,
  `GlFoam.DrawnDiagram.SpecialHomotopyEquivalent`: homotopy equivalence of two diagrams.
* `GlFoam.DrawnDiagram.HasChainRank`: chains free of a given graded rank.
-/

open CategoryTheory TensorProduct

namespace GlFoam

set_option maxSynthPendingDepth 3

section Bigraded

variable {k A B : Type} [CommRing k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

/-- The map `f` sends what has degree `j` to what has degree `j`. -/
def KeepsDegree (f : A →ₗ[k] B) (P : ℤ → Submodule k A) (Q : ℤ → Submodule k B) : Prop :=
  ∀ j, (P j).map f ≤ Q j

/-- The homology in the bidegree `(i, j)` of maps `d i i'` between the modules `C i`, each graded
by `P i`: the cycles of degree `j` in `C i` divided by the images of degree `j` from `C (i - 1)`. -/
abbrev BigradedHomology {C : ℤ → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]
    (d : ∀ i i', C i →ₗ[k] C i') (P : ∀ i, ℤ → Submodule k (C i)) (i j : ℤ) : Type :=
  ↥(P i j ⊓ LinearMap.ker (d i (i + 1))) ⧸
    ((P (i - 1) j).map (d (i - 1) i)).comap (P i j ⊓ LinearMap.ker (d i (i + 1))).subtype

/-- Two successive maps that compose to zero do so after an extension of coefficients. -/
theorem baseChange_comp_eq_zero {C : Type} [AddCommGroup C] [Module k C] (L : Type) [CommRing L]
    [Algebra k L] (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : g.comp f = 0) :
    (g.baseChange L).comp (f.baseChange L) = 0 := by
  rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_zero]

end Bigraded

namespace DrawnDiagram

variable (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k]

/-- The bigraded complex of a drawn diagram: the cochain complex of modules over symmetric
polynomials, which squares to zero by `GlFoam.DrawnDiagram.differential_comp`, together with its
grading by `q`, the pieces `chainPart`, which have the shifts of the crossings and are kept by the
differential (`isComplex`).  It is the cube of resolutions with the equivariant functor of state
spaces at the vertices; its reduction at `x₁ = … = x_N = 0` is `specialComplex`, for `N = 3`,
integral coefficients and an uncoloured diagram Khovanov's complex
(`GlFoam.DrawnDiagram.exists_complex_khovanovComplex`).

In the grading of MWW, with the oriented resolutions in degree zero, the degrees are less by
`(N-1)w`, as they note after their crossing complexes: `GlFoam.DrawnDiagram.complex_snd_add_writhe`.

See more: mww-invariants-4-manifolds p.12
See more: robert-wagner-closed-formula-evaluation p.40
See more: robert-wagner-closed-formula-evaluation p.69
Convention: the equivariant sl_N complex of RW (p. 19, p. 69): state spaces over symmetric polynomials where a non-equivariant theory has its groups, as MWW allow (p. 10); those are the case x = 0, `specialComplex`; q as Khovanov–Rozansky's, differing from MWW's by a shift of magnitude (N-1)w. -/
noncomputable def complex : CochainComplex (ModuleCat (SymPoly N k)) ℤ ×
    ((i : ℤ) → ℤ → Submodule k (D.Chain N k i)) :=
  (CochainComplex.of (fun i => ModuleCat.of (SymPoly N k) (D.Chain N k i))
      (fun i => ModuleCat.ofHom (D.differential N k i (i + 1)))
      fun i => ModuleCat.hom_ext (D.differential_comp N k i),
    D.chainPart N k)

/-- The bigraded equivariant homology: the cycles of degree `j` in homological degree `i` of the
complex over symmetric polynomials modulo the boundaries of chains of degree `j`, a module over
`k`.  These groups are the homology of the complex with its grading: the homology in degree `i` is
the direct sum over `j` of the classes of its cycles of degree `j`, which are this group
(`GlFoam.DrawnDiagram.exists_isInternal_foamHomology`).  The chains are the foams out of the empty
web modulo those that pair to zero, on which a foam acts by composition; the non-equivariant groups
are `specialHomology`, which for `N = 3`, integral coefficients and an uncoloured diagram are those
of Khovanov: `GlFoam.DrawnDiagram.nonempty_specialHomology_equiv_khovanovComplex`.

See more: mww-invariants-4-manifolds p.12
See more: robert-wagner-closed-formula-evaluation p.40
See more: robert-wagner-closed-formula-evaluation p.69
Convention: the equivariant sl_N link homology of RW (p. 19, p. 69), over symmetric polynomials with coefficients in k, which is KhR of MWW in the equivariant framework of their remark (p. 10), the functor of state spaces being the one represented by the empty web; the degrees are those of `stateDegree` and `chainPart`, normalised as Khovanov–Rozansky's, which differ from MWW's by a shift of q of magnitude (N-1)w. -/
noncomputable def foamHomology (i j : ℤ) : ModuleCat k :=
  ModuleCat.of k (BigradedHomology (fun i i' => (D.differential N k i i').restrictScalars k)
    (D.chainPart N k) i j)

/-- The symmetric polynomials without constant term. -/
noncomputable def augmentationIdeal : Ideal (SymPoly N k) :=
  RingHom.ker ((MvPolynomial.constantCoeff (R := k) (σ := Fin N)).comp
    (MvPolynomial.symmetricSubalgebra (Fin N) k).val.toRingHom)

/-- The chains at `x₁ = … = x_N = 0`: the chains modulo the symmetric polynomials without
constant term. -/
abbrev ReducedChain (i : ℤ) : Type :=
  D.Chain N k i ⧸ augmentationIdeal N k • (⊤ : Submodule (SymPoly N k) (D.Chain N k i))

/-- The differential at `x₁ = … = x_N = 0`. -/
noncomputable def reducedDifferential (i i' : ℤ) :
    D.ReducedChain N k i →ₗ[SymPoly N k] D.ReducedChain N k i' :=
  Submodule.mapQ _ _ (D.differential N k i i') <| Submodule.map_le_iff_le_comap.1 <| by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top

variable (L : Type) [CommRing L] [Algebra k L]

/-- The chains at `x₁ = … = x_N = 0` with coefficients extended to the algebra `L`.  For `N = 3`,
`k = L = ℤ` and an uncoloured diagram `D` they are the terms of Khovanov's complex `F(D)`: the
combinations of foams from the empty web to the flattenings `D_J`, where a combination is zero when
its composites with all foams from `D_J` to the empty web evaluate to zero, with his degrees and his
differential (`KhovanovFoam.exists_specialChain_foams`,
`GlFoam.DrawnDiagram.exists_specialChain_equiv_khovanov`).

See more: khovanov-sl3-link-homology p.6
Convention: Khovanov's is the case N = 3, k = L = ℤ: chains modulo the symmetric polynomials without constant term, tensored with L. Their grading by j is a further structure, `specialPart` (the image of `chainPart`, which has the shifts), as `chainPart` is for `Chain`. -/
abbrev SpecialChain (i : ℤ) : Type := L ⊗[k] D.ReducedChain N k i

/-- The differential on these chains. -/
noncomputable def specialDifferential (i i' : ℤ) :
    D.SpecialChain N k L i →ₗ[L] D.SpecialChain N k L i' :=
  LinearMap.baseChange L ((D.reducedDifferential N k i i').restrictScalars k)

/-- The chains of degree `j` at `x₁ = … = x_N = 0`. -/
noncomputable def specialPart (i j : ℤ) : Submodule L (D.SpecialChain N k L i) :=
  ((D.chainPart N k i j).map
    ((Submodule.mkQ (augmentationIdeal N k •
      (⊤ : Submodule (SymPoly N k) (D.Chain N k i)))).restrictScalars k)).baseChange L

/-- The reduced differentials compose to zero when the differentials do. -/
theorem reducedDifferential_comp (h : IsGradedComplex (D.differential N k)
    (D.chainPart N k)) (i : ℤ) :
    (D.reducedDifferential N k (i + 1) (i + 1 + 1)).comp (D.reducedDifferential N k i (i + 1)) =
      0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  show Submodule.Quotient.mk ((D.differential N k (i + 1) (i + 1 + 1)).comp
    (D.differential N k i (i + 1)) x) = 0
  rw [h.1 i]
  rfl

/-- The specialised differentials compose to zero when the differentials do. -/
theorem specialDifferential_comp (h : IsGradedComplex (D.differential N k)
    (D.chainPart N k)) (i : ℤ) :
    (D.specialDifferential N k L (i + 1) (i + 1 + 1)).comp
      (D.specialDifferential N k L i (i + 1)) = 0 :=
  baseChange_comp_eq_zero (k := k) L _ _ <| LinearMap.ext fun x =>
    LinearMap.congr_fun (D.reducedDifferential_comp N k h i) x

/-- The differential at `x₁ = … = x_N = 0` keeps the degree `j`. -/
theorem map_specialDifferential_le (i j : ℤ) :
    (D.specialPart N k L i j).map (D.specialDifferential N k L i (i + 1)) ≤
      D.specialPart N k L (i + 1) j := by
  rw [specialPart, Submodule.baseChange_eq_span, Submodule.map_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  exact Submodule.tmul_mem_baseChange_of_mem _
    ⟨_, (D.isComplex N k).2.1 i j ⟨x, hx, rfl⟩, rfl⟩

/-- The complex at `x₁ = … = x_N = 0` with coefficients in `L`, a complex of graded modules given
by its piece in every degree `j`: the chains of degree `j` with the differential, which keeps it.
For `N = 3`, `k = L = ℤ` and an uncoloured diagram it is the part of degree `j` of Khovanov's
complex: the combinations of foams of this degree modulo those that evaluate to zero with all foams
out (`KhovanovFoam.exists_specialComplex_foams`,
`GlFoam.DrawnDiagram.exists_specialComplex_equiv_khovanov`).

See more: khovanov-sl3-link-homology p.27
See more: khovanov-sl3-link-homology p.6
Convention: the complex of graded groups is given degree by degree in `j`; Khovanov's is N = 3, k = L = ℤ, with the degrees of `chainPart`: his, the crossings he calls positive (Figure 8) having writhe -1, so that here positive ones lie in homological degrees 0, -1, negative in 0, 1. -/
noncomputable def specialComplex (j : ℤ) : CochainComplex (ModuleCat L) ℤ :=
  CochainComplex.of (fun i => ModuleCat.of L (D.specialPart N k L i j))
    (fun i => ModuleCat.ofHom ((D.specialDifferential N k L i (i + 1)).restrict
      fun x hx => D.map_specialDifferential_le N k L i j ⟨x, hx, rfl⟩))
    fun i => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (LinearMap.congr_fun (D.specialDifferential_comp N k L (D.isComplex N k) i) x.1))

/-- The bigraded link homology of a diagram at `x₁ = … = x_N = 0` with coefficients in `L`: the
cycles of degree `j` in homological degree `i` modulo the boundaries of chains of degree `j`.  For
`N = 3`, `k = L = ℤ` and an uncoloured diagram it is the homology of Khovanov's complex
(`GlFoam.DrawnDiagram.nonempty_specialHomology_equiv_khovanovComplex`).  For `N ≥ 1`, `k = ℤ`,
`L = ℚ` and the uncoloured diagram of a drawn link it is the homology that Khovanov and Rozansky
define by matrix factorizations (`Supplements.exists_specialHomology_equiv_linkHomology`).

See more: khovanov-sl3-link-homology p.6
Convention: Khovanov's positive crossing (Figure 8) has writhe -1, as in Khovanov–Rozansky, so for N = 3 these are his degrees: crossings of writhe 1, positive here, lie in homological degrees 0, -1 at q^(N-1), q^N, the others in 0, 1 at the inverse powers (the grading of chainPart); the differentials always form a complex (`isComplex`). -/
noncomputable def specialHomology (i j : ℤ) : ModuleCat L :=
  ModuleCat.of L (BigradedHomology (D.specialDifferential N k L) (D.specialPart N k L) i j)

/-- Two diagrams have complexes over symmetric polynomials that are chain homotopy equivalent by
maps and homotopies that keep the degree `j`: homotopy equivalent as complexes of graded modules.
For `k = ℤ` this says that there are chain maps of degree zero that are inverse to each other up to
homotopies of degree zero (`FoamCat.GradedChainMap.exists_isHomotopyInverse_iff`), and then the
homology of the diagrams is the same in every bidegree
(`GlFoam.DrawnDiagram.GradedHomotopyEquivalent.nonempty_foamHomology_equiv`).

See more: mww-invariants-4-manifolds p.12
See more: robert-wagner-closed-formula-evaluation p.39
See more: robert-wagner-closed-formula-evaluation p.69
Convention: the equivariant version, as for `complex`; the second grading is that of `chainPart`. -/
def GradedHomotopyEquivalent (D D' : DrawnDiagram) : Prop :=
  ∃ e : HomotopyEquiv (D.complex N k).1 (D'.complex N k).1,
    ∀ i,
      let f : D.Chain N k i →ₗ[SymPoly N k] D'.Chain N k i := (e.hom.f i).hom
      let g : D'.Chain N k i →ₗ[SymPoly N k] D.Chain N k i := (e.inv.f i).hom
      let u : D.Chain N k i →ₗ[SymPoly N k] D.Chain N k (i - 1) :=
        (e.homotopyHomInvId.hom i (i - 1)).hom
      let v : D'.Chain N k i →ₗ[SymPoly N k] D'.Chain N k (i - 1) :=
        (e.homotopyInvHomId.hom i (i - 1)).hom
      KeepsDegree (f.restrictScalars k) (D.chainPart N k i) (D'.chainPart N k i) ∧
        KeepsDegree (g.restrictScalars k) (D'.chainPart N k i) (D.chainPart N k i) ∧
        KeepsDegree (u.restrictScalars k) (D.chainPart N k i) (D.chainPart N k (i - 1)) ∧
        KeepsDegree (v.restrictScalars k) (D'.chainPart N k i) (D'.chainPart N k (i - 1))

/-- Two diagrams have complexes at `x₁ = … = x_N = 0` that are chain homotopy equivalent by maps
and homotopies that keep the degree `j`.  For `N = 3`, `k = L = ℤ` and uncoloured diagrams this says
that Khovanov's complexes are homotopy equivalent in every degree (theorem
`GlFoam.DrawnDiagram.specialHomotopyEquivalent_iff_khovanovComplex`).

See more: khovanov-sl3-link-homology p.6
Convention: Khovanov's complex is the case `x₁ = … = x_N = 0`, `N = 3`, `k = L = ℤ` of the equivariant one: chains modulo the symmetric polynomials without constant term, coefficients extended to `L`; the degrees are those of `specialHomology`. -/
def SpecialHomotopyEquivalent (D D' : DrawnDiagram) : Prop :=
  ∀ j, Nonempty (HomotopyEquiv (D.specialComplex N k L j) (D'.specialComplex N k L j))

end DrawnDiagram

/-- The chains of a diagram in homological degree `i` are, as a graded module over symmetric
polynomials with the variables in degree `2`, free of finite rank with graded rank `p`: in some
basis with degrees `deg` a chain has degree `j` exactly when every monomial `m` of its coordinate
at the element `l` has `deg l + 2 |m| = j`, and `p` is the sum of the `q ^ deg l`. Over an integral
domain, such as `ℤ`, the graded rank is the same over the ring of all polynomials, the scalars of
Robert and Wagner (`GlFoam.DrawnDiagram.hasChainRank_iff_allPolynomials`). For `N = 3`, `k = ℤ` and
an uncoloured diagram it is the graded rank of Khovanov's chain groups
(`GlFoam.DrawnDiagram.HasChainRank.finrank_khovanovComplex`). With rational coefficients there is
exactly one graded rank, the sum of the shifted MOY evaluations of the resolutions in degree `i`
(`GlFoam.DrawnDiagram.hasChainRank_iff_eq_sum`).

A crossing of writhe `1` is one of his `p_-`, and the degree `n` of `M{q ^ n}` is the degree `0`
of `M`.

See more: robert-wagner-closed-formula-evaluation p.39
See more: robert-wagner-closed-formula-evaluation p.40
See more: khovanov-sl3-link-homology p.27
Convention: scalars are symmetric polynomials; degree j counts as q^j, as for RW's shift M{q^n}; chains and degrees are `Chain`, `chainPart`: for N = 3, colour one, Khovanov's with his positive crossing (Figure 8) the writhe -1 one here, so writhe 1 has thick term in degree -1 at q^N, oriented in 0 at q^(N-1). -/
def DrawnDiagram.HasChainRank (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k] (i : ℤ)
    (p : LaurentPolynomial ℤ) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) (SymPoly N k) (D.Chain N k i)) (deg : Fin n → ℤ),
    (∀ (j : ℤ) (x : D.Chain N k i), x ∈ D.chainPart N k i j ↔
      ∀ l, ∀ m ∈ (b.repr x l).1.support, deg l + 2 * (m.degree : ℤ) = j) ∧
      p = ∑ l, LaurentPolynomial.T (deg l)

end GlFoam
