/-
Tests for foam link homology.
-/
import Canon.LinkPoly.FoamEvaluation.Homology
import Canon.LinkPoly.FoamEvaluation.ColouredInvariant.Sanity
import Canon.LinkPoly.FoamEvaluation.Complex.Sanity
import Canon.LinkPoly.FoamEvaluation.StateSpace.Sanity
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainPartInternal
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyWebPart
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebZero
import Canon.Lemmas.LinkPoly.FoamEvaluation.CurlReduced
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecial
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecialAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.PairShift
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedHomotopyComplex
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstMove
import Canon.Lemmas.LinkPoly.FoamEvaluation.RationalHomology
import Canon.LinkPoly.FoamEvaluation.Coded.Sanity
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceBraidlikeForms
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceOfMoves
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelPair
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdWord
import Canon.Lemmas.LinkPoly.FoamEvaluation.SameCode
import Canon.Lemmas.FurtherTheory.FoamComplexSigns
import Canon.Lemmas.FurtherTheory.FoamCurlMembranes
import Canon.Lemmas.ComplementaryLemmas.EmptyDiagramChain
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Tests for foam link homology

* The polynomials without constant term: every variable sum lies there, `1` does not.
* Without differentials the homology of a part is the part.
* A diagram without crossings is homotopy equivalent to itself.
* The chains are spanned by foams from the empty web, on which the differential composes with
  the step foams; at zero the complex gives back the complex of graded groups, and the bigraded
  homology summed over `j` is the homology of the complex.
* The complex categorifies the invariant and has the powers of `q` of the resolutions; for
  `gl_3` and colour one its terms have Khovanov's degrees and ranks.
* The complexes have the given differentials.  The empty diagram has homology in the bidegree
  `(0, 0)` before and after setting the variables to zero, and none in other homological degrees;
  before that its homology is the ring of symmetric polynomials, after it a line;
  it is not homotopy equivalent to a circle of a colour above `N`, whose state space is zero.
* At zero a symmetric polynomial acts on the chains by its constant term, and the chains of the
  empty diagram are the coefficients, over every ring.
* The unknot has for `gl_3` the graded rank `[3]`, and at zero homology of dimension one in each of
  the bidegrees `(0, 2)`, `(0, 0)`, `(0, -2)`.
* For `gl_2` the complexes of a positive curl have differentials that are not zero; at zero the
  chains of bidegree `(-1, 1)` go onto a line.
* At zero the pieces of the degrees `j` span and the differential keeps them; the complexes of
  the pieces have the bigraded homology.
* The differential is felt: for `gl_2` a positive curl has chains and no homology in the bidegree
  `(-1, 1)`, before and after setting the variables to zero.
* The graded rank of the chains is that of any homogeneous basis; for the empty diagram it is `1`
  and not `0`, for linked circles of colours `1` and `2` and `gl_2` it is `q⁻³ + q⁻¹` and not
  `q³ + q`.
* The homotopy equivalences are symmetric and transitive and keep the homology of each bidegree.
  Two circles of colours `1` and `2` for `gl_2` and the same circles linked differ by a power of
  `q` only, and are not equivalent.
* A positive curl is homotopy equivalent to the circle for every `N ≥ 2`, keeping the degrees; for
  `gl_2` the two complexes are not isomorphic.
* The maps of the complex: the unzip at a positive crossing, the zip at a negative one, both
  entering with `+` at a curl; of two crossings the step at the second takes the parity of the
  first.  For `gl_2` the terms of a positive curl have ranks `2` and `4`, the differential of a
  negative curl is not zero, and for `gl_4` both steps of a curl of colour `2` are not zero.
  A negative curl too is homotopy equivalent to the circle, and for colour one every Reidemeister
  move gives such an equivalence.
* The unknot and the positive kink: ranks of the chains, the homology left by the boundaries.
  Over `ℚ` the chains of a diagram have only one graded rank in each homological degree.
-/

namespace GlFoam.HomologyTest

set_option maxSynthPendingDepth 3
-- the modules of chains over symmetric polynomials are found late among the imported instances
set_option synthInstance.maxHeartbeats 100000

open DrawnDiagram Witness CategoryTheory TensorProduct LinkPoly Diagram

/-- The sum of the variables has no constant term. -/
theorem psum_mem_augmentation (N : ℕ) (k : Type) [CommRing k] :
    (⟨MvPolynomial.psum (Fin N) k 1, MvPolynomial.psum_isSymmetric _ _ _⟩ : SymPoly N k) ∈
      augmentationIdeal N k := by
  show MvPolynomial.constantCoeff (MvPolynomial.psum (Fin N) k 1) = 0
  simp [MvPolynomial.psum]

/-- `1` has a constant term. -/
theorem one_notMem_augmentation (N : ℕ) (k : Type) [CommRing k] [Nontrivial k] :
    (1 : SymPoly N k) ∉ augmentationIdeal N k := by
  show ¬ MvPolynomial.constantCoeff (1 : MvPolynomial (Fin N) k) = 0
  simp

/-- Without differentials the homology in a bidegree is the part of that bidegree. -/
theorem bigradedHomology_zero {k : Type} [CommRing k] {C : ℤ → Type} [∀ i, AddCommGroup (C i)]
    [∀ i, Module k (C i)] (P : ∀ i, ℤ → Submodule k (C i)) (i j : ℤ) :
    Nonempty (BigradedHomology (fun i i' => (0 : C i →ₗ[k] C i')) P i j ≃ₗ[k] P i j) := by
  have hB : ((P (i - 1) j).map (0 : C (i - 1) →ₗ[k] C i)).comap
      (P i j ⊓ LinearMap.ker (0 : C i →ₗ[k] C (i + 1))).subtype = ⊥ := by
    rw [Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨(Submodule.quotEquivOfEqBot _ hB).trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.ker_zero, inf_top_eq]))⟩

/-- The complex with the identity of `ℤ` from degree `0` to degree `1` and zero elsewhere has no
homology in degrees `0` and `1`, and `ℤ` in degree `2`. -/
theorem toy_homology :
    Subsingleton (BigradedHomology (C := fun _ => ℤ)
        (fun i i' =>
          if i = 0 ∧ i' = 1 then (LinearMap.id : ℤ →ₗ[ℤ] ℤ) else 0)
        (fun _ _ => ⊤) 0 0) ∧
      Subsingleton (BigradedHomology (C := fun _ => ℤ)
        (fun i i' =>
          if i = 0 ∧ i' = 1 then (LinearMap.id : ℤ →ₗ[ℤ] ℤ) else 0)
        (fun _ _ => ⊤) 1 0) ∧
      Nontrivial (BigradedHomology (C := fun _ => ℤ)
        (fun i i' =>
          if i = 0 ∧ i' = 1 then (LinearMap.id : ℤ →ₗ[ℤ] ℤ) else 0)
        (fun _ _ => ⊤) 2 0) := by
  refine ⟨⟨fun a b => ?_⟩, ⟨fun a b => ?_⟩, ?_⟩
  · induction a using Submodule.Quotient.induction_on with | _ x => ?_
    induction b using Submodule.Quotient.induction_on with | _ y => ?_
    have hx := x.2.2
    have hy := y.2.2
    simp at hx hy
    exact congrArg _ (hx.trans hy.symm)
  · induction a using Submodule.Quotient.induction_on with | _ x => ?_
    induction b using Submodule.Quotient.induction_on with | _ y => ?_
    rw [Submodule.Quotient.eq]
    exact ⟨(x : ℤ) - y, trivial, by simp⟩
  · refine ⟨Submodule.Quotient.mk ⟨1, trivial, by simp⟩, 0, fun e => ?_⟩
    rw [Submodule.Quotient.mk_eq_zero] at e
    obtain ⟨z, -, hz⟩ := e
    simp at hz

/-- The zero map keeps every degree, and the identity does not carry everything to nothing. -/
theorem keepsDegree_zero_and_not :
    KeepsDegree (0 : ℤ →ₗ[ℤ] ℤ) (fun _ => ⊤) (fun _ => ⊥) ∧
      ¬ KeepsDegree (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (fun _ => ⊤) (fun _ => ⊥) := by
  refine ⟨fun j => by simp, fun h => ?_⟩
  have := h 0 ⟨(1 : ℤ), trivial, rfl⟩
  simp at this

/-- The identity does not carry the degree `0` to the degree `1`. -/
theorem not_keepsDegree_shift :
    ¬ KeepsDegree (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (fun j => if j = 0 then ⊤ else ⊥)
      (fun j => if j = 1 then ⊤ else ⊥) := fun h => by
  have := h 0 ⟨(1 : ℤ), by simp, rfl⟩
  simp at this

/-- The circle without crossings is homotopy equivalent to itself. -/
theorem circle_equivalent (N k₀ : ℕ) (hk : 0 < k₀) (k : Type) [CommRing k] :
    GradedHomotopyEquivalent N k (circleDiagram k₀ hk) (circleDiagram k₀ hk) := by
  refine ⟨HomotopyEquiv.refl _, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals rintro j _ ⟨x, hx, rfl⟩
  · exact hx
  · exact hx
  · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

theorem emptyDiagram_resolution (r : emptyDiagram.State) :
    emptyDiagram.resolution r = PlaneWeb.empty :=
  have : IsEmpty (Fin (emptyDiagram.numEdges + emptyDiagram.numCrossings * 8)) :=
    ⟨fun i => i.elim0⟩
  PlaneWeb.eq_empty (Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty (emptyDiagram.present r)))

variable (N : ℕ) (k : Type) [CommRing k]

theorem exists_unit_class {Γ : PlaneWeb} (h : Γ = PlaneWeb.empty) :
    ∃ x, x ∈ StateSpace.part N k Γ 0 ∧
      ∃ φ : StateSpace N k Γ →ₗ[SymPoly N k] SymPoly N k, φ x = 1 := by
  subst h
  refine ⟨StateSpace.foamClass N k emptyBetween, ?_, StateSpace.emptyPairing N k,
    StateSpace.emptyPairing_empty N k⟩
  simpa using StateSpaceTest.smul_mem_part N k 1 0 (MvPolynomial.isHomogeneous_one _ _)

theorem exists_unit_chain :
    ∃ x, x ∈ emptyDiagram.chainPart N k 0 0 ∧
      ∃ φ : emptyDiagram.Chain N k 0 →ₗ[SymPoly N k] SymPoly N k, φ x = 1 := by
  choose x hx φ hφ using fun r : {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} =>
    exists_unit_class N k (emptyDiagram_resolution r.1)
  refine ⟨x, fun r _ => ?_, (φ ⟨fun c => c.elim0, ?_⟩).comp (LinearMap.proj _), hφ _⟩
  · have : emptyDiagram.stateShift N r.1 = 0 := by simp [stateShift]
    simpa [this] using hx r
  · simp [stateDegree]

/-- The differential of a diagram without crossings is zero. -/
theorem differential_of_crossingless (D : DrawnDiagram) (h : D.numCrossings = 0) (i i' : ℤ) :
    D.differential N k i i' = 0 := by
  classical
  have : IsEmpty (Fin D.numCrossings) := ⟨fun c => absurd c.isLt (by omega)⟩
  refine LinearMap.ext fun x => funext fun r' => ?_
  simp only [differential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [transition, Finset.univ_eq_empty, Finset.sum_empty, LinearMap.zero_apply]

theorem emptyDiagram_isComplex : IsGradedComplex (emptyDiagram.differential N k)
    (emptyDiagram.chainPart N k) := by
  refine ⟨fun i => ?_, fun i j => ?_, emptyDiagram.isInternal_chainPart N k,
    fun i i' _ => differential_of_crossingless N k _ rfl i i'⟩ <;>
    rw [differential_of_crossingless N k _ rfl]
  · exact LinearMap.zero_comp _
  · rintro _ ⟨x, -, rfl⟩
    exact Submodule.zero_mem _

/-- The complex has the differential of the diagram. -/
theorem complex_d (D : DrawnDiagram) (i : ℤ) :
    ((D.complex N k).1.d i (i + 1)).hom = D.differential N k i (i + 1) := by
  simp [DrawnDiagram.complex]
  rfl

/-- The complex carries the grading by `q`: in every homological degree the chains are the direct
sum of the pieces, and the differential keeps them. -/
theorem complex_grading (D : DrawnDiagram) (i : ℤ) :
    DirectSum.IsInternal ((D.complex N k).2 i) ∧
      ∀ j, ∀ x ∈ (D.complex N k).2 i j,
        ((D.complex N k).1.d i (i + 1)).hom x ∈ (D.complex N k).2 (i + 1) j := by
  refine ⟨D.isInternal_chainPart N k i, fun j x hx => ?_⟩
  rw [complex_d]
  exact (D.isComplex N k).2.1 i j ⟨x, hx, rfl⟩

/-- The complex at zero has the differential at zero. -/
theorem specialComplex_d (D : DrawnDiagram) (L : Type) [CommRing L] [Algebra k L] (j i : ℤ)
    (x : D.specialPart N k L i j) :
    Subtype.val (((D.specialComplex N k L j).d i (i + 1)).hom x) =
      D.specialDifferential N k L i (i + 1) x.1 := by
  simp only [DrawnDiagram.specialComplex, CochainComplex.of_d]
  rfl

open Classical in
/-- The chains are those of the functor that takes a web to the foams from the empty web to it:
they are spanned by the classes of such foams at single resolutions, and the differential composes
such a foam with the foams of the steps, with their signs. -/
theorem chains_of_foams (D : DrawnDiagram) (i : ℤ) :
    Submodule.span (SymPoly N k) (⋃ r : {r : D.State // D.stateDegree r = i},
        Set.range fun F : FoamBetween PlaneWeb.empty (D.resolution r.1) =>
          ((Pi.single r (StateSpace.foamClass N k F) : D.Chain N k i))) = ⊤ ∧
      ∀ (r : {r : D.State // D.stateDegree r = i})
        (F : FoamBetween PlaneWeb.empty (D.resolution r.1))
        (r' : {r : D.State // D.stateDegree r = i + 1}),
        ((D.complex N k).1.d i (i + 1)).hom (Pi.single r (StateSpace.foamClass N k F)) r' =
          ∑ c, if h : D.IsStepAt c r.1 r'.1 then
            D.stepSign c r.1 • StateSpace.foamClass N k (F.stack (D.stepFoam h)) else 0 := by
  refine ⟨eq_top_iff.2 fun x _ => ?_, fun r F r' => ?_⟩
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun r _ => ?_
    generalize x r = y
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, Pi.single_add]
      exact Submodule.add_mem _ hu hv
    | single F a =>
      rw [show (Submodule.Quotient.mk (Finsupp.single F a) : StateSpace N k _) =
          a • StateSpace.foamClass N k F by
        rw [StateSpace.foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single', mul_one]]
      rw [← LinearMap.single_apply (R := SymPoly N k), map_smul]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_iUnion.2 ⟨r, F, rfl⟩))
  · rw [complex_d]
    show D.differential N k i (i + 1) (Pi.single r (StateSpace.foamClass N k F)) r' = _
    simp only [differential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single r (fun s _ hs => by rw [Pi.single_eq_of_ne hs, map_zero])
      (fun h => absurd (Finset.mem_univ r) h), Pi.single_eq_same, transition]
    rw [LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [LinearMap.smul_apply, StateSpace.foamMap_foamClass]
    · rfl

/-- At `x₁ = … = x_N = 0` the complex over symmetric polynomials gives back the complex of graded
groups: this is spanned in degree `j` by the `c ⊗ [x]` with `x` of degree `j` in the complex, and
its differential sends `c ⊗ [x]` to `c ⊗ [d x]`. -/
theorem complex_at_zero (D : DrawnDiagram) (L : Type) [CommRing L] [Algebra k L] (i j : ℤ) :
    D.specialPart N k L i j =
        Submodule.span L {z | ∃ x ∈ (D.complex N k).2 i j, ∃ c : L,
          c ⊗ₜ[k] (Submodule.Quotient.mk x : D.ReducedChain N k i) = z} ∧
      ∀ (c : L) (x : D.Chain N k i)
        (h : c ⊗ₜ[k] (Submodule.Quotient.mk x : D.ReducedChain N k i) ∈ D.specialPart N k L i j),
        Subtype.val (((D.specialComplex N k L j).d i (i + 1)).hom ⟨_, h⟩) =
          c ⊗ₜ[k] (Submodule.Quotient.mk (((D.complex N k).1.d i (i + 1)).hom x) :
            D.ReducedChain N k (i + 1)) := by
  refine ⟨le_antisymm ?_ (Submodule.span_le.2 ?_), fun c x h => ?_⟩
  · rw [specialPart, Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨x, hx, 1, rfl⟩
  · rintro _ ⟨x, hx, c, rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem _ ⟨x, hx, rfl⟩
  · rw [specialComplex_d, complex_d]
    rfl

set_option synthInstance.maxHeartbeats 100000 in
/-- The bigraded homology is that of the complex: summed over `j` it is the homology of the
complex of modules in homological degree `i`. -/
theorem foamHomology_splits (D : DrawnDiagram) (i : ℤ) :
    Nonempty ((DirectSum ℤ fun j => D.foamHomology N k i j) ≃+ (D.complex N k).1.homology i) := by
  obtain ⟨e⟩ := ComplexTest.cohomology_splits (D.isComplex N k) i
  refine ⟨e.toAddEquiv.trans ?_⟩
  have hd : ∀ a b, a + 1 = b → ((D.complex N k).1.d a b).hom = D.differential N k a b := by
    rintro a b rfl
    exact complex_d N k D a
  let S := (D.complex N k).1.sc' (i - 1) i (i + 1)
  have hg : S.g.hom = D.differential N k i (i + 1) := hd i (i + 1) rfl
  have hf : S.f.hom = D.differential N k (i - 1) i := hd (i - 1) i (by omega)
  let g := (HomologicalComplex.homologyIsoSc' (D.complex N k).1 (i - 1) i (i + 1) (by simp)
    (by simp)).trans S.moduleCatHomologyIso
  refine AddEquiv.trans ?_ g.toLinearEquiv.symm.toAddEquiv
  let z : ↥(LinearMap.ker ((D.differential N k i (i + 1)).restrictScalars k)) ≃+
      ↥(LinearMap.ker S.g.hom) :=
    { toFun := fun x => ⟨x.1, LinearMap.mem_ker.2 ((LinearMap.congr_fun hg x.1).trans x.2)⟩
      invFun := fun x => ⟨x.1, (LinearMap.congr_fun hg x.1).symm.trans x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine QuotientAddGroup.congr _ _ z ?_
  ext y
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
    LinearMap.mem_range]
  constructor
  · rintro ⟨x, ⟨w, hw⟩, rfl⟩
    exact ⟨w, Subtype.ext ((LinearMap.congr_fun hf w).trans hw)⟩
  · rintro ⟨w, hw⟩
    refine ⟨z.symm y, ⟨w, ?_⟩, z.apply_symm_apply y⟩
    exact (LinearMap.congr_fun hf w).symm.trans (congrArg Subtype.val hw)

theorem nontrivial_bigradedHomology {k : Type} [CommRing k] {C : ℤ → Type}
    [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] {d : ∀ i i', C i →ₗ[k] C i'}
    {P : ∀ i, ℤ → Submodule k (C i)} (hd : ∀ i i', d i i' = 0) {i j : ℤ} {x : C i}
    (hP : x ∈ P i j) (hx : x ≠ 0) : Nontrivial (BigradedHomology d P i j) := by
  refine ⟨Submodule.Quotient.mk ⟨x, hP, by simp [hd]⟩, 0, fun e => hx ?_⟩
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, hd, Submodule.map_zero,
    Submodule.mem_bot] at e
  exact e

/-- The empty diagram has homology in the bidegree `(0, 0)`. -/
theorem foamHomology_empty_nontrivial [Nontrivial k] :
    Nontrivial (emptyDiagram.foamHomology N k 0 0) := by
  obtain ⟨x, hx, φ, hφ⟩ := exists_unit_chain N k
  refine nontrivial_bigradedHomology (C := emptyDiagram.Chain N k)
    (d := fun i i' => (emptyDiagram.differential N k i i').restrictScalars k)
    (P := emptyDiagram.chainPart N k) (fun i i' => ?_) hx fun e =>
    one_ne_zero (α := SymPoly N k) ?_
  · rw [differential_of_crossingless N k _ rfl]; rfl
  · rw [← hφ, e, map_zero]

/-- A diagram without crossings has no chains in degrees other than zero. -/
theorem chain_subsingleton (D : DrawnDiagram) (h : D.numCrossings = 0) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (D.Chain N k i) := by
  have : IsEmpty (Fin D.numCrossings) := ⟨fun c => absurd c.isLt (by omega)⟩
  have : IsEmpty {r : D.State // D.stateDegree r = i} :=
    ⟨fun r => hi (r.2.symm.trans (by simp [stateDegree, Finset.univ_eq_empty]))⟩
  infer_instance

/-- The empty diagram has no homology in homological degrees other than zero. -/
theorem foamHomology_empty_subsingleton {i : ℤ} (hi : i ≠ 0) (j : ℤ) :
    Subsingleton (emptyDiagram.foamHomology N k i j) := by
  have := chain_subsingleton N k emptyDiagram rfl hi
  exact (Submodule.Quotient.mk_surjective _).subsingleton

/-- The unit chain is not zero at `x₁ = … = x_N = 0`. -/
theorem reduced_ne_zero [Nontrivial k] {i : ℤ} {D : DrawnDiagram} {x : D.Chain N k i}
    {φ : D.Chain N k i →ₗ[SymPoly N k] SymPoly N k} (h : φ x = 1) :
    (Submodule.Quotient.mk x : D.ReducedChain N k i) ≠ 0 := by
  intro e
  rw [Submodule.Quotient.mk_eq_zero] at e
  refine one_notMem_augmentation N k (h ▸ ?_)
  refine Submodule.smul_induction_on (p := fun y => φ y ∈ augmentationIdeal N k) e
    (fun a ha y _ => ?_) fun y z hy hz => ?_
  · rw [map_smul]
    exact Ideal.mul_mem_right _ _ ha
  · rw [map_add]
    exact Ideal.add_mem _ hy hz

/-- The chain at zero with coefficients in `k` of a unit chain. -/
theorem exists_special_chain [Nontrivial k] :
    ∃ x : emptyDiagram.SpecialChain N k k 0,
      x ∈ emptyDiagram.specialPart N k k 0 0 ∧ x ≠ 0 := by
  obtain ⟨x, hx, φ, hφ⟩ := exists_unit_chain N k
  refine ⟨1 ⊗ₜ Submodule.Quotient.mk x, Submodule.tmul_mem_baseChange_of_mem _ ⟨x, hx, rfl⟩,
    fun e => reduced_ne_zero N k hφ ?_⟩
  have e' := congrArg (TensorProduct.lid k (emptyDiagram.ReducedChain N k 0)) e
  simpa using e'

set_option maxHeartbeats 400000 in
theorem specialDifferential_of_crossingless (D : DrawnDiagram) (L : Type) [CommRing L]
    [Algebra k L] (h : D.numCrossings = 0) (i i' : ℤ) :
    D.specialDifferential N k L i i' = 0 := by
  have e : (D.reducedDifferential N k i i').restrictScalars k = 0 := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    show Submodule.Quotient.mk (D.differential N k i i' x) = 0
    rw [differential_of_crossingless N k D h]
    rfl
  refine LinearMap.ext fun y => ?_
  induction y using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a b =>
    show a ⊗ₜ[k] ((D.reducedDifferential N k i i').restrictScalars k) b = 0
    rw [e, LinearMap.zero_apply, TensorProduct.tmul_zero]
  | add a b ha hb => exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero _))

/-- The empty diagram has homology at zero in the bidegree `(0, 0)`. -/
theorem specialHomology_empty_nontrivial [Nontrivial k] :
    Nontrivial (emptyDiagram.specialHomology N k k 0 0) := by
  obtain ⟨x, hx, hne⟩ := exists_special_chain N k
  exact nontrivial_bigradedHomology (C := emptyDiagram.SpecialChain N k k)
    (d := emptyDiagram.specialDifferential N k k) (P := emptyDiagram.specialPart N k k)
    (specialDifferential_of_crossingless N k emptyDiagram k rfl) hx hne

/-- The circle without crossings is homotopy equivalent to itself at zero. -/
theorem circle_specialEquivalent (k₀ : ℕ) (hk : 0 < k₀) (L : Type) [CommRing L] [Algebra k L] :
    SpecialHomotopyEquivalent N k L (circleDiagram k₀ hk) (circleDiagram k₀ hk) := by
  exact fun j => ⟨HomotopyEquiv.refl _⟩

/-- A web with a segment thicker than `N` has the state space zero. -/
theorem subsingleton_stateSpace {Γ : PlaneWeb} (e : Fin Γ.numEdges) (h : N < Γ.thickness e) :
    Subsingleton (StateSpace N k Γ) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun u hu => ?_)
  clear hu
  rw [LinearMap.mem_ker]
  refine LinearMap.ext fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => rw [map_add, hv, hv', map_add]
  | single G b =>
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => rw [map_add, LinearMap.add_apply, hu, hu']; simp
    | single F a =>
      have hF := FoamBetween.isClosed_stack F G
      have : IsEmpty (Colouring N (F.stack G).toFoam) := ⟨fun c => by
        have hc := (F.card_topPigments (F.lowerColouring G c) e).symm.le.trans
          (Finset.card_le_univ _)
        rw [Fintype.card_fin] at hc
        omega⟩
      have h0 : (F.stack G).toDecoratedFoam.integralValue N = 0 := by
        refine DecoratedFoam.integralValue_eq _ N hF 0 ?_
        rw [DecoratedFoam.evaluation, Finset.univ_eq_empty, Finset.sum_empty]
        exact map_zero _
      have h1 : (F.stack G).toDecoratedFoam.polynomialValue N k = 0 := by
        refine Subtype.ext ?_
        show MvPolynomial.map (Int.castRingHom k)
          ((F.stack G).toDecoratedFoam.integralValue N).1 = 0
        rw [h0]
        exact map_zero _
      simp [foamPairing, h1]

/-- A diagram without crossings with all colours above `N` has no chains. -/
theorem chain_subsingleton_of_colour (D : DrawnDiagram) (h : D.numCrossings = 0)
    (e₀ : Fin D.numEdges) (hc : ∀ e, N < D.colour e) (i : ℤ) :
    Subsingleton (D.Chain N k i) := by
  have hp : ∀ e, D.IsPlain e := fun e c => absurd c.isLt (by omega)
  have : ∀ r : {r : D.State // D.stateDegree r = i},
      Subsingleton (StateSpace N k (D.resolution r.1)) := by
    intro r
    have hne : ∀ e, D.colour e ≠ 0 := fun e => (D.colour_pos e).ne'
    have hpos : 0 < (D.present r.1).card := Finset.card_pos.2
      ⟨D.pieceNumber (Sum.inl e₀), by simp [present, pieceThickness, hp, hne]⟩
    refine subsingleton_stateSpace N k (Γ := D.resolution r.1) ⟨0, hpos⟩ ?_
    show N < D.pieceThickness r.1 (D.pieceAt r.1 ⟨0, hpos⟩)
    rcases D.pieceAt r.1 ⟨0, hpos⟩ with e | x
    · simpa [pieceThickness, hp] using hc e
    · exact absurd x.1.isLt (by omega)
  exact ⟨fun x y => funext fun r => (this r).elim _ _⟩

/-- The chains of a circle of a colour above `N` are zero. -/
theorem circle_chain_subsingleton (i : ℤ) :
    Subsingleton (Chain (circleDiagram (N + 1) N.succ_pos) N k i) :=
  chain_subsingleton_of_colour N k _ rfl (0 : Fin 3) (fun _ => N.lt_succ_self) i

theorem isEmpty_homotopyEquiv {R : Type} [Ring R] (C C' : CochainComplex (ModuleCat.{0} R) ℤ)
    (hd : ∀ i j, C.d i j = 0) (i : ℤ) (hs : Subsingleton (C'.X i)) (x : C.X i) (hx : x ≠ 0) :
    IsEmpty (HomotopyEquiv C C') := by
  refine ⟨fun e => hx ?_⟩
  have h := congrArg (fun m => m.hom x) (e.homotopyHomInvId.comm i)
  simp [dNext, prevD, hd, Subsingleton.elim ((e.hom.f i).hom x) 0] at h
  exact h.symm

/-- The empty diagram is not homotopy equivalent to a circle of a colour above `N`. -/
theorem not_gradedEquivalent [Nontrivial k] :
    ¬ GradedHomotopyEquivalent N k emptyDiagram (circleDiagram (N + 1) N.succ_pos) := by
  rintro ⟨e, -⟩
  obtain ⟨x, -, φ, hφ⟩ := exists_unit_chain N k
  refine (isEmpty_homotopyEquiv _ _ (fun i j => ?_) 0
    (circle_chain_subsingleton N k 0) x fun hx => one_ne_zero (α := SymPoly N k) ?_).false e
  · by_cases hij : i + 1 = j
    · subst hij
      refine ModuleCat.hom_ext ?_
      rw [complex_d, differential_of_crossingless N k _ rfl]
      rfl
    · exact HomologicalComplex.shape _ i j hij
  · rw [← hφ, show x = 0 from hx, map_zero]

/-- The empty diagram is not homotopy equivalent at zero to a circle of a colour above `N`. -/
theorem not_specialEquivalent [Nontrivial k] :
    ¬ SpecialHomotopyEquivalent N k k emptyDiagram (circleDiagram (N + 1) N.succ_pos) := by
  intro he
  obtain ⟨e⟩ := he 0
  obtain ⟨x, hm, hx⟩ := exists_special_chain N k
  have := circle_chain_subsingleton N k 0
  have : Subsingleton (ReducedChain (circleDiagram (N + 1) N.succ_pos) N k 0) :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  have : Subsingleton (SpecialChain (circleDiagram (N + 1) N.succ_pos) N k k 0) := inferInstance
  have hs : Subsingleton ((circleDiagram (N + 1) N.succ_pos).specialPart N k k 0 0) := inferInstance
  refine (isEmpty_homotopyEquiv _ _ (fun i j => ?_) 0 hs
    (⟨x, hm⟩ : emptyDiagram.specialPart N k k 0 0) fun e0 => hx (congrArg Subtype.val e0)).false e
  by_cases hij : i + 1 = j
  · subst hij
    refine ModuleCat.hom_ext (LinearMap.ext fun y => Subtype.ext ?_)
    refine (specialComplex_d N k _ k 0 i y).trans ?_
    rw [specialDifferential_of_crossingless N k _ k rfl]
    rfl
  · exact HomologicalComplex.shape _ i j hij

/-- A diagram without crossings has the graded rank zero in degrees other than zero. -/
theorem chainRank_zero {i : ℤ} (hi : i ≠ 0) : emptyDiagram.HasChainRank N k i 0 := by
  have := chain_subsingleton N k emptyDiagram rfl hi
  exact ⟨0, Module.Basis.empty _, Fin.elim0, fun j x => ⟨fun _ l => l.elim0,
    fun _ => by rw [Subsingleton.elim x 0]; exact zero_mem _⟩, by simp⟩

/-- The chains of the empty diagram in degree zero do not have the rank zero. -/
theorem not_chainRank_zero [Nontrivial k] : ¬ emptyDiagram.HasChainRank N k 0 0 := by
  rintro ⟨n, b, deg, -, h⟩
  obtain ⟨x, -, φ, hφ⟩ := exists_unit_chain N k
  have e : ∀ j, LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
      (LaurentPolynomial.T j : LaurentPolynomial ℤ) = 1 := fun j => by
    simp [LaurentPolynomial.eval₂_T]
  have h' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  simp only [map_zero, map_sum, e, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h'
  obtain rfl : n = 0 := by exact_mod_cast h'.symm
  refine one_ne_zero (α := SymPoly N k) ?_
  rw [← hφ, (b.repr.map_eq_zero_iff).1 (Subsingleton.elim (b.repr x) 0), map_zero]


/-- The chains of the empty diagram have the graded rank `1` in the degree `0`. -/
theorem empty_chainRank (N : ℕ) : emptyDiagram.HasChainRank N ℚ 0 1 := by
  have h : ∀ r : emptyDiagram.State, HasHomogeneousBasis N (emptyDiagram.resolution r) :=
    fun r => by
      rw [emptyDiagram_resolution]
      exact HasDualFamilies.hasHomogeneousBasis (hasDualFamilies_empty N)
  have key := hasChainRank_chainRank (D := emptyDiagram) (N := N) h (i := 0)
  have e : emptyDiagram.chainRank N 0 = 1 := by
    have hu : (Finset.univ : Finset {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0}) =
        {⟨fun c => c.elim0, by simp [stateDegree]⟩} :=
      Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_univ _, fun r _ => Subtype.ext (funext fun c => c.elim0)⟩
    rw [chainRank, hu, Finset.sum_singleton]
    rw [emptyDiagram_resolution]
    simp [stateShift, moyEvaluation_empty]
  rwa [e] at key

/-- Free of a graded rank means: free on homogeneous chains whose degrees add up to it. -/
theorem hasChainRank_iff_homogeneousBasis (D : DrawnDiagram) (i : ℤ) (p : LaurentPolynomial ℤ) :
    D.HasChainRank N k i p ↔ ∃ (n : ℕ) (b : Module.Basis (Fin n) (SymPoly N k) (D.Chain N k i))
      (deg : Fin n → ℤ), (∀ a, b a ∈ D.chainPart N k i (deg a)) ∧
        p = ∑ a, LaurentPolynomial.T (deg a) :=
  ⟨fun ⟨n, b, deg, hb, hp⟩ => ⟨n, b, deg, D.mem_chainPart_of_repr N k b deg hb, hp⟩,
    fun ⟨n, b, deg, hb, hp⟩ => ⟨n, b, deg, D.mem_chainPart_iff_repr N k b deg hb, hp⟩⟩

/-- In a homogeneous basis the coordinates of a chain of degree `j` vanish at zero away from
`j`. -/
theorem constantCoeff_repr_eq_zero (D : DrawnDiagram) {i j : ℤ} {n : ℕ}
    (b : Module.Basis (Fin n) (SymPoly N k) (D.Chain N k i)) (deg : Fin n → ℤ)
    (hb : ∀ (j : ℤ) (x : D.Chain N k i), x ∈ D.chainPart N k i j ↔
      ∀ l, ∀ m ∈ (b.repr x l).1.support, deg l + 2 * (m.degree : ℤ) = j) {x : D.Chain N k i}
    (hx : x ∈ D.chainPart N k i j) (a : Fin n) (ha : deg a ≠ j) :
    MvPolynomial.constantCoeff (b.repr x a).1 = 0 := by
  by_contra h
  refine ha ?_
  have := (hb j x).1 hx a 0 (MvPolynomial.mem_support_iff.2 h)
  simpa using this

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 400000 in
/-- Over `ℚ` the chains in one homological degree have only one graded rank. -/
theorem chainRank_unique (D : DrawnDiagram) (i : ℤ) {p p' : LaurentPolynomial ℤ}
    (h : D.HasChainRank N ℚ i p) (h' : D.HasChainRank N ℚ i p') : p = p' := by
  classical
  obtain ⟨n, b, deg, hb, rfl⟩ := h
  obtain ⟨n', b', deg', hb', rfl⟩ := h'
  have key : ∀ {m : ℕ} (c : Module.Basis (Fin m) (SymPoly N ℚ) (D.Chain N ℚ i)) (d : Fin m → ℤ),
      (∀ (j : ℤ) (x : D.Chain N ℚ i), x ∈ D.chainPart N ℚ i j ↔
        ∀ l, ∀ m ∈ (c.repr x l).1.support, d l + 2 * (m.degree : ℤ) = j) → ∀ j,
        Module.finrank ℚ ((D.chainPart N ℚ i j).map
          ((Submodule.mkQ (RingHom.ker (evalZero N ℚ).toRingHom •
            (⊤ : Submodule (SymPoly N ℚ) (D.Chain N ℚ i)))).restrictScalars ℚ)) =
          (Finset.univ.filter fun a => d a = j).card := fun c d hc j =>
    finrank_map_mkQ_smul_top c (evalZero N ℚ) _ _
      (fun a ha => (Finset.mem_filter.1 ha).2 ▸ D.mem_chainPart_of_repr N ℚ c d hc a)
      fun x hx a ha => constantCoeff_repr_eq_zero N ℚ D c d hc hx a fun e =>
        ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, e⟩)
  have hT : ∀ {m : ℕ} (d : Fin m → ℤ) (j : ℤ),
      (∑ a, LaurentPolynomial.T (d a) : LaurentPolynomial ℤ).coeff j =
        (Finset.univ.filter fun a => d a = j).card := fun d j => by
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finset.sum_apply', Finsupp.single_apply, Finset.sum_boole]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  rw [hT, hT, ← key b deg hb j, ← key b' deg' hb' j]

open Classical in
/-- At a positive curl for `gl_2` the chains of bidegree `(-1, 1)` are the multiples of one, whose
boundary has a constant term under some functional. -/
theorem curl_lowest : ∃ x ∈ (curl true 1 one_pos).chainPart 2 ℚ (-1) 1,
    (∀ y ∈ (curl true 1 one_pos).chainPart 2 ℚ (-1) 1, ∃ t : ℚ, y = t • x) ∧
    ∃ ψ : (curl true 1 one_pos).Chain 2 ℚ 0 →ₗ[SymPoly 2 ℚ] SymPoly 2 ℚ,
      MvPolynomial.constantCoeff (ψ ((curl true 1 one_pos).differential 2 ℚ (-1) 0 x)).1 ≠ 0 := by
  let D := curl true 1 one_pos
  have hp := (ComplexTest.curl_isPositive true (0 : Fin 1)).2 rfl
  have hstep := (ComplexTest.positive_step (0 : Fin 1)).1
  obtain ⟨x, hx, hspan, φ, hφ⟩ := CurlZip.exists_lowest (r := ComplexTest.thick true)
    (r' := ComplexTest.smoothing true) (c := (0 : Fin 1)) rfl rfl
    (D.isSquareStep_resolution_symm (fun d hd => (hstep.1 d hd).symm) ((if_pos hp).mp hstep.2))
    (D.isSquareStep_resolution (fun d hd => (hstep.1 d hd).symm) ((if_pos hp).mp hstep.2))
    (Or.inr rfl) (Or.inl rfl)
  let r₀ : {r : D.State // D.stateDegree r = -1} := ⟨ComplexTest.thick true, by
    simp [D, stateDegree, crossingSign, ComplexTest.curl_isPositive, ComplexTest.thick]⟩
  let r₁ : {r : D.State // D.stateDegree r = 0} := ⟨ComplexTest.smoothing true, by
    simp [D, stateDegree, ComplexTest.smoothing]⟩
  have huniq : ∀ r, r = r₀ := fun r => by
    refine Subtype.ext (funext fun c => Fin.ext ?_)
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim _ _
    have h := r.2
    simp [D, stateDegree, crossingSign, ComplexTest.curl_isPositive] at h
    simp [r₀, ComplexTest.thick]
    omega
  have hs : D.stateShift 2 r₀.1 = 2 := by
    simp [D, r₀, stateShift, baseShift, crossingSign, ComplexTest.curl_isPositive,
      ComplexTest.thick, leftColour, rightColour]
  refine ⟨Pi.single r₀ x, fun r _ => ?_, fun y hy => ?_, φ.comp (LinearMap.proj r₁), ?_⟩
  · rw [huniq r, Pi.single_eq_same]
    show x ∈ StateSpace.part 2 ℚ _ (1 - D.stateShift 2 r₀.1)
    rw [hs]
    exact hx
  · have h : y r₀ ∈ StateSpace.part 2 ℚ _ (1 - D.stateShift 2 r₀.1) := hy r₀ trivial
    rw [hs] at h
    obtain ⟨t, ht⟩ := hspan _ h
    refine ⟨t, funext fun r => ?_⟩
    rw [huniq r, Pi.smul_apply, Pi.single_eq_same, ht, algebraMap_smul]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, differential, LinearMap.pi_apply,
      LinearMap.sum_apply, Finset.sum_eq_single r₀ (fun r _ hr => absurd (huniq r) hr)
        (fun h => absurd (Finset.mem_univ _) h), LinearMap.comp_apply, LinearMap.proj_apply,
      Pi.single_eq_same, transition, Finset.sum_eq_single (0 : Fin 1)
        (fun c _ hc => absurd (Subsingleton.elim _ _) hc) (fun h => absurd (Finset.mem_univ _) h),
      dif_pos hstep, LinearMap.smul_apply, ComplexTest.curl_sign, one_smul, stepFoam, dif_pos hp]
    exact hφ

/-- A bidegree with one class up to scalars, which is not a cycle, has no homology. -/
theorem subsingleton_of_not_cycle {K : Type} [Field K] {C : ℤ → Type} [∀ i, AddCommGroup (C i)]
    [∀ i, Module K (C i)] (d : ∀ i i', C i →ₗ[K] C i') (P : ∀ i, ℤ → Submodule K (C i)) {i j : ℤ}
    {z : C i} (hz : z ∈ P i j) (hP : ∀ w ∈ P i j, ∃ t : K, w = t • z) (hdz : d i (i + 1) z ≠ 0) :
    Nontrivial (P i j) ∧ Subsingleton (BigradedHomology d P i j) := by
  refine ⟨nontrivial_of_ne ⟨z, hz⟩ 0 fun h => hdz ?_, ?_⟩
  · rw [show z = 0 from congrArg Subtype.val h, map_zero]
  have key : ∀ a : BigradedHomology d P i j, a = 0 := fun a => by
    induction a using Submodule.Quotient.induction_on with | _ y => ?_
    obtain ⟨t, ht⟩ := hP y.1 y.2.1
    have h0 : d i (i + 1) y.1 = 0 := y.2.2
    rw [ht, map_smul] at h0
    have hy : y = 0 := Subtype.ext (by
      rw [ht, (smul_eq_zero.1 h0).resolve_right hdz, zero_smul]; rfl)
    rw [hy]
    rfl
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- Over `ℚ` nothing is lost by extending to `ℚ`. -/
theorem eq_zero_of_one_tmul {M : Type} [AddCommGroup M] [Module ℚ M] {w : M}
    (h : (1 : ℚ) ⊗ₜ[ℚ] w = 0) : w = 0 := by
  simpa using congrArg (TensorProduct.lid ℚ M) h

/-- For `gl_2` a positive curl has chains and no homology in the bidegree `(-1, 1)`. -/
theorem curl_foamHomology :
    Nontrivial ((curl true 1 one_pos).chainPart 2 ℚ (-1) 1) ∧
      Subsingleton ((curl true 1 one_pos).foamHomology 2 ℚ (-1) 1) := by
  obtain ⟨x, hx, hspan, ψ, hψ⟩ := curl_lowest
  refine subsingleton_of_not_cycle (i := -1) (j := 1)
    (fun i i' => ((curl true 1 one_pos).differential 2 ℚ i i').restrictScalars ℚ)
    ((curl true 1 one_pos).chainPart 2 ℚ) hx hspan fun h => hψ ?_
  rw [show (curl true 1 one_pos).differential 2 ℚ (-1) 0 x = 0 from h, map_zero]
  simp

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- At zero too it has chains and no homology in that bidegree. -/
theorem curl_specialHomology :
    Nontrivial ((curl true 1 one_pos).specialPart 2 ℚ ℚ (-1) 1) ∧
      Subsingleton ((curl true 1 one_pos).specialHomology 2 ℚ ℚ (-1) 1) := by
  obtain ⟨x, hx, hspan, ψ, hψ⟩ := curl_lowest
  refine subsingleton_of_not_cycle (i := -1) (j := 1) (z := (1 : ℚ) ⊗ₜ Submodule.Quotient.mk x)
    ((curl true 1 one_pos).specialDifferential 2 ℚ ℚ) ((curl true 1 one_pos).specialPart 2 ℚ ℚ)
    (Submodule.tmul_mem_baseChange_of_mem _ ⟨x, hx, rfl⟩) (fun w hw => ?_) fun h => hψ ?_
  · rw [specialPart, Submodule.baseChange_eq_span] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hw
      obtain ⟨t, rfl⟩ := hspan y hy
      refine ⟨t, ?_⟩
      rw [map_smul, map_smul]
      rfl
    | zero => exact ⟨0, (zero_smul ℚ _).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := And.intro ha hb
      exact ⟨s + t, (add_smul s t _).symm⟩
    | smul c a _ ha =>
      obtain ⟨t, rfl⟩ := ha
      exact ⟨c * t, smul_smul c t _⟩
  rw [specialDifferential, LinearMap.baseChange_tmul] at h
  refine Submodule.smul_induction_on ((Submodule.Quotient.mk_eq_zero _).1 (eq_zero_of_one_tmul h))
    (fun p hp w _ => ?_) fun v w hv hw => ?_
  · have hp0 : MvPolynomial.constantCoeff p.1 = 0 := hp
    rw [map_smul, smul_eq_mul, MulMemClass.coe_mul, map_mul, hp0, zero_mul]
  · rw [map_add, AddMemClass.coe_add, map_add, hv, hw, add_zero]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
/-- The unknot has for `gl_3` the graded rank `[3]`, which at zero is that of its homology. -/
theorem circle_homology :
    (circleDiagram 1 one_pos).HasChainRank 3 ℚ 0
        (LaurentPolynomial.T 2 + LaurentPolynomial.T 0 + LaurentPolynomial.T (-2)) ∧
      ∀ j : ℤ, Module.finrank ℚ ((circleDiagram 1 one_pos).specialHomology 3 ℚ ℚ 0 j) =
        if j = 2 ∨ j = 0 ∨ j = -2 then 1 else 0 := by
  classical
  let D := circleDiagram 1 one_pos
  have hb : ∀ r : D.State, HasHomogeneousBasis 3 (D.resolution r) := fun r =>
    (D.hasDualFamilies_resolution_of_moves 3 (isTraceInvariant_hasDualFamilies 3)
      (Brick.brickMoves_hasDualFamilies 3) r).hasHomogeneousBasis
  have hdeg : ∀ r : D.State, D.stateDegree r = 0 := fun r => by simp [D, stateDegree]
  have e : D.chainRank 3 0 =
      LaurentPolynomial.T 2 + LaurentPolynomial.T 0 + LaurentPolynomial.T (-2) := by
    refine Eq.trans ?_ ColouredInvariantSanity.circle_invariant_values.2
    rw [chainRank, colouredMOYInvariant, ← Equiv.sum_comp (Equiv.subtypeUnivEquiv hdeg).symm]
    refine Finset.sum_congr rfl fun r _ => ?_
    show LaurentPolynomial.T _ * _ = LaurentPolynomial.C (((D.stateDegree r).negOnePow : ℤˣ) : ℤ) *
      LaurentPolynomial.T _ * _
    rw [hdeg r]
    simp
    rfl
  refine ⟨e ▸ D.hasChainRank_chainRank 3 hb 0, fun j => ?_⟩
  obtain ⟨n, deg, hn, hfin⟩ := D.finrank_specialPart 3 hb 0
  have hd : D.specialDifferential 3 ℚ ℚ = fun a b => 0 := funext fun a => funext fun b =>
    specialDifferential_of_crossingless 3 ℚ D ℚ rfl a b
  have hH : Nonempty (BigradedHomology (D.specialDifferential 3 ℚ ℚ) (D.specialPart 3 ℚ ℚ) 0 j ≃ₗ[ℚ]
      D.specialPart 3 ℚ ℚ 0 j) := by
    rw [hd]
    exact bigradedHomology_zero _ 0 j
  obtain ⟨f⟩ := hH
  refine (f.finrank_eq.trans (hfin j).2).trans ?_
  have h := congrArg (fun p : LaurentPolynomial ℤ => p.coeff j) (e.symm.trans hn)
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply,
    Finset.sum_boole] at h
  split_ifs at h ⊢ <;> omega

/-- Every resolution has a homogeneous basis. -/
theorem hasHomogeneousBasis_resolution (D : DrawnDiagram) (N : ℕ) (r : D.State) :
    HasHomogeneousBasis N (D.resolution r) :=
  (D.hasDualFamilies_resolution_of_moves N (isTraceInvariant_hasDualFamilies N)
    (Brick.brickMoves_hasDualFamilies N) r).hasHomogeneousBasis

/-- Homotopy equivalence keeping the degrees is symmetric and transitive, gives isomorphic
homology in every bidegree and passes to the complexes at zero. -/
theorem gradedEquivalent_laws {D D' D'' : DrawnDiagram} (N : ℕ) (k : Type) [CommRing k]
    (L : Type) [CommRing L] [Algebra k L] (h : GradedHomotopyEquivalent N k D D') :
    GradedHomotopyEquivalent N k D' D ∧
      (GradedHomotopyEquivalent N k D' D'' → GradedHomotopyEquivalent N k D D'') ∧
      SpecialHomotopyEquivalent N k L D D' ∧
      ∀ i j : ℤ, Nonempty (D.foamHomology N k i j ≃ₗ[k] D'.foamHomology N k i j) :=
  ⟨h.symm, h.trans, h.special L, h.nonempty_foamHomology_equiv⟩

/-- The homology of the pieces of one degree is the bigraded homology. -/
theorem nonempty_pieceHomology {L : Type} [CommRing L] {C : ℤ → Type} [∀ i, AddCommGroup (C i)]
    [∀ i, Module L (C i)] {d : ∀ i i', C i →ₗ[L] C i'} {P : ∀ i, ℤ → Submodule L (C i)} {j : ℤ}
    (dA : ∀ i i', P i j →ₗ[L] P i' j) (hA : ∀ i i', i + 1 = i' → ∀ x, (dA i i' x : C i') = d i i' x)
    (i : ℤ) : Nonempty (BigradedHomology dA (fun _ _ => ⊤) i j ≃ₗ[L] BigradedHomology d P i j) := by
  let φ : ↥((⊤ : Submodule L (P i j)) ⊓ LinearMap.ker (dA i (i + 1))) ≃ₗ[L]
      ↥(P i j ⊓ LinearMap.ker (d i (i + 1))) :=
    { toFun := fun x => ⟨x.1.1, x.1.2,
        (hA i _ rfl x.1).symm.trans (congrArg Subtype.val x.2.2)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, trivial,
        Subtype.ext ((hA i _ rfl _).trans y.2.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨Submodule.Quotient.equiv _ _ φ (le_antisymm ?_ fun y hy => ?_)⟩
  · rintro _ ⟨x, ⟨w, -, hw⟩, rfl⟩
    exact ⟨w.1, w.2, (hA _ _ (by omega) w).symm.trans (congrArg Subtype.val hw)⟩
  · obtain ⟨w, hw, he⟩ := hy
    exact ⟨φ.symm y, ⟨⟨w, hw⟩, trivial, Subtype.ext ((hA _ _ (by omega) _).trans he)⟩,
      φ.apply_symm_apply y⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- An equivalence at zero gives isomorphic homology at zero in every bidegree, in particular in
the same degree `j`, and can be reversed and composed. -/
theorem specialEquivalent_laws {D D' D'' : DrawnDiagram} (N : ℕ) (k : Type) [CommRing k]
    (L : Type) [CommRing L] [Algebra k L] (h : SpecialHomotopyEquivalent N k L D D') :
    SpecialHomotopyEquivalent N k L D' D ∧
      (SpecialHomotopyEquivalent N k L D' D'' → SpecialHomotopyEquivalent N k L D D'') ∧
      ∀ i j : ℤ, Nonempty (D.specialHomology N k L i j ≃ₗ[L] D'.specialHomology N k L i j) := by
  refine ⟨fun j => ⟨(h j).some.symm⟩, fun h' j => ⟨(h j).some.trans (h' j).some⟩,
    fun i j => ?_⟩
  classical
  let dA : ∀ (E : DrawnDiagram) (i i' : ℤ),
      E.specialPart N k L i j →ₗ[L] E.specialPart N k L i' j := fun E i i' =>
    if hi : i + 1 = i' then (E.specialDifferential N k L i i').restrict fun x hx => by
      subst hi
      exact E.map_specialDifferential_le N k L i j ⟨x, hx, rfl⟩
    else 0
  have hA : ∀ E i i', i + 1 = i' → ∀ x,
      (dA E i i' x : E.SpecialChain N k L i') = E.specialDifferential N k L i i' x := by
    intro E i i' hi x
    simp only [dA, dif_pos hi]
    rfl
  have eq : ∀ E : DrawnDiagram, (fun i => ModuleCat.ofHom ((E.specialDifferential N k L i
      (i + 1)).restrict fun x hx => E.map_specialDifferential_le N k L i j ⟨x, hx, rfl⟩)) =
      fun i => ModuleCat.ofHom (dA E i (i + 1)) := fun E => funext fun i => by simp [dA]
  have sq : ∀ (E : DrawnDiagram) (i : ℤ), ModuleCat.ofHom (dA E i (i + 1)) ≫
      ModuleCat.ofHom (dA E (i + 1) (i + 1 + 1)) = 0 := fun E i =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ((hA E _ _ rfl _).trans
      ((congrArg (E.specialDifferential N k L _ _) (hA E i _ rfl x)).trans
        (LinearMap.congr_fun (E.specialDifferential_comp N k L (E.isComplex N k) i) x.1))))
  obtain ⟨e⟩ := h j
  unfold DrawnDiagram.specialComplex at e
  simp only [eq] at e
  have hp := gradedHomotopyPair_of_homotopyEquiv (k := L) (P := fun _ _ => ⊤) (P' := fun _ _ => ⊤)
    (sqA := sq D) (sqB := sq D') e (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
  obtain ⟨E⟩ := hp.nonempty_bigradedHomology_equiv i j
  obtain ⟨F⟩ := nonempty_pieceHomology (P := D.specialPart N k L) (dA D) (hA D) i
  obtain ⟨F'⟩ := nonempty_pieceHomology (P := D'.specialPart N k L) (dA D') (hA D') i
  exact ⟨F.symm.trans (E.trans F')⟩

/-- The homology at zero is that of the complex with coefficients in `L`: the coefficients are
extended before the homology is taken, not after it. -/
theorem nonempty_specialHomology_equiv (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k]
    (L : Type) [CommRing L] [Algebra k L] (i j : ℤ) :
    Nonempty (D.specialHomology N k L i j ≃ₗ[L] (D.specialComplex N k L j).homology i) := by
  have hd : ∀ a b, a + 1 = b → ∀ x : D.specialPart N k L a j,
      Subtype.val (((D.specialComplex N k L j).d a b).hom x) =
        D.specialDifferential N k L a b x.1 := by
    rintro a b rfl x
    exact specialComplex_d N k D L j a x
  let S := (D.specialComplex N k L j).sc' (i - 1) i (i + 1)
  let g := (HomologicalComplex.homologyIsoSc' (D.specialComplex N k L j) (i - 1) i (i + 1)
    (by simp) (by simp)).trans S.moduleCatHomologyIso
  let φ : ↥(D.specialPart N k L i j ⊓ LinearMap.ker (D.specialDifferential N k L i (i + 1))) ≃ₗ[L]
      ↥(LinearMap.ker S.g.hom) :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext ((hd i _ rfl _).trans x.2.2)⟩
      invFun := fun x => ⟨x.1.1, x.1.2, (hd i _ rfl x.1).symm.trans (congrArg Subtype.val x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨(Submodule.Quotient.equiv _ (LinearMap.range S.moduleCatToCycles) φ
    (le_antisymm ?_ fun y hy => ?_)).trans g.toLinearEquiv.symm⟩
  · rintro _ ⟨x, ⟨w, hw, he⟩, rfl⟩
    exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext ((hd _ _ (by omega) _).trans he))⟩
  · obtain ⟨w, rfl⟩ := hy
    exact ⟨φ.symm (S.moduleCatToCycles w), ⟨w.1, w.2, (hd _ _ (by omega) w).symm⟩,
      φ.apply_symm_apply _⟩

/-- Without crossings the homology is all chains of the bidegree. -/
theorem foamHomology_crossingless (D : DrawnDiagram) (h : D.numCrossings = 0) (N : ℕ) (k : Type)
    [CommRing k] (i j : ℤ) :
    Nonempty (D.foamHomology N k i j ≃ₗ[k] D.chainPart N k i j) := by
  have hd : (fun i i' => (D.differential N k i i').restrictScalars k) = fun i i' => 0 :=
    funext fun a => funext fun b => by rw [differential_of_crossingless N k D h]; rfl
  show Nonempty (BigradedHomology (fun i i' => (D.differential N k i i').restrictScalars k)
    (D.chainPart N k) i j ≃ₗ[k] _)
  rw [hd]
  exact bigradedHomology_zero _ i j

/-- The state space of a web without segments is the ring of symmetric polynomials, each variable
in degree `2`. -/
theorem exists_equiv_symPoly {Γ : PlaneWeb} (h : Γ = PlaneWeb.empty) :
    ∃ e : StateSpace N k Γ ≃ₗ[SymPoly N k] SymPoly N k, ∀ (j : ℤ) (x : StateSpace N k Γ),
      x ∈ StateSpace.part N k Γ j ↔ ∀ m ∈ (e x).1.support, 2 * (m.degree : ℤ) = j := by
  subst h
  have inv : ∀ x, x = StateSpace.emptyPairing N k x • StateSpace.foamClass N k emptyBetween :=
    fun x => by
      obtain ⟨p, rfl⟩ := StateSpaceTest.empty_spans N k x
      rw [map_smul, StateSpace.emptyPairing_empty, smul_eq_mul, mul_one]
  refine ⟨LinearEquiv.ofBijective (StateSpace.emptyPairing N k) ⟨?_, fun p =>
    ⟨p • StateSpace.foamClass N k emptyBetween, ?_⟩⟩, fun j x =>
    ⟨StateSpace.two_mul_degree_emptyPairing N k, fun h => ?_⟩⟩
  · intro x y hxy
    rw [inv x, inv y, hxy]
  · rw [map_smul, StateSpace.emptyPairing_empty, smul_eq_mul, mul_one]
  · rw [inv x]
    change ∀ m ∈ (StateSpace.emptyPairing N k x).1.support, _ at h
    generalize StateSpace.emptyPairing N k x = p at h
    by_cases hp : p.1.support = ∅
    · rw [show p = 0 from Subtype.ext (MvPolynomial.support_eq_empty.1 hp), zero_smul]
      exact zero_mem _
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hp
      rw [← h a ha]
      refine StateSpaceTest.smul_mem_part N k p a.degree fun m hm => ?_
      have h1 := h m (MvPolynomial.mem_support_iff.2 hm)
      have h2 := h a ha
      refine (DFunLike.congr_fun Finsupp.degree_eq_weight_one m).symm.trans ?_
      omega

/-- The equivariant homology of the empty diagram is the ring of symmetric polynomials, each
variable in degree `2`: in the bidegree `(0, j)` those whose monomials have degree `j / 2`. -/
theorem foamHomology_empty (j : ℤ) :
    ∃ e : emptyDiagram.foamHomology N k 0 j →ₗ[k] SymPoly N k, Function.Injective e ∧
      ∀ p, p ∈ LinearMap.range e ↔ ∀ m ∈ p.1.support, 2 * (m.degree : ℤ) = j := by
  obtain ⟨f⟩ := foamHomology_crossingless emptyDiagram rfl N k 0 j
  let r₀ : {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} :=
    ⟨fun c => c.elim0, by simp [stateDegree]⟩
  have hr : ∀ r, r = r₀ := fun r => Subtype.ext (funext fun c => c.elim0)
  obtain ⟨e, he⟩ := exists_equiv_symPoly N k (emptyDiagram_resolution r₀.1)
  have hs : emptyDiagram.stateShift N r₀.1 = 0 := by simp [stateShift]
  have hm : ∀ x : emptyDiagram.Chain N k 0, x ∈ emptyDiagram.chainPart N k 0 j ↔
      ∀ m ∈ (e (x r₀)).1.support, 2 * (m.degree : ℤ) = j := fun x => by
    rw [← he, chainPart, Submodule.mem_pi]
    refine ⟨fun h => by simpa [hs] using h r₀ trivial, fun h r _ => ?_⟩
    rw [hr r, hs, sub_zero]
    exact h
  let g : emptyDiagram.chainPart N k 0 j →ₗ[k] SymPoly N k :=
    (e.toLinearMap.restrictScalars k).comp
      (((LinearMap.proj r₀ : emptyDiagram.Chain N k 0 →ₗ[SymPoly N k] _).restrictScalars k).comp
        (Submodule.subtype _))
  refine ⟨g.comp f.toLinearMap, ?_, fun p => ⟨?_, fun hp => ?_⟩⟩
  · refine fun x y hxy => f.injective (Subtype.ext (funext fun r => ?_))
    rw [hr r]
    exact e.injective hxy
  · rintro ⟨x, rfl⟩
    exact (hm (f x).1).1 (f x).2
  · let x : emptyDiagram.Chain N k 0 := fun r => (hr r).symm ▸ e.symm p
    have hx : x r₀ = e.symm p := rfl
    refine ⟨f.symm ⟨x, (hm x).2 ?_⟩, ?_⟩
    · rw [hx, e.apply_symm_apply]
      exact hp
    · show g (f (f.symm _)) = p
      rw [f.apply_symm_apply]
      exact e.apply_symm_apply p

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- The empty diagram has at zero one line of homology, in the bidegree `(0, 0)`. -/
theorem specialHomology_empty (N : ℕ) (j : ℤ) :
    Module.finrank ℚ (emptyDiagram.specialHomology N ℚ ℚ 0 j) = if j = 0 then 1 else 0 := by
  classical
  obtain ⟨n, deg, hn, hfin⟩ :=
    emptyDiagram.finrank_specialPart N (hasHomogeneousBasis_resolution _ N) 0
  have e : emptyDiagram.chainRank N 0 = 1 := chainRank_unique N _ 0
    (hasChainRank_chainRank _ N (hasHomogeneousBasis_resolution _ N) 0) (empty_chainRank N)
  have hH : Nonempty (BigradedHomology (emptyDiagram.specialDifferential N ℚ ℚ)
      (emptyDiagram.specialPart N ℚ ℚ) 0 j ≃ₗ[ℚ] emptyDiagram.specialPart N ℚ ℚ 0 j) := by
    rw [show emptyDiagram.specialDifferential N ℚ ℚ = fun a b => 0 from funext fun a => funext
      fun b => specialDifferential_of_crossingless N ℚ emptyDiagram ℚ rfl a b]
    exact bigradedHomology_zero _ 0 j
  obtain ⟨f⟩ := hH
  refine (f.finrank_eq.trans (hfin j).2).trans ?_
  have h := congrArg (fun p : LaurentPolynomial ℤ => p.coeff j) (e.symm.trans hn)
  rw [← LaurentPolynomial.T_zero] at h
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single, Finset.sum_apply', Finsupp.single_apply,
    Finset.sum_boole] at h
  split_ifs at h ⊢ <;> omega

/-- At zero a symmetric polynomial acts on the chains by its constant term: the variables
`x₁, …, x_N` are zero there. -/
theorem smul_reducedChain (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k] (i : ℤ)
    (p : SymPoly N k) (x : D.ReducedChain N k i) :
    p • x = MvPolynomial.constantCoeff p.1 • x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  have h : p • y - MvPolynomial.constantCoeff p.1 • y =
      (p - algebraMap k (SymPoly N k) (MvPolynomial.constantCoeff p.1)) • y := by
    rw [sub_smul, algebraMap_smul]
  rw [h]
  refine Submodule.smul_mem_smul ?_ trivial
  show MvPolynomial.constantCoeff (p.1 - algebraMap k _ _) = 0
  simp

/-- The chains of the empty diagram at zero are the coefficients: `ℤ` for `k = L = ℤ`. -/
theorem empty_specialChain (N : ℕ) (k L : Type) [CommRing k] [CommRing L] [Algebra k L] :
    Nonempty (emptyDiagram.SpecialChain N k L 0 ≃ₗ[L] L) := by
  let r₀ : {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} :=
    ⟨fun c => c.elim0, by simp [stateDegree]⟩
  let _ : Unique {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} :=
    ⟨⟨r₀⟩, fun r => Subtype.ext (funext fun c => c.elim0)⟩
  obtain ⟨e, -⟩ := exists_equiv_symPoly N k (emptyDiagram_resolution r₀.1)
  obtain ⟨h⟩ := ComplementaryLemmas.nonempty_quotient_smul_top_equiv (k := k)
    ((MvPolynomial.constantCoeff (R := k) (σ := Fin N)).comp
      (MvPolynomial.symmetricSubalgebra (Fin N) k).val.toRingHom)
    (fun a => MvPolynomial.constantCoeff_C _ a)
    ((LinearEquiv.piUnique (SymPoly N k) fun r :
      {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} =>
        StateSpace N k (emptyDiagram.resolution r.1)).trans e)
  exact ⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) h).trans
    (TensorProduct.AlgebraTensorModule.rid k L L)⟩

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- Over `ℚ` the chains of the unknot at zero have for `gl_3` the dimension `3`, whereas before
that they are free of rank `3` over symmetric polynomials. -/
theorem circle_specialChain :
    Module.finrank ℚ ((circleDiagram 1 one_pos).SpecialChain 3 ℚ ℚ 0) = 3 := by
  classical
  let D := circleDiagram 1 one_pos
  obtain ⟨n, b, deg, -, hp⟩ := circle_homology.1
  have h3 : n = 3 := by
    have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hp
    simp [LaurentPolynomial.eval₂_T] at h
    omega
  rw [(TensorProduct.lid ℚ (D.ReducedChain 3 ℚ 0)).finrank_eq, ← finrank_top ℚ]
  have h := finrank_map_mkQ_smul_top b (evalZero 3 ℚ) ⊤ Finset.univ (fun a _ => trivial)
    fun x _ a ha => absurd (Finset.mem_univ a) ha
  rw [Submodule.map_top, Finset.card_univ, Fintype.card_fin, h3] at h
  rw [LinearMap.range_eq_top.2 fun y => (Submodule.Quotient.mk_surjective _ y).imp
    fun x hx => hx] at h
  exact h

/-- The ranks of the chains of a positive curl for `gl_2`: `q³ + q` in degree `-1`, where the
thick resolution is shifted by `q²`, and `q³ + 2q + q⁻¹` in degree `0`. -/
theorem curl_chainRank :
    (curl true 1 one_pos).HasChainRank 2 ℚ (-1)
        (LaurentPolynomial.T 3 + LaurentPolynomial.T 1) ∧
      (curl true 1 one_pos).HasChainRank 2 ℚ 0 (LaurentPolynomial.T 3 + LaurentPolynomial.T 1 +
        LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) := by
  classical
  let D := curl true 1 one_pos
  have hp := (ComplexTest.curl_isPositive true (0 : Fin 1)).2 rfl
  have hr : ∀ r : D.State, D.stateDegree r = -((r 0 : ℕ) : ℤ) := fun r => by
    simp [D, stateDegree, crossingSign, ComplexTest.curl_isPositive]
  have key : ∀ (i : ℤ) (s : D.State), D.stateDegree s = i → D.chainRank 2 i =
      LaurentPolynomial.T (D.stateShift 2 s) * (D.resolution s).moyEvaluation 2 := fun i s hs => by
    rw [chainRank, Finset.sum_eq_single ⟨s, hs⟩]
    · intro r _ hne
      refine absurd (Subtype.ext (funext fun c => Fin.ext ?_)) hne
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim _ _
      have := r.2
      rw [hr] at this hs
      show (r.1 0 : ℕ) = (s 0 : ℕ)
      omega
    · exact fun h => absurd (Finset.mem_univ _) h
  constructor
  · have h := hasChainRank_chainRank D 2 (hasHomogeneousBasis_resolution D 2) (-1)
    rw [key (-1) (ComplexTest.thick true) (by rw [hr]; rfl),
      ResolutionValues.curl_thick _ rfl] at h
    have hs : D.stateShift 2 (ComplexTest.thick true) = 2 := by
      simp [D, stateShift, baseShift, crossingSign, ComplexTest.curl_isPositive,
        ComplexTest.thick, leftColour, rightColour]
    rw [hs] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add,
      ← LaurentPolynomial.T_add] at h
    convert h using 1
    norm_num
    abel
  · have h := hasChainRank_chainRank D 2 (hasHomogeneousBasis_resolution D 2) 0
    rw [key 0 (ComplexTest.smoothing true) (by rw [hr]; rfl),
      ResolutionValues.curl_smoothing _ rfl] at h
    have hs : D.stateShift 2 (ComplexTest.smoothing true) = 1 := by
      simp [D, stateShift, baseShift, crossingSign, ComplexTest.curl_isPositive,
        ComplexTest.smoothing, leftColour, rightColour]
    rw [hs] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add,
      ← LaurentPolynomial.T_add] at h
    convert h using 1
    norm_num
    abel

/-- The exponents are the degrees and not their negatives: linked circles of colours `1` and `2`
have for `gl_2` the rank `q⁻³ + q⁻¹`, not `q³ + q`. -/
theorem linked_pair_chainRank :
    (twoCircles true 1 2 one_pos two_pos).HasChainRank 2 ℚ 0
        (LaurentPolynomial.T (-3) + LaurentPolynomial.T (-1)) ∧
      ¬ (twoCircles true 1 2 one_pos two_pos).HasChainRank 2 ℚ 0
        (LaurentPolynomial.T 3 + LaurentPolynomial.T 1) := by
  have h := hasChainRank_chainRank (D := twoCircles true 1 2 one_pos two_pos) (N := 2)
    (PairShift.hasHomogeneousBasis true) 0
  rw [PairShift.chainRank_eq, if_pos rfl] at h
  simp only [if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add,
    ← LaurentPolynomial.T_add] at h
  norm_num at h
  refine ⟨h, fun h' => ?_⟩
  have e := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 3) (chainRank_unique 2 _ _ h' h)
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.single_apply] at e
  norm_num at e

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
/-- The differential at zero of a positive curl for `gl_2` carries the chains of bidegree `(-1, 1)`
onto a line of chains of bidegree `(0, 1)`. -/
theorem curl_specialDifferential_image :
    Module.finrank ℚ (((curl true 1 one_pos).specialPart 2 ℚ ℚ (-1) 1).map
      ((curl true 1 one_pos).specialDifferential 2 ℚ ℚ (-1) 0)) = 1 := by
  classical
  let D := curl true 1 one_pos
  obtain ⟨hne, hs⟩ := curl_specialHomology
  obtain ⟨m, deg', hn', hfin'⟩ :=
    D.finrank_specialPart 2 (hasHomogeneousBasis_resolution D 2) (-1)
  have := (hfin' 1).1
  have h1 : Module.finrank ℚ (D.specialPart 2 ℚ ℚ (-1) 1) = 1 := by
    rw [(hfin' 1).2]
    have e := (chainRank_unique 2 D (-1)
      (hasChainRank_chainRank D 2 (hasHomogeneousBasis_resolution D 2) (-1))
      curl_chainRank.1).symm
    have h := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 1) (e.trans hn')
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply,
      Finset.sum_boole] at h
    norm_num at h
    omega
  refine Eq.trans ?_ h1
  have hinj : Set.InjOn (D.specialDifferential 2 ℚ ℚ (-1) 0) (D.specialPart 2 ℚ ℚ (-1) 1) := by
    intro a ha b hb hab
    have hab' : D.specialDifferential 2 ℚ ℚ (-1) 0 (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hz : (⟨a - b, Submodule.sub_mem _ ha hb, hab'⟩ :
        ↥(D.specialPart 2 ℚ ℚ (-1) 1 ⊓ LinearMap.ker (D.specialDifferential 2 ℚ ℚ (-1) 0))) ∈
        ((D.specialPart 2 ℚ ℚ (-1 - 1) 1).map
          (D.specialDifferential 2 ℚ ℚ (-1 - 1) (-1))).comap (Submodule.subtype _) :=
      (Submodule.Quotient.mk_eq_zero _).1 (hs.elim _ _)
    obtain ⟨y, -, hy⟩ := hz
    have : IsEmpty {r : D.State // D.stateDegree r = -1 - 1} := ⟨fun r => by
      have h := r.2
      have := (r.1 0).isLt
      simp [D, stateDegree, crossingSign, ComplexTest.curl_isPositive, leftColour,
        rightColour] at h this
      omega⟩
    have : Subsingleton (D.Chain 2 ℚ (-1 - 1)) := inferInstance
    have : Subsingleton (D.ReducedChain 2 ℚ (-1 - 1)) :=
      (Submodule.Quotient.mk_surjective _).subsingleton
    rw [Subsingleton.elim y 0, map_zero] at hy
    exact sub_eq_zero.1 hy.symm
  rw [← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective _ fun a b hab =>
    Subtype.ext (hinj a.2 b.2 hab)).finrank_eq.symm

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
/-- In the bidegree `(0, 1)` a positive curl has two chains at zero, both cycles, one of them a
boundary: one line of homology is left, as for the unknot. -/
theorem curl_specialHomology_zero :
    Module.finrank ℚ ((curl true 1 one_pos).specialPart 2 ℚ ℚ 0 1) = 2 ∧
      Module.finrank ℚ ((curl true 1 one_pos).specialHomology 2 ℚ ℚ 0 1) = 1 := by
  classical
  let D := curl true 1 one_pos
  obtain ⟨n, deg, hn, hfin⟩ := D.finrank_specialPart 2 (hasHomogeneousBasis_resolution D 2) 0
  have := (hfin 1).1
  have h2 : Module.finrank ℚ (D.specialPart 2 ℚ ℚ 0 1) = 2 := by
    rw [(hfin 1).2]
    have e := (chainRank_unique 2 D 0
      (hasChainRank_chainRank D 2 (hasHomogeneousBasis_resolution D 2) 0) curl_chainRank.2).symm
    have h := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 1) (e.trans hn)
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply,
      Finset.sum_boole] at h
    norm_num at h
    omega
  refine ⟨h2, ?_⟩
  set S := D.specialPart 2 ℚ ℚ 0 1 ⊓ LinearMap.ker (D.specialDifferential 2 ℚ ℚ 0 1)
  set B := ((D.specialPart 2 ℚ ℚ (-1) 1).map (D.specialDifferential 2 ℚ ℚ (-1) 0)).comap S.subtype
  show Module.finrank ℚ (S ⧸ B) = 1
  have hS : S = D.specialPart 2 ℚ ℚ 0 1 := by
    refine inf_eq_left.2 fun w _ => ?_
    have : IsEmpty {r : D.State // D.stateDegree r = 1} := ⟨fun r => by
      have h := r.2
      simp [D, stateDegree, crossingSign, ComplexTest.curl_isPositive] at h
      omega⟩
    have : Subsingleton (D.Chain 2 ℚ 1) := inferInstance
    have : Subsingleton (D.ReducedChain 2 ℚ 1) :=
      (Submodule.Quotient.mk_surjective _).subsingleton
    exact Subsingleton.elim _ _
  have hle : (D.specialPart 2 ℚ ℚ (-1) 1).map (D.specialDifferential 2 ℚ ℚ (-1) 0) ≤ S := by
    rw [hS]
    exact D.map_specialPart_le 2 (D.isComplex 2 ℚ) (-1) 0 rfl 1
  have hB : Module.finrank ℚ B = 1 :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq.trans curl_specialDifferential_image
  have := Submodule.finrank_quotient_add_finrank B
  rw [hB, (LinearEquiv.ofEq _ _ hS).finrank_eq, h2] at this
  omega

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- For `gl_2` neither complex of a positive curl has a zero differential from degree `-1` to
degree `0`. -/
theorem curl_complex_d_ne_zero :
    ((curl true 1 one_pos).complex 2 ℚ).1.d (-1) 0 ≠ 0 ∧
      ((curl true 1 one_pos).specialComplex 2 ℚ ℚ 1).d (-1) 0 ≠ 0 := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨x, -, -, ψ, hψ⟩ := curl_lowest
    refine hψ ?_
    rw [show (curl true 1 one_pos).differential 2 ℚ (-1) 0 = 0 from
      (complex_d 2 ℚ _ (-1)).symm.trans (congrArg ModuleCat.Hom.hom e), LinearMap.zero_apply,
      map_zero]
    simp
  · have h0 : ((curl true 1 one_pos).specialPart 2 ℚ ℚ (-1) 1).map
        ((curl true 1 one_pos).specialDifferential 2 ℚ ℚ (-1) 0) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨x, hx, rfl⟩
      refine (specialComplex_d 2 ℚ (curl true 1 one_pos) ℚ 1 (-1) ⟨x, hx⟩).symm.trans ?_
      exact congrArg (fun m => Subtype.val (m.hom ⟨x, hx⟩)) e
    have h1 := curl_specialDifferential_image
    rw [h0, finrank_bot] at h1
    exact absurd h1 zero_ne_one

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- At zero, with any coefficients, the chains of all degrees `j` span, and the differential of
the complex keeps the degree: the complex is one of graded modules. -/
theorem specialPart_spans_and_kept (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k]
    (L : Type) [CommRing L] [Algebra k L] (i : ℤ) :
    (⨆ j, D.specialPart N k L i j) = ⊤ ∧ ∀ j, (D.specialPart N k L i j).map
      (D.specialDifferential N k L i (i + 1)) ≤ D.specialPart N k L (i + 1) j := by
  refine ⟨eq_top_iff.2 fun z _ => ?_, fun j => ?_⟩
  · induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul c y =>
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hx : x ∈ ⨆ j, D.chainPart N k i j := by
        rw [(D.isInternal_chainPart N k i).submodule_iSup_eq_top]; trivial
      refine Submodule.iSup_induction _
        (motive := fun x => c ⊗ₜ[k] Submodule.Quotient.mk x ∈ ⨆ j, D.specialPart N k L i j)
        hx (fun j x hx => ?_) ?_ fun x y hx hy => ?_
      · exact Submodule.mem_iSup_of_mem j (Submodule.tmul_mem_baseChange_of_mem _ ⟨x, hx, rfl⟩)
      · simp
      · rw [Submodule.Quotient.mk_add, TensorProduct.tmul_add]
        exact Submodule.add_mem _ hx hy
    | add z w hz hw => exact Submodule.add_mem _ (hz trivial) (hw trivial)
  · rw [specialPart, Submodule.baseChange_eq_span, Submodule.map_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem _
      ⟨_, (D.isComplex N k).2.1 i j ⟨x, hx, rfl⟩, rfl⟩

open Classical in
/-- Khovanov's normalisation, his negative crossings being the `P` crossings that are positive here
and his positive ones the other `M`: for colour one and `N = 3` the homology at zero lies in the
degrees from `-P` to `M`, and the chains of a degree `-P + J` are moved up by `3 P - 2 M - J`. -/
theorem specialHomology_khovanov_normalisation (D : DrawnDiagram) (hD : ∀ e, D.colour e = 1)
    (k : Type) [CommRing k] (L : Type) [CommRing L] [Algebra k L] (i j : ℤ) :
    let P : ℤ := ∑ c, if D.IsPositive c then 1 else 0
    let M : ℤ := ∑ c, if D.IsPositive c then 0 else 1
    ((i < -P ∨ M < i) → Subsingleton (D.specialHomology 3 k L i j)) ∧
      ∀ r : D.State, D.stateDegree r = i → D.stateShift 3 r = 3 * P - 2 * M - (i + P) := by
  dsimp only
  refine ⟨fun hi => ?_, fun r hr => ?_⟩
  · have : IsEmpty {r : D.State // D.stateDegree r = i} := ⟨fun r => by
      have h := (ComplexTest.colour_one_degrees D hD r.1).1
      rw [r.2] at h
      have hj : ∀ c, ((r.1 c : ℕ) : ℤ) ≤ 1 := fun c => by
        have := (r.1 c).isLt
        simp [leftColour, rightColour, hD] at this
        omega
      have h0 : (0 : ℤ) ≤ ∑ c, if D.IsPositive c then 1 - ((r.1 c : ℕ) : ℤ) else (r.1 c : ℕ) :=
        Finset.sum_nonneg fun c _ => by have := hj c; split_ifs <;> omega
      have h1 : (∑ c, if D.IsPositive c then 1 - ((r.1 c : ℕ) : ℤ) else (r.1 c : ℕ)) ≤
          (∑ c, if D.IsPositive c then (1 : ℤ) else 0) +
            ∑ c, if D.IsPositive c then (0 : ℤ) else 1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun c _ => by have := hj c; split_ifs <;> omega
      omega⟩
    have : Subsingleton (D.Chain 3 k i) := inferInstance
    have : Subsingleton (D.ReducedChain 3 k i) :=
      (Submodule.Quotient.mk_surjective _).subsingleton
    have hs : Subsingleton (D.SpecialChain 3 k L i) := inferInstance
    exact (Submodule.Quotient.mk_surjective _).subsingleton
  · obtain ⟨h, h'⟩ := ComplexTest.colour_one_degrees D hD r
    rw [hr] at h
    omega

/-- Where the differentials are zero a homotopy equivalence is inverse to the one back. -/
theorem inv_hom_eq {R : Type} [Ring R] {C C' : CochainComplex (ModuleCat.{0} R) ℤ}
    (hd : ∀ i j, C.d i j = 0) (e : HomotopyEquiv C C') (i : ℤ) (x : C.X i) :
    (e.inv.f i).hom ((e.hom.f i).hom x) = x := by
  have h := congrArg (fun m => m.hom x) (e.homotopyHomInvId.comm i)
  simpa [dNext, prevD, hd] using h

/-- Of circles of colours `1` and `2` for `gl_2` the differential is zero. -/
theorem pair_differential_eq_zero (l : Bool) (i i' : ℤ) :
    (twoCircles l 1 2 one_pos two_pos).differential 2 ℚ i i' = 0 := by
  by_cases h : i' = i + 1
  · subst h
    rcases eq_or_ne i 0 with rfl | hi
    · have := PairShift.subsingleton_chain l (i := 0 + 1) (by decide)
      exact LinearMap.ext fun x => Subsingleton.elim _ _
    · have := PairShift.subsingleton_chain l hi
      exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  · exact ComplexTest.differential_eq_zero _ 2 ℚ h

/-- Their complexes have no differentials. -/
theorem complex_d_eq_zero (l : Bool) (i j : ℤ) :
    ((twoCircles l 1 2 one_pos two_pos).complex 2 ℚ).1.d i j = 0 := by
  by_cases hij : i + 1 = j
  · subst hij
    refine ModuleCat.hom_ext ?_
    rw [complex_d, pair_differential_eq_zero]
    rfl
  · exact HomologicalComplex.shape _ i j hij

/-- For `gl_2` linking circles of colours `1` and `2` changes the degrees only, and the complexes
are then not homotopy equivalent keeping them. -/
theorem not_gradedEquivalent_shift : ¬ GradedHomotopyEquivalent 2 ℚ
    (twoCircles false 1 2 one_pos two_pos) (twoCircles true 1 2 one_pos two_pos) := by
  rintro ⟨e, he⟩
  obtain ⟨n, b, deg, hb, hp⟩ :=
    hasChainRank_chainRank (D := twoCircles false 1 2 one_pos two_pos) (N := 2)
      (PairShift.hasHomogeneousBasis false) 0
  let F : Chain (twoCircles false 1 2 one_pos two_pos) 2 ℚ 0 ≃ₗ[SymPoly 2 ℚ]
      Chain (twoCircles true 1 2 one_pos two_pos) 2 ℚ 0 :=
    LinearEquiv.ofLinearMap (e.hom.f 0).hom (e.inv.f 0).hom
      (LinearMap.ext fun y => inv_hom_eq (complex_d_eq_zero true) e.symm 0 y)
      (LinearMap.ext fun x => inv_hom_eq (complex_d_eq_zero false) e 0 x)
  have hF : (twoCircles true 1 2 one_pos two_pos).HasChainRank 2 ℚ 0
      ((twoCircles false 1 2 one_pos two_pos).chainRank 2 0) :=
    (hasChainRank_iff_homogeneousBasis 2 ℚ _ 0 _).2 ⟨n, b.map F, deg, fun a =>
      (he 0).1 (deg a) ⟨b a, (twoCircles false 1 2 one_pos two_pos).mem_chainPart_of_repr 2 ℚ
        b deg hb a, rfl⟩, hp⟩
  have := chainRank_unique 2 _ 0 hF
    (hasChainRank_chainRank (D := twoCircles true 1 2 one_pos two_pos) (N := 2)
      (PairShift.hasHomogeneousBasis true) 0)
  rw [PairShift.chainRank_eq, PairShift.chainRank_eq, if_pos rfl, if_pos rfl] at this
  exact PairShift.rank_ne (by simpa using this)

/-- The pieces of the complex at zero are those of the degree `j` itself: the linked circles of
colours `1` and `2` have for `gl_2` the degrees `-3` and `-1`. -/
theorem pair_specialComplex_degree :
    Nontrivial (((twoCircles true 1 2 one_pos two_pos).specialComplex 2 ℚ ℚ (-1)).X 0) := by
  classical
  obtain ⟨n, deg, hp, hf⟩ := (twoCircles true 1 2 one_pos two_pos).finrank_specialPart 2
    (PairShift.hasHomogeneousBasis true) 0
  have h := congrArg (fun p : LaurentPolynomial ℤ => p.coeff (-1)) hp
  rw [PairShift.chainRank_eq] at h
  simp only [if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add,
    ← LaurentPolynomial.T_add] at h
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply,
    Finset.sum_boole] at h
  norm_num at h
  have := (hf (-1)).1
  refine Module.nontrivial_of_finrank_pos (R := ℚ) ?_
  show 0 < Module.finrank ℚ ((twoCircles true 1 2 one_pos two_pos).specialPart 2 ℚ ℚ 0 (-1))
  rw [(hf (-1)).2]
  omega

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- Nor at zero. -/
theorem specialComplex_d_eq_zero (l : Bool) (j i i' : ℤ) :
    ((twoCircles l 1 2 one_pos two_pos).specialComplex 2 ℚ ℚ j).d i i' = 0 := by
  have e : ∀ a a', (twoCircles l 1 2 one_pos two_pos).specialDifferential 2 ℚ ℚ a a' = 0 := by
    intro a a'
    have e' : ((twoCircles l 1 2 one_pos two_pos).reducedDifferential 2 ℚ a a').restrictScalars ℚ =
        0 := by
      refine LinearMap.ext fun y => ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      show Submodule.Quotient.mk
        ((twoCircles l 1 2 one_pos two_pos).differential 2 ℚ a a' x) = 0
      rw [pair_differential_eq_zero]
      rfl
    rw [specialDifferential, e', LinearMap.baseChange_zero]
  by_cases hij : i + 1 = i'
  · subst hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    refine (specialComplex_d 2 ℚ _ ℚ j i x).trans ?_
    rw [e]
    rfl
  · exact HomologicalComplex.shape _ i i' hij

set_option synthInstance.maxHeartbeats 100000 in
/-- Nor are they at zero. -/
theorem not_specialEquivalent_shift : ¬ SpecialHomotopyEquivalent 2 ℚ ℚ
    (twoCircles false 1 2 one_pos two_pos) (twoCircles true 1 2 one_pos two_pos) := by
  classical
  intro he
  let D := twoCircles false 1 2 one_pos two_pos
  let D' := twoCircles true 1 2 one_pos two_pos
  obtain ⟨n, deg, hp, hf⟩ := D.finrank_specialPart 2 (PairShift.hasHomogeneousBasis false) 0
  obtain ⟨n', deg', hp', hf'⟩ := D'.finrank_specialPart 2 (PairShift.hasHomogeneousBasis true) 0
  have key : ∀ j, (Finset.univ.filter fun a => deg a = j).card =
      (Finset.univ.filter fun a => deg' a = j).card := fun j => by
    have := (hf' j).1
    have := (hf j).1
    rw [← (hf j).2, ← (hf' j).2]
    obtain ⟨e⟩ := he j
    exact LinearEquiv.finrank_eq
      (LinearEquiv.ofLinearMap (e.hom.f 0).hom (e.inv.f 0).hom
      (LinearMap.ext fun y => inv_hom_eq (specialComplex_d_eq_zero true j) e.symm 0 y)
      (LinearMap.ext fun x => inv_hom_eq (specialComplex_d_eq_zero false j) e 0 x) :
        D.specialPart 2 ℚ ℚ 0 j ≃ₗ[ℚ] D'.specialPart 2 ℚ ℚ 0 j)
  have hT : D.chainRank 2 0 = D'.chainRank 2 0 := by
    rw [hp, hp']
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
    simpa only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finset.sum_apply', Finsupp.single_apply, Finset.sum_boole, Nat.cast_inj] using key j
  rw [PairShift.chainRank_eq, PairShift.chainRank_eq, if_pos rfl, if_pos rfl] at hT
  exact PairShift.rank_ne (by simpa using hT)

/-- The empty diagram is equivalent to itself with the degrees kept, so none is shifted. -/
theorem empty_gradedEquivalent (N : ℕ) (k : Type) [CommRing k] :
    GradedHomotopyEquivalent N k emptyDiagram emptyDiagram :=
  .refl

/-- The same at zero. -/
theorem empty_specialEquivalent (N : ℕ) (k : Type) [CommRing k] :
    SpecialHomotopyEquivalent N k k emptyDiagram emptyDiagram :=
  GradedHomotopyEquivalent.refl.special k

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- Over `ℚ` the chains of one bidegree are finite dimensional. -/
theorem finiteDimensional_chainPart (D : DrawnDiagram) (N : ℕ) (i j : ℤ) :
    FiniteDimensional ℚ (D.chainPart N ℚ i j) := by
  classical
  obtain ⟨n, b, deg, hb, -⟩ := D.hasChainRank_chainRank N (hasHomogeneousBasis_resolution D N) i
  let S : Fin n → Submodule ℚ (SymPoly N ℚ) := fun a =>
    (MvPolynomial.restrictTotalDegree (Fin N) ℚ (j - deg a).natAbs).comap
      (MvPolynomial.symmetricSubalgebra (Fin N) ℚ).val.toLinearMap
  have : ∀ a, FiniteDimensional ℚ (S a) := fun a =>
    Module.Finite.of_injective
      ((MvPolynomial.symmetricSubalgebra (Fin N) ℚ).val.toLinearMap.restrict (p := S a)
        (q := MvPolynomial.restrictTotalDegree (Fin N) ℚ (j - deg a).natAbs) fun x hx => hx)
      fun x y h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h')
  let Φ : (∀ a, S a) →ₗ[ℚ] D.Chain N ℚ i :=
    ∑ a, (((LinearMap.toSpanSingleton (SymPoly N ℚ) _ (b a)).restrictScalars ℚ).comp
      ((S a).subtype.comp (LinearMap.proj a)))
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range Φ) fun x hx => ?_
  refine ⟨fun a => ⟨b.repr x a, (MvPolynomial.mem_restrictTotalDegree _ _ _).2
    (Finset.sup_le fun m hm => ?_)⟩, ?_⟩
  · have := (hb j x).1 hx a m hm
    show m.degree ≤ _
    omega
  · conv_rhs => rw [← b.sum_repr x]
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- The boundaries are divided out before the variables are set to zero too: in the bidegree
`(0, 1)` every chain of a positive curl is a cycle and the homology is smaller than the chains. -/
theorem curl_foamHomology_zero :
    Module.finrank ℚ ((curl true 1 one_pos).foamHomology 2 ℚ 0 1) <
      Module.finrank ℚ ((curl true 1 one_pos).chainPart 2 ℚ 0 1) := by
  classical
  set D := curl true 1 one_pos
  have := finiteDimensional_chainPart D 2 0 1
  obtain ⟨x, hx, -, ψ, hψ⟩ := curl_lowest
  have : IsEmpty {r : D.State // D.stateDegree r = 1} := ⟨fun r => by
    have h := r.2
    simp [D, stateDegree, crossingSign, ComplexTest.curl_isPositive] at h
    omega⟩
  have : Subsingleton (D.Chain 2 ℚ 1) := inferInstance
  set S := D.chainPart 2 ℚ 0 1 ⊓ LinearMap.ker ((D.differential 2 ℚ 0 1).restrictScalars ℚ)
  set B := ((D.chainPart 2 ℚ (-1) 1).map
    ((D.differential 2 ℚ (-1) 0).restrictScalars ℚ)).comap S.subtype
  have : FiniteDimensional ℚ S := Submodule.finiteDimensional_of_le inf_le_left
  let IG : AddCommGroup S := S.addCommGroup
  show Module.finrank ℚ (↥S ⧸ B) < _
  have hy : D.differential 2 ℚ (-1) 0 x ∈ S :=
    ⟨(D.isComplex 2 ℚ).2.1 (-1) 1 ⟨x, hx, rfl⟩, Subsingleton.elim _ _⟩
  have hB : B ≠ ⊥ := fun h => hψ <| by
    have h0 : (⟨_, hy⟩ : S) ∈ B := ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at h0
    rw [show D.differential 2 ℚ (-1) 0 x = 0 from congrArg Subtype.val h0, map_zero]
    simp
  have h1 : 0 < Module.finrank ℚ B :=
    Nat.pos_of_ne_zero fun h => hB (Submodule.finrank_eq_zero.1 h)
  have h2 : Module.finrank ℚ S ≤ Module.finrank ℚ (D.chainPart 2 ℚ 0 1) :=
    Submodule.finrank_mono inf_le_left
  have h3 := Submodule.finrank_quotient_add_finrank B
  omega

/-- The curl is homotopy equivalent to the circle keeping the degrees, before and after setting
the variables to zero: the first Reidemeister move. -/
theorem circle_curl_gradedEquivalent (N : ℕ) (hN : 2 ≤ N) :
    GradedHomotopyEquivalent N ℤ (circleDiagram 1 one_pos) (curl true 1 one_pos) ∧
      SpecialHomotopyEquivalent N ℤ ℚ (circleDiagram 1 one_pos) (curl true 1 one_pos) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Bool × Bool, PD.IsOrientedMove (.inl τ)
      ⟨HomflyExample.loops 1, HomflyExample.loopsO 1⟩
      ⟨HomflyExample.kinkPos, HomflyExample.kinkPosO⟩ := by decide +kernel
  have h := gradedHomotopyEquivalent_of_first hN (fun _ => rfl) (fun _ => rfl)
    (CodedSanity.circle_coded 1 one_pos) CodedSanity.curl_coded.1 hτ
  exact ⟨h, h.special ℚ⟩

/-- The complexes at zero of circle and curl are not isomorphic: the curl has chains in
homological degree `-1`, so homotopy equivalence is weaker than isomorphism. -/
theorem circle_curl_not_iso :
    IsEmpty ((circleDiagram 1 one_pos).specialComplex 2 ℤ ℚ 1 ≅
      (curl true 1 one_pos).specialComplex 2 ℤ ℚ 1) := by
  refine ⟨fun e => ?_⟩
  have := chain_subsingleton 2 ℤ (circleDiagram 1 one_pos) rfl (i := -1) (by decide)
  have : Subsingleton ((circleDiagram 1 one_pos).ReducedChain 2 ℤ (-1)) :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  have hc : Subsingleton ((curl true 1 one_pos).specialPart 2 ℤ ℚ (-1) 1) :=
    haveI : Subsingleton (((circleDiagram 1 one_pos).specialComplex 2 ℤ ℚ 1).X (-1)) :=
      inferInstanceAs (Subsingleton ((circleDiagram 1 one_pos).specialPart 2 ℤ ℚ (-1) 1))
    (HomologicalComplex.Hom.isoApp e (-1)).toLinearEquiv.symm.injective.subsingleton
  obtain ⟨hne, -⟩ := curl_specialHomology
  refine not_subsingleton _ (⟨fun a b => Subtype.ext ?_⟩ :
    Subsingleton ((curl true 1 one_pos).specialPart 2 ℚ ℚ (-1) 1))
  obtain ⟨x, hx, hxa⟩ := ((curl true 1 one_pos).map_specialToRat_specialPart 2 (-1) 1).ge a.2
  obtain ⟨y, hy, hyb⟩ := ((curl true 1 one_pos).map_specialToRat_specialPart 2 (-1) 1).ge b.2
  rw [← hxa, ← hyb, show x = y from congrArg Subtype.val (hc.elim ⟨x, hx⟩ ⟨y, hy⟩)]


open Classical in
/-- Khovanov's term: for `gl_3` and colour one, with `P` crossings of writhe `1`, his negative
ones, and `M` of writhe `-1`, the chains of degree `-P + i` have the graded rank of the direct sum
of the state spaces of their resolutions shifted by `3 P - 2 M - i`, and there are none unless
`0 ≤ i ≤ P + M`. -/
theorem chainRank_khovanov_term (D : DrawnDiagram) (hD : ∀ e, D.colour e = 1) (i : ℤ) :
    let P : ℤ := ∑ c, if D.IsPositive c then 1 else 0
    let M : ℤ := ∑ c, if D.IsPositive c then 0 else 1
    D.HasChainRank 3 ℚ (-P + i) (LaurentPolynomial.T (3 * P - 2 * M - i) *
        ∑ r : {r : D.State // D.stateDegree r = -P + i}, (D.resolution r.1).moyEvaluation 3) ∧
      (i < 0 ∨ P + M < i → D.HasChainRank 3 ℚ (-P + i) 0) := by
  intro P M
  have h := hasChainRank_chainRank D 3 (hasHomogeneousBasis_resolution D 3) (-P + i)
  refine ⟨?_, fun hi => ?_⟩
  · convert h using 1
    rw [chainRank, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨hd, hs⟩ := ComplexTest.colour_one_degrees D hD r.1
    rw [r.2] at hd
    congr 2
    simp only [P, M] at *
    omega
  · rwa [chainRank_eq_zero] at h
    intro r hr
    obtain ⟨hd, -⟩ := ComplexTest.colour_one_degrees D hD r
    rw [hr] at hd
    have hj : ∀ c, ((r c : ℕ) : ℤ) ≤ 1 := fun c => by
      have := (r c).isLt
      simp [leftColour, rightColour, hD] at this
      omega
    have h0 : (0 : ℤ) ≤ ∑ c, if D.IsPositive c then 1 - ((r c : ℕ) : ℤ) else (r c : ℕ) :=
      Finset.sum_nonneg fun c _ => by have := hj c; split_ifs <;> omega
    have h1 : (∑ c, if D.IsPositive c then 1 - ((r c : ℕ) : ℤ) else (r c : ℕ)) ≤
        (∑ c, if D.IsPositive c then (1 : ℤ) else 0) +
          ∑ c, if D.IsPositive c then (0 : ℤ) else 1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ => by have := hj c; split_ifs <;> omega
    simp only [P, M] at *
    omega

/-- The Euler characteristic of the complex: in every homological degree it is free on elements of
definite degrees for its grading, and the alternating sum of their powers of `q` is the invariant
of Murakami, Ohtsuki and Yamada, which for `N = 3` and colour one is Kuperberg's bracket. -/
theorem complex_categorifies (D : DrawnDiagram) (N : ℕ) :
    ∃ p : ℤ → LaurentPolynomial ℤ,
      (∀ i, ∃ (n : ℕ) (b : Module.Basis (Fin n) (SymPoly N ℚ) (D.Chain N ℚ i)) (deg : Fin n → ℤ),
        (∀ a, b a ∈ (D.complex N ℚ).2 i (deg a)) ∧ p i = ∑ a, LaurentPolynomial.T (deg a)) ∧
      ∑ᶠ i : ℤ, LaurentPolynomial.C ((i.negOnePow : ℤˣ) : ℤ) * p i = D.colouredMOYInvariant N :=
  ⟨D.chainRank N, fun i => (hasChainRank_iff_homogeneousBasis N ℚ D i _).1
    (hasChainRank_chainRank D N (hasHomogeneousBasis_resolution D N) i), D.finsum_chainRank N⟩

/-- The Euler characteristic of the homology at zero: it is finite dimensional, and the alternating
sum over the homological degrees of the dimensions in the degrees `j` is the same invariant. -/
theorem specialHomology_categorifies (D : DrawnDiagram) (N : ℕ) :
    (∀ i j : ℤ, FiniteDimensional ℚ (D.specialHomology N ℚ ℚ i j)) ∧
      {x : ℤ × ℤ | Nontrivial (D.specialHomology N ℚ ℚ x.1 x.2)}.Finite ∧
      ∑ᶠ x : ℤ × ℤ, LaurentPolynomial.C
          (((x.1.negOnePow : ℤˣ) : ℤ) * (Module.finrank ℚ (D.specialHomology N ℚ ℚ x.1 x.2) : ℤ)) *
        LaurentPolynomial.T x.2 = D.colouredMOYInvariant N :=
  D.eulerChar_specialHomology N (hasHomogeneousBasis_resolution D N) (D.isComplex N ℚ)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
/-- The grading of the complex has the powers of `q` of the resolutions: linked circles of colours
`1` and `2` have for `gl_2` chains in the degree `-3` and none in the degree `-5`. -/
theorem pair_complex_degrees :
    (∃ x ∈ ((twoCircles true 1 2 one_pos two_pos).complex 2 ℚ).2 0 (-3), x ≠ 0) ∧
      ∀ x ∈ ((twoCircles true 1 2 one_pos two_pos).complex 2 ℚ).2 0 (-5), x = 0 := by
  classical
  obtain ⟨n, b, deg, hb, hp⟩ := linked_pair_chainRank.1
  have hc : ∀ j : ℤ, ((Finset.univ.filter fun a => deg a = j).card : ℤ) =
      (if -3 = j then 1 else 0) + (if -1 = j then 1 else 0) := fun j => by
    have h := congrArg (fun p : LaurentPolynomial ℤ => p.coeff j) hp
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply,
      Finset.sum_boole] at h
    exact h.symm
  refine ⟨?_, fun x hx => ?_⟩
  · obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter fun a => deg a = -3).card by
      have := hc (-3)
      norm_num at this
      omega)
    exact ⟨b a, (Finset.mem_filter.1 ha).2 ▸
      (twoCircles true 1 2 one_pos two_pos).mem_chainPart_of_repr 2 ℚ b deg hb a, b.ne_zero a⟩
  · have h : b.repr x = 0 := Finsupp.ext fun a => Subtype.ext <| MvPolynomial.support_eq_empty.1 <|
      Finset.eq_empty_of_forall_notMem fun m hm => by
        have := (hb (-5) x).1 hx a m hm
        have h1 := hc (deg a)
        have h2 : 0 < (Finset.univ.filter fun b => deg b = deg a).card :=
          Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩⟩
        split_ifs at h1 <;> omega
    simpa using h

/-- Between consecutive degrees the complex has the differential of the diagram. -/
theorem complex_d_of_add_one (D : DrawnDiagram) {i i' : ℤ} (h : i + 1 = i') :
    ((D.complex N k).1.d i i').hom = D.differential N k i i' := by
  subst h
  exact complex_d N k D i

open Classical in
/-- At a positive curl the differential is the unzip with the sign `+`: the class of a foam into
the thick resolution goes to the class of that foam followed by the membrane to the smoothing. -/
theorem positive_curl_membrane
    (r : {r : (curl true 1 one_pos).State // (curl true 1 one_pos).stateDegree r = -1})
    (r' : {r : (curl true 1 one_pos).State // (curl true 1 one_pos).stateDegree r = 0})
    (hne : ∀ c, c ≠ (0 : Fin 1) → r.1 c = r'.1 c)
    (hc : (r.1 (0 : Fin 1) : ℕ) = r'.1 (0 : Fin 1) + 1)
    (F : FoamBetween PlaneWeb.empty ((curl true 1 one_pos).resolution r.1)) :
    (((curl true 1 one_pos).complex N k).1.d (-1) 0).hom
        (Pi.single r (StateSpace.foamClass N k F)) r' =
      StateSpace.foamClass N k (F.stack (FoamBetween.membrane
        ((curl true 1 one_pos).isSquareStep_resolution_symm hne hc))) := by
  have hp := (ComplexTest.curl_isPositive true (0 : Fin 1)).2 rfl
  have hs : (curl true 1 one_pos).IsStepAt (0 : Fin 1) r.1 r'.1 :=
    ⟨fun d hd => (hne d hd).symm, by rwa [if_pos hp]⟩
  rw [complex_d_of_add_one N k _ (show (-1 : ℤ) + 1 = 0 by decide)]
  refine (FurtherTheory.stepSum_single _ N k (fun c s => (curl true 1 one_pos).stepSign c s)
    r r' hs _).trans ?_
  rw [ComplexTest.curl_sign, one_smul, StateSpace.foamMap_foamClass, stepFoam, dif_pos hp]

open Classical in
/-- At a negative curl the differential is the zip with the sign `+`, from the smoothing in degree
`0` to the thick resolution in degree `1`. -/
theorem negative_curl_membrane
    (r : {r : (curl false 1 one_pos).State // (curl false 1 one_pos).stateDegree r = 0})
    (r' : {r : (curl false 1 one_pos).State // (curl false 1 one_pos).stateDegree r = 1})
    (hne : ∀ c, c ≠ (0 : Fin 1) → r'.1 c = r.1 c)
    (hc : (r'.1 (0 : Fin 1) : ℕ) = r.1 (0 : Fin 1) + 1)
    (F : FoamBetween PlaneWeb.empty ((curl false 1 one_pos).resolution r.1)) :
    (((curl false 1 one_pos).complex N k).1.d 0 1).hom
        (Pi.single r (StateSpace.foamClass N k F)) r' =
      StateSpace.foamClass N k (F.stack (FoamBetween.membrane
        ((curl false 1 one_pos).isSquareStep_resolution hne hc))) := by
  have hp : ¬ (curl false 1 one_pos).IsPositive (0 : Fin 1) := fun h =>
    Bool.false_ne_true ((ComplexTest.curl_isPositive false (0 : Fin 1)).1 h)
  have hs : (curl false 1 one_pos).IsStepAt (0 : Fin 1) r.1 r'.1 :=
    ⟨hne, by rwa [if_neg hp]⟩
  rw [complex_d_of_add_one N k _ (show (0 : ℤ) + 1 = 1 by decide)]
  refine (FurtherTheory.stepSum_single _ N k (fun c s => (curl false 1 one_pos).stepSign c s)
    r r' hs _).trans ?_
  rw [ComplexTest.curl_sign, one_smul, StateSpace.foamMap_foamClass, stepFoam, dif_neg hp]

open Classical in
/-- The signs are those of a tensor product of the crossing complexes in their order: of two
overlapping circles, out of the resolution thick at the first crossing only, the zip at the second
crossing enters with `-` and the unzip at the first with `+`. -/
theorem overlap_complex_signs
    (r : {r : (twoCircles false 1 1 one_pos one_pos).State //
      (twoCircles false 1 1 one_pos one_pos).stateDegree r = -1})
    (s t : {r : (twoCircles false 1 1 one_pos one_pos).State //
      (twoCircles false 1 1 one_pos one_pos).stateDegree r = 0})
    (h₀ : (r.1 (0 : Fin 2) : ℕ) = 1)
    (hs : ∀ c, c ≠ (1 : Fin 2) → s.1 c = r.1 c)
    (hs₁ : (s.1 (1 : Fin 2) : ℕ) = r.1 (1 : Fin 2) + 1)
    (ht : ∀ c, c ≠ (0 : Fin 2) → r.1 c = t.1 c)
    (ht₀ : (r.1 (0 : Fin 2) : ℕ) = t.1 (0 : Fin 2) + 1)
    (F : FoamBetween PlaneWeb.empty ((twoCircles false 1 1 one_pos one_pos).resolution r.1)) :
    (((twoCircles false 1 1 one_pos one_pos).complex N k).1.d (-1) 0).hom
        (Pi.single r (StateSpace.foamClass N k F)) s =
      -StateSpace.foamClass N k (F.stack (FoamBetween.membrane
        ((twoCircles false 1 1 one_pos one_pos).isSquareStep_resolution hs hs₁))) ∧
    (((twoCircles false 1 1 one_pos one_pos).complex N k).1.d (-1) 0).hom
        (Pi.single r (StateSpace.foamClass N k F)) t =
      StateSpace.foamClass N k (F.stack (FoamBetween.membrane
        ((twoCircles false 1 1 one_pos one_pos).isSquareStep_resolution_symm ht ht₀))) := by
  let D := twoCircles false 1 1 one_pos one_pos
  have hp0 : D.IsPositive (0 : Fin 2) := by simp [D, ResolutionValues.pair_positive]
  have hp1 : ¬ D.IsPositive (1 : Fin 2) := by simp [D, ResolutionValues.pair_positive]
  have ha : D.IsStepAt (1 : Fin 2) r.1 s.1 := ⟨hs, by rwa [if_neg hp1]⟩
  have hb : D.IsStepAt (0 : Fin 2) r.1 t.1 := ⟨fun d hd => (ht d hd).symm, by rwa [if_pos hp0]⟩
  have hfirst : D.stepSign (0 : Fin 2) r.1 = 1 := by
    rw [stepSign, Finset.sum_eq_zero fun d hd => absurd (Finset.mem_filter.1 hd).2
      (Fin.not_lt_zero d)]
    simp
  rw [complex_d_of_add_one N k _ (show (-1 : ℤ) + 1 = 0 by decide)]
  constructor
  · refine (FurtherTheory.stepSum_single _ N k (fun c s => D.stepSign c s) r s ha _).trans ?_
    rw [ComplexTest.second_sign D (0 : Fin 2) (1 : Fin 2) rfl rfl r.1 h₀, neg_one_smul,
      StateSpace.foamMap_foamClass, stepFoam, dif_neg hp1]
  · refine (FurtherTheory.stepSum_single _ N k (fun c s => D.stepSign c s) r t hb _).trans ?_
    rw [hfirst, one_smul, StateSpace.foamMap_foamClass, stepFoam, dif_pos hp0]

open Classical in
/-- A step with a map that is not zero gives a differential that is not zero. -/
theorem complex_d_ne_zero_of_step (D : DrawnDiagram) (N : ℕ) {i i' : ℤ} (hi : i + 1 = i')
    {c : Fin D.numCrossings} {r r' : D.State} (h : D.IsStepAt c r r') (hr : D.stateDegree r = i)
    (hr' : D.stateDegree r' = i')
    (hne : StateSpace.foamMap N ℚ (D.stepFoam h) ≠ 0) : (D.complex N ℚ).1.d i i' ≠ 0 := by
  intro e
  obtain ⟨F, -, hF⟩ := StateSpace.exists_homogeneous_ne_zero ℚ hne
  refine hF ?_
  have h0 : D.differential N ℚ i i' = 0 :=
    (complex_d_of_add_one N ℚ D hi).symm.trans (congrArg ModuleCat.Hom.hom e)
  have h1 : D.stepSign c r • StateSpace.foamMap N ℚ (D.stepFoam h)
      (StateSpace.foamClass N ℚ F) = 0 := by
    rw [← FurtherTheory.stepSum_single D N ℚ (fun c s => D.stepSign c s) ⟨r, hr⟩ ⟨r', hr'⟩ h]
    show D.differential N ℚ i i' (Pi.single ⟨r, hr⟩ (StateSpace.foamClass N ℚ F)) ⟨r', hr'⟩ = 0
    rw [h0]
    rfl
  rcases Int.units_eq_one_or (∑ d ∈ Finset.univ.filter (· < c), ((r d : ℕ) : ℤ)).negOnePow with
    e | e <;> simpa [stepSign, e] using h1

/-- For `gl_2` the differential of a negative curl, from degree `0` to degree `1`, is not zero. -/
theorem negative_curl_complex_d_ne_zero :
    ((curl false 1 one_pos).complex 2 ℚ).1.d 0 1 ≠ 0 := by
  have hp : ¬ (curl false 1 one_pos).IsPositive (0 : Fin 1) := fun h =>
    Bool.false_ne_true ((ComplexTest.curl_isPositive false (0 : Fin 1)).1 h)
  refine complex_d_ne_zero_of_step _ 2 (by decide) (ComplexTest.negative_step (0 : Fin 1)).1
    ?_ ?_ ?_
  · simp [stateDegree, ComplexTest.smoothing]
  · simp [stateDegree, crossingSign, ComplexTest.curl_isPositive, ComplexTest.thick]
  · rw [stepFoam, dif_neg hp]
    exact FurtherTheory.zip_negative_ne_zero rfl rfl _

/-- For colour `2` the complex of a positive curl has three terms and both its differentials are
not zero: for `gl_4` the one from degree `-2` and the one from degree `-1`. -/
theorem colour_two_complex_steps :
    ((curl true 2 two_pos).complex 4 ℚ).1.d (-2) (-1) ≠ 0 ∧
      ((curl true 2 two_pos).complex 4 ℚ).1.d (-1) 0 ≠ 0 := by
  let D := curl true 2 two_pos
  have hp : ∀ c : Fin 1, D.IsPositive c := fun c => by simp [D, DrawnDiagram.IsPositive, det2]
  let s : ℕ → D.State := fun v _ => ⟨min v 2, by simp [D, leftColour, rightColour]⟩
  have hd : ∀ v, v ≤ 2 → D.stateDegree (s v) = -(v : ℤ) := fun v hv => by
    simp [D, stateDegree, crossingSign, hp, s, hv]
  have hs : ∀ v, v < 2 → D.IsStepAt (0 : Fin 1) (s (v + 1)) (s v) := fun v hv =>
    ⟨fun d hd => absurd (Subsingleton.elim (α := Fin 1) d 0) hd, by
      rw [if_pos (hp 0)]
      simp [s]
      omega⟩
  refine ⟨complex_d_ne_zero_of_step D 4 (by decide) (hs 1 (by decide)) (hd 2 le_rfl)
    (hd 1 (by decide)) ?_, complex_d_ne_zero_of_step D 4 (by decide) (hs 0 (by decide))
    (hd 1 (by decide)) (hd 0 (by decide)) ?_⟩ <;> rw [stepFoam, dif_pos (hp 0)]
  · exact FurtherTheory.colour_two_thick_ne_zero rfl rfl _
  · exact FurtherTheory.colour_two_middle_ne_zero rfl rfl _

set_option synthInstance.maxHeartbeats 100000 in
/-- The terms of the complex: for `gl_2` a positive curl has the thick resolution, free of rank
`2`, in degree `-1`, and the smoothing, free of rank `4`, in degree `0`. -/
theorem curl_complex_terms :
    Module.finrank (SymPoly 2 ℚ) (((curl true 1 one_pos).complex 2 ℚ).1.X (-1)) = 2 ∧
      Module.finrank (SymPoly 2 ℚ) (((curl true 1 one_pos).complex 2 ℚ).1.X 0) = 4 := by
  have key : ∀ {i : ℤ} {p : LaurentPolynomial ℤ} (m : ℕ),
      (curl true 1 one_pos).HasChainRank 2 ℚ i p →
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) p = m →
      Module.finrank (SymPoly 2 ℚ) ((curl true 1 one_pos).Chain 2 ℚ i) = m := by
    rintro i p m ⟨n, b, deg, -, rfl⟩ h
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    simp [LaurentPolynomial.eval₂_T] at h
    exact_mod_cast h
  exact ⟨key 2 curl_chainRank.1 (by simp [LaurentPolynomial.eval₂_T]),
    key 4 curl_chainRank.2 (by simp [LaurentPolynomial.eval₂_T])⟩

/-- A negative curl too is homotopy equivalent to the circle keeping the degrees. -/
theorem circle_negative_curl_gradedEquivalent (N : ℕ) (hN : 2 ≤ N) :
    GradedHomotopyEquivalent N ℤ (circleDiagram 1 one_pos) (curl false 1 one_pos) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Bool × Bool, PD.IsOrientedMove (.inl τ)
      ⟨HomflyExample.loops 1, HomflyExample.loopsO 1⟩
      ⟨HomflyExample.kinkNeg, HomflyExample.kinkNegO⟩ := by decide +kernel
  exact gradedHomotopyEquivalent_of_first hN (fun _ => rfl) (fun _ => rfl)
    (CodedSanity.circle_coded 1 one_pos) CodedSanity.curl_coded.2 hτ

/-- For colour one, diagrams that differ by a Reidemeister move of any kind have complexes that
are homotopy equivalent keeping the degrees. -/
theorem reidemeister_gradedEquivalent (N : ℕ) (hN : 2 ≤ N) (D D' : DrawnDiagram) (P P' : PD)
    (o : P.Orientation) (o' : P'.Orientation)
    (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool) (hD : ∀ e, D.colour e = 1)
    (hD' : ∀ e, D'.colour e = 1) (hP : D.IsCodedBy P o) (hP' : D'.IsCodedBy P' o')
    (hm : PD.IsOrientedReidemeisterMove τ ⟨P, o⟩ ⟨P', o'⟩) :
    GradedHomotopyEquivalent N ℤ D D' :=
  gradedHomotopyEquivalent_of_forms
    (fun D D' P P' o o' hD hD' hP hP' hi => gradedHomotopyEquivalent_of_isoCarrying N (D := D)
      (D' := D') (P := P) (P' := P') (o := o) (o' := o') hD hD' hP hP' hi)
    (fun τ hτ => gradedHomotopyEquivalent_of_basicForm (τ := τ) hN
      (fun _ hDp _ _ b _ _ hga hlo hup =>
        (b.isBraidWord hga).hasMatchedCubes hDp N (DrawnDiagram.isPositive_three hlo hup)) hτ)
    hD hD' hP hP' hm

end GlFoam.HomologyTest
