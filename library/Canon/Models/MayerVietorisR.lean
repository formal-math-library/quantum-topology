import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Lemmas.SingularHomology.DualAugmented
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# Spaces without singular homology in a given positive degree

For a commutative ring `A`, the predicate `SmallChains.CyclesBoundR A T n` expresses that
`H_{n+1}(T; A)` is zero.  It is invariant under homeomorphism and holds for every contractible
space.  Mayer-Vietoris lets us deduce it for a union of two open sets.  We apply this to the
punctured plane, covered by two slit planes, whose homology is zero from degree two on.

## Main statements

* `SmallChains.cyclesBoundR_union_succ`: the case of two open sets whose intersection has no
  homology one degree lower.
* `SmallChains.cyclesBoundR_union_disjoint`: the case of two disjoint open sets.
* `SmallChains.cyclesBoundR_puncturedPlane`: `H_{n+2}(ℂ ∖ {0}; A) = 0`.
-/

universe u

noncomputable section

open CategoryTheory Limits
open Set AlgebraicTopology

namespace SmallChains

/-- The singular homology `H_{n+1}(T; A)` is zero: each `(n + 1)`-cycle of `T` with coefficients
in `A` bounds. -/
def CyclesBoundR (A : Type u) [CommRing A] (T : Type u) [TopologicalSpace T] (n : ℕ) : Prop :=
  IsZero <|
    ((singularHomologyFunctor (ModuleCat.{u} A) (n + 1)).obj (ModuleCat.of A A)).obj (TopCat.of T)

variable {A : Type u} [CommRing A] {T T' : Type u}
  [TopologicalSpace T] [TopologicalSpace T'] {n : ℕ}

/-- Unfolds `CyclesBoundR` to the vanishing of a homology module. -/
theorem cyclesBoundR_iff : CyclesBoundR A T n ↔ IsZero
    (((singularHomologyFunctor (ModuleCat.{u} A) (n + 1)).obj (ModuleCat.of A A)).obj
      (TopCat.of T)) :=
  ⟨fun h => h, fun h => h⟩

/-- The property passes along a homeomorphism. -/
theorem CyclesBoundR.of_homeomorph (bound : CyclesBoundR A T' n) (φ : T ≃ₜ T') :
    CyclesBoundR A T n :=
  cyclesBoundR_iff.2 <| IsZero.of_iso (cyclesBoundR_iff.1 bound)
    (AlgebraicTopology.singularHomologyIsoOfHomeomorph _ _ φ)

/-- A contractible space has no homology in positive degrees. -/
theorem cyclesBoundR_of_contractible (A : Type u) [CommRing A] (T : Type u)
    [TopologicalSpace T] [ContractibleSpace T] (n : ℕ) : CyclesBoundR A T n :=
  cyclesBoundR_iff.2 <|
    AlgebraicTopology.isZero_singularHomologyFunctor_of_contractibleSpace _ n.succ_ne_zero T

/-- An empty space has no homology in any degree, not even in degree zero. -/
theorem isZero_homology_of_isEmpty (A : Type u) [CommRing A] (E : TopCat.{u}) [IsEmpty E]
    (m : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} A) m).obj (ModuleCat.of A A)).obj E) := by
  have noChains := TopCat.isZero_chainComplex_X_of_isEmpty A E m
  refine HomologicalComplex.ExactAt.isZero_homology ?_
  exact ShortComplex.exact_of_isZero_X₂ _ noChains

variable {P Q : Set T}

/-- If two open sets have no homology in degree `n + 2` and their intersection has none in degree
`n + 1`, then their union has none in degree `n + 2`. -/
theorem cyclesBoundR_union_succ (openP : IsOpen P) (openQ : IsOpen Q)
    (boundP : CyclesBoundR A P (n + 1)) (boundQ : CyclesBoundR A Q (n + 1))
    (boundPQ : CyclesBoundR A ↥(P ∩ Q) n) : CyclesBoundR A ↥(P ∪ Q) (n + 1) := by
  -- the connecting map embeds the homology of the union into a zero module
  have inj :=
    SingularHomology.mono_unionMayerVietorisδ _ P Q openP openQ (n + 1) boundP boundQ
  exact IsZero.of_mono
    (SingularHomology.unionMayerVietorisδ _ P Q openP openQ (n + 1)) boundPQ

/-- If two disjoint open sets have no homology in some positive degree, neither has their
union. -/
theorem cyclesBoundR_union_disjoint (openP : IsOpen P) (openQ : IsOpen Q)
    (disjPQ : P ∩ Q = ∅) (boundP : CyclesBoundR A P n) (boundQ : CyclesBoundR A Q n) :
    CyclesBoundR A ↥(P ∪ Q) n := by
  have noPoints : IsEmpty (TopCat.of ↥(P ∩ Q)) := isEmpty_coe_sort.mpr disjPQ
  have inj := SingularHomology.mono_unionMayerVietorisδ _ P Q openP openQ n boundP boundQ
  have target := isZero_homology_of_isEmpty A (TopCat.of ↥(P ∩ Q)) n
  exact IsZero.of_mono (SingularHomology.unionMayerVietorisδ _ P Q openP openQ n) target

/-- The punctured plane has no homology from degree two on.  It is the union of the planes slit
along the negative and along the positive real axis, and these meet in the disjoint union of the
open upper and lower half planes. -/
theorem cyclesBoundR_puncturedPlane (A : Type) [CommRing A] (n : ℕ) :
    CyclesBoundR A ↥({0}ᶜ : Set ℂ) (n + 1) := by
  -- each slit plane is star-shaped, hence contractible
  have contrSlit : ContractibleSpace Complex.slitPlane :=
    Complex.starConvex_one_slitPlane.contractibleSpace ⟨_, Complex.one_mem_slitPlane⟩
  have contrNeg : ContractibleSpace ↥(-Complex.slitPlane) := by
    refine Complex.starConvex_one_slitPlane.neg.contractibleSpace ⟨-1, ?_⟩
    simp only [Set.mem_neg, neg_neg, Complex.one_mem_slitPlane]
  -- each half plane is convex, hence contractible
  have contrUp : ContractibleSpace ↥{w : ℂ | 0 < w.im} := by
    refine (convex_halfSpace_im_gt 0).contractibleSpace ?_
    exact ⟨Complex.I, by simp⟩
  have contrDown : ContractibleSpace ↥{w : ℂ | w.im < 0} := by
    refine (convex_halfSpace_im_lt 0).contractibleSpace ?_
    exact ⟨-Complex.I, by simp⟩
  have apart : {w : ℂ | 0 < w.im} ∩ {w : ℂ | w.im < 0} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun w hw => ?_
    simp only [mem_ofPred_eq, mem_inter_iff] at hw
    exact lt_asymm hw.1 hw.2
  -- the slit planes cover the punctured plane and meet in the half planes
  have cover : ({0}ᶜ : Set ℂ) = Complex.slitPlane ∪ -Complex.slitPlane := by
    ext w
    simp only [mem_union, Set.mem_neg, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun hw => Complex.mem_slitPlane_or_neg_mem_slitPlane hw, fun hw hzero =>
      hw.elim (fun a => Complex.slitPlane_ne_zero a hzero)
        (fun b => Complex.slitPlane_ne_zero b (neg_eq_zero.2 hzero))⟩
  have overlap : Complex.slitPlane ∩ -Complex.slitPlane =
      {w : ℂ | 0 < w.im} ∪ {w : ℂ | w.im < 0} := by
    ext w
    simp only [Complex.mem_slitPlane_iff, Set.mem_neg, mem_inter_iff, mem_union,
      mem_ofPred_eq, Complex.neg_im, Complex.neg_re, neg_ne_zero, neg_pos]
    grind
  -- apply Mayer-Vietoris to the cover, and then to the overlap
  refine CyclesBoundR.of_homeomorph ?_ (Homeomorph.setCongr cover)
  refine cyclesBoundR_union_succ Complex.isOpen_slitPlane Complex.isOpen_slitPlane.neg
    (cyclesBoundR_of_contractible A _ _) (cyclesBoundR_of_contractible A _ _) ?_
  refine CyclesBoundR.of_homeomorph ?_ (Homeomorph.setCongr overlap)
  exact cyclesBoundR_union_disjoint
    (isOpen_lt continuous_const Complex.continuous_im)
    (isOpen_lt Complex.continuous_im continuous_const) apart
    (cyclesBoundR_of_contractible A _ _) (cyclesBoundR_of_contractible A _ _)

end SmallChains
