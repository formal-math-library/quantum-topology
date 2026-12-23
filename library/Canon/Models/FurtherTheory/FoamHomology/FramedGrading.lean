/-
The grading of foam homology by the crossing complexes of blackboard framed diagrams.
-/
import Canon.FoamCategories.Lasagna.LinkHomology
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Grading

/-!
# The framed grading of foam homology

The crossing complexes of a blackboard framed diagram put a factor `q` at the thick web of a
positive crossing, `q⁻¹` at that of a negative one and nothing at an oriented web.  In this grading
a foam into a resolution of homological degree `i` has its own degree less `i`.  The homology
`FoamCat.KhR` of a diagram of writhe `w` has these classes of bidegree `(i, j)` as its part of
bidegree `(i, j + (N - 1) w)`.

## Main definitions

* `FurtherTheory.FoamHomology.writhe`: the writhe of a drawn diagram.
* `FurtherTheory.FoamHomology.framedChains`: the combinations of foams of one framed degree.
* `FurtherTheory.FoamHomology.framedPart`: the classes of the cycles among them.

## Main results

* `FurtherTheory.FoamHomology.framedChains_eq`, `FurtherTheory.FoamHomology.framedPart_eq`: they
  are the chains and the classes of a degree moved by `N - 1` times the writhe.
* `FurtherTheory.FoamHomology.homologyMap_mem_framedPart`: the framed degree of the map that a chain
  map induces.
-/

open GlFoam FoamCat
open scoped DirectSum TensorProduct

namespace FurtherTheory.FoamHomology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The writhe of a drawn diagram: the sum of the signs of its crossings. -/
noncomputable def writhe (D : DrawnDiagram) : ℤ := ∑ c, D.crossingSign c

variable (N : ℕ) (k : Type) [CommRing k] (D : DrawnDiagram)

/-- The combinations of the foams from the empty web into the resolutions of homological degree `i`
that have degree `j + i`. -/
noncomputable def framedChains (i j : ℤ) : Submodule k (D.SpecialChain N ℤ k i) :=
  open Classical in
  Submodule.span k {c | ∃ (r : {r : D.State // D.stateDegree r = i})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1)),
    F.toDecoratedFoam.IsHomogeneous ∧ F.toDecoratedFoam.degree N = j + i ∧
      1 ⊗ₜ[ℤ] Submodule.Quotient.mk (Pi.single r (StateSpace.foamClass N ℤ F)) = c}

/-- The classes of bidegree `p = (i, j)` in the framed grading: those of the cycles that are
combinations of foams of degree `j + i` into resolutions of homological degree `i`. -/
noncomputable def framedPart (p : ℤ × ℤ) : Submodule k (KhR N k D) :=
  Submodule.span k {x | ∃ (j : ℤ) (c : ↥(D.specialPart N ℤ k p.1 j ⊓
      LinearMap.ker (D.specialDifferential N ℤ k p.1 (p.1 + 1)))),
    c.1 ∈ framedChains N k D p.1 p.2 ∧
      KhR.of N k D p.1 j (Submodule.Quotient.mk c) = x}

variable {D}

/-- The power of `q` of a resolution less `N - 1` times the writhe is minus its homological
degree. -/
theorem stateShift_sub_writhe (hD : D.IsUncoloured) (r : D.State) :
    D.stateShift N r - ((N : ℤ) - 1) * writhe D = -D.stateDegree r := by
  unfold writhe DrawnDiagram.stateShift DrawnDiagram.stateDegree
  rw [neg_neg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : D.baseShift N c = (N : ℤ) - 1 := by
    simp [DrawnDiagram.baseShift, DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _]
  rw [h]
  ring

/-- The chain at zero that has the element `z` at the resolution `r`. -/
private noncomputable def chainAt {i : ℤ} (r : {r : D.State // D.stateDegree r = i}) :
    StateSpace N ℤ (D.resolution r.1) →ₗ[ℤ] D.SpecialChain N ℤ k i :=
  open Classical in
  (TensorProduct.mk ℤ k (D.ReducedChain N ℤ i) 1).comp
    (((Submodule.mkQ _).comp (LinearMap.single (SymPoly N ℤ)
      (fun s : {r : D.State // D.stateDegree r = i} => StateSpace N ℤ (D.resolution s.1)) r))
        |>.toAddMonoidHom.toIntLinearMap)

/-- At zero a polynomial acts by its constant term. -/
private theorem chainAt_smul {i : ℤ} (r : {r : D.State // D.stateDegree r = i}) (p : SymPoly N ℤ)
    (z : StateSpace N ℤ (D.resolution r.1)) :
    chainAt N k r (p • z) = MvPolynomial.constantCoeff p.1 • chainAt N k r z := by
  classical
  have e : (Pi.single r (p • z) : D.Chain N ℤ i) = p • Pi.single r z :=
    map_smul (LinearMap.single (SymPoly N ℤ) (fun s : {r : D.State // D.stateDegree r = i} =>
      StateSpace N ℤ (D.resolution s.1)) r) p _
  show (1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single r (p • z)) : D.ReducedChain N ℤ i) =
    MvPolynomial.constantCoeff p.1 • (1 : k) ⊗ₜ[ℤ] _
  rw [e, FurtherProofs.SplitProduct.mk_smul, TensorProduct.tmul_smul]
  rfl

/-- A foam of the framed degree `j` gives a framed chain. -/
private theorem chainAt_foamClass_mem {i j : ℤ} (r : {r : D.State // D.stateDegree r = i})
    {F : FoamBetween PlaneWeb.empty (D.resolution r.1)} (hF : F.toDecoratedFoam.IsHomogeneous)
    (hd : F.toDecoratedFoam.degree N = j + i) :
    chainAt N k r (StateSpace.foamClass N ℤ F) ∈ framedChains N k D i j :=
  Submodule.subset_span ⟨r, F, hF, hd, rfl⟩

/-- The elements of degree `j + i` of a state space give framed chains. -/
private theorem chainAt_mem {i j : ℤ} (r : {r : D.State // D.stateDegree r = i})
    {z : StateSpace N ℤ (D.resolution r.1)}
    (hz : z ∈ StateSpace.part N ℤ (D.resolution r.1) (j + i)) :
    chainAt N k r z ∈ framedChains N k D i j := by
  suffices h : StateSpace.part N ℤ (D.resolution r.1) (j + i) ≤
      (AddSubgroup.toIntSubmodule (framedChains N k D i j).toAddSubgroup).comap (chainAt N k r) from
    h hz
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, d, F, hp, hF, hd, rfl⟩
  show chainAt N k r (p • StateSpace.foamClass N ℤ F) ∈ framedChains N k D i j
  rw [chainAt_smul]
  obtain rfl | h0 := eq_or_ne d 0
  · exact zsmul_mem (chainAt_foamClass_mem N k r hF (by simpa using hd)) _
  · rw [show MvPolynomial.constantCoeff p.1 = 0 from
      hp.coeff_eq_zero (by simpa using h0.symm), zero_smul]
    exact zero_mem _

/-- **The framed chains** of a diagram of writhe `w` in the degree `j` are the chains of the degree
`j + (N - 1) w`. -/
theorem framedChains_eq (hD : D.IsUncoloured) (i j : ℤ) :
    framedChains N k D i j = D.specialPart N ℤ k i (j + ((N : ℤ) - 1) * writhe D) := by
  classical
  have hs : ∀ r : {r : D.State // D.stateDegree r = i},
      j + ((N : ℤ) - 1) * writhe D - D.stateShift N r.1 = j + i := fun r => by
    have := stateShift_sub_writhe N hD r.1
    rw [r.2] at this
    linarith
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨r, F, hF, hd, rfl⟩
    refine Submodule.tmul_mem_baseChange_of_mem _ ⟨_, fun s _ => ?_, rfl⟩
    show _ ∈ StateSpace.part N ℤ (D.resolution s.1) _
    rw [hs]
    by_cases h : s = r
    · subst h
      rw [Pi.single_eq_same]
      exact Submodule.subset_span ⟨1, 0, F, MvPolynomial.isHomogeneous_one _ _, hF,
        by rw [hd]; simp, one_smul _ _⟩
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [DrawnDiagram.specialPart, Submodule.baseChange_eq_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    show (1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk x : D.ReducedChain N ℤ i) ∈ framedChains N k D i j
    rw [← Finset.univ_sum_single x, ← Submodule.mkQ_apply, map_sum, TensorProduct.tmul_sum]
    exact Submodule.sum_mem _ fun r _ => chainAt_mem N k r (hs r ▸ hx r trivial)

/-- **The framed grading.**  The classes of framed bidegree `(i, j)` of a diagram of writhe `w` are
the part of bidegree `(i, j + (N - 1) w)`. -/
theorem framedPart_eq (hD : D.IsUncoloured) (i j : ℤ) :
    framedPart N k D (i, j) = KhR.part N k D (i, j + ((N : ℤ) - 1) * writhe D) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨j', c, hc, rfl⟩
    rw [framedChains_eq N k hD] at hc
    obtain rfl | h := eq_or_ne j' (j + ((N : ℤ) - 1) * writhe D)
    · exact LinearMap.mem_range_self _ _
    · have h0 : c = 0 := Subtype.ext <| by
        have h1 := KhovanovStudies.LasagnaKuenneth.specialProjection_of_mem D N k (j := j') c.2.1
        rw [if_pos rfl, KhovanovStudies.LasagnaKuenneth.specialProjection_of_mem D N k hc,
          if_neg h.symm] at h1
        exact h1.symm
      rw [h0]
      have : (KhR.of N k D i j') (Submodule.Quotient.mk 0) = 0 := LinearMap.map_zero _
      exact this ▸ zero_mem _
  · rintro _ ⟨y, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact Submodule.subset_span ⟨_, c, (framedChains_eq N k hD i j).symm ▸ c.2.1, rfl⟩

/-- **The framed degree of a map.**  A chain map that raises `q` by `d` moves the framed degree by
`d` less `N - 1` times the change of the writhe. -/
theorem homologyMap_mem_framedPart {D' : DrawnDiagram} (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) {d : ℤ} (f : GradedChainMap N D D' d) {i j : ℤ} {x : KhR N k D}
    (hx : x ∈ framedPart N k D (i, j)) : f.homologyMap k x ∈
      framedPart N k D' (i, j + (d - ((N : ℤ) - 1) * (writhe D' - writhe D))) := by
  rw [framedPart_eq N k hD] at hx
  obtain ⟨v, rfl⟩ := hx
  rw [framedPart_eq N k hD', show j + (d - ((N : ℤ) - 1) * (writhe D' - writhe D)) +
    ((N : ℤ) - 1) * writhe D' = j + ((N : ℤ) - 1) * writhe D + d by ring]
  exact ⟨f.bidegreeMap k i _ v, (f.homologyMap_of i _ v).symm⟩

end FurtherTheory.FoamHomology
