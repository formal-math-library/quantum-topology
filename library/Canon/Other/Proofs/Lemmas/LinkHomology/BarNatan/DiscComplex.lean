import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SignCount
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CastValues
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DiagonalChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MovieChangeRing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Tautological
import Canon.Other.Proofs.Lemmas.LinkHomology.TotalHomology
import Canon.Other.Proofs.LinkHomology.BarNatan.DiscComplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The tautological functor on brackets and their maps, on chains

Through discs the matrices of formal cobordisms over the integers act on the images of brackets as
they act on Khovanov chains, over any ring. So the image of a bracket is the Khovanov complex, and
homotopic maps act alike on cycles up to boundaries.

## Main results

* `Canon.BarNatan.chainDiscs_bijOn`;
* `Canon.BarNatan.tautologicalComplex_d_chainDiscs`;
* `Canon.BarNatan.tautologicalComplexFunctor_map_chainDiscs`.
-/

noncomputable section

open CategoryTheory

namespace Canon.BarNatan

open LinkHomology UnorientedVirtualTangleDiagram VirtualTangleDiagram

universe u

variable {k : Type u} [CommRing k] {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

private lemma neg_one_pow_mul_self (m : ℕ) : (-1 : k) ^ m * (-1) ^ m = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The discs of a chain at a state. -/
theorem chainDiscs_apply (i : ℤ) (v : KhovanovGenerator D.toUnorientedDiagram → k)
    (B : (ofLinkDiagram D).Layer i) :
    chainDiscs k hD i v B = discMap k ⟨stateSmoothing hD B.1⟩
      fun l => (-1 : k) ^ B.1.card.choose 2 * v ⟨B.1, (codeLabels hD B.1).symm l⟩ :=
  (map_smul (discMap k _) ((-1 : k) ^ B.1.card.choose 2) _).symm

/-- In each degree the discs identify the chains of that degree with the families of morphisms. -/
theorem chainDiscs_bijOn (i : ℤ) :
    Set.BijOn (chainDiscs k hD i)
      ↑(⨆ j, khovanovChains k D i j : Submodule k _) Set.univ := by
  rw [← totalChains_eq_iSup]
  refine ⟨Set.mapsTo_univ _ _, fun v hv w hw h => funext fun g => ?_, fun x _ => ?_⟩
  · obtain ⟨B, l⟩ := g
    by_cases hB : (B.card : ℤ) - D.numNegative = i
    · have e := congrFun ((discEquiv k _).injective ((chainDiscs_apply i v ⟨B, hB⟩).symm.trans
        ((congrFun h ⟨B, hB⟩).trans (chainDiscs_apply i w ⟨B, hB⟩))))
        (codeLabels hD B l)
      simp only [Equiv.symm_apply_apply] at e
      exact (IsUnit.pow _ isUnit_one.neg).mul_left_cancel e
    · exact (hv ⟨B, l⟩ hB).trans (hw ⟨B, l⟩ hB).symm
  · refine ⟨fun g => if h : (g.state.card : ℤ) - D.numNegative = i then
        (-1 : k) ^ g.state.card.choose 2 * (discEquiv k ⟨stateSmoothing hD g.state⟩).symm
          (x ⟨g.state, h⟩) (codeLabels hD g.state g.label) else 0,
      fun g hg => dif_neg hg, funext fun B => (chainDiscs_apply i _ B).trans ?_⟩
    refine Eq.trans (congrArg (discMap k _) (funext fun l => ?_))
      ((discEquiv k _).apply_symm_apply (x B))
    refine (congrArg (_ * ·) (dif_pos B.2)).trans ?_
    show _ * ((-1 : k) ^ B.1.card.choose 2 * _) = _
    rw [← mul_assoc, neg_one_pow_mul_self, one_mul, Equiv.apply_symm_apply]

/-- A matrix over the integers, read over `k` among dotted cobordisms, takes the discs of a chain to
the discs of its image by the map of chains of the family. -/
theorem sum_chainDiscs_comp (f : FormalFamily hD hD') {r r' : ℤ}
    (hf : ∀ r₀, r₀ ≠ r → f r₀ r' = 0) (v : KhovanovGenerator D.toUnorientedDiagram → k)
    (B' : (ofLinkDiagram D').Layer r') :
    ∑ B : (ofLinkDiagram D).Layer r, chainDiscs k hD r v B ≫ (UndottedCob.toDotted k 0).map
        ((UndottedCob.changeRing (Int.castRingHom k) 0).map (f r r' B B')) =
      chainDiscs k hD' r' (familyChains k f v) B' := by
  refine (Finset.sum_congr rfl fun B _ => (congrArg (· ≫ _) (chainDiscs_apply r v B)).trans
    (discMap_naturality _ _)).trans
    ((map_sum (discMap k _) _ _).symm.trans (Eq.trans ?_ (chainDiscs_apply r' _ B').symm))
  refine congrArg _ (funext fun y => ?_)
  obtain ⟨y, rfl⟩ := (codeLabels hD' B'.1).surjective y
  refine (Finset.sum_apply _ _ _).trans
    ((Finset.sum_congr rfl fun B _ => dottedHomMap_changeLocalHom _ _ _).trans ?_)
  obtain ⟨B', rfl⟩ := B'
  show _ = (-1 : k) ^ B'.card.choose 2 * ∑ g, (familyCoeff f g
    ⟨B', (codeLabels hD' B').symm (codeLabels hD' B' y)⟩ : k) * v g
  rw [Equiv.symm_apply_apply, sum_generators_layer r _ fun g hg => by
    rw [familyCoeff_eq_zero f (hf _ hg), Int.cast_zero, zero_mul], Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  refine (Equiv.sum_comp (codeLabels hD B.1) _).symm.trans
    ((Finset.sum_congr rfl fun x _ => ?_).trans (Finset.mul_sum _ _ _).symm)
  refine Eq.trans ?_ (congrArg (fun n : ℤ => (-1 : k) ^ B'.card.choose 2 * ((n : k) * v ⟨B.1, x⟩))
    (familyCoeff_layer f B ⟨B', rfl⟩ x y)).symm
  show _ * ((-1 : k) ^ B.1.card.choose 2 * v ⟨B.1, (codeLabels hD B.1).symm
    (codeLabels hD B.1 x)⟩) = _
  rw [Equiv.symm_apply_apply]
  have alg : ∀ (n : ℤ) (a b : ℕ) (w : k), (n : k) * ((-1) ^ a * w) =
      (-1) ^ b * ((((-1) ^ (a + b) * n : ℤ) : k) * w) := fun n a b w => by
    have h : ((-1 : k) ^ b) * (-1) ^ b = 1 := neg_one_pow_mul_self b
    push_cast
    rw [pow_add]
    linear_combination (-((n : k) * (-1) ^ a * w)) * h
  exact alg _ _ _ _

/-- The discs of a chain of bidegree `(i, j)` have the degree `j` less the shift of the bracket. -/
theorem chainDiscs_mem_homogeneous {i j : ℤ} {v : KhovanovGenerator D.toUnorientedDiagram → k}
    (hv : v ∈ khovanovChains k D i j) (B : (ofLinkDiagram D).Layer i) :
    chainDiscs k hD i v B ∈
      DottedCob.homogeneous k (j - (i + D.writhe)) _ _ := by
  refine Submodule.smul_mem _ ((-1 : k) ^ B.1.card.choose 2) ?_
  rw [LinearMap.comp_apply, discMap, Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases h : v ⟨B.1, l ∘ closedCircleEquiv hD B.1⟩ = 0
  · simp [h]
  · obtain ⟨hi, hj⟩ := not_imp_comm.1 (hv ⟨B.1, l ∘ closedCircleEquiv hD B.1⟩) h
    refine Submodule.smul_mem _ _ ?_
    convert DottedCob.ofCobordism_mem_homogeneous (Cobordism.labelledDiscs _ l) using 3
    rw [degree_labelledDiscs, LinkDiagram.writhe_eq_sub,
      ← (closedCircleEquiv hD B.1).sum_comp]
    simp only [KhovanovGenerator.quantumDegree, KhovanovGenerator.homologicalDegree,
      KhovanovGenerator.bracketDegree, KhovanovGenerator.bracketHeight] at hi hj
    have hsum : (∑ x, (l (closedCircleEquiv hD B.1 x)).degree) + B.1.card + D.numPositive -
      2 * (D.numNegative : ℤ) = j := hj
    have hcard : (B.1.card : ℤ) - D.numNegative = i := hi
    refine Eq.trans (b := ∑ x, (l (closedCircleEquiv hD B.1 x)).degree) ?_ rfl
    linarith

/-- The differential of the image of the bracket is the Khovanov differential. -/
theorem tautologicalComplex_d_chainDiscs (i : ℤ)
    (v : KhovanovGenerator D.toUnorientedDiagram → k) :
    ((tautologicalComplexFunctor k).obj ((toDottedComplex k 0).obj
        ((ofLinkDiagram D).bracket k hD))).d i (i + 1)
        (chainDiscs k hD i v) = chainDiscs k hD (i + 1) (khovanovDifferential k D v) := by
  rw [← familyChains_differential (R := k) (hD := hD) (isPlanar_of_ofLinkDiagram hD)]
  funext B'
  refine (LocalCob.matrixRightComp_apply _ _ _ B').trans (Eq.trans ?_
    (sum_chainDiscs_comp ((ofLinkDiagram D).bracket ℤ hD).d
      (fun r₀ h => HomologicalComplex.shape _ _ _ fun e => h (add_right_cancel e)) v B'))
  refine Finset.sum_congr rfl fun B _ =>
    congrArg (fun e => chainDiscs k hD i v B ≫ (UndottedCob.toDotted k 0).map e) ?_
  exact (((ofLinkDiagram D).bracket_d_apply k hD i B B').trans
      (changeRing_edgeEntry (Int.castRingHom k) hD _ _).symm).trans
    (congrArg _ ((ofLinkDiagram D).bracket_d_apply ℤ hD i B B').symm)

/-- The image of a map of brackets with coefficients from the integers acts on discs as its map of
Khovanov chains. -/
theorem tautologicalComplexFunctor_map_chainDiscs
    (φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD') (i : ℤ)
    (v : KhovanovGenerator D.toUnorientedDiagram → k) :
    ((tautologicalComplexFunctor k).map
        ((toDottedComplex k 0).map (changeRingHom (Int.castRingHom k) φ))).f i
        (chainDiscs k hD i v) = chainDiscs k hD' i (formalChains k φ v) := by
  funext B'
  refine (LocalCob.matrixRightComp_apply _ _ _ B').trans (Eq.trans ?_
    (sum_chainDiscs_comp (chainFamily φ) (fun r₀ h => chainFamily_of_ne φ h) v B'))
  refine Finset.sum_congr rfl fun B _ =>
    congrArg (fun e => chainDiscs k hD i v B ≫ (UndottedCob.toDotted k 0).map e) ?_
  exact (changeRingHom_apply (Int.castRingHom k) φ i B B').trans
    (congrArg (UndottedCob.changeRing (Int.castRingHom k) 0).map
      (congrFun (congrFun (chainFamily_self φ i) B) B').symm)

/-- Homotopic maps of complexes of modules differ on a cycle by a boundary. -/
theorem apply_sub_apply_of_cycle {C C' : CochainComplex (ModuleCat.{u} k) ℤ} {f g : C ⟶ C'}
    (H : Homotopy f g) (i : ℤ) (x : C.X (i + 1)) (hx : C.d (i + 1) (i + 1 + 1) x = 0) :
    f.f (i + 1) x - g.f (i + 1) x = C'.d i (i + 1) (H.hom (i + 1) i x) := by
  rw [sub_eq_iff_eq_add, H.comm (i + 1),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    dNext_eq _ (show (ComplexShape.up ℤ).Rel (i + 1) (i + 1 + 1) from rfl)]
  simp [hx, add_comm]

/-- Homotopic maps of brackets act alike on the discs of cycles, up to the discs of boundaries. -/
theorem exists_boundary_of_homotopy {φ ψ : (ofLinkDiagram D).bracket k hD ⟶
      (ofLinkDiagram D').bracket k hD'} (h : Homotopy φ ψ)
    {z : KhovanovGenerator D.toUnorientedDiagram → k} (hz : khovanovDifferential k D z = 0) :
    ∃ u, ∀ i,
      ((tautologicalComplexFunctor k).map ((toDottedComplex k 0).map φ)).f i (chainDiscs k hD i z) -
        ((tautologicalComplexFunctor k).map ((toDottedComplex k 0).map ψ)).f i
            (chainDiscs k hD i z) =
        chainDiscs k hD' i (khovanovDifferential k D' u) := by
  classical
  let F := LocalCob.tautologicalMatFunctor (LocalCob.mk (R := dottedRelations k) Smoothing.empty)
  let H : Homotopy ((tautologicalComplexFunctor k).map ((toDottedComplex k 0).map φ))
      ((tautologicalComplexFunctor k).map ((toDottedComplex k 0).map ψ)) :=
    F.mapHomotopy ((UndottedCob.toDotted k 0).mapMat_.mapHomotopy h)
  choose v hv hvx using fun i : ℤ =>
    (chainDiscs_bijOn (hD := hD') (k := k) i).2.2 (Set.mem_univ
      (H.hom (i + 1) i (chainDiscs k hD (i + 1) z)))
  refine ⟨fun g => v g.homologicalDegree g, fun i => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
  rw [← tautologicalComplex_d_chainDiscs i]
  have hu : chainDiscs k hD' i (fun g => v g.homologicalDegree g) = chainDiscs k hD' i (v i) := by
    funext B
    refine (chainDiscs_apply i _ B).trans (Eq.trans ?_ (chainDiscs_apply i _ B).symm)
    refine congrArg _ (funext fun l => congrArg (_ * ·) ?_)
    exact congrArg (v · _) B.2
  rw [hu, hvx]
  exact apply_sub_apply_of_cycle H i _
    ((tautologicalComplex_d_chainDiscs (i + 1) z).trans (by rw [hz, map_zero]; rfl))

end Canon.BarNatan

end
