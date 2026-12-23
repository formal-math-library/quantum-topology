/-
The fundamental classes of a simplicial complex and of a triangulation.
-/
import Canon.Lemmas.SimplicialComplex.ChainOrderIso
import Canon.Lemmas.SimplicialComplex.CycleOrientation
import Canon.Lemmas.Triangulation.HomologyVanishing
import Canon.Lemmas.Triangulation.LocalClass

/-!
# Simplicial and singular fundamental classes

An oriented finite simplicial complex has a fundamental class in simplicial homology
(`Geometry.SimplicialComplex.CycleOrientation.fundamentalClass`), an oriented triangulation of a
space has one in the singular homology of the space (`TriangulationB.fundamentalClass`).  When the
triangulation has the simplices of the complex, the orientations are the same signs, and the
first class goes to the second under the map from simplicial to singular chains.

## Main results

* `SharedLemmasB.TriangulatedChains.orientationEquiv`: the orientations of the complex are those of
  the triangulation.
* `SharedLemmasB.TriangulatedChains.homologyMap_fundamentalClass`: the map from simplicial to singular
  homology takes the one fundamental class to the other.
-/

open CategoryTheory AlgebraicTopology AbstractSimplicialComplex

noncomputable section

namespace SharedLemmasB.TriangulatedChains

variable {E : Type} [AddCommGroup E] [Module ℝ E] {K : Geometry.SimplicialComplex ℝ E}
  [LinearOrder K.vertices] {X : Type} [TopologicalSpace X] {T : TriangulationB X}
  (e : K.vertices ≃o Fin T.numVertices)
  (he : ∀ s : Finset K.vertices, s ∈ K.abstractComplex ↔ s.map e.toEquiv.toEmbedding ∈ T.complex)

/-- The simplices of the complex are those of the triangulation. -/
def simplexEquiv (n : ℕ) : K.abstractComplex.Simplex n ≃ T.Simplex n :=
  (Simplex.orderIsoEquiv e he n).trans
    { toFun := fun s => ⟨s.vertices, s.mem, s.card_eq⟩
      invFun := fun s => ⟨s.1, s.2.1, s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The faces correspond as well. -/
theorem face_simplexEquiv {n : ℕ} (s : K.abstractComplex.Simplex (n + 1)) (i : Fin (n + 2)) :
    (simplexEquiv e he (n + 1) s).face i = simplexEquiv e he n (s.deleteVertex i) :=
  Subtype.ext (congrArg Simplex.vertices (Simplex.deleteVertex_orderIsoEquiv e he s i))

/-- A simplicial chain as a singular chain: a simplex is the affine singular simplex with its
vertices in increasing order. -/
def chainMap (n : ℕ) :
    (K.abstractComplex.Simplex n →₀ ℤ) →ₗ[ℤ] (singularChainComplexB ℤ X).X n :=
  Finsupp.linearCombination ℤ fun s =>
    singularChainComplexB.ofSimplex ℤ n (simplexEquiv e he n s).toSingular

/-- The singular chain of a simplex with a coefficient. -/
theorem chainMap_single {n : ℕ} (s : K.abstractComplex.Simplex n) (a : ℤ) :
    chainMap e he n (Finsupp.single s a) =
      a • singularChainComplexB.ofSimplex ℤ n (simplexEquiv e he n s).toSingular :=
  (Finsupp.linearCombination_single ℤ a s).trans (int_smul_eq_zsmul _ _ _)

/-- The boundary of a simplicial chain is that of its singular chain. -/
theorem chainMap_simplicialBoundaryMap {n : ℕ} (c : K.abstractComplex.Simplex (n + 1) →₀ ℤ) :
    chainMap e he n (simplicialBoundaryMap K.abstractComplex ℤ n c) =
      ((singularChainComplexB ℤ X).d (n + 1) n).hom (chainMap e he (n + 1) c) := by
  refine LinearMap.congr_fun (f := chainMap e he n ∘ₗ simplicialBoundaryMap K.abstractComplex ℤ n)
    (g := ((singularChainComplexB ℤ X).d (n + 1) n).hom ∘ₗ chainMap e he (n + 1))
    (Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_) c
  have h1 : simplicialBoundaryMap K.abstractComplex ℤ n (Finsupp.single s (1 : ℤ)) =
      ∑ m : Fin (n + 2), ((-1) ^ (m : ℕ) : ℤ) • Finsupp.single (s.deleteVertex m) (1 : ℤ) :=
    (Finsupp.linearCombination_single ℤ 1 s).trans (one_smul ℤ _)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [h1, map_sum, chainMap_single, one_smul, singularChainComplexB.d_ofSimplex]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_zsmul, chainMap_single, one_smul, ← face_simplexEquiv]
  exact congrArg _ (congrArg _ (ContinuousMap.ext fun x =>
    (TriangulationB.Simplex.toSingular_stdFace _ m x).symm))

/-- The map from simplicial to singular chains. -/
def toSingularChains :
    K.abstractComplex.simplicialChainComplex ℤ ⟶ singularChainComplexB ℤ X where
  f n := ModuleCat.ofHom (chainMap e he n)
  comm' := by
    rintro _ n rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    exact (chainMap_simplicialBoundaryMap e he c).symm.trans
      (congrArg (chainMap e he n) (LinearMap.congr_fun (d_hom_succ ℤ K.abstractComplex n) c).symm)

include e in
/-- The complex is finite, as the triangulation is. -/
theorem finite_faces : K.faces.Finite := by
  have : Fintype K.vertices := .ofEquiv _ e.symm.toEquiv
  refine (Set.finite_range fun s : Finset K.vertices =>
    s.map (Function.Embedding.subtype _)).subset fun s hs => ?_
  classical
  exact ⟨s.subtype (· ∈ K.vertices), Finset.subtype_map_of_mem fun x hx =>
    K.down_closed hs (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x)⟩

/-- The signs of the simplices make a cycle in the complex exactly when they do in the
triangulation. -/
theorem d_signedSum_eq_zero_iff {d : ℕ} (ε : T.Simplex d → ℤˣ) :
    ((K.abstractComplex.simplicialChainComplex ℤ).d d (d - 1)).hom
        (K.signedSum d fun s => ε (simplexEquiv e he d s)) = 0 ↔
      ∀ t ∈ T.complex.faces, ∑ᶠ s : T.Simplex d, ∑ i : Fin (d + 1),
        (if s.1.erase (s.vertex i) = t then (-1) ^ (i : ℕ) * (ε s : ℤ) else 0) = 0 := by
  classical
  cases d with
  | zero =>
    rw [(K.abstractComplex.simplicialChainComplex ℤ).shape 0 (0 - 1) (by simp)]
    refine iff_of_true rfl fun t ht => ?_
    refine (finsum_congr fun s => Finset.sum_eq_zero fun i _ => if_neg fun h => ?_).trans
      finsum_zero
    have h1 : (s.1.erase (s.vertex i)).card = 0 :=
      (Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ s.2.2 i)).trans (by rw [s.2.2])
    exact (T.nonempty_of_mem t ht).ne_empty (h ▸ Finset.card_eq_zero.1 h1)
  | succ n =>
    have : Fintype (K.abstractComplex.Simplex (n + 1)) := .ofEquiv _ (simplexEquiv e he _).symm
    have key (t : K.abstractComplex.Simplex n) :
        simplicialBoundaryMap K.abstractComplex ℤ n
          (K.signedSum (n + 1) fun s => ε (simplexEquiv e he (n + 1) s)) t =
        ∑ᶠ s : T.Simplex (n + 1), ∑ i : Fin (n + 2),
          (if s.1.erase (s.vertex i) = (simplexEquiv e he n t).1
            then (-1) ^ (i : ℕ) * (ε s : ℤ) else 0) := by
      rw [← finsum_comp_equiv (simplexEquiv e he (n + 1)), Geometry.SimplicialComplex.signedSum,
        finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [simplicialBoundaryMap, Finsupp.linearCombination_single, Finsupp.smul_apply,
        Finsupp.finsetSum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (simplexEquiv e he (n + 1) s).1.erase ((simplexEquiv e he (n + 1) s).vertex i) =
          (simplexEquiv e he n t).1 ↔ s.deleteVertex i = t := by
        rw [← (simplexEquiv e he n).apply_eq_iff_eq, ← face_simplexEquiv, Subtype.ext_iff]
        rfl
      simp only [hi, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [Nat.add_sub_cancel, d_hom_succ]
    constructor
    · intro h t ht
      by_cases hc : t.card = n + 1
      · have h1 := (key ((simplexEquiv e he n).symm ⟨t, ht, hc⟩)).symm.trans
          (DFunLike.congr_fun (F := K.abstractComplex.Simplex n →₀ ℤ) h _)
        rwa [Equiv.apply_symm_apply] at h1
      · refine (finsum_congr fun s => Finset.sum_eq_zero fun i _ => if_neg fun h1 => hc ?_).trans
          finsum_zero
        rw [← h1]
        exact (s.face i).2.2
    · exact fun h => Finsupp.ext fun t => (key t).trans (h _ (simplexEquiv e he n t).2.1)

/-- The orientations of the complex are those of the triangulation. -/
def orientationEquiv (d : ℕ) : K.CycleOrientation d ≃ T.Orientation d where
  toFun o :=
    { sign := fun s => o.sign ((simplexEquiv e he d).symm s)
      boundary_eq_zero := (d_signedSum_eq_zero_iff e he _).1 (by
        simpa only [Equiv.symm_apply_apply] using o.d_signedSum) }
  invFun o :=
    { finite := finite_faces e
      sign := fun s => o.sign (simplexEquiv e he d s)
      d_signedSum := (d_signedSum_eq_zero_iff e he _).2 o.boundary_eq_zero }
  left_inv o := by
    ext
    simp
  right_inv o := by
    cases o
    simp

/-- **The two fundamental classes correspond.** -/
theorem homologyMap_fundamentalClass {d : ℕ} (o : K.CycleOrientation d) :
    (HomologicalComplex.homologyMap (toSingularChains e he) d).hom o.fundamentalClass =
      T.fundamentalClass (orientationEquiv e he d o) := by
  rw [o.fundamentalClass_eq_cycleClass, homologyMap_cycleClass ℤ _ _ _ o.isCycle_signedSum]
  refine Eq.trans ?_ (TriangulationB.fundamentalClass_eq_cycleClass _).symm
  congr 1
  have : Fintype (K.abstractComplex.Simplex d) := .ofEquiv _ (simplexEquiv e he _).symm
  change chainMap e he d (K.signedSum d o.sign) = _
  rw [← finsum_comp_equiv (simplexEquiv e he d), Geometry.SimplicialComplex.signedSum,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [chainMap_single]
  simp [orientationEquiv]

end SharedLemmasB.TriangulatedChains
