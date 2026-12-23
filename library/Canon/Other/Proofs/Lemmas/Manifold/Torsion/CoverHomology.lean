import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularComplexExists
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.HomologyOrders
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.CoveringCycles
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SemilocallySimplyConnected

/-!
# The homology of the coverings between the maximal abelian one and the space

A covering of a finite CW complex that is the quotient of the maximal abelian covering by the
kernel of a homomorphism `π` of `H₁` onto a group `G` has its singular homology computed by the
cellular complex of the maximal abelian covering with coefficients moved to `ℤ[G]`, and `G` acts
alike on both.

## Main results

* `CellularChainComplex.exists_homologyEquiv_intermediateCover`: any such covering.
* `CellularChainComplex.exists_homologyEquiv_cover`: the maximal abelian covering itself.
-/

noncomputable section

namespace Canon

open CategoryTheory Set Topology MaximalAbelianCover

variable {X : Type} [TopologicalSpace X] {x : X} {G : Type} [CommGroup G] {E : Type}
  [TopologicalSpace E] [MulAction G E]

namespace MaximalAbelianCover

/-- Through `q`, the covering `p : E → X` is the quotient of the maximal abelian covering by the
kernel of `π`, with `G` acting freely on it. -/
structure IsIntermediateCover (P : MaximalAbelianCover X x)
    (π : Abelianization (FundamentalGroup X x) →* G) (p : E → X) (q : C(P.Total, E)) : Prop where
  /-- It is a covering. -/
  isCoveringMap : IsCoveringMap p
  /-- The map from the maximal abelian covering lies over the space. -/
  proj_comp : ∀ e, p (q e) = P.proj e
  /-- The map is equivariant along the homomorphism. -/
  map_smul : ∀ h e, q (h • e) = π h • q e
  /-- The action is free. -/
  smul_injective : ∀ e : E, Function.Injective fun g : G => g • e
  /-- The map is onto. -/
  surjective : Function.Surjective q
  /-- The homomorphism is onto. -/
  map_surjective : Function.Surjective π

variable (P : MaximalAbelianCover X x) {π : Abelianization (FundamentalGroup X x) →* G}
  {p : E → X} {q : C(P.Total, E)}

/-- The maximal abelian covering is the quotient of itself by the trivial group. -/
theorem isIntermediateCover_id :
    P.IsIntermediateCover (MonoidHom.id _) P.proj (ContinuousMap.id P.Total) where
  isCoveringMap := P.isQuotientCoveringMap.isCoveringMap
  proj_comp _ := rfl
  map_smul _ _ := rfl
  smul_injective e :=
    have := P.isQuotientCoveringMap.isCancelSMul
    fun g g' h ↦ IsCancelSMul.right_cancel g g' e h
  surjective := Function.surjective_id
  map_surjective := Function.surjective_id

variable {P}

/-- The group acts over the space. -/
theorem IsIntermediateCover.proj_smul (hq : P.IsIntermediateCover π p q) (g : G) (e : E) :
    p (g • e) = p e := by
  obtain ⟨h, rfl⟩ := hq.map_surjective g
  obtain ⟨e, rfl⟩ := hq.surjective e
  rw [← hq.map_smul, hq.proj_comp, hq.proj_comp, P.isQuotientCoveringMap.map_smul]

end MaximalAbelianCover

/-- The chains over the skeleta of a space over a CW complex increase with the dimension. -/
theorem chainsWithin_skeleton_le [T2Space X] [CWComplex (univ : Set X)] (p : E → X) {i k m : ℕ}
    (hkm : k ≤ m) :
    chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) i ≤
      chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (m : ℕ) : Set X)) i :=
  chainsWithin_mono (preimage_mono (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 hkm)))

/-- Translation by an element of a group acting by homeomorphisms, as a continuous map. -/
def translationMap [ContinuousConstSMul G E] (g : G) : C(E, E) :=
  ⟨fun e ↦ g • e, continuous_const_smul g⟩

variable [T2Space X] [CWComplex (univ : Set X)] {P : MaximalAbelianCover X x}

namespace CellularChainComplex

variable (K : CellularChainComplex P) {n : ℕ}

/-- The singular chain of a cellular chain of the maximal abelian covering: the combination of
its translated oriented lifted cells. -/
def liftedChain (n : ℕ) : K.complex.Chains n →+ singularChains P.Total n :=
  (sumCellChainHom P (K.lift n)).comp <| AddMonoidHom.mk'
    (fun v k ↦ (K.orientation n k : ℤ) • v k) fun _ _ ↦ funext fun _ ↦ zsmul_add _ _ _

/-- The chain of a cellular chain, cell by cell. -/
theorem liftedChain_apply (v : K.complex.Chains n) : K.liftedChain n v =
    ∑ k, toIntChain (P.cellChain (K.lift n k) ((K.orientation n k : ℤ) • v k)) :=
  map_sum toIntChain (fun k ↦ P.cellChain (K.lift n k) ((K.orientation n k : ℤ) • v k)) Finset.univ

/-- The chain of a cellular chain lies over the skeleton. -/
theorem liftedChain_mem (v : K.complex.Chains n) :
    K.liftedChain n v ∈ chainsWithin (P.skeletonPreimage (n + 1)) n := by
  rw [liftedChain_apply]
  refine sum_mem fun k _ ↦ ?_
  induction ((K.orientation n k : ℤ) • v k) using MonoidAlgebra.induction_linear with
  | zero => rw [cellChain_zero, map_zero]; exact zero_mem _
  | add a b ha hb => rw [cellChain_add, map_add]; exact add_mem ha hb
  | single g m =>
    rw [cellChain_single, map_zsmul, toIntChain_simplexChain]
    refine zsmul_mem (toChain_mem_chainsOf ?_) m
    rintro _ ⟨t, rfl⟩
    exact mem_preimage.2 ((P.isQuotientCoveringMap.map_smul g).trans ((K.lift n k).proj_map _) ▸
      range_cellMap_subset _ ⟨_, rfl⟩)

/-- The boundary of the chain of a cellular chain is the chain of the cellular boundary, up to a
boundary over the skeleton and a chain over the skeleton below. -/
theorem exists_d_liftedChain_sub_mem (v : K.complex.Chains (n + 1)) :
    ∃ w ∈ chainsWithin (P.skeletonPreimage (n + 1)) (n + 1),
      singularBoundary P.Total n (K.liftedChain (n + 1) v) - K.liftedChain n (K.complex.d n v) -
          singularBoundary P.Total n w ∈ chainsWithin (P.skeletonPreimage n) n := by
  choose w hw hd using K.differential_spec n
  let o : ∀ j, ℤ := fun j ↦ (K.orientation (n + 1) j : ℤ)
  have hj : ∀ j, ∃ u ∈ chainsSupportedIn ℤ (n + 1) (P.skeletonPreimage (n + 1)),
      ((singularChainsOver ℤ P.Total).d (n + 1) n).hom
          (simplexChain ℤ (K.lift (n + 1) j).simplex)
        - ∑ k, P.cellChain (K.lift n k)
          ((o j * (K.orientation n k : ℤ)) • K.complex.differential n k j)
        - ((singularChainsOver ℤ P.Total).d (n + 1) n).hom u ∈
          chainsSupportedIn ℤ n (P.skeletonPreimage n) := fun j ↦ by
    refine ⟨o j • w j, zsmul_mem (hw j) _, ?_⟩
    convert zsmul_mem (hd j) (o j) using 1
    simp only [o, zsmul_sub, map_zsmul, smul_smul, Int.units_coe_mul_self, one_smul]
    congr 2
    refine Eq.trans ?_ (map_sum (zsmulAddGroupHom (α := (singularChainsOver ℤ P.Total).X n)
      (K.orientation (n + 1) j : ℤ)) _ _).symm
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (map_zsmul (cellChainHom P (K.lift n k)) _ _).trans (mul_zsmul _ _ _)
  choose u hu hdu using fun j ↦ P.exists_d_cellChain_sub_sum_mem (K.lift n)
    (K.lift (n + 1) j) (hj j) (o j • v j)
  refine ⟨∑ j, toIntChain (u j), sum_mem fun j _ ↦ toIntChain_mem (hu j), ?_⟩
  convert sum_mem (t := Finset.univ) fun j _ ↦ toIntChain_mem (hdu j) using 1
  simp only [map_sub, toIntChain_d, Finset.sum_sub_distrib, liftedChain_apply, map_sum]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_sum, show ∀ f : Fin (K.complex.rank (n + 1)) → MonoidAlgebra ℤ _,
    ∑ j, P.cellChain (K.lift n k) (f j) = P.cellChain (K.lift n k) (∑ j, f j) from
    fun f ↦ (map_sum (cellChainHom P (K.lift n k)) f _).symm]
  congr 2
  rw [BasedChainComplex.d, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_smul_comm, ← mul_assoc, Int.units_coe_mul_self, one_mul, mul_comm (v j)]

variable [ContinuousConstSMul G E]

/-- The singular chain in the covering of a chain of cells with coefficients in `ℤ[G]`: the
translates of the images of the oriented lifted cells. -/
def coverChain (q : C(P.Total, E)) (n : ℕ) :
    (Fin (K.complex.rank n) → MonoidAlgebra ℤ G) →+ singularChains E n :=
  AddMonoidHom.mk' (fun v ↦ ∑ k, (v k).coeff.sum fun g m ↦ ((K.orientation n k : ℤ) * m) •
      SingularSimplex.toChain (((translationMap (E := E) g).comp q).comp (K.lift n k).simplex))
    fun v w ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Pi.add_apply, MonoidAlgebra.coeff_add]
      exact Finsupp.sum_add_index' (fun _ ↦ by rw [mul_zero, zero_zsmul])
        fun _ _ _ ↦ by rw [mul_add, add_zsmul]

/-- The chain of one cell with a monomial coefficient. -/
theorem coverChain_single (q : C(P.Total, E)) (k : Fin (K.complex.rank n)) (g : G) (m : ℤ) :
    K.coverChain q n (Pi.single k (MonoidAlgebra.single g m)) = ((K.orientation n k : ℤ) * m) •
      SingularSimplex.toChain (((translationMap (E := E) g).comp q).comp (K.lift n k).simplex) := by
  simp only [coverChain, AddMonoidHom.mk'_apply]
  rw [Finset.sum_eq_single k
    (fun l _ hl ↦ by rw [Pi.single_eq_of_ne hl]; exact Finsupp.sum_zero_index)
    (by simp), Pi.single_eq_same, MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by rw [mul_zero, zero_zsmul])

/-- Translation multiplies the chain of cells by the element. -/
theorem pushChain_translationMap_coverChain (q : C(P.Total, E)) (g : G)
    (v : Fin (K.complex.rank n) → MonoidAlgebra ℤ G) :
    pushChain (translationMap (E := E) g) n (K.coverChain q n v) =
      K.coverChain q n (MonoidAlgebra.of ℤ G g • v) := by
  rw [← Finset.univ_sum_single v, Finset.smul_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Pi.single_smul, smul_eq_mul]
  generalize v k = a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp only [mul_zero, Pi.single_zero, map_zero]
  | add a b ha hb => simp only [mul_add, Pi.single_add, map_add, ha, hb]
  | single g' m =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, coverChain_single,
      coverChain_single, map_zsmul, pushChain_toChain]
    congr 2
    ext t
    exact smul_smul g g' _

section Intermediate

variable {π : Abelianization (FundamentalGroup X x) →* G} {p : E → X} {q : C(P.Total, E)}
  (hq : P.IsIntermediateCover π p q)

include hq

/-- The chain with coefficients moved to `ℤ[G]` is the image of the chain of the maximal abelian
covering. -/
theorem coverChain_map (v : K.complex.Chains n) :
    K.coverChain q n (MonoidAlgebra.mapDomainRingHom ℤ π ∘ v) =
      pushChain q n (K.liftedChain n v) := by
  rw [liftedChain_apply, map_sum]
  simp only [coverChain, AddMonoidHom.mk'_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  induction v k using MonoidAlgebra.induction_linear with
  | zero => simp [cellChain_zero]
  | add a b ha hb =>
    rw [map_add, zsmul_add, cellChain_add, map_add, map_add, ← ha, ← hb, MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ by rw [mul_zero, zero_zsmul])
      fun _ _ _ ↦ by rw [mul_add, add_zsmul]
  | single h m =>
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [mul_zero, zero_zsmul]),
      MonoidAlgebra.smul_single, cellChain_single, smul_eq_mul, map_zsmul, map_zsmul,
      toIntChain_simplexChain, pushChain_toChain]
    congr 2
    ext t
    exact (hq.map_smul h _).symm

omit [T2Space X] [CWComplex (univ : Set X)] [ContinuousConstSMul G E] in
/-- Every chain with coefficients in `ℤ[G]` comes from one with coefficients in `ℤ[H₁]`. -/
theorem exists_mapDomain_comp_eq {ι : Type*} (v : ι → MonoidAlgebra ℤ G) :
    ∃ u : ι → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)),
      MonoidAlgebra.mapDomainRingHom ℤ π ∘ u = v := by
  have hsurj : Function.Surjective (MonoidAlgebra.mapDomainRingHom ℤ π) := fun a ↦ by
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩
    | single g m =>
      obtain ⟨h, rfl⟩ := hq.map_surjective g
      exact ⟨MonoidAlgebra.single h m, MonoidAlgebra.mapDomain_single ..⟩
  exact ⟨fun i ↦ (hsurj (v i)).choose, funext fun i ↦ (hsurj (v i)).choose_spec⟩

omit [ContinuousConstSMul G E] in
/-- The map to the covering respects the skeleta. -/
theorem mapsTo_skeleton (k : ℕ) : MapsTo q (P.skeletonPreimage k)
    (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) := fun e he ↦
  mem_preimage.2 ((hq.proj_comp e).symm ▸ he)

/-- Translations respect the skeleta. -/
theorem mapsTo_translationMap (g : G) (k : ℕ) :
    MapsTo (translationMap (E := E) g)
      (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X))
      (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) := fun e he ↦
  mem_preimage.2 ((hq.proj_smul g e).symm ▸ he)

/-- The chain in the covering lies over the skeleton. -/
theorem coverChain_mem (v : Fin (K.complex.rank n) → MonoidAlgebra ℤ G) :
    K.coverChain q n v ∈ chainsWithin (skeletonOver p n) n := by
  obtain ⟨u, rfl⟩ := exists_mapDomain_comp_eq hq v
  rw [K.coverChain_map hq]
  exact pushChain_mem_chainsWithin q (mapsTo_skeleton hq _) (K.liftedChain_mem u)

/-- In the covering, the boundary of the chain of a cellular chain is that of the cellular
boundary, up to a boundary over the skeleton and a chain over the skeleton below. -/
theorem exists_d_coverChain_sub_mem
    (v : (K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).Chains (n + 1)) :
    ∃ w ∈ chainsWithin (skeletonOver p n) (n + 1),
      singularBoundary E n (K.coverChain q (n + 1) v) -
          K.coverChain q n ((K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).d n v) -
          singularBoundary E n w ∈
        chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) n := by
  obtain ⟨u, rfl⟩ := exists_mapDomain_comp_eq hq (ι := Fin (K.complex.rank (n + 1))) v
  obtain ⟨w, hw, hd⟩ := K.exists_d_liftedChain_sub_mem u
  refine ⟨pushChain q (n + 1) w, pushChain_mem_chainsWithin q (mapsTo_skeleton hq _) hw, ?_⟩
  have := pushChain_mem_chainsWithin q (mapsTo_skeleton hq _) hd
  rwa [map_sub, map_sub, pushChain_singularBoundary, pushChain_singularBoundary,
    ← K.coverChain_map hq, ← K.coverChain_map hq, ← BasedChainComplex.d_baseChange] at this

variable [RelCWComplex.Finite (univ : Set X)]

/-- A chain over the skeleton with boundary over the skeleton below is that of a chain of cells,
up to a boundary and a chain over the skeleton below. -/
theorem exists_sub_coverChain_mem {z : singularChains E n}
    (hz : z ∈ chainsWithin (skeletonOver p n) n)
    (hd : (singularChainComplex E).d n (n - 1) z ∈
      chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) (n - 1)) :
    ∃ v : Fin (K.complex.rank n) → MonoidAlgebra ℤ G,
      ∃ w ∈ chainsWithin (skeletonOver p n) (n + 1),
      z - K.coverChain q n v - singularBoundary E n w ∈
        chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) n := by
  obtain ⟨s, m, w, hw, h⟩ := exists_sub_sum_cellMapLift_mem hq.isCoveringMap hz hd
  suffices hmem : (∑ c ∈ s, m c • SingularSimplex.toChain (c.2.1.comp (simplexToCube n))) ∈
      (K.coverChain (G := G) q n).range by
    obtain ⟨v, hv⟩ := hmem
    exact ⟨v, w, hw, by
      rw [show K.coverChain q n v = _ from hv]; exact h⟩
  refine sum_mem fun c _ ↦ zsmul_mem ?_ _
  obtain ⟨a, M, hM⟩ := c
  obtain ⟨k, rfl⟩ := (K.order n).surjective a
  obtain ⟨e, he⟩ := hq.surjective (M ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  obtain ⟨h₀, (hh : h₀ • (K.lift n k).center = e)⟩ :=
    P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 (((hq.proj_comp e).symm.trans
      (congrArg p he)).trans ((hM _).trans ((K.lift n k).proj_map _).symm))
  let L : C(Metric.closedBall (0 : Fin n → ℝ) 1, E) :=
    ((translationMap (E := E) (π h₀)).comp q).comp (K.lift n k).map
  have hL : ∀ v, p (L v) = cellMap n (K.order n k) v := fun v ↦
    ((hq.proj_smul _ _).trans (hq.proj_comp _)).trans ((K.lift n k).proj_map v)
  have hML : M = L := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1
    (eq_of_cellMapLift_eq hq.isCoveringMap (q := ⟨K.order n k, M, hM⟩)
      (q' := ⟨K.order n k, L, hL⟩) (v := ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
      (v' := ⟨0, Metric.mem_closedBall_self zero_le_one⟩) (by simp)
      (show _ = π h₀ • q (K.lift n k).center by rw [← hq.map_smul, hh, he])).1).2)
  refine ⟨Pi.single k (MonoidAlgebra.single (π h₀) (K.orientation n k : ℤ)), ?_⟩
  rw [coverChain_single, Int.units_coe_mul_self, one_zsmul]
  show _ = SingularSimplex.toChain (M.comp (simplexToCube n))
  rw [hML]
  rfl

/-- A chain of cells whose chain is a boundary relative to the skeleton below vanishes. -/
theorem eq_zero_of_coverChain_mem {v : Fin (K.complex.rank n) → MonoidAlgebra ℤ G}
    {w : singularChains E (n + 1)} (hw : w ∈ chainsWithin (skeletonOver p n) (n + 1))
    (h : K.coverChain q n v - singularBoundary E n w ∈
      chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) n) :
    v = 0 := by
  classical
  let L : Fin (K.complex.rank n) × G → CellMapLift p n := fun c ↦
    ⟨K.order n c.1, ((translationMap (E := E) c.2).comp q).comp (K.lift n c.1).map, fun y ↦
      ((hq.proj_smul _ _).trans (hq.proj_comp _)).trans ((K.lift n c.1).proj_map y)⟩
  have hL : Function.Injective L := by
    rintro ⟨k, g⟩ ⟨k', g'⟩ e
    obtain rfl := (K.order n).injective (congrArg Sigma.fst e)
    exact congrArg (Prod.mk k) (hq.smul_injective (q (K.lift n k).center)
      (congrArg (fun c : CellMapLift p n ↦ c.2.1 ⟨0, Metric.mem_closedBall_self zero_le_one⟩) e))
  let T := (Finset.univ : Finset (Fin (K.complex.rank n))).biUnion
    fun k ↦ (v k).coeff.support.image (Prod.mk k)
  let c : Fin (K.complex.rank n) × G → ℤ := fun a ↦
    (K.orientation n a.1 : ℤ) * (v a.1).coeff a.2
  have hsum : K.coverChain q n v = ∑ a ∈ T.image L,
      Function.extend L c 0 a • SingularSimplex.toChain (a.2.1.comp (simplexToCube n)) := by
    rw [Finset.sum_image fun _ _ _ _ e ↦ hL e, Finset.sum_biUnion fun k _ k' _ hk ↦
      Finset.disjoint_left.2 fun a ha ha' ↦ hk (by
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨g', -, e⟩ := Finset.mem_image.1 ha'
        exact (congrArg Prod.fst e).symm)]
    simp only [coverChain, AddMonoidHom.mk'_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_image fun _ _ _ _ e ↦ congrArg Prod.snd e, Finsupp.sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [hL.extend_apply]
    rfl
  rw [hsum] at h
  funext k
  refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  by_contra hne
  have := eq_zero_of_sum_cellMapLift_mem hq.isCoveringMap _ _ hw h
    (Finset.mem_image_of_mem L (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k,
      Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hne)⟩) : L (k, g) ∈ T.image L)
  rw [hL.extend_apply] at this
  exact hne ((mul_eq_zero.1 this).resolve_left (Units.ne_zero _))

end Intermediate

/-- A chain of cells corresponds to a singular cycle over the skeleton when its chain is that
cycle up to a boundary and a chain over the skeleton below. -/
def CorrespondsTo (p : E → X) (q : C(P.Total, E)) (n : ℕ)
    (v : Fin (K.complex.rank n) → MonoidAlgebra ℤ G) (z : singularChains E n) : Prop :=
  z ∈ chainsWithin (skeletonOver p n) n ∧
    (singularChainComplex E).d n (n - 1) z = 0 ∧
    ∃ w ∈ chainsWithin (skeletonOver p n) (n + 1),
      z - K.coverChain q n v - singularBoundary E n w ∈
        chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) n

variable {K} {π : Abelianization (FundamentalGroup X x) →* G} {p : E → X} {q : C(P.Total, E)}

/-- The correspondence respects differences. -/
theorem CorrespondsTo.sub {v v' : Fin (K.complex.rank n) → MonoidAlgebra ℤ G}
    {z z' : singularChains E n} (h : K.CorrespondsTo p q n v z)
    (h' : K.CorrespondsTo p q n v' z') : K.CorrespondsTo p q n (v - v') (z - z') := by
  obtain ⟨hz, hd, w, hw, hr⟩ := h
  obtain ⟨hz', hd', w', hw', hr'⟩ := h'
  refine ⟨sub_mem hz hz', by rw [map_sub, hd, hd', sub_zero], w - w', sub_mem hw hw', ?_⟩
  convert sub_mem hr hr' using 1
  rw [map_sub, map_sub]
  abel

/-- The correspondence respects sums. -/
theorem CorrespondsTo.add {v v' : Fin (K.complex.rank n) → MonoidAlgebra ℤ G}
    {z z' : singularChains E n} (h : K.CorrespondsTo p q n v z)
    (h' : K.CorrespondsTo p q n v' z') : K.CorrespondsTo p q n (v + v') (z + z') := by
  obtain ⟨hz, hd, w, hw, hr⟩ := h
  obtain ⟨hz', hd', w', hw', hr'⟩ := h'
  refine ⟨add_mem hz hz', by rw [map_add, hd, hd', add_zero], w + w', add_mem hw hw', ?_⟩
  convert add_mem hr hr' using 1
  rw [map_add, map_add]
  abel

/-- The zero chain corresponds to zero. -/
theorem CorrespondsTo.zero :
    K.CorrespondsTo p q n (0 : Fin (K.complex.rank n) → MonoidAlgebra ℤ G) 0 :=
  ⟨zero_mem _, map_zero _, 0, zero_mem _,
    by rw [map_zero, map_zero, sub_zero, sub_zero]; exact zero_mem _⟩

variable (hq : P.IsIntermediateCover π p q)
include hq

/-- The correspondence commutes with translations. -/
theorem CorrespondsTo.translate {v : Fin (K.complex.rank n) → MonoidAlgebra ℤ G}
    {z : singularChains E n} (h : K.CorrespondsTo p q n v z) (g : G) :
    K.CorrespondsTo p q n (MonoidAlgebra.of ℤ G g • v)
      (pushChain (translationMap (E := E) g) n z) := by
  obtain ⟨hz, hd, w, hw, hr⟩ := h
  refine ⟨pushChain_mem_chainsWithin _ (mapsTo_translationMap hq g _) hz, ?_,
    pushChain (translationMap (E := E) g) (n + 1) w,
    pushChain_mem_chainsWithin _ (mapsTo_translationMap hq g _) hw, ?_⟩
  · cases n with
    | zero => rw [(singularChainComplex E).shape _ _ (by simp)]; rfl
    | succ m =>
      show singularBoundary E m _ = 0
      rw [← pushChain_singularBoundary, show singularBoundary E m z = 0 from hd, map_zero]
  · convert pushChain_mem_chainsWithin (translationMap (E := E) g) (mapsTo_translationMap hq g _) hr
      using 1
    rw [map_sub, map_sub, pushChain_singularBoundary, K.pushChain_translationMap_coverChain]

variable [RelCWComplex.Finite (univ : Set X)]

/-- A chain of cells corresponding to a singular cycle is a cycle. -/
theorem CorrespondsTo.mem_cycles
    {v : (K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).Chains n}
    {z : singularChains E n} (h : K.CorrespondsTo p q n v z) :
    v ∈ (K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).cycles n := by
  obtain ⟨-, hd, w, hw, hr⟩ := h
  cases n with
  | zero => exact Submodule.mem_top
  | succ m =>
    obtain ⟨u, hu, hdu⟩ := K.exists_d_coverChain_sub_mem hq v
    refine K.eq_zero_of_coverChain_mem hq (sub_mem (neg_mem hu) hr) ?_
    convert neg_mem hdu using 1
    rw [map_sub, map_sub, map_sub, map_neg, singularBoundary_boundary, sub_zero,
      show singularBoundary E m z = 0 from hd]
    abel

variable (K)

/-- Every cycle of cells corresponds to a singular cycle. -/
theorem exists_correspondsTo
    {v : (K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).Chains n}
    (hv : v ∈ (K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).cycles n) :
    ∃ z, K.CorrespondsTo p q n v z := by
  cases n with
  | zero =>
    exact ⟨K.coverChain q 0 v, K.coverChain_mem hq v,
      by rw [(singularChainComplex E).shape _ _ (by simp)]; rfl, 0, zero_mem _,
      by rw [map_zero, sub_self, sub_zero]; exact zero_mem _⟩
  | succ m =>
    obtain ⟨w, hw, h⟩ := K.exists_d_coverChain_sub_mem hq v
    have h0 : K.coverChain q m
        ((K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).d m v) = 0 :=
      (congrArg (K.coverChain q m) (show _ = (fun _ ↦ 0) from hv)).trans (map_zero _)
    rw [h0, sub_zero, ← map_sub] at h
    obtain ⟨u, hu, hdu⟩ := exists_boundary_eq_of_mem_preimage_skeletonLT hq.isCoveringMap le_rfl h
      (ConcreteCategory.congr_hom ((singularChainComplex E).d_comp_d (m + 1) m (m - 1)) _)
    have hu' := chainsWithin_skeleton_le p m.le_succ hu
    refine ⟨K.coverChain q (m + 1) v - w - u, sub_mem (sub_mem (K.coverChain_mem hq v)
      (chainsWithin_skeleton_le p (m + 1).le_succ hw))
      (chainsWithin_skeleton_le p (m + 1).le_succ hu'), ?_, 0, zero_mem _, ?_⟩
    · show singularBoundary E m _ = 0
      rw [map_sub]
      exact sub_eq_zero.2 hdu.symm
    · convert neg_mem (add_mem hw hu') using 1
      rw [map_zero]
      abel

omit hq [ContinuousConstSMul G E] in
/-- A chain in the covering is over the cells of dimension less than some number. -/
theorem exists_chainsWithin_skeleton (k : ℕ) {i : ℕ} (z : singularChains E i) :
    ∃ m, k ≤ m ∧
      z ∈ chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (m : ℕ) : Set X)) i := by
  obtain ⟨N, hN⟩ := exists_skeletonLT_eq_univ X
  refine ⟨N + k, Nat.le_add_left k N, ?_⟩
  have huniv : p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (N + k : ℕ) : Set X) = univ :=
    eq_univ_of_univ_subset fun e _ ↦ RelCWComplex.skeletonLT_mono
      (Nat.cast_le.2 (Nat.le_add_right N k)) (hN.symm.subset (mem_univ (p e)))
  rw [huniv, chainsWithin_univ]
  exact AddSubgroup.mem_top z

/-- Every singular cycle is homologous to one corresponding to a cycle of cells. -/
theorem exists_correspondsTo_sub_boundary {z : singularChains E n}
    (hz : (singularChainComplex E).d n (n - 1) z = 0) :
    ∃ v ∈ (K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).cycles n, ∃ u,
      K.CorrespondsTo p q n v (z - singularBoundary E n u) := by
  obtain ⟨m, hm, hmem⟩ := exists_chainsWithin_skeleton (X := X) (p := p) (n + 1) z
  obtain ⟨u, hu⟩ := exists_sub_boundary_mem_of_le hq.isCoveringMap (Nat.lt_succ_self n) hm hmem
    (by rw [hz]; exact zero_mem _)
  have hd : (singularChainComplex E).d n (n - 1) (z - singularBoundary E n u) = 0 := by
    rw [map_sub, hz, zero_sub, neg_eq_zero]
    exact ConcreteCategory.congr_hom ((singularChainComplex E).d_comp_d (n + 1) n (n - 1)) u
  obtain ⟨v, w, hw, h⟩ := K.exists_sub_coverChain_mem hq hu (by rw [hd]; exact zero_mem _)
  have hc : K.CorrespondsTo p q n v (z - singularBoundary E n u) := ⟨hu, hd, w, hw, h⟩
  exact ⟨v, hc.mem_cycles hq, u, hc⟩

variable {K}

/-- A singular cycle corresponding to a boundary of cells is a boundary. -/
theorem CorrespondsTo.exists_boundary_eq
    {b : (K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).Chains (n + 1)}
    {z : singularChains E n}
    (h : K.CorrespondsTo p q n
      ((K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).d n b) z) :
    ∃ y, singularBoundary E n y = z := by
  obtain ⟨-, hd, w, -, hr⟩ := h
  obtain ⟨w', -, hr'⟩ := K.exists_d_coverChain_sub_mem hq b
  let s := K.coverChain q (n + 1) b + w - w'
  have hmem : z - singularBoundary E n s ∈
      chainsWithin (p ⁻¹' (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) n := by
    convert sub_mem hr hr' using 1
    rw [map_sub, map_add]
    abel
  obtain ⟨u, -, hu⟩ := exists_boundary_eq_of_mem_preimage_skeletonLT hq.isCoveringMap le_rfl hmem
    (by
      rw [map_sub, hd, zero_sub, neg_eq_zero]
      exact ConcreteCategory.congr_hom ((singularChainComplex E).d_comp_d (n + 1) n (n - 1)) s)
  exact ⟨s + u, by rw [map_add, hu, add_sub_cancel]⟩

/-- A cycle of cells corresponding to a boundary is a boundary. -/
theorem CorrespondsTo.mem_boundaries
    {v : (K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).Chains n}
    {y : singularChains E (n + 1)}
    (h : K.CorrespondsTo p q n v (singularBoundary E n y)) :
    v ∈ (K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).boundaries n := by
  obtain ⟨hz, -, w, hw, hr⟩ := h
  obtain ⟨m, hm, hmem⟩ := exists_chainsWithin_skeleton (X := X) (p := p) (n + 1 + 1) y
  obtain ⟨u, hu⟩ := exists_sub_boundary_mem_of_le hq.isCoveringMap (n := n + 1)
    (Nat.lt_succ_self (n + 1)) hm hmem (chainsWithin_skeleton_le p (n + 1).le_succ hz)
  have hy : singularBoundary E n (y - singularBoundary E (n + 1) u) = singularBoundary E n y := by
    rw [map_sub, singularBoundary_boundary, sub_zero]
  obtain ⟨b, w', hw', hb⟩ := K.exists_sub_coverChain_mem hq hu
    (show singularBoundary E n _ ∈ chainsWithin _ n from hy.symm ▸ hz)
  obtain ⟨w'', hw'', hd⟩ := K.exists_d_coverChain_sub_mem hq b
  refine ⟨b, sub_eq_zero.1 (K.eq_zero_of_coverChain_mem hq
    (w := w - w'' - (y - singularBoundary E (n + 1) u - K.coverChain q (n + 1) b -
      singularBoundary E (n + 1) w')) (sub_mem (sub_mem hw hw'') hb) ?_)⟩
  convert sub_mem hr hd using 1
  have hsub : ∀ a c : Fin (K.complex.rank n) → MonoidAlgebra ℤ G,
      K.coverChain q n (a - c) = K.coverChain q n a - K.coverChain q n c := map_sub _
  erw [hsub]
  rw [map_sub (singularBoundary E n) (w - w''),
    map_sub (singularBoundary E n) w, map_sub (singularBoundary E n) (y - _ - _),
    map_sub (singularBoundary E n) (y - _), singularBoundary_boundary, hy]
  abel

variable (K)

/-- The cellular complex with coefficients moved to `ℤ[G]` computes the singular homology of the
covering, translations corresponding to multiplication by the elements of `G`. -/
theorem exists_homologyEquiv_intermediateCover (n : ℕ) :
    ∃ f : (K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).Homology n ≃+
        singularHomology n E,
      ∀ (g : G) (ζ : (K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)).Homology n),
        f (MonoidAlgebra.of ℤ G g • ζ) = singularHomologyMap n (translationMap (E := E) g)
          (f ζ) := by
  let D := K.complex.baseChange (MonoidAlgebra.mapDomainRingHom ℤ π)
  let S := singularChainComplex E
  let cls : S.cycles n →+ singularHomology n E := (S.homologyπ n).hom.toAddMonoidHom
  choose z hz using fun v : D.cycles n ↦ K.exists_correspondsTo hq v.2
  choose ζ hζ using fun v ↦ ChainHomology.exists_iCycles_eq S n (hz v).2.1
  -- cycles corresponding to one class of cells give one singular class
  have huniq : ∀ {v : D.cycles n} {v' : D.Chains n} (a : S.cycles n),
      (v : D.Chains n) - v' ∈ D.boundaries n →
      K.CorrespondsTo p q n v' ((S.iCycles n).hom a) → cls (ζ v) = cls a := fun {v v'} a hb ha ↦ by
    obtain ⟨b, hb⟩ := hb
    obtain ⟨y, hy⟩ := CorrespondsTo.exists_boundary_eq hq (b := b)
      (z := z v - (S.iCycles n).hom a)
      ((congrArg (K.CorrespondsTo p q n · (z v - (S.iCycles n).hom a)) hb).mpr ((hz v).sub ha))
    refine sub_eq_zero.1 ((map_sub cls _ _).symm.trans
      ((ChainHomology.homologyπ_eq_zero_iff S n _).2 ⟨y, ?_⟩))
    rw [map_sub, hζ]
    exact hy
  have hadd : ∀ u v, cls (ζ (u + v)) = cls (ζ u) + cls (ζ v) := fun u v ↦ by
    rw [← map_add]
    refine huniq _ (v' := (u : D.Chains n) + v) (by simp) ?_
    rw [map_add, hζ, hζ]
    exact (hz u).add (hz v)
  let F : D.cycles n →+ singularHomology n E := AddMonoidHom.mk' (fun v ↦ cls (ζ v)) hadd
  have hker : ((D.boundaries n).comap (D.cycles n).subtype).toAddSubgroup ≤ F.ker := fun v hv ↦ by
    refine AddMonoidHom.mem_ker.2 ((huniq 0 (v' := 0) (by simpa using hv) ?_).trans (map_zero cls))
    rw [map_zero]
    exact CorrespondsTo.zero
  let Φ : D.Homology n →+ singularHomology n E := QuotientAddGroup.lift _ F hker
  have hbij : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).2 fun a ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      intro h
      obtain ⟨y, hy⟩ := (ChainHomology.homologyπ_eq_zero_iff S n (ζ v)).1 h
      refine (Submodule.Quotient.mk_eq_zero _).2 (CorrespondsTo.mem_boundaries hq (y := y) ?_)
      rw [show singularBoundary E n y = z v from hy.trans (hζ v)]
      exact hz v
    · obtain ⟨a, rfl⟩ := ChainHomology.homologyπ_surjective S n c
      obtain ⟨v, hv, u, hc⟩ :=
        K.exists_correspondsTo_sub_boundary hq (ChainHomology.d_iCycles S n a (n - 1))
      obtain ⟨b, hb⟩ := ChainHomology.exists_iCycles_eq S n hc.2.1
      refine ⟨Submodule.Quotient.mk ⟨v, hv⟩,
        (huniq (v := ⟨v, hv⟩) b (by simp) (hb.symm ▸ hc)).trans (sub_eq_zero.1
          ((map_sub cls _ _).symm.trans ((ChainHomology.homologyπ_eq_zero_iff S n _).2
            ⟨-u, ?_⟩)))⟩
      rw [map_sub, hb, map_neg]
      abel
  refine ⟨AddEquiv.ofBijective Φ hbij, fun g ↦ fun a ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have hnat := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (translationMap (E := E) g)))
      (ModuleCat.of ℤ ℤ)) n) (ζ v)
  refine (huniq _ (v' := MonoidAlgebra.of ℤ G g • (v : D.Chains n)) (by simp) ?_).trans hnat.symm
  refine (congrArg (K.CorrespondsTo p q n (MonoidAlgebra.of ℤ G g • (v : D.Chains n))) ?_).mpr
    ((hz v).translate hq g)
  rw [pushChain_eq_map, ← hζ v]
  exact ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i _ n) (ζ v)

omit hq [ContinuousConstSMul G E] in
/-- The cellular complex of the maximal abelian covering computes its singular homology, with
deck transformations corresponding to multiplication by their classes. -/
theorem exists_homologyEquiv_cover (n : ℕ) :
    ∃ f : K.complex.Homology n ≃+ singularHomology n P.Total,
      ∀ (g : Abelianization (FundamentalGroup X x)) (ζ : K.complex.Homology n),
        f (MonoidAlgebra.of ℤ _ g • ζ) = singularHomologyMap n (deckMap P g) (f ζ) := by
  have := P.isQuotientCoveringMap.toContinuousConstSMul
  have h := K.exists_homologyEquiv_intermediateCover P.isIntermediateCover_id n
  rw [MonoidAlgebra.mapDomainRingHom_id,
    show K.complex.baseChange
      (RingHom.id _) = K.complex by simp [BasedChainComplex.baseChange]] at h
  exact h

end CellularChainComplex

end Canon

end
