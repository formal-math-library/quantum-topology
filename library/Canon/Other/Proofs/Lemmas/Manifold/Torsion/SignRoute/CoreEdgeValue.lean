import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreDegree
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreEdgeAxis
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreSurfaces
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualEdgeValues
import Canon.Other.Proofs.Lemmas.Topology.TubeCoordinates

/-!
# The boundary of a weighted fundamental cycle at the cores

Simplicial cells of a closed oriented 3-manifold have cores that carry tubes, and a weight is
given on the segments between barycentres by a cocycle off the cores. The boundary of the weighted
fundamental cycle vanishes at the edges off the cores, and at an edge at the core of a tube it is
minus the value on the longitude times the sign with which the edge runs along the core.

## Main results

* `Canon.IsSimplicialCells.weightedChain_weightedChain_eq_of_lift`,
  `Canon.IsSimplicialCells.weightedChain_weightedChain_eq_neg_mul`
* `Canon.IsSimplicialCells.weightedChain_weightedChain_eq_of_arc`,
  `Canon.IsSimplicialCells.weightedChain_weightedChain_eq_zero`
-/

noncomputable section

open Set Topology Function AffineMap ComplexConjugate
open scoped Manifold ContDiff Real

namespace Canon

open BasedChainComplex (weighted weightedChain weightedChain_one)

/-- A cochain without coboundary off a set takes opposite values on the two directions of a
segment off it. -/
theorem apply_simplexSegment_symm {X : Type} [TopologicalSpace X] {K : Set X}
    {f : SingularSimplex X 1 → ℤ}
    (hf : ∀ w ∈ chainsWithin Kᶜ 2, evalChain f (singularBoundary X 1 w) = 0) {n : ℕ}
    (s' : SingularSimplex X n) (p q : ClosedSimplex n)
    (hpq : ∀ s, simplexSegment s' p q s ∉ K) :
    f (simplexSegment s' q p) = -f (simplexSegment s' p q) := by
  have hface : ∀ (v : Fin 3 → ClosedSimplex n) (i : Fin 3),
      SingularSimplex.face (s'.comp (affineSimplex v) : SingularSimplex X 2) i =
        simplexSegment s' (v (i.succAbove 0)) (v (i.succAbove 1)) := fun v i => by
    refine ContinuousMap.ext fun t => congrArg s' ?_
    show affineSimplex v (stdSimplex.map i.succAbove t) = affineSimplex _ t
    rw [map_eq_affineSimplex, affineSimplex_affineSimplex]
    congr 2
    funext l
    fin_cases l <;> simp
  have hmem : ∀ a b : Fin 2, ∀ z,
      s' (affineSimplex ![![p, q] a, ![p, q] b, ![p, q] a] z) ∉ K := fun a b z => by
    have e : ![![p, q] a, ![p, q] b, ![p, q] a] = ![p, q] ∘ ![a, b, a] :=
      funext fun l => by fin_cases l <;> rfl
    rw [show affineSimplex ![![p, q] a, ![p, q] b, ![p, q] a] z =
      affineSimplex ![p, q] (stdSimplex.map ![a, b, a] z) by
        rw [e, map_eq_affineSimplex, affineSimplex_affineSimplex]
        congr 2
        funext l
        simp]
    exact hpq _
  have key : ∀ a b : Fin 2, f (simplexSegment s' (![p, q] b) (![p, q] a)) -
      f (simplexSegment s' (![p, q] a) (![p, q] a)) +
        f (simplexSegment s' (![p, q] a) (![p, q] b)) = 0 := fun a b => by
    have h := hf (SingularSimplex.toChain
      (s'.comp (affineSimplex ![![p, q] a, ![p, q] b, ![p, q] a]) : SingularSimplex X 2))
      (toChain_mem_chainsOf (by rintro _ ⟨z, rfl⟩; exact hmem a b z))
    rw [singularBoundary_toChain, Fin.sum_univ_three] at h
    simp only [map_add, map_zsmul, evalChain_toChain] at h
    rw [hface, hface, hface] at h
    simpa [sub_eq_add_neg, Fin.succAbove, smul_eq_mul] using h
  have h0 := key 0 0
  have h1 := key 0 1
  simp at h0 h1
  omega

namespace IsSimplicialCells

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {V : Type} [Fintype V] [LinearOrder V] {q : X → V → ℝ} {face : ∀ n, Cell X n → Finset V}

omit [Fintype V] in
/-- A face with a facet of given vertices has one more vertex. -/
theorem card_eq_succ_of_simplexIncidence_ne_zero {r s : Finset V} (h : simplexIncidence r s ≠ 0) :
    s.card = r.card + 1 := by
  obtain ⟨v, hv, rfl⟩ := exists_erase_of_simplexIncidence_ne_zero h
  rw [Finset.card_erase_add_one hv]

variable (hs : IsSimplicialCells q face)

/-- The incidence number of a facet of a cell. -/
theorem simplexIncidence_face {n : ℕ} [DecidableEq (Cell X n)] (a : Cell X (n + 1))
    (b : Cell X n) : simplexIncidence (face n b) (face (n + 1) a) =
      ∑ k : Fin (n + 2), if hs.facet a k = b then (-1) ^ (k : ℕ) else 0 := by
  rw [simplexIncidence_eq_sum (hs.card_face (n + 1) a)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hs.face_facet]
  refine if_congr ⟨fun hk => ?_, fun hk => hk ▸ rfl⟩ rfl rfl
  exact eq_of_heq (Sigma.mk.inj_iff.1
    (hs.face_injective (a₁ := ⟨n, hs.facet a k⟩) (a₂ := ⟨n, b⟩) hk)).2

include hs in
/-- The vertices of an edge and the affine map of the unit interval onto it. -/
theorem exists_edgeSegment {ι : Type*} {fc : ι → Finset V}
    (hface : ∀ r, ∃ k a, face k a = fc r) {t : ι} {a b : V} (hab : a < b) (htab : fc t = {a, b}) :
    ∃ e : Cell X 1, face 1 e = fc t ∧ ∀ c : unitInterval,
      q (hs.simplexOf e (stdSimplexHomeomorphUnitInterval.symm c)) =
        lineMap (Pi.single a 1 : V → ℝ) (Pi.single b 1 : V → ℝ) (c : ℝ) := by
  classical
  obtain ⟨k, e, he⟩ := hface t
  obtain rfl : k = 1 := by
    have h2 : (fc t).card = 2 := by rw [htab, Finset.card_pair hab.ne]
    rw [← he, hs.card_face] at h2
    omega
  refine ⟨e, he, fun c => ?_⟩
  set v' := (face 1 e).orderEmbOfFin (hs.card_face 1 e) 0
  set w' := (face 1 e).orderEmbOfFin (hs.card_face 1 e) 1
  have hvw : v' < w' := ((face 1 e).orderEmbOfFin (hs.card_face 1 e)).strictMono (by decide)
  have hm : v' ∈ ({a, b} : Finset V) ∧ w' ∈ ({a, b} : Finset V) := by
    rw [← htab, ← he]
    exact ⟨Finset.orderEmbOfFin_mem _ _ _, Finset.orderEmbOfFin_mem _ _ _⟩
  have hvw' : v' = a ∧ w' = b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with ⟨h1 | h1, h2 | h2⟩ <;> rw [h1, h2] at hvw
    exacts [(lt_irrefl _ hvw).elim, ⟨h1, h2⟩, (lt_asymm hab hvw).elim, (lt_irrefl _ hvw).elim]
  obtain ⟨P, rfl⟩ := stdSimplexHomeomorphUnitInterval.surjective c
  rw [Homeomorph.symm_apply_apply, hs.simplexOf_apply, ← hvw'.1, ← hvw'.2]
  funext x
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two,
    lineMap_apply_module,
    show ((stdSimplexHomeomorphUnitInterval P : unitInterval) : ℝ) = P 1 from rfl]
  have hsum := (Fin.sum_univ_two _).symm.trans (stdSimplex.sum_eq_one P)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, show (1 : ℝ) - P 1 = P 0 by linarith, v', w', eq_comm]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)] [Fintype (Cell M 3)]
  [DecidableEq (Cell M 2)] {o : ManifoldOrientation (𝓡 3) M} {q : M → V → ℝ}
  {face : ∀ n, Cell M n → Finset V} {ι : Type*} [Fintype ι]

omit [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [RelCWComplex.Finite (univ : Set M)] in
/-- The boundary of the fundamental cycle weighted by values of a cocycle off a subcomplex that
holds no triangle has, at an edge, the coefficient of the dual edges round it, read by an
extension of the cocycle carried back by a homeomorphism. -/
theorem exists_weightedChain_eq_edgeCoefficient (hs : IsSimplicialCells q face) (h : M ≃ₜ M)
    {n : Cell M 3 → ℤ}
    {fc : ι → Finset V} (hfc : Injective fc) (hcell : ∀ k a, ∃ r, fc r = face k a)
    (hface : ∀ r, ∃ k a, face k a = fc r) {d : ι → ι → ℤ}
    (hd : ∀ r s, d r s = simplexIncidence (fc r) (fc s)) {μ : ι → ℝ}
    (hμ : ∀ t r, fc r = face 3 t → μ r = n t) (hμ₀ : ∀ r, μ r ≠ 0 → (fc r).card = 4)
    {C : Finset V} (hC : ∀ r, fc r ⊆ C → (fc r).card ≤ 2)
    {f₀ : SingularSimplex ↥(q ⁻¹' closedSimplex C)ᶜ 1 → ℤ}
    (hf₀ : ∀ w, evalChain f₀ (singularBoundary ↥(q ⁻¹' closedSimplex C)ᶜ 1 w) = 0)
    {g : ι → ι → ℝ}
    (hg : ∀ r s, fc r ⊆ fc s → ¬fc r ⊆ C →
      ∀ (x y : ↥(q ⁻¹' closedSimplex C)ᶜ) (γ : Path x y),
        q x = simplexBarycentre (fc s) → q y = simplexBarycentre (fc r) →
        (∀ t : unitInterval, q (γ t) ∈ closedSimplex (fc s)) →
          g r s = (f₀ (Hurewicz.pathSimplex γ) : ℝ)) :
    ∃ f : SingularSimplex M 1 → ℤ,
      (∀ w ∈ chainsWithin (h ⁻¹' (q ⁻¹' closedSimplex C))ᶜ 2,
        evalChain f (singularBoundary M 1 w) = 0) ∧
      (∀ (s : SingularSimplex ↥(h ⁻¹' (q ⁻¹' closedSimplex C))ᶜ 1)
        (s' : SingularSimplex ↥(q ⁻¹' closedSimplex C)ᶜ 1), (∀ z, (s' z : M) = h (s z)) →
          f ((subtypeInclusion (h ⁻¹' (q ⁻¹' closedSimplex C))ᶜ).comp s) = f₀ s') ∧
      (∀ T k (z : ClosedSimplex 3), (∀ i, 0 < z (Fin.succAbove k i)) →
        (h.symm : C(M, M)).comp (hs.simplexOf T) z ∉ h ⁻¹' (q ⁻¹' closedSimplex C)) ∧
      ∀ [Fintype (Cell M 2)] [DecidableEq (Cell M 1)] (e : Cell M 1) (i : ι), fc i = face 1 e →
        weightedChain d 1 (weightedChain d g μ) i = (edgeCoefficient hs.facet (faceCoefficient n
          hs.facet fun T k => f (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf T)) k))
            e : ℝ) := by
  classical
  -- cells and faces
  choose r hr using hcell
  have hrinj : ∀ k, Injective (r k) := fun k a a' e => eq_of_heq (Sigma.mk.inj_iff.1
    (hs.face_injective (a₁ := ⟨k, a⟩) (a₂ := ⟨k, a'⟩) (by
      show face k a = face k a'
      rw [← hr, ← hr, e]))).2
  have hsurj : ∀ k i, (fc i).card = k + 1 → ∃ a, r k a = i := fun k i hi => by
    obtain ⟨k', a, ha⟩ := hface i
    obtain rfl : k' = k := by rw [← ha, hs.card_face] at hi; omega
    exact ⟨a, hfc ((hr _ a).trans ha)⟩
  -- the cochain
  let K : Set M := q ⁻¹' closedSimplex C
  let K₀ : Set M := h ⁻¹' K
  let j : C(↥K₀ᶜ, ↥Kᶜ) := ⟨fun p => ⟨h p, p.2⟩,
    (h.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hincl : Injective fun s : SingularSimplex ↥K₀ᶜ 1 => (subtypeInclusion K₀ᶜ).comp s :=
    fun s s' e => ContinuousMap.ext fun z => Subtype.ext (DFunLike.congr_fun e z)
  let f : SingularSimplex M 1 → ℤ := extend
    (fun s : SingularSimplex ↥K₀ᶜ 1 => (subtypeInclusion K₀ᶜ).comp s) (fun s => f₀ (j.comp s)) 0
  have hfs : ∀ s, f ((subtypeInclusion K₀ᶜ).comp s) = f₀ (j.comp s) :=
    fun s => hincl.extend_apply _ _ s
  have hf : ∀ w ∈ chainsWithin K₀ᶜ 2, evalChain f (singularBoundary M 1 w) = 0 := fun w hw => by
    obtain ⟨w', rfl⟩ := exists_pushChain_eq hw
    have e : (evalChain f).comp (pushChain (subtypeInclusion K₀ᶜ) 1) =
        (evalChain f₀).comp (pushChain j 1) :=
      singularChains_addHom_ext fun s => by
        simp only [AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain, hfs]
    rw [← pushChain_singularBoundary]
    refine (DFunLike.congr_fun e _).trans ?_
    rw [AddMonoidHom.comp_apply, pushChain_singularBoundary, hf₀]
  let s₀ : Cell M 3 → SingularSimplex M 3 := fun T => (h.symm : C(M, M)).comp (hs.simplexOf T)
  let a : Cell M 3 → Fin 4 → ℤ := fun T k => f (centreEdge (s₀ T) k)
  have hoff : ∀ T k (z : ClosedSimplex 3), (∀ i, 0 < z (Fin.succAbove k i)) → s₀ T z ∉ K₀ :=
    fun T k z hz hK => by
      have hnot : ¬face 2 (hs.facet T k) ⊆ C := fun hsub => by
        have h3 := hC _ ((hr 2 (hs.facet T k)).trans_subset hsub)
        rw [hr, hs.card_face] at h3
        omega
      obtain ⟨v, hv, hpv⟩ := hs.exists_pos_of_facet_not_subset hnot hz
      refine hpv.ne' ?_
      have h2 : q (h (h.symm (hs.simplexOf T z))) ∈ closedSimplex C := hK
      rw [h.apply_symm_apply] at h2
      exact h2.2 v hv
  -- the weight of a triangle in a tetrahedron
  have hga : ∀ T k, g (r 2 (hs.facet T k)) (r 3 T) = -(a T k : ℝ) := by
    intro T k
    let c : SingularSimplex M 1 := simplexSegment (s₀ T) stdSimplex.barycenter (facetBarycentre k)
    have hc : ∀ z, c z ∉ K₀ := fun z => by
      refine hoff T k _ fun i => ?_
      have hp := centreEdge_pos k (stdSimplex.map ![1, 0] z) i
      rw [map_eq_affineSimplex, affineSimplex_affineSimplex] at hp
      convert hp using 3
      congr 1
      funext l
      fin_cases l <;> simp
    have hrev : f c = -a T k :=
      apply_simplexSegment_symm hf (s₀ T) _ _ fun z => hoff T k _ fun i => centreEdge_pos k z i
    let pr : ClosedSimplex 1 ≃ₜ unitInterval := stdSimplexHomeomorphUnitInterval
    let c' : SingularSimplex ↥K₀ᶜ 1 :=
      ⟨fun z => ⟨c z, hc z⟩, c.continuous.subtype_mk hc⟩
    have e0 : pr.symm 0 = simplexVertex 0 := pr.injective (by
      rw [Homeomorph.apply_symm_apply]
      exact Subtype.ext (by show (0 : ℝ) = (simplexVertex (0 : Fin 2) : ClosedSimplex 1) 1
                            simp [simplexVertex]))
    have e1 : pr.symm 1 = simplexVertex 1 := pr.injective (by
      rw [Homeomorph.apply_symm_apply]
      exact Subtype.ext (by show (1 : ℝ) = (simplexVertex (1 : Fin 2) : ClosedSimplex 1) 1
                            simp [simplexVertex]))
    let γ : Path ((j.comp c') (simplexVertex 0)) ((j.comp c') (simplexVertex 1)) :=
      { toFun := fun u => (j.comp c') (pr.symm u)
        continuous_toFun := (j.comp c').continuous.comp pr.symm.continuous
        source' := congrArg (j.comp c') e0
        target' := congrArg (j.comp c') e1 }
    have hγs : Hurewicz.pathSimplex γ = j.comp c' := ContinuousMap.ext fun z =>
      congrArg (j.comp c') (pr.symm_apply_apply z)
    have hsub : fc (r 2 (hs.facet T k)) ⊆ fc (r 3 T) := by
      rw [hr, hr, hs.face_facet]
      exact Finset.erase_subset _ _
    have hval : ∀ z, q ((j.comp c') z : M) =
        q (hs.simplexOf T (affineSimplex ![stdSimplex.barycenter, facetBarycentre k] z)) := fun z =>
      congrArg q (h.apply_symm_apply _)
    rw [hg _ _ hsub (fun h' => by
        have h3 := hC _ h'
        rw [hr, hs.card_face] at h3
        omega) _ _ γ ?_ ?_ ?_, hγs, ← hfs, show (subtypeInclusion K₀ᶜ).comp c' = c from rfl,
      hrev, Int.cast_neg]
    · rw [hval, affineSimplex_vertex, hr, ← hs.simplexOf_barycenter]
      rfl
    · rw [hval, affineSimplex_vertex, hr, ← hs.simplexOf_barycenter, ← hs.face_simplexOf]
      show q (hs.simplexOf T (facetBarycentre k)) =
        q (hs.simplexOf T (stdSimplex.map k.succAbove stdSimplex.barycenter))
      rw [map_eq_affineSimplex]
      rfl
    · intro u
      show q ((j.comp c') (pr.symm u) : M) ∈ _
      rw [hval, hr, ← hs.image_closedCell]
      exact mem_image_of_mem q (hs.range_simplexOf_subset T (mem_range_self _))
  -- the triangles
  have hDμ : ∀ F, weightedChain d g μ (r 2 F) = (faceCoefficient n hs.facet a F : ℝ) := by
    intro F
    rw [faceCoefficient, ← Finset.sum_neg_distrib]
    push_cast
    refine (Fintype.sum_of_injective (r 3) (hrinj 3) _ _ (fun i hi => ?_) fun T => ?_).symm
    · rw [show μ i = 0 from by_contra fun h0 => hi (hsurj 3 i (hμ₀ i h0)), mul_zero]
    · rw [hμ T _ (hr 3 T), weighted, hd, hr, hr, hs.simplexIncidence_face]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rw [← hk, hga]
        ring
      · simp
  refine ⟨f, hf, fun s s' hs' => (hfs s).trans
    (congrArg f₀ (ContinuousMap.ext fun z => Subtype.ext (hs' z).symm)), hoff, ?_⟩
  intro _ _ e i hi
  obtain rfl : r 1 e = i := hfc ((hr 1 e).trans hi.symm)
  rw [weightedChain_one, edgeCoefficient]
  push_cast
  refine (Fintype.sum_of_injective (r 2) (hrinj 2) _ _ (fun i hi => ?_) fun F => ?_).symm
  · rw [hd]
    by_cases h0 : simplexIncidence (fc (r 1 e)) (fc i) = 0
    · simp [h0]
    · refine absurd (hsurj 2 i ?_) hi
      rw [card_eq_succ_of_simplexIncidence_ne_zero h0, hr, hs.card_face]
  · rw [hd, hr, hr, hs.simplexIncidence_face, hDμ, mul_comm]
    push_cast
    rfl

omit [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] in
/-- At an edge off the subcomplex the boundary of the weighted fundamental cycle vanishes. -/
theorem weightedChain_weightedChain_eq_zero (hs : IsSimplicialCells q face) {n : Cell M 3 → ℤ}
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    {fc : ι → Finset V} (hfc : Injective fc) (hcell : ∀ k a, ∃ r, fc r = face k a)
    (hface : ∀ r, ∃ k a, face k a = fc r) {d : ι → ι → ℤ}
    (hd : ∀ r s, d r s = simplexIncidence (fc r) (fc s)) {μ : ι → ℝ}
    (hμ : ∀ t r, fc r = face 3 t → μ r = n t) (hμ₀ : ∀ r, μ r ≠ 0 → (fc r).card = 4)
    {C : Finset V} (hC : ∀ r, fc r ⊆ C → (fc r).card ≤ 2)
    {f₀ : SingularSimplex ↥(q ⁻¹' closedSimplex C)ᶜ 1 → ℤ}
    (hf₀ : ∀ w, evalChain f₀ (singularBoundary ↥(q ⁻¹' closedSimplex C)ᶜ 1 w) = 0)
    {g : ι → ι → ℝ}
    (hg : ∀ r s, fc r ⊆ fc s → ¬fc r ⊆ C →
      ∀ (x y : ↥(q ⁻¹' closedSimplex C)ᶜ) (γ : Path x y),
        q x = simplexBarycentre (fc s) → q y = simplexBarycentre (fc r) →
        (∀ t : unitInterval, q (γ t) ∈ closedSimplex (fc s)) →
          g r s = (f₀ (Hurewicz.pathSimplex γ) : ℝ))
    {t : ι} (ht : (fc t).card = 2) (htC : ¬fc t ⊆ C) :
    weightedChain d 1 (weightedChain d g μ) t = 0 := by
  classical
  have := finite_cell (X := M) 2
  have := Fintype.ofFinite (Cell M 2)
  obtain ⟨f, hf, -, -, hval⟩ := hs.exists_weightedChain_eq_edgeCoefficient (Homeomorph.refl M)
    (n := n) hfc hcell hface hd hμ hμ₀ hC hf₀ hg
  obtain ⟨k, e, he⟩ := hface t
  obtain rfl : k = 1 := by rw [← he, hs.card_face] at ht; omega
  rw [← he] at htC
  obtain ⟨u, hu, -, -⟩ := hs.exists_edgePosition e
  rw [hval e t he.symm,
    edgeCoefficient_eq_zero_of_notMem (φ := hs.facet) (φ' := hs.facet) (σ := fun T =>
        ((Homeomorph.refl M).symm : C(M, M)).comp (hs.simplexOf T))
      (ρ := hs.simplexOf) hs.face_simplexOf hcyc (fun T => hs.sum_facet_facet_eq_zero T e) hu
      (K := Homeomorph.refl M ⁻¹' (q ⁻¹' closedSimplex C)) hf ?_, Int.cast_zero]
  intro T k l z hl hz hK
  obtain ⟨v, hv, hvC⟩ := Finset.not_subset.1 htC
  obtain ⟨i, rfl⟩ : v ∈ range ((face 1 e).orderEmbOfFin (hs.card_face 1 e)) := by
    rwa [Finset.range_orderEmbOfFin]
  have h2 : q (hs.simplexOf T z) ∈ closedSimplex C := hK
  rw [hs.simplexOf_apply] at h2
  have h3 := h2.2 _ hvC
  rw [← (hs.facet_facet_eq_iff T k l e).1 hl, comp_apply, hu T k l hl, stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply] at h3
  refine absurd h3 (ne_of_gt ((hz i).trans_le ?_))
  exact Finset.single_le_sum (f := fun i => z i) (fun i _ => z.2.1 i) (by simp)

/-- At an edge at the core of a tube the boundary of the fundamental cycle weighted by values of a
cocycle is minus its value on the longitude times the direction in which a lift of the edge to the
axis runs. -/
theorem weightedChain_weightedChain_eq_of_lift (hs : IsSimplicialCells q face) {h : M ≃ₜ M}
    (hh : (h : C(M, M)).Homotopic (ContinuousMap.id M)) {n : Cell M 3 → ℤ}
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hfund : IsFundamentalCycle o (∑ t, n t • (hs.simplexOf t).toChain))
    {fc : ι → Finset V} (hfc : Injective fc) (hcell : ∀ k a, ∃ r, fc r = face k a)
    (hface : ∀ r, ∃ k a, face k a = fc r) {d : ι → ι → ℤ}
    (hd : ∀ r s, d r s = simplexIncidence (fc r) (fc s)) {μ : ι → ℝ}
    (hμ : ∀ t r, fc r = face 3 t → μ r = n t) (hμ₀ : ∀ r, μ r ≠ 0 → (fc r).card = 4)
    {C Qb : Finset V} (hQC : Qb ⊆ C) (hC : ∀ r, fc r ⊆ C → (fc r).card ≤ 2)
    {Φ Φ₀ : C(ℝ × ℂ, M)} (hΦ : ∀ p, Φ (p.1, conj p.2) = h (Φ₀ p))
    (hpos : ∀ x, IsPositiveTubeAt o Φ₀ x)
    (hopen : IsOpenMap Φ)
    (hinj : ∀ p p', Φ p = Φ p' → p'.2 = p.2 ∧ ∃ k : ℤ, p'.1 = p.1 + k)
    (hoffC : ∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ p ∉ q ⁻¹' closedSimplex C)
    (hcore : range (fun t : ℝ => Φ (t, 0)) = q ⁻¹' closedSimplex Qb)
    {v : ℤ} {f₀ : SingularSimplex ↥(q ⁻¹' closedSimplex C)ᶜ 1 → ℤ}
    (hf₀ : ∀ w, evalChain f₀ (singularBoundary ↥(q ⁻¹' closedSimplex C)ᶜ 1 w) = 0)
    (hlong : ∀ (y : ℝ) (γ : C(unitInterval, ↥(q ⁻¹' closedSimplex C)ᶜ)),
      (∀ t : unitInterval, (γ t : M) = Φ (y, unitPoint (-(t : ℝ)))) → f₀ (Canon.pathSimplex γ) = -v)
    {g : ι → ι → ℝ}
    (hg : ∀ r s, fc r ⊆ fc s → ¬fc r ⊆ C →
      ∀ (x y : ↥(q ⁻¹' closedSimplex C)ᶜ) (γ : Path x y),
        q x = simplexBarycentre (fc s) → q y = simplexBarycentre (fc r) →
        (∀ t : unitInterval, q (γ t) ∈ closedSimplex (fc s)) →
          g r s = (f₀ (Hurewicz.pathSimplex γ) : ℝ))
    {t : ι} {a b : V} (hab : a < b) (htab : fc t = {a, b})
    (θ : C(unitInterval, ℝ))
    (hθ : ∀ (c : unitInterval) (z : M),
      q z = lineMap (Pi.single a 1 : V → ℝ) (Pi.single b 1 : V → ℝ) (c : ℝ) → Φ (θ c, 0) = z) :
    weightedChain d 1 (weightedChain d g μ) t = -(v : ℝ) * if θ 0 < θ 1 then 1 else -1 := by
  classical
  have := finite_cell (X := M) 2
  have := Fintype.ofFinite (Cell M 2)
  obtain ⟨f, hf, hfs, hoff, hval⟩ := hs.exists_weightedChain_eq_edgeCoefficient h (n := n) hfc
    hcell hface hd hμ hμ₀ hC hf₀ hg
  let K : Set M := q ⁻¹' closedSimplex C
  let K₀ : Set M := h ⁻¹' K
  let j : C(↥K₀ᶜ, ↥Kᶜ) := ⟨fun p => ⟨h p, p.2⟩,
    (h.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let s₀ : Cell M 3 → SingularSimplex M 3 := fun T => (h.symm : C(M, M)).comp (hs.simplexOf T)
  obtain ⟨e, he, hline⟩ := hs.exists_edgeSegment hface hab htab
  rw [hval e t he.symm]
  obtain ⟨u, hu, huP, hute⟩ := hs.exists_edgePosition e
  let pr : ClosedSimplex 1 ≃ₜ unitInterval := stdSimplexHomeomorphUnitInterval
  replace hθ : ∀ c, Φ (θ c, 0) = hs.simplexOf e (pr.symm c) := fun c => hθ c _ (hline c)
  let θ₁ : C(ClosedSimplex 1, ℝ) := θ.comp (pr : C(ClosedSimplex 1, unitInterval))
  have hθ₁ : ∀ P, Φ₀ (θ₁ P, 0) = h.symm (hs.simplexOf e P) := fun P => by
    rw [h.eq_symm_apply, ← hΦ, map_zero]
    exact (hθ (pr P)).trans (congrArg _ (pr.symm_apply_apply P))
  have hθinj : Injective θ₁ := fun P P' hPP => hs.injective_simplexOf_one e (by
    rw [← h.symm.injective.eq_iff, ← hθ₁, ← hθ₁, hPP])
  have hopen₀ : IsOpenMap Φ₀ := by
    have e : (Φ₀ : ℝ × ℂ → M) =
        h.symm ∘ Φ ∘ ((Homeomorph.refl ℝ).prodCongr Complex.conjCLE.toHomeomorph) :=
      funext fun p => h.eq_symm_apply.2 (hΦ p).symm
    rw [e]
    exact h.symm.isOpenMap.comp (hopen.comp
      ((Homeomorph.refl ℝ).prodCongr Complex.conjCLE.toHomeomorph).isOpenMap)
  have hinj₀ : ∀ x : ℝ, InjOn Φ₀ (Ioo (x - 1 / 2) (x + 1 / 2) ×ˢ univ) := by
    intro x p hp p' hp' hpp
    obtain ⟨h2, k, hk⟩ := hinj _ _ ((hΦ p).trans ((congrArg h hpp).trans (hΦ p').symm))
    simp only at h2 hk
    have hk1 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hp.1.2, hp'.1.1],
      by linarith [hp.1.1, hp'.1.2]⟩
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
    rw [hk0, Int.cast_zero, add_zero] at hk
    exact Prod.ext hk.symm ((starRingEnd ℂ).injective h2.symm)
  have hKΦ : ∀ p, Φ₀ p ∈ K₀ ↔ p.2 = 0 := fun p => by
    show h (Φ₀ p) ∈ K ↔ _
    rw [← hΦ]
    refine ⟨fun hp => by_contra fun h0 => hoffC _ (by simpa using h0) hp, fun h0 => ?_⟩
    have h1 : q (Φ (p.1, 0)) ∈ closedSimplex Qb := hcore.le ⟨p.1, rfl⟩
    rw [h0, map_zero]
    exact closedSimplex_mono hQC h1
  have hv₀ : ∀ y, evalChain f (coreTriangleLoop Φ₀ y) = -v := fun y => by
    rw [evalChain_coreTriangleLoop_eq_circle (fun p => (hKΦ p).1) hf y]
    let G : C(EuclideanSpace ℝ (Fin 2), M) := Φ₀.comp (discAt y)
    let δ : C(unitInterval, ↥K₀ᶜ) := ⟨fun c => ⟨G (FieldDegree.circleCurve c), fun hm => by
      have h0 := (hKΦ _).1 hm
      have hi := FieldDegree.inner_circleCurve (c : ℝ) c
      rw [show FieldDegree.circleCurve (c : ℝ) = 0 by
        ext l
        fin_cases l
        exacts [congrArg Complex.re h0, congrArg Complex.im h0]] at hi
      simp at hi⟩,
      (G.continuous.comp
        (FieldDegree.circleCurve.continuous.comp continuous_subtype_val)).subtype_mk _⟩
    have hedge : pushChain G 1 (FieldDegree.arc 0 1) =
        SingularSimplex.toChain ((subtypeInclusion K₀ᶜ).comp (Canon.pathSimplex δ)) := by
      rw [FieldDegree.arc, FieldDegree.segmentChain, pushChain_toChain, pushChain_toChain]
      refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun z => ?_)
      show G (FieldDegree.circleCurve (straightSimplex ![0, 1] z)) =
        G (FieldDegree.circleCurve (z 1))
      simp [straightSimplex_apply, Fin.sum_univ_two]
    rw [hedge, evalChain_toChain, hfs _ (j.comp (Canon.pathSimplex δ)) fun _ => rfl]
    refine hlong y (j.comp δ) fun c => ?_
    show h (Φ₀ (y, ⟨FieldDegree.circleCurve c 0, FieldDegree.circleCurve c 1⟩)) = _
    rw [← hΦ]
    congr 2
    rw [unitPoint, Circle.coe_exp, Complex.ext_iff, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp [FieldDegree.circleCurve]
  have hfund₀ : IsFundamentalCycle o (∑ T, n T • (s₀ T).toChain) := by
    have hsymm : (h.symm : C(M, M)).Homotopic (ContinuousMap.id M) := by
      have h1 := (ContinuousMap.Homotopic.refl (h.symm : C(M, M))).comp hh
      rw [ContinuousMap.comp_id, Homeomorph.symm_comp_toContinuousMap] at h1
      exact h1.symm
    have h1 := hfund.pushChain_of_homotopic hsymm
    simpa [map_sum, map_zsmul, pushChain_toChain] using h1
  have key := evalChain_centreEdge_axis (s := s₀) (φ := hs.facet)
    (φ' := hs.facet)
    (ρ := fun F => (h.symm : C(M, M)).comp (hs.simplexOf F)) hinj₀ hopen₀ hpos hKΦ
    (fun T k => congrArg (ContinuousMap.comp (h.symm : C(M, M))) (hs.face_simplexOf T k)) hcyc
    (fun T => hs.sum_facet_facet_eq_zero T e) hu hfund₀ (fun T k l z _ hz => hoff T k z hz) hf hv₀
    θ₁ hθinj (fun T k l P hl => by
      show h.symm _ = _
      rw [huP T k l P hl, hθ₁])
    (te := stdSimplex.barycenter) simplexBarycenter_pos (fun T z hz => by
      refine hute _ simplexBarycenter_pos T z (h.symm.injective ?_)
      exact hz.trans (hθ₁ _))
  simp only [dualEdgeWeight] at key
  rw [edgeCoefficient_eq_neg_evalChain, key]
  have e0 : θ₁ (simplexVertex 0) = θ 0 := congrArg θ (Subtype.ext (by
    show (simplexVertex (0 : Fin 2) : ClosedSimplex 1) 1 = (0 : ℝ)
    simp [simplexVertex]))
  have e1 : θ₁ (simplexVertex 1) = θ 1 := congrArg θ (Subtype.ext (by
    show (simplexVertex (1 : Fin 2) : ClosedSimplex 1) 1 = (1 : ℝ)
    simp [simplexVertex]))
  rw [e0, e1]
  split_ifs <;> simp

/-- At an edge at the core of a tube the boundary of the fundamental cycle weighted by values of a
cocycle is minus its value on the longitude times the direction of the edge along the core. -/
theorem weightedChain_weightedChain_eq_neg_mul (hs : IsSimplicialCells q face) {h : M ≃ₜ M}
    (hh : (h : C(M, M)).Homotopic (ContinuousMap.id M)) {n : Cell M 3 → ℤ}
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hfund : IsFundamentalCycle o (∑ t, n t • (hs.simplexOf t).toChain))
    {fc : ι → Finset V} (hfc : Injective fc) (hcell : ∀ k a, ∃ r, fc r = face k a)
    (hface : ∀ r, ∃ k a, face k a = fc r) {d : ι → ι → ℤ}
    (hd : ∀ r s, d r s = simplexIncidence (fc r) (fc s)) {μ : ι → ℝ}
    (hμ : ∀ t r, fc r = face 3 t → μ r = n t) (hμ₀ : ∀ r, μ r ≠ 0 → (fc r).card = 4)
    {C Qb : Finset V} (hQC : Qb ⊆ C) (hC : ∀ r, fc r ⊆ C → (fc r).card ≤ 2)
    {Φ Φ₀ : C(ℝ × ℂ, M)} (hΦ : ∀ p, Φ (p.1, conj p.2) = h (Φ₀ p))
    (hpos : ∀ x, IsPositiveTubeAt o Φ₀ x)
    (hper : ∀ (p : ℝ × ℂ) (k : ℤ), Φ (p.1 + k, p.2) = Φ p) (hopen : IsOpenMap Φ)
    (hinj : ∀ p p', Φ p = Φ p' → p'.2 = p.2 ∧ ∃ k : ℤ, p'.1 = p.1 + k)
    (hoffC : ∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ p ∉ q ⁻¹' closedSimplex C)
    (hcore : range (fun t : ℝ => Φ (t, 0)) = q ⁻¹' closedSimplex Qb)
    (hstar : ∀ r, (∃ v ∈ fc r, v ∈ Qb) → q ⁻¹' closedSimplex (fc r) ⊆ range Φ)
    {v : ℤ} {f₀ : SingularSimplex ↥(q ⁻¹' closedSimplex C)ᶜ 1 → ℤ}
    (hf₀ : ∀ w, evalChain f₀ (singularBoundary ↥(q ⁻¹' closedSimplex C)ᶜ 1 w) = 0)
    (hlong : ∀ (y : ℝ) (γ : C(unitInterval, ↥(q ⁻¹' closedSimplex C)ᶜ)),
      (∀ t : unitInterval, (γ t : M) = Φ (y, unitPoint (-(t : ℝ)))) → f₀ (Canon.pathSimplex γ) = -v)
    {g : ι → ι → ℝ}
    (hg : ∀ r s, fc r ⊆ fc s → ¬fc r ⊆ C →
      ∀ (x y : ↥(q ⁻¹' closedSimplex C)ᶜ) (γ : Path x y),
        q x = simplexBarycentre (fc s) → q y = simplexBarycentre (fc r) →
        (∀ t : unitInterval, q (γ t) ∈ closedSimplex (fc s)) →
          g r s = (f₀ (Hurewicz.pathSimplex γ) : ℝ))
    {E : ι → ℝ} (hE₀ : ∀ t, ¬((fc t).card = 2 ∧ fc t ⊆ Qb) → E t = 0)
    (hE : ∀ t v w, v < w → fc t = {v, w} → fc t ⊆ Qb → ∀ θ : C(unitInterval, ℝ),
      (∀ (c : unitInterval) (z : M), q z = lineMap (Pi.single v 1 : V → ℝ)
        (Pi.single w 1 : V → ℝ) (c : ℝ) →
        Φ (θ c, 0) = z) → E t = if θ 0 < θ 1 then 1 else -1)
    {t : ι} (ht : (fc t).card = 2) (htQ : ∃ v ∈ fc t, v ∈ Qb) :
    weightedChain d 1 (weightedChain d g μ) t = -(v : ℝ) * E t := by
  classical
  obtain ⟨a, b, hab, hpair⟩ : ∃ a b, a < b ∧ fc t = {a, b} := by
    obtain ⟨a, b, hne, h2⟩ := Finset.card_eq_two.1 ht
    rcases hne.lt_or_gt with hab | hab
    exacts [⟨a, b, hab, h2⟩, ⟨b, a, hab, h2.trans (Finset.pair_comm a b)⟩]
  obtain ⟨e, he, hline⟩ := hs.exists_edgeSegment hface hab hpair
  rw [← he] at htQ
  by_cases heQ : face 1 e ⊆ Qb
  swap
  · -- an edge that leaves the cores
    have heC : ¬face 1 e ⊆ C := fun heC => heQ fun v hv => by
      have hb := (simplexBarycentre_mem_openSimplex (s := face 1 e) ⟨v, hv⟩)
      let p := hs.simplexOf e stdSimplex.barycenter
      have hp : q p = simplexBarycentre (face 1 e) := hs.simplexOf_barycenter e
      obtain ⟨x, hx⟩ := hstar t (by rwa [← he]) (show q p ∈ closedSimplex (fc t) by
        rw [hp, ← he]
        exact hb.1)
      by_contra hvQ
      refine (hb.2 v hv).ne' ?_
      rw [← hp]
      by_cases hx2 : x.2 = 0
      · have h2 : p ∈ q ⁻¹' closedSimplex Qb := hcore ▸ ⟨x.1, by rw [← hx2]; exact hx⟩
        exact h2.2 v hvQ
      · refine absurd ?_ (hoffC x hx2)
        show q (Φ x) ∈ closedSimplex C
        rw [hx, hp]
        exact closedSimplex_mono heC hb.1
    rw [hs.weightedChain_weightedChain_eq_zero hcyc hfc hcell hface hd hμ hμ₀ hC hf₀ hg ht
        (he ▸ heC), hE₀ _ (fun h' => heQ (he ▸ h'.2)), mul_zero]
  let pr : ClosedSimplex 1 ≃ₜ unitInterval := stdSimplexHomeomorphUnitInterval
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hax : ∀ P, q (hs.simplexOf e P) ∈ closedSimplex Qb := fun P =>
    closedSimplex_mono heQ ((hs.image_closedCell e).le
      (mem_image_of_mem q (hs.range_simplexOf_subset e (mem_range_self P))))
  obtain ⟨ℓ, hℓ⟩ := exists_tube_lift hper hopen hinj
    ((hs.simplexOf e).comp (pr.symm : C(unitInterval, ClosedSimplex 1)))
        (range_subset_iff.2 fun c => by
      obtain ⟨x, hx⟩ := hcore.ge (hax (pr.symm c))
      exact ⟨_, hx⟩)
  have hℓ2 : ∀ c, (ℓ c).2 = 0 := fun c => by
    obtain ⟨x, hx⟩ := hcore.ge (hax (pr.symm c))
    exact ((hinj _ _ (hx.trans (hℓ c).symm)).1)
  let θ : C(unitInterval, ℝ) := ContinuousMap.fst.comp ℓ
  have hθ : ∀ c, Φ (θ c, 0) = hs.simplexOf e (pr.symm c) := fun c => by
    rw [← hℓ2 c]
    exact hℓ c
  have hlift : ∀ (c : unitInterval) (z : M),
      q z = lineMap (Pi.single a 1 : V → ℝ) (Pi.single b 1 : V → ℝ) (c : ℝ) → Φ (θ c, 0) = z :=
    fun c z hz => (hθ c).trans (hs.injective ((hline c).trans hz.symm))
  rw [hE t a b hab hpair (he ▸ heQ) θ hlift]
  exact hs.weightedChain_weightedChain_eq_of_lift hh hcyc hfund hfc hcell hface hd hμ hμ₀ hQC hC hΦ
    hpos hopen hinj hoffC hcore hf₀ hlong hg hab hpair θ hlift

/-- At an edge that an arc of the axis of a tube runs through from `p` to `p'` the boundary of the
weighted fundamental cycle is minus the value on the longitude times the incidence of `p'`. -/
theorem weightedChain_weightedChain_eq_of_arc (hs : IsSimplicialCells q face) {h : M ≃ₜ M}
    (hh : (h : C(M, M)).Homotopic (ContinuousMap.id M)) {n : Cell M 3 → ℤ}
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hfund : IsFundamentalCycle o (∑ t, n t • (hs.simplexOf t).toChain))
    {fc : ι → Finset V} (hfc : Injective fc) (hcell : ∀ k a, ∃ r, fc r = face k a)
    (hface : ∀ r, ∃ k a, face k a = fc r) {d : ι → ι → ℤ}
    (hd : ∀ r s, d r s = simplexIncidence (fc r) (fc s)) {μ : ι → ℝ}
    (hμ : ∀ t r, fc r = face 3 t → μ r = n t) (hμ₀ : ∀ r, μ r ≠ 0 → (fc r).card = 4)
    {C Qb : Finset V} (hQC : Qb ⊆ C) (hC : ∀ r, fc r ⊆ C → (fc r).card ≤ 2)
    {Φ Φ₀ : C(ℝ × ℂ, M)} (hΦ : ∀ p, Φ (p.1, conj p.2) = h (Φ₀ p))
    (hpos : ∀ x, IsPositiveTubeAt o Φ₀ x)
    (hper : ∀ (p : ℝ × ℂ) (k : ℤ), Φ (p.1 + k, p.2) = Φ p) (hopen : IsOpenMap Φ)
    (hinj : ∀ p p', Φ p = Φ p' → p'.2 = p.2 ∧ ∃ k : ℤ, p'.1 = p.1 + k)
    (hoffC : ∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ p ∉ q ⁻¹' closedSimplex C)
    (hcore : range (fun t : ℝ => Φ (t, 0)) = q ⁻¹' closedSimplex Qb)
    {v : ℤ} {f₀ : SingularSimplex ↥(q ⁻¹' closedSimplex C)ᶜ 1 → ℤ}
    (hf₀ : ∀ w, evalChain f₀ (singularBoundary ↥(q ⁻¹' closedSimplex C)ᶜ 1 w) = 0)
    (hlong : ∀ (y : ℝ) (γ : C(unitInterval, ↥(q ⁻¹' closedSimplex C)ᶜ)),
      (∀ t : unitInterval, (γ t : M) = Φ (y, unitPoint (-(t : ℝ)))) → f₀ (Canon.pathSimplex γ) = -v)
    {g : ι → ι → ℝ}
    (hg : ∀ r s, fc r ⊆ fc s → ¬fc r ⊆ C →
      ∀ (x y : ↥(q ⁻¹' closedSimplex C)ᶜ) (γ : Path x y),
        q x = simplexBarycentre (fc s) → q y = simplexBarycentre (fc r) →
        (∀ t : unitInterval, q (γ t) ∈ closedSimplex (fc s)) →
          g r s = (f₀ (Hurewicz.pathSimplex γ) : ℝ))
    {t : ι} (htQ : fc t ⊆ Qb) {p p' : V} (hpp : p ≠ p') (htp : fc t = {p, p'}) {x y : ℝ}
    (hxy : x < y) (hx : q (Φ (x, 0)) = Pi.single p 1) (hy : q (Φ (y, 0)) = Pi.single p' 1)
    (hseg : ∀ s ∈ Icc x y, q (Φ (s, 0)) ∈ closedSimplex (fc t)) :
    weightedChain d 1 (weightedChain d g μ) t = -(v : ℝ) * simplexIncidence {p'} (fc t) := by
  classical
  obtain ⟨a, b, hab, hpair, hor⟩ : ∃ a b, a < b ∧ fc t = {a, b} ∧
      (p = a ∧ p' = b ∨ p = b ∧ p' = a) := by
    rcases hpp.lt_or_gt with hab | hab
    exacts [⟨p, p', hab, htp, .inl ⟨rfl, rfl⟩⟩,
      ⟨p', p, hab, htp.trans (Finset.pair_comm p p'), .inr ⟨rfl, rfl⟩⟩]
  obtain ⟨e, he, hline⟩ := hs.exists_edgeSegment hface hab hpair
  let pr : ClosedSimplex 1 ≃ₜ unitInterval := stdSimplexHomeomorphUnitInterval
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hax : ∀ P, hs.simplexOf e P ∈ range fun s : ℝ => Φ (s, 0) := fun P => hcore.ge
    (closedSimplex_mono (he.trans_subset htQ) ((hs.image_closedCell e).le
      (mem_image_of_mem q (hs.range_simplexOf_subset e (mem_range_self P)))))
  obtain ⟨ℓ, hℓ⟩ := exists_tube_lift hper hopen hinj
    ((hs.simplexOf e).comp (pr.symm : C(unitInterval, ClosedSimplex 1)))
        (range_subset_iff.2 fun c => by
      obtain ⟨s, hs'⟩ := hax (pr.symm c)
      exact ⟨_, hs'⟩)
  let θ : C(unitInterval, ℝ) := ContinuousMap.fst.comp ℓ
  have hθ : ∀ c, Φ (θ c, 0) = hs.simplexOf e (pr.symm c) := fun c => by
    obtain ⟨s, hs'⟩ := hax (pr.symm c)
    rw [show (0 : ℂ) = (ℓ c).2 from ((hinj _ _ (hs'.trans (hℓ c).symm)).1).symm]
    exact hℓ c
  have hlift : ∀ (c : unitInterval) (z : M),
      q z = lineMap (Pi.single a 1 : V → ℝ) (Pi.single b 1 : V → ℝ) (c : ℝ) → Φ (θ c, 0) = z :=
    fun c z hz => (hθ c).trans (hs.injective ((hline c).trans hz.symm))
  rw [hs.weightedChain_weightedChain_eq_of_lift hh hcyc hfund hfc hcell hface hd hμ hμ₀ hQC hC hΦ
    hpos hopen hinj hoffC hcore hf₀ hlong hg hab hpair θ hlift]
  -- the arc and the lift move along the axis alike
  let σ : C(unitInterval, ℝ) := ⟨fun c => x + c * (y - x), by fun_prop⟩
  have hσ : ∀ c, σ c ∈ Icc x y := fun c => by
    constructor <;> simp only [σ, ContinuousMap.coe_mk] <;> nlinarith [c.2.1, c.2.2]
  let w : C(unitInterval, unitInterval) := ⟨fun c => projIcc 0 1 zero_le_one (q (Φ (σ c, 0)) b),
    continuous_projIcc.comp ((continuous_apply b).comp (hs.continuous.comp
      (Φ.continuous.comp (σ.continuous.prodMk continuous_const))))⟩
  have hw : ∀ c, q (Φ (σ c, 0)) =
      lineMap (Pi.single a 1 : V → ℝ) (Pi.single b 1 : V → ℝ) (w c : ℝ) := fun c => by
    obtain ⟨⟨hnn, hsum⟩, hz⟩ := hpair ▸ hseg _ (hσ c)
    have hz' : ∀ u, u ≠ a → u ≠ b → q (Φ (σ c, 0)) u = 0 := fun u hua hub =>
      hz u (by simp [hua, hub])
    have h1 : q (Φ (σ c, 0)) a + q (Φ (σ c, 0)) b = 1 := by
      rw [← hsum, ← Finset.sum_pair hab.ne]
      exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        exact hz' u hu.1 hu.2
    have hwc : (w c : ℝ) = q (Φ (σ c, 0)) b := by
      show ((projIcc 0 1 zero_le_one _ : unitInterval) : ℝ) = _
      rw [projIcc_of_mem _ ⟨hnn b, by linarith [hnn a]⟩]
    rw [hwc, lineMap_apply_module]
    funext u
    by_cases hua : u = a
    · subst hua
      simp [hab.ne]
      linarith
    by_cases hub : u = b
    · subst hub
      simp [hab.ne']
    simp [hua, hub, hz' u hua hub]
  have hmove := tubeLift_fst_sub_eq hinj
    ((θ.continuous.comp w.continuous).prodMk (continuous_const (y := (0 : ℂ))))
    (σ.continuous.prodMk (continuous_const (y := (0 : ℂ))))
    (fun c => hlift (w c) _ (hw c)) 1 0
  have hσ0 : σ 0 = x := by simp [σ]
  have hσ1 : σ 1 = y := by simp [σ]
  have hw0 : w 0 = if p' = b then 0 else 1 := Subtype.ext (by
    show ((projIcc 0 1 zero_le_one _ : unitInterval) : ℝ) = _
    rw [hσ0, hx]
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hab.ne, hab.ne'])
  have hw1 : w 1 = if p' = b then 1 else 0 := Subtype.ext (by
    show ((projIcc 0 1 zero_le_one _ : unitInterval) : ℝ) = _
    rw [hσ1, hy]
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hab.ne, hab.ne'])
  simp only [Function.comp_apply, hσ0, hσ1, hw0, hw1] at hmove
  congr 1
  have ha : ({a, b} : Finset V).erase a = {b} := Finset.erase_insert (by simp [hab.ne])
  have hb : ({a, b} : Finset V).erase b = {a} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simp [hab.ne'])]
  rw [hpair, simplexIncidence, Finset.sum_filter, Finset.sum_pair hab.ne, ha, hb]
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [↓reduceIte] at hmove
    rw [if_pos (by linarith)]
    simp [hab.ne, Finset.filter_insert, Finset.filter_singleton, hab.le.not_gt]
  · simp only [hab.ne, ↓reduceIte] at hmove
    rw [if_neg (by linarith)]
    simp [hab, hab.ne', Finset.filter_insert, Finset.filter_singleton]

end IsSimplicialCells

end Canon

end
