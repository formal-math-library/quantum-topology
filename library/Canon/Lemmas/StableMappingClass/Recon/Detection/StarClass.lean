/-
The classes of the closures of the star strata.
-/
import Canon.Lemmas.StableMappingClass.Recon.Connected.SmoothJoined
import Canon.Lemmas.StableMappingClass.Recon.Detection.Tangent
import Canon.Lemmas.StableMappingClass.Recon.Detection.UnitLaws
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Integral
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Comparison

/-!
# The star strata have Euler classes

The weighted sum of the push-forwards of one from the graphs with as many edges as `Γ` whose
curves are among those of `Γ` vanishes off them, and agrees on the smooth curves at the vertices of
`Γ` with the whole sum, so with the product of the classes `-ψ' - ψ''` of the edges.  With smooth
curves at the other vertices only the marks at the centre count in this product, and every curve is
joined to a smooth one: all slices along the centre give the same class.

## Main results

* `StableMappingClass.Recon.exists_starClass`: the class of the closure of a stratum.
* `StableMappingClass.Recon.hasStarEulerClasses_of_gluingCalculus`: the star strata have Euler
  classes.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli MvPolynomial Set

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n : ℕ}

variable (Γ : StableGraph g n)

/-- **The class of the closure of the stratum of a graph**: it vanishes off the closure and
agrees on the open stratum with the sum over all graphs with as many edges. -/
theorem exists_starClass (hM : M.IsDeligneMumford) (C : GluingCalculus M) :
    ∃ T : ComplexCohomology (M.space g n),
      (∀ W, IsOpen W → Disjoint W (range (M.glueGraph Γ)) →
        ComplexCohomology.pullback ((ContinuousMap.id _).restrict W) T = 0) ∧
      ComplexCohomology.pullback (openMap M Γ) T =
        ComplexCohomology.pullback (openMap M Γ) (unitSum M Γ.numEdges g n) := by
  classical
  have H := intersectionFacts_of_isDeligneMumford hM
  have G := graphGlueFacts_of_isDeligneMumford hM
  have hs : 2 < 2 * g + n := H.stable_of_nonempty g n ⟨M.glueGraph Γ fun v =>
    (connectedSpace_space hM (Γ.two_lt_valence v)).toNonempty.some⟩
  have hoff : ∀ (B : StableGraph g n)
      {α : ComplexCohomology (∀ v, M.space (B.genus v) (B.valence v))}
      {β : ComplexCohomology (M.space g n)} {U : Set (M.space g n)}, IsOpen U →
      Disjoint U (range (M.glueGraph B)) →
      IsPushforward (M.glueGraph B) (M.productIntegral B.genus B.valence) (M.integral g n) α β →
        ComplexCohomology.pullback ((ContinuousMap.id _).restrict U) β = 0 :=
    fun B _ _ _ hU hd => (strataFacts_of_isDeligneMumford hM).restrict_eq_zero g n hs _ _ _ _ _ _
      hU fun x hx => disjoint_left.1 hd hx (mem_range_self x)
  choose β hβ using fun B : StableGraph g n => G.exists_isPushforward g n B
    (colouredTerm (unitCoeff M) unitEdge B (nodeIndex g n 1) fun _ => (0, 0))
  have hsum : unitSum M Γ.numEdges g n =
      ∑ B : StableGraph g n with B.numEdges = Γ.numEdges, (B.weight : ℂ) • β B :=
    graphCoeff_eq_sum H G (isVertexClass_unitCoeff C).toIsColouredFamily
      (fun _ _ h q a ha => unitCoeff_eq_zero H h q a ha) unitEdge _ g n hs _ subset_rfl _ β
      fun B _ => hβ B
  refine ⟨∑ B : StableGraph g n with (B.numEdges = Γ.numEdges ∧
    range (M.glueGraph B) ⊆ range (M.glueGraph Γ)), (B.weight : ℂ) • β B,
    fun W hW hdisj => ?_, ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun B hB => ?_
    rw [map_smul, hoff B hW
      (hdisj.mono_right (Finset.mem_filter.1 hB).2.2) (hβ B), smul_zero]
  · rw [hsum, map_sum, map_sum]
    refine Finset.sum_subset (fun B hB => ?_) fun B hB hB' => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ B, (Finset.mem_filter.1 hB).2.1⟩
    · have hE : B.numEdges = Γ.numEdges := (Finset.mem_filter.1 hB).2
      have hmem : ∀ x, openMap M Γ x ∈ (range (M.glueGraph B))ᶜ := fun x ⟨y, hy⟩ =>
        hB' (Finset.mem_filter.2 ⟨Finset.mem_univ B, hE, range_glueGraph_subset hM hE x.2 hy.symm⟩)
      have := fun v => compactSpace_space hM (B.genus v) (B.valence v)
      have := t2Space_of_isDeligneMumford hM g n
      let j : C(smoothVertices M Γ, ((range (M.glueGraph B))ᶜ : Set (M.space g n))) :=
        ⟨fun x => ⟨openMap M Γ x, hmem x⟩, (openMap M Γ).continuous.subtype_mk _⟩
      rw [map_smul, show openMap M Γ = ((ContinuousMap.id _).restrict _).comp j from rfl,
        ← singularCohomologyRingMap_map]
      change (B.weight : ℂ) • ComplexCohomology.pullback j _ = 0
      rw [hoff B
        (isCompact_range (M.glueGraph B).continuous).isClosed.isOpen_compl disjoint_compl_left
        (hβ B), map_zero, smul_zero]

variable {Γ} {q : Fin n}

/-- The classes at the points along a slice: those of the centre stay, the others vanish. -/
theorem pullback_slice_psiClass (σ : C(starCentre M Γ q, ∀ v, M.space (Γ.genus v) (Γ.valence v)))
    (hc : ∀ x, σ x (Γ.legVertex q) = x.1)
    (hr : ∀ v, v ≠ Γ.legVertex q → ∃ y, ∀ x, σ x v = y)
    (p : Σ v, Fin (Γ.valence v)) :
    ComplexCohomology.pullback σ (ComplexCohomology.pullback
        (vertexProjection M Γ.genus Γ.valence p.1) (M.psiClass p.2)) =
      ∑ i with (⟨Γ.legVertex q, i⟩ : Σ v, Fin (Γ.valence v)) = p,
        ComplexCohomology.of 2 (smoothPsi M _ _ i) := by
  classical
  obtain ⟨v, a⟩ := p
  rw [singularCohomologyRingMap_map]
  by_cases hv : v = Γ.legVertex q
  · subst hv
    dsimp only
    rw [show (Finset.univ.filter fun i => (⟨Γ.legVertex q, i⟩ : Σ v, Fin (Γ.valence v)) =
        ⟨Γ.legVertex q, a⟩) = {a} by ext i; simp, Finset.sum_singleton,
      show (vertexProjection M Γ.genus Γ.valence (Γ.legVertex q)).comp σ =
        smoothInclusion M _ _ from ContinuousMap.ext hc]
    exact singularCohomologyRingMap_of ℂ _ 2 (M.psi a)
  · obtain ⟨y, hy⟩ := hr v hv
    dsimp only
    rw [show (Finset.univ.filter fun i => (⟨Γ.legVertex q, i⟩ : Σ v, Fin (Γ.valence v)) =
        ⟨v, a⟩) = ∅ by ext i; simpa using fun h => absurd h.symm hv, Finset.sum_empty,
      show (vertexProjection M Γ.genus Γ.valence v).comp σ =
        (ContinuousMap.const PUnit.{2} y).comp (ContinuousMap.const _ PUnit.unit) from
          ContinuousMap.ext hy, ← singularCohomologyRingMap_map]
    exact (congrArg (ComplexCohomology.pullback (ContinuousMap.const _ _))
      (pullback_point_eq_zero two_ne_zero ⟨M.psi a, rfl⟩ y)).trans (map_zero _)

/-- **The product over the edges along a slice** is that of the centre. -/
theorem pullback_slice_edgeEuler
    (σ : C(starCentre M Γ q, ∀ v, M.space (Γ.genus v) (Γ.valence v)))
    (hc : ∀ x, σ x (Γ.legVertex q) = x.1)
    (hr : ∀ v, v ≠ Γ.legVertex q → ∃ y, ∀ x, σ x v = y) :
    ComplexCohomology.pullback σ (edgeEuler M Γ) = centreEuler M Γ q := by
  classical
  rw [edgeEuler, centreEuler, ← List.prod_ofFn, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
  simp only [Function.comp_apply, edgeClass, centreForm, slotClass, map_neg, map_add, map_sum,
    evenEval_X, pullback_slice_psiClass σ hc hr]
  have hp : ∀ (s : Γ.Slot) (i : Fin (Γ.valence (Γ.legVertex q))),
      ((⟨Γ.legVertex q, i⟩ : Σ v, Fin (Γ.valence v)) = Cut.slotPoint Γ s) ↔
        Γ.slot (Γ.legVertex q) i = s := fun s i =>
    ⟨fun h => (congrArg (fun p : Σ v, Fin (Γ.valence v) => Γ.slot p.1 p.2) h).trans
      (Cut.slot_slotPoint Γ s), fun h => by rw [← h]; exact (Cut.slotPoint_slot Γ ⟨_, i⟩).symm⟩
  rw [edgeMarks, Finset.filter_or, Finset.sum_union (Finset.disjoint_filter.2 fun i _ h h' =>
    Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj (h.symm.trans h'))))]
  simp only [hp]
  rfl

/-- The central component of the splitting. -/
theorem starSplit_apply_centre (p : starCentre M Γ q × StarRest M Γ q) :
    (starSplit M Γ q p).1 (Γ.legVertex q) = p.1.1 :=
  congrArg (fun r => r.1.1) ((starHomeomorph M Γ q).apply_symm_apply p)

/-- The other components of the splitting. -/
theorem starSplit_apply_rest (p : starCentre M Γ q × StarRest M Γ q)
    (v : {v // v ≠ Γ.legVertex q}) : (starSplit M Γ q p).1 v.1 = p.2 v :=
  congrArg (fun r => r.2 v) ((starHomeomorph M Γ q).apply_symm_apply p)

/-- A class which is the product over the edges on the open stratum is that of the centre on every
slice. -/
theorem pullback_slice_eq_centreEuler (hM : M.IsDeligneMumford) {G : ℕ} (hs : IsStarGraph Γ G q)
    {T : ComplexCohomology (M.space g n)}
    (hT : ComplexCohomology.pullback (openMap M Γ) T =
      ComplexCohomology.pullback (openInclusion M Γ) (edgeEuler M Γ))
    (y : StarRest M Γ q) :
    ComplexCohomology.pullback ((ContinuousMap.id (starCentre M Γ q)).prodMk
          (ContinuousMap.const (starCentre M Γ q) y) :
          C(starCentre M Γ q, starCentre M Γ q × StarRest M Γ q))
        (ComplexCohomology.pullback (starSplit M Γ q) (ComplexCohomology.pullback (starMap M Γ q)
          (degreePart _ (2 * Γ.numEdges) T))) = centreEuler M Γ q := by
  choose y' hy' hjoin using fun v : {v // v ≠ Γ.legVertex q} =>
    exists_smooth_joined hM (Γ.two_lt_valence v.1) (y v)
  let γ : Path y' y := Path.pi fun v => (hjoin v).somePath
  have hhom : ContinuousMap.Homotopic
      ((ContinuousMap.id (starCentre M Γ q)).prodMk (ContinuousMap.const _ y'))
      ((ContinuousMap.id (starCentre M Γ q)).prodMk (ContinuousMap.const _ y)) :=
    ⟨⟨⟨fun p => (p.2, γ p.1), continuous_snd.prodMk (γ.continuous.comp continuous_fst)⟩,
      fun x => by simp, fun x => by simp⟩⟩
  rw [ComplexCohomology.pullback, ← singularCohomologyRingMap_eq_of_homotopic ℂ hhom]
  change ComplexCohomology.pullback _ _ = _
  rw [← degreePart_pullback, ← degreePart_pullback, ← degreePart_pullback]
  let j : C(starCentre M Γ q, smoothVertices M Γ) :=
    ⟨fun x => ⟨(starSplit M Γ q (x, y')).1, fun v => by
      by_cases hv : v = Γ.legVertex q
      · subst hv
        exact (starSplit_apply_centre (x, y')).symm ▸ x.2
      · exact (starSplit_apply_rest (x, y') ⟨v, hv⟩).symm ▸ hy' ⟨v, hv⟩⟩,
      (continuous_subtype_val.comp ((starSplit M Γ q).continuous.comp
        (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  have hj : ComplexCohomology.pullback
      ((ContinuousMap.id (starCentre M Γ q)).prodMk (ContinuousMap.const _ y'))
      (ComplexCohomology.pullback (starSplit M Γ q)
        (ComplexCohomology.pullback (starMap M Γ q) T)) =
      ComplexCohomology.pullback j (ComplexCohomology.pullback (openMap M Γ) T) := by
    simp only [singularCohomologyRingMap_map]
    rfl
  rw [hj, hT, singularCohomologyRingMap_map,
    pullback_slice_edgeEuler ((openInclusion M Γ).comp j)
      (fun x => starSplit_apply_centre (x, y'))
      fun v hv => ⟨y' ⟨v, hv⟩, fun x => starSplit_apply_rest (x, y') ⟨v, hv⟩⟩]
  exact (IsPureDegree.degreePart_eq ⟨_, evenEval_eq_of ℂ _ _ (prod_centreForm_ne_zero hs).1⟩
    _).trans (if_pos rfl)

/-- **The star strata have Euler classes**, from the calculus of the gluings and
free generation on the smooth curves of large genus. -/
theorem hasStarEulerClasses_of_gluingCalculus (hM : M.IsDeligneMumford) (C : GluingCalculus M)
    (hfree : ∀ K, ∃ G₁, ∀ G, G₁ ≤ G → ∀ m, 1 ≤ m → ∀ p ≤ K,
      IsFreelyGeneratedAt ℂ (sumWeight (Fin m) kappaWeight)
        (even_sumWeight (hwt := even_kappaWeight) (Fin m))
        (sumClasses (smoothKappa M G m) (smoothPsi M G m)) p) :
    HasStarEulerClasses M := by
  intro K
  obtain ⟨G₁, hG₁⟩ := hfree (K + 2)
  refine ⟨G₁, fun G hG g n Γ q hs W hW hdisj => ?_⟩
  obtain ⟨T, hTW, hT⟩ := exists_starClass Γ hM C
  rw [pullback_openMap_unitSum_eq_edgeEuler hM C Γ (Fin.pos q)] at hT
  set T' := degreePart (M.space g n) (2 * Γ.numEdges) T
  set E := ComplexCohomology.pullback (starMap M Γ q) T'
  have hEp : IsPureDegree (2 * Γ.numEdges) E := (isPureDegree_degreePart _ T).pullback _
  have htop : 2 * Γ.numEdges ≤ K + 2 → HasStarTopPart M Γ q E := fun he => ⟨hEp,
    hasTopPart_of_slices (even_two_mul _) (hEp.pullback _)
      ⟨_, evenEval_eq_of ℂ _ _ (prod_centreForm_ne_zero hs).1⟩
      (fun p hp => finiteDimensional_of_isFreelyGeneratedAt (sumWeight_kappaWeight_finite _).1
        (sumWeight_kappaWeight_finite _).2
        (hG₁ _ (hG.trans hs.genus_le) _ one_le_valence_centre p (hp.trans he)))
      (pullback_slice_eq_centreEuler hM hs hT)⟩
  refine ⟨E, ⟨T', 1, one_ne_zero, isPureDegree_degreePart _ T, ?_, (one_smul ℂ E).symm⟩,
    fun j hj => (htop (by omega)).isInjectiveMulAt hG₁ hG hs (by omega),
    fun hV he v hv i hi x hx z hz h => (htop (by omega)).eq_zero_of_pullback_eq_mul
      (fun G hG m hm p hp => hG₁ G hG m hm p (by omega)) hG hs hV he hv hx hz h⟩
  change ComplexCohomology.pullback ((ContinuousMap.id _).restrict W) T' = 0
  rw [← degreePart_pullback, hTW W hW hdisj, map_zero]

end StableMappingClass.Recon
