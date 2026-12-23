/-
The surface with a vertex of three triangles removed.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Relative
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.MergeClosure
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.MergeOrientation
import Canon.TuraevViro.Extended.TriangulatedBordism
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PlanarModel

/-!
# The surface after a merge

A triangulated extended surface with a planar model has, for every vertex `x` of three triangles
on the sides of `abc` only, with `abc` no simplex, a triangulated extended surface on the same
space which has the triangle `abc` in their place and the same points wherever `a`, `b`, `c` do
not all have weight.

## Main results

* `exists_mergeSurface`: the surface after the merge.
-/

open Set Function Manifold BordismB AbstractSimplicialComplex TriangulationB TuraevViro
  TuraevViro.Surfaces
open scoped Topology Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier}

/-- A vertex all whose darts to the three vertices about it lie in positive triangles is not
marked. -/
theorem marked_ne {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
    {v : ι → Fin n} (hP : IsTriangleOrder K P) (C : DiscClosure K P v) {a b c x : Fin n}
    (habx : ![a, b, x] ∈ P) (hbcx : ![b, c, x] ∈ P) (hcax : ![c, a, x] ∈ P)
    (hstar : ∀ s ∈ K.faces, x ∈ s → s ⊆ {a, b, c, x}) (j : ι) : v j ≠ x := by
  intro hj
  have hd1 : (C.discBase j).1.1 = x := (C.vert_discBase j).trans hj
  have hfree := (isFree_iff hP C (C.discBase j)).2 ⟨j, C.face_discBase j⟩
  have hmem := hstar _ (C.discBase j).2.2 (by rw [← hd1]; simp)
    (show (C.discBase j).1.2 ∈ ({(C.discBase j).1.1, (C.discBase j).1.2} : Finset (Fin n)) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with e | e | e | e
  · exact hfree b (by rw [hd1, e]; exact hP.rotate _ _ _ (hP.rotate _ _ _ habx))
  · exact hfree c (by rw [hd1, e]; exact hP.rotate _ _ _ (hP.rotate _ _ _ hbcx))
  · exact hfree a (by rw [hd1, e]; exact hP.rotate _ _ _ (hP.rotate _ _ _ hcax))
  · exact (C.discBase j).2.1 (hd1.trans e.symm)

/-- The merge at three triangles of which `abx` is positive as listed. -/
theorem exists_mergeSurface_of_positive [PreconnectedSpace S.carrier]
    (T : SurfaceTriangulation reversed S p) {f : S.carrier → ℂ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Injective f)
    (hfd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    {a b c x : Fin T.triangulation.numVertices}
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x)
    (htri : {x, b, c} ∈ T.triangulation.faces ∧ {a, x, c} ∈ T.triangulation.faces ∧
      {a, b, x} ∈ T.triangulation.faces)
    (habc : {a, b, c} ∉ T.triangulation.faces)
    (hstar : ∀ s ∈ T.triangulation.faces, x ∈ s → s ⊆ {a, b, c, x})
    (habx : T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) ![a, b, x]) :
    ∃ (T' : SurfaceTriangulation reversed S p)
      (φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices),
      IsBistellar T.triangulation.complex.toPreAbstractSimplicialComplex
        T'.triangulation.complex.toPreAbstractSimplicialComplex {a, b, c} {x} φ ∧
      (∀ i, i ∈ range φ ↔ i ≠ x) ∧
      (∀ t : Fin 3 → Fin T'.triangulation.numVertices,
        Finset.univ.image (φ ∘ t) ∈ T.triangulation.faces →
          (T'.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) t ↔
            T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) (φ ∘ t))) ∧
      (∀ j, (StringNet.walk T'.closure.toMap (T'.closure.base.1 (Sum.inr j))).map
          (fun y => (φ y.1.1, φ y.1.2)) =
        (StringNet.walk T.closure.toMap (T.closure.base.1 (Sum.inr j))).map
          fun y => (y.1.1, y.1.2)) ∧
      ∀ (y : stdSimplex ℝ (Fin T'.triangulation.numVertices))
        (hy' : (y : Fin T'.triangulation.numVertices → ℝ) ∈
          T'.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map φ y : Fin T.triangulation.numVertices → ℝ) ∈
          T.triangulation.complex.stdRealization),
        ¬{a, b, c} ⊆ (carrier y).image φ →
          T'.triangulation.toHomeomorph ⟨_, hy'⟩ = T.triangulation.toHomeomorph ⟨_, hy⟩ := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hne
  set o := orientBy reversed S.orientation
  obtain ⟨J, j, hj, hpres, hJ⟩ := exists_positive_model o hf hfd
  have hji : Injective j := fun u v e => hfi (by rw [← hJ u, ← hJ v, e])
  have hP := isTriangleOrder_of_isSmoothlyOrientable T.smooth
  have hcoh := isCoherent_of_discClosure hP T.closure
  let K := T.triangulation.complex
  have hbcx : T.triangulation.IsPositiveOrdering o ![b, c, x] := by
    rcases hP.positive b c x h4 h5 h6 (show _ ∈ K.faces by
      convert htri.1 using 1; ext; simp; tauto) with h | h
    · exact h
    · exact absurd (hcoh.unique _ _ _ _ h (hP.rotate _ _ _ habx)).symm h2
  have hcax : T.triangulation.IsPositiveOrdering o ![c, a, x] := by
    rcases hP.positive c a x h2.symm h6 h3 (show _ ∈ K.faces by
      convert htri.2.1 using 1; ext; simp; tauto) with h | h
    · exact h
    · exact absurd (hcoh.unique _ _ _ _ (hP.rotate _ _ _ h)
        (hP.rotate _ _ _ (hP.rotate _ _ _ habx))).symm h4
  have hmarked := marked_ne hP T.closure habx hbcx hcax hstar
  -- the vertices but `x`
  let φ : Fin ((Finset.univ : Finset (Fin T.triangulation.numVertices)).erase x).card →
      Fin T.triangulation.numVertices :=
    (Finset.univ.erase x).orderEmbOfFin rfl
  have hφ : StrictMono φ := (Finset.orderEmbOfFin _ rfl).strictMono
  have hrange : ∀ i, i ∈ range φ ↔ i ≠ x := fun i => by
    rw [show range φ = _ from Finset.range_orderEmbOfFin _ rfl]; simp
  obtain ⟨K', Ψ, hK', hΨ⟩ := exists_mergeHomeomorph hne K hφ.injective hrange htri habc hstar
  obtain ⟨a', hφa⟩ := (hrange a).2 h3
  obtain ⟨b', hφb⟩ := (hrange b).2 h5
  obtain ⟨c', hφc⟩ := (hrange c).2 h6
  let h₀ : K'.stdRealization ≃ₜ S.carrier := Ψ.trans T.triangulation.toHomeomorph
  have hwφ : φ ∘ ![a', b', c'] = ![a, b, c] := by rw [comp_vecThree, hφa, hφb, hφc]
  have hw : Injective ![a', b', c'] :=
    Injective.of_comp (f := φ) (hwφ ▸ injective_vecThree h1 h2 h4)
  have hwimage : (Finset.univ.image ![a', b', c']).image φ = {a, b, c} := by
    rw [Finset.image_image, hwφ, image_vecThree]
  have hwK : Finset.univ.image ![a', b', c'] ∈ K'.faces := (hK' _).2 (Or.inr hwimage)
  have hcard : ∀ s ∈ K'.faces, s.card ≤ 3 := fun s hs => by
    rw [← Finset.card_image_of_injective s hφ.injective]
    rcases (hK' s).1 hs with h | h
    · exact hcoh.card_le_three _ h
    · rw [h]; exact Finset.card_le_three
  -- the new triangle made regular
  obtain ⟨e, hkeep, hrest', hreg⟩ := exists_regular_part (ι := f) hf.continuous hfi
    (TriangulationB.ofHomeomorph K' h₀) hcard (A := {Finset.univ.image ![a', b', c']})
    (fun s hs => by
      rw [mem_singleton_iff.1 hs, Finset.card_image_of_injective _ hw, Finset.card_fin])
  have hrest : ∀ y : K'.stdRealization, (∃ k, (y : _ → ℝ) (![a', b', c'] k) = 0) → e y = y :=
    fun y ⟨k, hk⟩ => hrest' y fun s hs => ⟨_, by
      rw [mem_singleton_iff.1 hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k), hk⟩
  let T₁ : TriangulationB S.carrier := TriangulationB.ofHomeomorph K' (e.trans h₀)
  -- away from the new triangle the points are the old ones
  have hsame : ∀ (y : stdSimplex ℝ (Fin T₁.numVertices))
      (hy' : (y : _ → ℝ) ∈ K'.stdRealization)
      (hy : (stdSimplex.map φ y : _ → ℝ) ∈ K.stdRealization),
      ((y : _ → ℝ) a' = 0 ∨ (y : _ → ℝ) b' = 0 ∨ (y : _ → ℝ) c' = 0) →
      T₁.toHomeomorph ⟨_, hy'⟩ = T.triangulation.toHomeomorph ⟨_, hy⟩ := fun y hy' hy h0 => by
    show T.triangulation.toHomeomorph (Ψ (e ⟨_, hy'⟩)) = _
    rw [hrest ⟨_, hy'⟩ (by
      rcases h0 with h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩])]
    refine congrArg _ (Subtype.ext ?_)
    rw [hΨ]
    show coneShift a b c x (FunOnFinite.linearMap ℝ ℝ φ y) = FunOnFinite.linearMap ℝ ℝ φ y
    refine coneShift_eq_self (realization_subset_stdSimplex K hy).1 ?_
    rw [← hφa, ← hφb, ← hφc, linearMap_apply_injective hφ.injective,
      linearMap_apply_injective hφ.injective, linearMap_apply_injective hφ.injective]
    exact h0
  -- in a kept simplex one of the three weights is zero
  have hzero : ∀ {s : Finset (Fin T₁.numVertices)} {z : Fin T₁.numVertices → ℝ},
      z ∈ closedFace s → s.image φ ∈ K.faces → z a' = 0 ∨ z b' = 0 ∨ z c' = 0 := by
    intro s z hz hs
    by_contra! h
    refine habc ((K.isRelLowerSet_faces hs).2 ?_ (Finset.insert_nonempty _ _))
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [hφa ▸ Finset.mem_image_of_mem φ (by_contra fun hn => h.1 (hz.2 _ hn)),
      hφb ▸ Finset.mem_image_of_mem φ (by_contra fun hn => h.2.1 (hz.2 _ hn)),
      hφc ▸ Finset.mem_image_of_mem φ (by_contra fun hn => h.2.2 (hz.2 _ hn))]
  have hkept : ∀ t : Fin 3 → Fin T₁.numVertices, Finset.univ.image (φ ∘ t) ∈ K.faces →
      (T₁.IsPositiveOrdering o t ↔ T.triangulation.IsPositiveOrdering o (φ ∘ t)) := fun t ht => by
    have ht' : Finset.univ.image t ∈ K'.faces :=
      (hK' _).2 (Or.inl (by rwa [Finset.image_image]))
    have hpt : ∀ u : openSimplex 2,
        T₁.toHomeomorph ⟨_, K'.map_mem_realization t ht'
          (fun k => Finset.mem_image_of_mem t (Finset.mem_univ k)) (barycentric u)⟩ =
        T.triangulation.toHomeomorph ⟨_, K.map_mem_realization (φ ∘ t) ht
          (fun k => Finset.mem_image_of_mem (φ ∘ t) (Finset.mem_univ k)) (barycentric u)⟩ :=
      fun u => by
      have hm : stdSimplex.map φ (stdSimplex.map t (barycentric u)) =
          stdSimplex.map (φ ∘ t) (barycentric u) := stdSimplex.map_comp_apply t φ _
      refine (hsame _ _ (hm ▸ K.map_mem_realization (φ ∘ t) ht
        (fun k => Finset.mem_image_of_mem (φ ∘ t) (Finset.mem_univ k)) _)
        (hzero (s := Finset.univ.image t)
          (map_mem_closedFace t (fun k => Finset.mem_image_of_mem t (Finset.mem_univ k)) _)
          (by rwa [Finset.image_image]))).trans ?_
      exact congrArg _ (Subtype.ext (congrArg (fun q : stdSimplex ℝ _ => (q : _ → ℝ)) hm :))
    constructor
    · rintro ⟨hi, _, F, hF, hFp⟩
      exact ⟨hφ.injective.comp hi, ht, F, fun u => (hF u).trans (hpt u), hFp⟩
    · rintro ⟨hi, _, F, hF, hFp⟩
      exact ⟨Injective.of_comp hi, ht', F, fun u => (hF u).trans (hpt u).symm, hFp⟩
  -- the new triangle is positive
  have hnew : T₁.IsPositiveOrdering o ![a', b', c'] := by
    obtain ⟨G, hG, hGd⟩ := hreg _ hw hwK rfl
    refine isPositiveOrdering_merge hj hji hpres T.triangulation.toHomeomorph Ψ hΨ e hcard hkeep
      hw hwK hrest hφ.injective hrange hne ⟨hφa, hφb, hφc⟩ habx
      (G := fun t => J.symm (G t)) (fun t y hy => ?_) fun t ht => ?_
    · show J.symm (G t) = j (h₀ (e y))
      rw [hG t y hy, ← hJ, J.symm_apply_apply]
    · obtain ⟨L, hL, hLb⟩ := hGd t ht
      exact ⟨(J.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp L, J.symm.hasFDerivAt.comp t hL,
        (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2
          (J.symm.bijective.comp hLb :))).ne_zero⟩
  have hsmooth : T₁.IsSmoothlyOrientable o id 2 := fun s hs => ⟨hcard s hs, fun hc => by
    rcases (hK' s).1 hs with h | h
    · obtain ⟨v, hv, hvp⟩ := (T.smooth _ h).2 (by
        rw [Finset.card_image_of_injective _ hφ.injective]; exact hc)
      have hvr : ∀ k, ∃ i, φ i = v k := fun k => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1
          (hv ▸ Finset.mem_image_of_mem v (Finset.mem_univ k) : v k ∈ s.image φ)
        exact ⟨i, hi⟩
      choose t ht using hvr
      obtain rfl : φ ∘ t = v := funext ht
      exact ⟨t, Finset.image_injective hφ.injective (by rw [Finset.image_image]; exact hv),
        (hkept t (hv.symm ▸ h)).2 hvp⟩
    · exact ⟨_, Finset.image_injective hφ.injective (hwimage.trans h.symm), hnew⟩⟩
  choose marked hmarked' using fun i => (hrange _).2 (hmarked i)
  obtain ⟨D, hD⟩ := exists_mergeClosure (K := K.toPreAbstractSimplicialComplex)
    (K' := K'.toPreAbstractSimplicialComplex) (v' := marked) hP
    (isTriangleOrder_of_isSmoothlyOrientable hsmooth) T.closure hne hφ hrange hφa hφb hφc habx
    hbcx hcax hnew habc hstar hK' K.singleton_mem hmarked' fun u v w huvw => by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← comp_vecThree]
      exact (hkept ![u, v, w] (by rwa [comp_vecThree, image_vecThree])).symm
  let T' : SurfaceTriangulation reversed S p :=
    { triangulation := T₁
      smooth := hsmooth
      marked := marked
      simplex_marked := fun i => by
        rw [← T.simplex_marked i]
        obtain ⟨q, hq⟩ : ∃ q, T.triangulation.simplex {T.marked i} = {q} :=
          ⟨_, T.simplex_marked i⟩
        have hsub : T₁.simplex {marked i} ⊆ T.triangulation.simplex {T.marked i} := by
          rintro _ ⟨z, hz, rfl⟩
          let y : stdSimplex ℝ (Fin T₁.numVertices) := ⟨z.1, hz.1⟩
          have hmap : (stdSimplex.map φ y : _ → ℝ) ∈ closedFace {T.marked i} := by
            refine ⟨(stdSimplex.map φ y).2, fun k hk => ?_⟩
            rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
            refine Finset.sum_eq_zero fun l hl => hz.2 l fun hl' => hk ?_
            rw [← (Finset.mem_filter.1 hl).2, Finset.mem_singleton.1 hl', hmarked']
            exact Finset.mem_singleton_self _
          refine ⟨⟨_, closedFace_subset_realization K (K.singleton_mem _) hmap⟩, hmap,
            (hsame y z.2 _ (hzero hz ?_)).symm⟩
          rw [Finset.image_singleton]
          exact K.singleton_mem _
        have hne' : (T₁.simplex {marked i}).Nonempty :=
          ⟨_, ⟨⟨Pi.single (marked i) 1, closedFace_subset_realization K' (K'.singleton_mem _)
            ⟨single_mem_stdSimplex ℝ _, fun k hk => Pi.single_eq_of_ne
              (fun e => hk (Finset.mem_singleton.2 e)) 1⟩⟩,
            ⟨single_mem_stdSimplex ℝ _, fun k hk => Pi.single_eq_of_ne
              (fun e => hk (Finset.mem_singleton.2 e)) 1⟩, rfl⟩⟩
        rw [hq] at hsub ⊢
        exact hne'.subset_singleton_iff.1 hsub
      closure := D }
  refine ⟨T', φ, isBistellar_merge hφ hrange hne htri habc hstar hK', hrange, hkept,
    fun i => (hD i).symm, fun y hy' hy hnot => hsame y hy' hy ?_⟩
  by_contra! h
  refine hnot fun i hi => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  exacts [hφa ▸ Finset.mem_image_of_mem φ (mem_carrier.2 h.1),
    hφb ▸ Finset.mem_image_of_mem φ (mem_carrier.2 h.2.1),
    hφc ▸ Finset.mem_image_of_mem φ (mem_carrier.2 h.2.2)]

/-- **The surface after a merge.**  In a triangulated extended surface with a planar model let
`x` lie in the three triangles on the sides of `abc` only and `abc` be no simplex.  Then the
surface with these three replaced by `abc` exists on the same space, with the same points
wherever `a`, `b` and `c` do not all have weight. -/
theorem exists_mergeSurface [PreconnectedSpace S.carrier]
    (T : SurfaceTriangulation reversed S p) {f : S.carrier → ℂ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Injective f)
    (hfd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    {a b c x : Fin T.triangulation.numVertices}
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x)
    (htri : {x, b, c} ∈ T.triangulation.faces ∧ {a, x, c} ∈ T.triangulation.faces ∧
      {a, b, x} ∈ T.triangulation.faces)
    (habc : {a, b, c} ∉ T.triangulation.faces)
    (hstar : ∀ s ∈ T.triangulation.faces, x ∈ s → s ⊆ {a, b, c, x}) :
    ∃ (T' : SurfaceTriangulation reversed S p)
      (φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices),
      IsBistellar T.triangulation.complex.toPreAbstractSimplicialComplex
        T'.triangulation.complex.toPreAbstractSimplicialComplex {a, b, c} {x} φ ∧
      (∀ i, i ∈ range φ ↔ i ≠ x) ∧
      (∀ t : Fin 3 → Fin T'.triangulation.numVertices,
        Finset.univ.image (φ ∘ t) ∈ T.triangulation.faces →
          (T'.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) t ↔
            T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) (φ ∘ t))) ∧
      (∀ j, (StringNet.walk T'.closure.toMap (T'.closure.base.1 (Sum.inr j))).map
          (fun y => (φ y.1.1, φ y.1.2)) =
        (StringNet.walk T.closure.toMap (T.closure.base.1 (Sum.inr j))).map
          fun y => (y.1.1, y.1.2)) ∧
      ∀ (y : stdSimplex ℝ (Fin T'.triangulation.numVertices))
        (hy' : (y : Fin T'.triangulation.numVertices → ℝ) ∈
          T'.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map φ y : Fin T.triangulation.numVertices → ℝ) ∈
          T.triangulation.complex.stdRealization),
        ¬{a, b, c} ⊆ (carrier y).image φ →
          T'.triangulation.toHomeomorph ⟨_, hy'⟩ = T.triangulation.toHomeomorph ⟨_, hy⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hne
  have hP := isTriangleOrder_of_isSmoothlyOrientable T.smooth
  rcases hP.positive a b x h1 h3 h5 htri.2.2 with h | h
  · exact exists_mergeSurface_of_positive T hf hfi hfd hne htri habc hstar h
  · rw [Finset.insert_comm a b {c}] at habc ⊢
    refine exists_mergeSurface_of_positive T hf hfi hfd ⟨h1.symm, h4, h5, h2, h3, h6⟩
      ⟨?_, ?_, ?_⟩ habc (fun s hs hx => (hstar s hs hx).trans (by
        simp [Finset.subset_iff])) (hP.rotate _ _ _ (hP.rotate _ _ _ h))
    · convert htri.2.1 using 1; ext; simp; tauto
    · convert htri.1 using 1; ext; simp; tauto
    · convert htri.2.2 using 1; ext; simp; tauto

end ShortProofs.TuraevViroExtended
