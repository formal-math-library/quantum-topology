/-
The surface with a diagonal exchanged.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Relative
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.FlipClosure
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.FlipHomeomorph
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.FlipOrientation
import Canon.TuraevViro.Extended.TriangulatedBordism
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PlanarModel

/-!
# The surface with a diagonal exchanged

A triangulated extended surface with a planar model has, for every interior edge whose opposite
vertices are not joined, a triangulated extended surface on the same space which differs from it
by the flip of this edge and has the same points wherever the two ends of the new diagonal do not
both have weight.

## Main results

* `exists_flipSurface`: the surface after the flip.
-/

open Set Function Manifold BordismB AbstractSimplicialComplex TriangulationB TuraevViro
  TuraevViro.Surfaces
open scoped Topology Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier}

/-- The edge `ab` lies in two triangles only. -/
theorem subset_of_diagonal {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} (hK : IsCoherent K P) {a b c d : Fin n} (hab : a ≠ b)
    (habc : ![a, b, c] ∈ P) (hbad : ![b, a, d] ∈ P) {f : Finset (Fin n)} (hf : f ∈ K.faces)
    (habf : {a, b} ⊆ f) : f ⊆ {a, b, c} ∨ f ⊆ {a, b, d} := by
  by_cases hz : ∃ z ∈ f, z ≠ a ∧ z ≠ b
  · obtain ⟨z, hzf, hza, hzb⟩ := hz
    have h3 : ({a, b, z} : Finset (Fin n)).card = 3 :=
      Finset.card_eq_three.2 ⟨a, b, z, hab, hza.symm, hzb.symm, rfl⟩
    have he : ({a, b, z} : Finset (Fin n)) = f := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (habf (by simp)) (Finset.insert_subset (habf (by simp))
        (Finset.singleton_subset_iff.2 hzf))) (by rw [h3]; exact hK.card_le_three f hf)
    rcases hK.positive a b z hab hza.symm hzb.symm (he ▸ hf) with h | h
    · rw [hK.unique _ _ _ _ habc h, he]
      exact Or.inl subset_rfl
    · rw [hK.unique _ _ _ _ hbad (hK.rotate _ _ _ (hK.rotate _ _ _ h)), he]
      exact Or.inr subset_rfl
  · refine Or.inl fun z hzf => ?_
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact hz ⟨z, hzf, h.1, h.2.1⟩

/-- The flip at a quadrilateral whose old triangles are positive as listed. -/
theorem exists_flipSurface_of_positive [PreconnectedSpace S.carrier]
    (T : SurfaceTriangulation reversed S p) {f : S.carrier → ℂ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Injective f)
    (hfd : ∀ x, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f x))
    {a b c d : Fin T.triangulation.numVertices}
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (hcd : {c, d} ∉ T.triangulation.faces)
    (habc : T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) ![a, b, c])
    (hbad : T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) ![b, a, d]) :
    ∃ (T' : SurfaceTriangulation reversed S p)
      (φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices),
      IsFlip T.closure T'.closure a b c d φ ∧
      ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
        (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈
          T'.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map φ x : Fin T.triangulation.numVertices → ℝ) ∈
          T.triangulation.complex.stdRealization),
        ¬{c, d} ⊆ (carrier x).image φ →
          T'.triangulation.toHomeomorph ⟨_, hx⟩ = T.triangulation.toHomeomorph ⟨_, hy⟩ := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hne
  set o := orientBy reversed S.orientation
  obtain ⟨J, j, hj, hpres, hJ⟩ := exists_positive_model o hf hfd
  have hji : Injective j := fun x y e => hfi (by rw [← hJ x, ← hJ y, e])
  have hP := isTriangleOrder_of_isSmoothlyOrientable T.smooth
  have hcoh := isCoherent_of_discClosure hP T.closure
  let K := T.triangulation.complex
  have hedge : ∀ s ∈ K.faces, {a, b} ⊆ s → s ⊆ {a, b, c} ∨ s ⊆ {a, b, d} :=
    fun s hs => subset_of_diagonal hcoh h1 habc hbad hs
  have habcf : ({a, b, c} : Finset _) ∈ K.faces := (hP.triangle _ _ _ habc).2.2.2
  have habdf : ({a, b, d} : Finset _) ∈ K.faces := by
    rw [Finset.insert_comm]; exact (hP.triangle _ _ _ hbad).2.2.2
  obtain ⟨K', Ψ, hK', hΨ⟩ := exists_flipHomeomorph K hne habcf habdf hcd hedge
  let h₀ : K'.stdRealization ≃ₜ S.carrier := Ψ.trans T.triangulation.toHomeomorph
  have hA : ({a, c, d} : Finset _) ∈ K'.faces :=
    (hK' _).2 (Or.inr ⟨Finset.insert_nonempty _ _, Or.inl subset_rfl⟩)
  have hB : ({b, c, d} : Finset _) ∈ K'.faces :=
    (hK' _).2 (Or.inr ⟨Finset.insert_nonempty _ _, Or.inr subset_rfl⟩)
  have h3c : ∀ s ∈ K'.faces, s.card ≤ 3 := fun s hs => by
    rcases (hK' s).1 hs with ⟨h, -⟩ | ⟨-, h | h⟩
    · exact hcoh.card_le_three s h
    all_goals exact (Finset.card_le_card h).trans Finset.card_le_three
  -- the new triangles made regular
  obtain ⟨e, hkeep, hrest', hreg⟩ := exists_regular_part (ι := f) hf.continuous hfi
    (TriangulationB.ofHomeomorph K' h₀) h3c (A := {{a, c, d}, {b, c, d}}) (fun s hs => by
      rcases hs with rfl | rfl
      exacts [Finset.card_eq_three.2 ⟨a, c, d, h2, h3, h6, rfl⟩,
        Finset.card_eq_three.2 ⟨b, c, d, h4, h5, h6, rfl⟩])
  have hrest : ∀ y : K'.stdRealization, ((y : Fin T.triangulation.numVertices → ℝ) c = 0 ∨
      (y : Fin T.triangulation.numVertices → ℝ) d = 0) → e y = y := fun y hy =>
    hrest' y fun s hs => by
      rcases hs with rfl | rfl <;> rcases hy with hy | hy <;>
        exact ⟨_, by simp, hy⟩
  let T₁ : TriangulationB S.carrier := TriangulationB.ofHomeomorph K' (e.trans h₀)
  -- away from `c` and `d` the points are the old ones
  have hsame : ∀ (z : Fin T.triangulation.numVertices → ℝ) (hz : z ∈ K.stdRealization)
      (hz' : z ∈ K'.stdRealization), (z c = 0 ∨ z d = 0) →
      T₁.toHomeomorph ⟨z, hz'⟩ = T.triangulation.toHomeomorph ⟨z, hz⟩ := fun z hz hz' h0 => by
    show T.triangulation.toHomeomorph (Ψ (e ⟨z, hz'⟩)) = _
    rw [hrest ⟨z, hz'⟩ h0]
    refine congrArg _ (Subtype.ext ?_)
    rw [hΨ]
    exact diagonalShift_eq_self (realization_subset_stdSimplex K hz).1 h0
  have hkeptzero : ∀ s ∈ K.faces, ∀ z ∈ closedFace s, z c = 0 ∨ z d = 0 := fun s hs z hz => by
    by_contra! h
    exact hcd ((K.isRelLowerSet_faces hs).2 (Finset.insert_subset
      (by_contra fun hc => h.1 (hz.2 c hc))
      (Finset.singleton_subset_iff.2 (by_contra fun hd => h.2 (hz.2 d hd))))
      (Finset.insert_nonempty _ _))
  have hkept : ∀ v : Fin 3 → Fin T.triangulation.numVertices, Finset.univ.image v ∈ K.faces →
      ¬{a, b} ⊆ Finset.univ.image v →
      (T₁.IsPositiveOrdering o v ↔ T.triangulation.IsPositiveOrdering o v) := fun v hv hab =>
    ⟨isPositiveOrderingOver_congr (K := K') (L := K) hv fun z hz hz' hzv =>
      (hsame z hz' hz (hkeptzero _ hv z hzv)).symm,
     isPositiveOrderingOver_congr (K := K) (L := K') ((hK' _).2 (Or.inl ⟨hv, hab⟩))
      fun z hz hz' hzv => hsame z hz hz' (hkeptzero _ hv z hzv)⟩
  -- the new triangles are positive
  have hnew : ∀ w ∈ [![a, d, c], ![b, c, d]], T₁.IsPositiveOrdering o w := by
    refine isPositiveOrdering_flip hj hji hpres T.triangulation.toHomeomorph Ψ hΨ e hkeep hrest
      hne hA hB habc hbad fun w hw => ?_
    have hwc : w = ![a, d, c] ∨ w = ![b, c, d] := by simpa using hw
    obtain ⟨G, hG, hGd⟩ : ∃ G : EuclideanSpace ℝ (Fin 2) → ℂ,
        (∀ (t : openSimplex 2) (y : K'.stdRealization),
          (y : Fin T.triangulation.numVertices → ℝ) = stdSimplex.map w (barycentric t) →
            G t = f (h₀ (e y))) ∧
        ∀ t ∈ openSimplex 2, ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ,
          HasFDerivAt G L t ∧ Bijective L := by
      rcases hwc with rfl | rfl
      · exact hreg _ (injective_vecThree h3 h2 h6.symm)
          (by rw [image_vecThree, Finset.pair_comm d c]; exact hA)
          (by rw [image_vecThree, Finset.pair_comm d c]; exact Or.inl rfl)
      · exact hreg _ (injective_vecThree h4 h5 h6) (by rw [image_vecThree]; exact hB)
          (by rw [image_vecThree]; exact Or.inr rfl)
    refine ⟨fun t => J.symm (G t), fun t y hy => ?_, fun t ht => ?_⟩
    · show J.symm (G t) = j (h₀ (e y))
      rw [hG t y hy, ← hJ, J.symm_apply_apply]
    · obtain ⟨L, hL, hLb⟩ := hGd t ht
      exact ⟨(J.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp L, J.symm.hasFDerivAt.comp t hL,
        (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2
          (J.symm.bijective.comp hLb :))).ne_zero⟩
  have hadc := hnew ![a, d, c] (by simp)
  have hbcd := hnew ![b, c, d] (by simp)
  have hsmooth : T₁.IsSmoothlyOrientable o id 2 := fun s hs => ⟨h3c s hs, fun hc => by
    rcases (hK' s).1 hs with ⟨hsK, hab⟩ | ⟨-, h | h⟩
    · obtain ⟨v, hv, hvp⟩ := (T.smooth s hsK).2 hc
      subst hv
      exact ⟨v, rfl, (hkept v hsK hab).2 hvp⟩
    · refine ⟨![a, d, c], ?_, hadc⟩
      rw [image_vecThree, Finset.pair_comm d c]
      exact (Finset.eq_of_subset_of_card_le h (by rw [hc]; exact Finset.card_le_three)).symm
    · refine ⟨![b, c, d], ?_, hbcd⟩
      rw [image_vecThree]
      exact (Finset.eq_of_subset_of_card_le h (by rw [hc]; exact Finset.card_le_three)).symm⟩
  obtain ⟨D, hD⟩ := exists_flipClosure (K := K.toPreAbstractSimplicialComplex)
    (K' := K'.toPreAbstractSimplicialComplex) hP (isTriangleOrder_of_isSmoothlyOrientable hsmooth)
    T.closure hne habc hbad hadc hbcd hcd hK' K.singleton_mem hedge fun x y z hxyz hab =>
      (hkept ![x, y, z] (by rwa [image_vecThree]) (by rwa [image_vecThree])).symm
  let T' : SurfaceTriangulation reversed S p :=
    { triangulation := T₁
      smooth := hsmooth
      marked := T.marked
      simplex_marked := fun i => by
        rw [← T.simplex_marked i]
        have h0 : ∀ z ∈ closedFace ({T.marked i} : Finset _), z c = 0 ∨ z d = 0 :=
          hkeptzero _ (T.triangulation.singleton_mem _)
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z.1, closedFace_subset_realization K (T.triangulation.singleton_mem _) hz⟩, hz,
            (hsame _ _ z.2 (h0 _ hz)).symm⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z.1, closedFace_subset_realization K' (K'.singleton_mem _) hz⟩, hz,
            hsame _ z.2 _ (h0 _ hz)⟩
      closure := D }
  refine ⟨T', id, ⟨strictMono_id, surjective_id, hne, habcf, habdf, hcd, fun s => ?_,
    fun t _ ht hab => ?_, fun i => (hD i).symm⟩, fun x hx hy hnot => ?_⟩
  · rw [Finset.image_id]
    exact hK' s
  · exact hkept t ht hab
  · simp only [stdSimplex.map_id_apply] at hy ⊢
    refine hsame _ hy hx ?_
    rw [Finset.image_id] at hnot
    by_contra! h
    exact hnot (Finset.insert_subset (mem_carrier.2 h.1)
      (Finset.singleton_subset_iff.2 (mem_carrier.2 h.2)))

/-- **The surface after a flip.**  In a triangulated extended surface with a planar model let
`abc` and `abd` be triangles and `cd` be no edge.  Then the surface with this diagonal flipped
exists on the same space, with the same points wherever `c` and `d` do not both have weight. -/
theorem exists_flipSurface [PreconnectedSpace S.carrier]
    (T : SurfaceTriangulation reversed S p) {f : S.carrier → ℂ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Injective f)
    (hfd : ∀ x, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f x))
    {a b c d : Fin T.triangulation.numVertices}
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (habc : {a, b, c} ∈ T.triangulation.faces) (habd : {a, b, d} ∈ T.triangulation.faces)
    (hcd : {c, d} ∉ T.triangulation.faces) :
    ∃ (T' : SurfaceTriangulation reversed S p)
      (φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices),
      IsFlip T.closure T'.closure a b c d φ ∧
      ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
        (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈
          T'.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map φ x : Fin T.triangulation.numVertices → ℝ) ∈
          T.triangulation.complex.stdRealization),
        ¬{c, d} ⊆ (carrier x).image φ →
          T'.triangulation.toHomeomorph ⟨_, hx⟩ = T.triangulation.toHomeomorph ⟨_, hy⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have hP := isTriangleOrder_of_isSmoothlyOrientable T.smooth
  have hK := isCoherent_of_discClosure hP T.closure
  rcases hP.positive a b c h1 h2 h4 habc with hc | hc
  · rcases hP.positive a b d h1 h3 h5 habd with hd | hd
    · exact absurd (hK.unique _ _ _ _ hc hd) h6
    · exact exists_flipSurface_of_positive T hf hfi hfd ⟨h1, h2, h3, h4, h5, h6⟩ hcd hc
        (hP.rotate _ _ _ (hP.rotate _ _ _ hd))
  · have hc' := hP.rotate _ _ _ (hP.rotate _ _ _ hc)
    rcases hP.positive a b d h1 h3 h5 habd with hd | hd
    · obtain ⟨T', φ, hflip, hpoint⟩ := exists_flipSurface_of_positive T hf hfi hfd
        ⟨h1.symm, h4, h5, h2, h3, h6⟩ hcd hc' hd
      exact ⟨T', φ, ⟨hflip.strictMono, hflip.surjective, ⟨h1, h2, h3, h4, h5, h6⟩, habc, habd,
        hflip.edge_notMem,
        fun s => (hflip.faces_iff s).trans (by rw [Finset.pair_comm b a]; tauto),
        fun t h h' h'' => hflip.positive_iff t h h' (by rwa [Finset.pair_comm b a]),
        hflip.disc_sides⟩, hpoint⟩
    · exact absurd (hK.unique _ _ _ _ hc' (hP.rotate _ _ _ (hP.rotate _ _ _ hd))) h6

end ShortProofs.TuraevViroExtended
