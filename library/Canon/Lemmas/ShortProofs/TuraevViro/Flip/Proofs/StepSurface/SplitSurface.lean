/-
The surface with a vertex put into a triangle.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Relative
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.MergeClosure
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.SplitOrientation
import Canon.TuraevViro.Extended.TriangulatedBordism
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PlanarModel

/-!
# The surface after a split

A triangulated extended surface with a planar model has, for every triangle `abc` and every place
`k` in the order of its vertices, a triangulated extended surface on the same space with a new
vertex at that place and three triangles instead of `abc`, of which it is the merge, with the same
points wherever `a`, `b`, `c` do not all have weight.

## Main results

* `exists_splitHomeomorph`: the complex on the same space.
* `exists_splitSurface`: the surface after the split.
-/

open Set Function Manifold BordismB AbstractSimplicialComplex TriangulationB TuraevViro
  TuraevViro.Surfaces
open scoped Topology Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N : ClosedOrientedManifold 1} {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier}

/-- The complex with the vertex `x` put into the triangle `abc` and its realisation. -/
theorem exists_splitHomeomorph {n m : ℕ} {φ : Fin n → Fin m} {x : Fin m} (hφ : Injective φ)
    (hrange : ∀ i, i ∈ range φ ↔ i ≠ x) (K : AbstractSimplicialComplex (Fin n)) {a b c : Fin n}
    (hne : a ≠ b ∧ a ≠ c ∧ b ≠ c) (habc : {a, b, c} ∈ K.faces)
    (hcard : ∀ s ∈ K.faces, s.card ≤ 3) :
    ∃ (K' : AbstractSimplicialComplex (Fin m)) (Ψ : K.stdRealization ≃ₜ K'.stdRealization),
      (∀ s, s ∈ K'.faces ↔ (∃ t ∈ K.faces, ¬{a, b, c} ⊆ t ∧ t.image φ = s) ∨
        s.Nonempty ∧ (s ⊆ {x, φ b, φ c} ∨ s ⊆ {φ a, x, φ c} ∨ s ⊆ {φ a, φ b, x})) ∧
      (∀ y, (Ψ y : Fin m → ℝ) =
        coneShift (φ a) (φ b) (φ c) x (FunOnFinite.linearMap ℝ ℝ φ y)) ∧
      (∀ s, s ∈ K.faces ↔ s.image φ ∈ K'.faces ∨ s.image φ = {φ a, φ b, φ c}) ∧
      {φ a, φ b, φ c} ∉ K'.faces ∧ ∀ s ∈ K'.faces, x ∈ s → s ⊆ {φ a, φ b, φ c, x} := by
  classical
  obtain ⟨hab, hac, hbc⟩ := hne
  have hφx : ∀ i, φ i ≠ x := fun i => (hrange _).1 ⟨i, rfl⟩
  have hne : φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ x ∧ φ b ≠ φ c ∧ φ b ≠ x ∧ φ c ≠ x :=
    ⟨hφ.ne hab, hφ.ne hac, hφx a, hφ.ne hbc, hφx b, hφx c⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hne
  let K' : AbstractSimplicialComplex (Fin m) :=
    { faces := {s | (∃ t ∈ K.faces, ¬{a, b, c} ⊆ t ∧ t.image φ = s) ∨
        s.Nonempty ∧ (s ⊆ {x, φ b, φ c} ∨ s ⊆ {φ a, x, φ c} ∨ s ⊆ {φ a, φ b, x})}
      isRelLowerSet_faces := fun s hs => by
        rcases hs with ⟨t, ht, hnot, rfl⟩ | ⟨hne', h⟩
        · refine ⟨(K.isRelLowerSet_faces ht).1.image φ, fun u hu hune => ?_⟩
          obtain ⟨u', hu', rfl⟩ := Finset.subset_image_iff.1 hu
          exact Or.inl ⟨u', (K.isRelLowerSet_faces ht).2 hu' (Finset.image_nonempty.1 hune),
            fun h => hnot (h.trans hu'), rfl⟩
        · exact ⟨hne', fun u hu hune =>
            Or.inr ⟨hune, h.imp hu.trans (Or.imp hu.trans hu.trans)⟩⟩
      singleton_mem := fun i => by
        by_cases hi : i = x
        · exact Or.inr ⟨Finset.singleton_nonempty i, Or.inl (by simp [hi])⟩
        · obtain ⟨l, rfl⟩ := (hrange i).2 hi
          refine Or.inl ⟨{l}, K.singleton_mem l, fun h => hab ?_, Finset.image_singleton φ l⟩
          have ha := h (show a ∈ ({a, b, c} : Finset _) by simp)
          have hb := h (show b ∈ ({a, b, c} : Finset _) by simp)
          rw [Finset.mem_singleton] at ha hb
          rw [ha, hb] }
  have himage : ({a, b, c} : Finset (Fin n)).image φ =
      {φ a, φ b, φ c} := by simp
  have htri : ({x, φ b, φ c} : Finset _) ∈ K'.faces ∧ ({φ a, x, φ c} : Finset _) ∈ K'.faces ∧
      ({φ a, φ b, x} : Finset _) ∈ K'.faces :=
    ⟨Or.inr ⟨Finset.insert_nonempty _ _, Or.inl subset_rfl⟩,
      Or.inr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inl subset_rfl)⟩,
      Or.inr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr subset_rfl)⟩⟩
  have hnot : ({φ a, φ b, φ c} : Finset _) ∉ K'.faces := by
    rintro (⟨t, -, hsub, he⟩ | ⟨-, h | h | h⟩)
    · exact hsub (Finset.image_injective hφ (he.trans himage.symm)).ge
    · simpa [h1, h2, h3] using h (show φ a ∈ ({φ a, φ b, φ c} : Finset _) by simp)
    · simpa [h1.symm, h4, h5] using h (show φ b ∈ ({φ a, φ b, φ c} : Finset _) by simp)
    · simpa [h2.symm, h4.symm, h6] using h (show φ c ∈ ({φ a, φ b, φ c} : Finset _) by simp)
  have hstar : ∀ s ∈ K'.faces, x ∈ s → s ⊆ {φ a, φ b, φ c, x} := by
    rintro s (⟨t, -, -, rfl⟩ | ⟨-, h⟩) hx
    · obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hx
      exact absurd hl (hφx l)
    · intro i hi
      rcases h with h | h | h <;> (have := h hi; simp at this ⊢; tauto)
  obtain ⟨L, Ψ, hL, hΨ⟩ := exists_mergeHomeomorph hne K' hφ hrange htri hnot hstar
  have hLK : L = K := by
    refine AbstractSimplicialComplex.ext (Set.ext fun s => (hL s).trans ⟨?_, fun hs => ?_⟩)
    · rintro ((⟨t, ht, -, he⟩ | ⟨hne', h⟩) | h)
      · exact Finset.image_injective hφ he ▸ ht
      · refine (K.isRelLowerSet_faces habc).2 (fun i hi => ?_) (Finset.image_nonempty.1 hne')
        have hi' := Finset.mem_image_of_mem φ hi
        rcases h with h | h | h <;>
          (have := h hi'; simp [hφx i, hφ.eq_iff] at this ⊢; tauto)
      · exact (Finset.image_injective hφ (h.trans himage.symm)).symm ▸ habc
    · by_cases h : ({a, b, c} : Finset _) ⊆ s
      · exact Or.inr (by rw [← Finset.eq_of_subset_of_card_le h (by
          rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
          exact hcard s hs), himage])
      · exact Or.inl (Or.inl ⟨s, hs, h, rfl⟩)
  subst hLK
  exact ⟨K', Ψ, fun _ => Iff.rfl, hΨ, hL, hnot, hstar⟩

/-- The split of a triangle positive as listed. -/
theorem exists_splitSurface_of_positive [PreconnectedSpace S.carrier]
    (T : SurfaceTriangulation reversed S p) {f : S.carrier → ℂ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Injective f)
    (hfd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    {a b c : Fin T.triangulation.numVertices} (k : Fin (T.triangulation.numVertices + 1))
    (habc : T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) ![a, b, c]) :
    ∃ (T' : SurfaceTriangulation reversed S p)
      (φ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices)
      (x : Fin T'.triangulation.numVertices),
      IsBistellar T'.triangulation.complex.toPreAbstractSimplicialComplex
        T.triangulation.complex.toPreAbstractSimplicialComplex {φ a, φ b, φ c} {x} φ ∧
      (∀ i, i ∈ range φ ↔ i ≠ x) ∧
      (∀ i, x < φ i ↔ (k : ℕ) ≤ i) ∧
      (∀ s, s ∈ T'.triangulation.faces ↔
        (∃ t ∈ T.triangulation.faces, ¬{a, b, c} ⊆ t ∧ t.image φ = s) ∨
          s.Nonempty ∧ (s ⊆ {x, φ b, φ c} ∨ s ⊆ {φ a, x, φ c} ∨ s ⊆ {φ a, φ b, x})) ∧
      (∀ t : Fin 3 → Fin T.triangulation.numVertices,
        Finset.univ.image (φ ∘ t) ∈ T'.triangulation.faces →
          (T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) t ↔
            T'.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) (φ ∘ t))) ∧
      (∀ j, (StringNet.walk T.closure.toMap (T.closure.base.1 (Sum.inr j))).map
          (fun y => (φ y.1.1, φ y.1.2)) =
        (StringNet.walk T'.closure.toMap (T'.closure.base.1 (Sum.inr j))).map
          fun y => (y.1.1, y.1.2)) ∧
      ∀ (y : stdSimplex ℝ (Fin T.triangulation.numVertices))
        (hy' : (y : Fin T.triangulation.numVertices → ℝ) ∈
          T.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map φ y : Fin T'.triangulation.numVertices → ℝ) ∈
          T'.triangulation.complex.stdRealization),
        ¬{φ a, φ b, φ c} ⊆ (carrier y).image φ →
          T.triangulation.toHomeomorph ⟨_, hy'⟩ = T'.triangulation.toHomeomorph ⟨_, hy⟩ := by
  classical
  set o := orientBy reversed S.orientation
  obtain ⟨J, j, hj, hpres, hJ⟩ := exists_positive_model o hf hfd
  have hji : Injective j := fun u v e => hfi (by rw [← hJ u, ← hJ v, e])
  have hP := isTriangleOrder_of_isSmoothlyOrientable T.smooth
  have hcoh := isCoherent_of_discClosure hP T.closure
  let K := T.triangulation.complex
  obtain ⟨hab, hac, hbc, habcK⟩ := hP.triangle _ _ _ habc
  let x : Fin (T.triangulation.numVertices + 1) := k
  let φ : Fin T.triangulation.numVertices → Fin (T.triangulation.numVertices + 1) := x.succAbove
  have hφ : StrictMono φ := Fin.strictMono_succAbove x
  have hrange : ∀ i, i ∈ range φ ↔ i ≠ x := fun i => by
    rw [show range φ = _ from Fin.range_succAbove x]; simp
  have hφx : ∀ i, φ i ≠ x := fun i => (hrange _).1 ⟨i, rfl⟩
  have hne : φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ x ∧ φ b ≠ φ c ∧ φ b ≠ x ∧ φ c ≠ x :=
    ⟨hφ.injective.ne hab, hφ.injective.ne hac, hφx a, hφ.injective.ne hbc, hφx b, hφx c⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hne
  obtain ⟨K', Ψ, hK', hΨ, hL, hnot, hstar⟩ := exists_splitHomeomorph hφ.injective hrange
    T.triangulation.complex ⟨hab, hac, hbc⟩ habcK hcoh.card_le_three
  have himage : ({a, b, c} : Finset (Fin T.triangulation.numVertices)).image φ =
      {φ a, φ b, φ c} := by simp
  have htri : ({x, φ b, φ c} : Finset _) ∈ K'.faces ∧ ({φ a, x, φ c} : Finset _) ∈ K'.faces ∧
      ({φ a, φ b, x} : Finset _) ∈ K'.faces :=
    ⟨(hK' _).2 (Or.inr ⟨Finset.insert_nonempty _ _, Or.inl subset_rfl⟩),
      (hK' _).2 (Or.inr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inl subset_rfl)⟩),
      (hK' _).2 (Or.inr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr subset_rfl)⟩)⟩
  let h₀ : K'.stdRealization ≃ₜ S.carrier := Ψ.symm.trans T.triangulation.toHomeomorph
  have hcard : ∀ s ∈ K'.faces, s.card ≤ 3 := by
    intro s hs
    rcases (hK' s).1 hs with ⟨t, ht, -, rfl⟩ | ⟨-, h | h | h⟩
    · exact Finset.card_image_le.trans (hcoh.card_le_three t ht)
    all_goals exact (Finset.card_le_card h).trans Finset.card_le_three
  -- the three triangles made regular
  obtain ⟨e, hkeep, hrest', hreg⟩ := exists_regular_part (ι := f) hf.continuous hfi
    (TriangulationB.ofHomeomorph K' h₀) hcard
    (A := {{x, φ b, φ c}, {φ a, x, φ c}, {φ a, φ b, x}}) (fun s hs => by
      rcases hs with rfl | rfl | rfl
      exacts [Finset.card_eq_three.2 ⟨_, _, _, h5.symm, h6.symm, h4, rfl⟩,
        Finset.card_eq_three.2 ⟨_, _, _, h3, h2, h6.symm, rfl⟩,
        Finset.card_eq_three.2 ⟨_, _, _, h1, h3, h5, rfl⟩])
  have hrest : ∀ y : K'.stdRealization, (y : _ → ℝ) x = 0 → e y = y := fun y hy =>
    hrest' y fun s hs => ⟨x, by rcases hs with rfl | rfl | rfl <;> simp, hy⟩
  let T₁ : TriangulationB S.carrier := TriangulationB.ofHomeomorph K' (e.trans h₀)
  -- away from the new triangles the points are the old ones
  have hsame : ∀ (y : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hy' : (y : _ → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map φ y : _ → ℝ) ∈ K'.stdRealization),
      ((y : _ → ℝ) a = 0 ∨ (y : _ → ℝ) b = 0 ∨ (y : _ → ℝ) c = 0) →
      T.triangulation.toHomeomorph ⟨_, hy'⟩ = T₁.toHomeomorph ⟨_, hy⟩ := fun y hy' hy h0 => by
    show _ = T.triangulation.toHomeomorph (Ψ.symm (e ⟨_, hy⟩))
    rw [hrest ⟨_, hy⟩ (linearMap_apply_notMem _ fun h => (hrange x).1 h rfl)]
    refine congrArg _ ((Homeomorph.eq_symm_apply Ψ).2 (Subtype.ext ?_))
    rw [hΨ]
    refine coneShift_eq_self (realization_subset_stdSimplex K' hy).1 ?_
    rwa [linearMap_apply_injective hφ.injective, linearMap_apply_injective hφ.injective,
      linearMap_apply_injective hφ.injective]
  -- in a kept simplex one of the three weights is zero
  have hzero : ∀ {s : Finset (Fin T.triangulation.numVertices)}
      {z : Fin T.triangulation.numVertices → ℝ},
      z ∈ closedFace s → s.image φ ∈ K'.faces → z a = 0 ∨ z b = 0 ∨ z c = 0 := by
    intro s z hz hs
    by_contra! h
    refine hnot ((K'.isRelLowerSet_faces hs).2 ?_ (Finset.insert_nonempty _ _))
    rw [← himage]
    refine Finset.image_subset_image fun i hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [by_contra fun hn => h.1 (hz.2 _ hn), by_contra fun hn => h.2.1 (hz.2 _ hn),
      by_contra fun hn => h.2.2 (hz.2 _ hn)]
  have hkept : ∀ t : Fin 3 → Fin T.triangulation.numVertices,
      Finset.univ.image (φ ∘ t) ∈ K'.faces →
      (T.triangulation.IsPositiveOrdering o t ↔ T₁.IsPositiveOrdering o (φ ∘ t)) := fun t ht => by
    have ht' : Finset.univ.image t ∈ T.triangulation.complex.faces :=
      (hL _).2 (Or.inl (by rwa [Finset.image_image]))
    have hpt : ∀ u : openSimplex 2,
        T.triangulation.toHomeomorph ⟨_, K.map_mem_realization t ht'
          (fun k => Finset.mem_image_of_mem t (Finset.mem_univ k)) (barycentric u)⟩ =
        T₁.toHomeomorph ⟨_, K'.map_mem_realization (φ ∘ t) ht
          (fun k => Finset.mem_image_of_mem (φ ∘ t) (Finset.mem_univ k)) (barycentric u)⟩ :=
      fun u => by
      have hm : stdSimplex.map φ (stdSimplex.map t (barycentric u)) =
          stdSimplex.map (φ ∘ t) (barycentric u) := stdSimplex.map_comp_apply t φ _
      refine (hsame _ _ (hm ▸ K'.map_mem_realization (φ ∘ t) ht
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
  -- the new triangles are positive
  have hnew : ∀ {p q r : Fin T.triangulation.numVertices},
      T.triangulation.IsPositiveOrdering o ![p, q, r] →
      φ p ≠ φ q ∧ φ p ≠ φ r ∧ φ p ≠ x ∧ φ q ≠ φ r ∧ φ q ≠ x ∧ φ r ≠ x →
      coneShift (φ p) (φ q) (φ r) x = coneShift (φ a) (φ b) (φ c) x →
      ({φ p, φ q, φ r, x} : Finset _) = {φ a, φ b, φ c, x} →
      ({φ p, φ q, x} : Finset _) ∈ K'.faces →
      ({φ p, φ q, x} : Finset _) ∈
        ({{x, φ b, φ c}, {φ a, x, φ c}, {φ a, φ b, x}} : Set (Finset _)) →
      T₁.IsPositiveOrdering o ![φ p, φ q, x] := fun {p q r} hpqr hne' hcs hset hpK hpA => by
    obtain ⟨G, hG, hGd⟩ := hreg ![φ p, φ q, x] (injective_vecThree hne'.1 hne'.2.2.1 hne'.2.2.2.2.1)
      (by rw [image_vecThree]; exact hpK) (by rw [image_vecThree]; exact hpA)
    refine isPositiveOrdering_split (K := K') (K' := T.triangulation.complex) (φ := φ) (a := φ p)
      (b := φ q) (c := φ r) (x := x) hj hji hpres T.triangulation.toHomeomorph Ψ
      (fun y => by rw [hΨ, hcs]) e (fun s hs => hcoh.card_le_three s hs) hkeep hrest
      (fun s hs hx => hset ▸ hstar s hs hx) hpK hφ.injective hrange hne'
      (v := ![p, q, r]) ⟨rfl, rfl, rfl⟩ hpqr (G := fun t => J.symm (G t))
      (fun t y hy => ?_) fun t ht => ?_
    · show J.symm (G t) = j (h₀ (e y))
      rw [hG t y hy, ← hJ, J.symm_apply_apply]
    · obtain ⟨L, hL', hLb⟩ := hGd t ht
      exact ⟨(J.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp L, J.symm.hasFDerivAt.comp t hL',
        (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2
          (J.symm.bijective.comp hLb :))).ne_zero⟩
  have habx := hnew habc hne rfl rfl htri.2.2 (Or.inr (Or.inr rfl))
  have e1 : ({φ b, φ c, x} : Finset _) = {x, φ b, φ c} := by
    rw [Finset.pair_comm (φ c) x, Finset.insert_comm (φ b) x]
  have e2 : ({φ c, φ a, x} : Finset _) = {φ a, x, φ c} := by
    rw [Finset.insert_comm (φ c) (φ a), Finset.pair_comm (φ c) x]
  have hbcx := hnew (hP.rotate _ _ _ habc) ⟨h4, h1.symm, h5, h2.symm, h6, h3⟩
    (coneShift_rotate _ _ _ _)
    (by rw [Finset.insert_comm (φ c) (φ a), Finset.insert_comm (φ b) (φ a)])
    (e1 ▸ htri.1) (Or.inl e1)
  have hcax := hnew (hP.rotate _ _ _ (hP.rotate _ _ _ habc)) ⟨h2.symm, h4.symm, h6, h1, h3, h5⟩
    (by rw [coneShift_rotate, coneShift_rotate])
    (by rw [Finset.insert_comm (φ c) (φ a), Finset.insert_comm (φ c) (φ b)])
    (e2 ▸ htri.2.1) (Or.inr (Or.inl e2))
  have hsmooth : T₁.IsSmoothlyOrientable o id 2 := fun s hs => ⟨hcard s hs, fun hc => by
    rcases (hK' s).1 hs with ⟨t, ht, hsub, rfl⟩ | ⟨-, h⟩
    · obtain ⟨v, hv, hvp⟩ := (T.smooth _ ht).2
        (by rw [← hc, Finset.card_image_of_injective _ hφ.injective])
      refine ⟨φ ∘ v, by rw [← hv, Finset.image_image], (hkept v ?_).1 hvp⟩
      exact (hK' _).2 (Or.inl ⟨t, ht, hsub, by rw [← hv, Finset.image_image]⟩)
    · have heq : ∀ {p q r : Fin (T.triangulation.numVertices + 1)}, s ⊆ {p, q, r} →
          ({p, q, r} : Finset _) = s := fun hh =>
        (Finset.eq_of_subset_of_card_le hh (by rw [hc]; exact Finset.card_le_three)).symm
      rcases h with h | h | h
      · exact ⟨_, by rw [← heq h, image_vecThree, e1], hbcx⟩
      · exact ⟨_, by rw [← heq h, image_vecThree, e2], hcax⟩
      · exact ⟨_, by rw [← heq h, image_vecThree], habx⟩⟩
  obtain ⟨D, hD⟩ := exists_splitClosure (K := K'.toPreAbstractSimplicialComplex)
    (K' := T.triangulation.complex.toPreAbstractSimplicialComplex) (v := fun i => φ (T.marked i))
    (v' := T.marked) (φ := φ) (isTriangleOrder_of_isSmoothlyOrientable hsmooth) hP T.closure hne hφ
    hrange rfl rfl rfl habx hbcx hcax habc hnot hstar hL K'.singleton_mem (fun _ => rfl)
    fun u v w huvw => by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← comp_vecThree]
      exact (hkept ![u, v, w] (by rwa [comp_vecThree, image_vecThree])).symm
  let T' : SurfaceTriangulation reversed S p :=
    { triangulation := T₁
      smooth := hsmooth
      marked := fun i => φ (T.marked i)
      simplex_marked := fun i => by
        rw [← T.simplex_marked i]
        let y : stdSimplex ℝ (Fin T.triangulation.numVertices) :=
          ⟨Pi.single (T.marked i) 1, single_mem_stdSimplex ℝ _⟩
        have hy₀ : (y : _ → ℝ) ∈ closedFace {T.marked i} :=
          ⟨y.2, fun l hl => Pi.single_eq_of_ne (fun e => hl (Finset.mem_singleton.2 e)) 1⟩
        have hmap : (stdSimplex.map φ y : _ → ℝ) ∈ closedFace {φ (T.marked i)} := by
          refine ⟨(stdSimplex.map φ y).2, fun l hl => ?_⟩
          rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
          refine Finset.sum_eq_zero fun q hq => hy₀.2 q fun hq' => hl ?_
          rw [← (Finset.mem_filter.1 hq).2, Finset.mem_singleton.1 hq']
          exact Finset.mem_singleton_self _
        have huniq : ∀ {m : ℕ} {l : Fin m} {u u' : Fin m → ℝ},
            u ∈ closedFace {l} → u' ∈ closedFace {l} → u = u' := fun {m l u u'} hu hu' => by
          have hone : ∀ {v : Fin m → ℝ}, v ∈ closedFace {l} → v l = 1 := fun {v} hv =>
            (Finset.sum_eq_single l (fun i _ hil => hv.2 i (by simpa using hil)) (by simp)).symm.trans
              hv.1.2
          funext i
          by_cases hi : i = l
          · rw [hi, hone hu, hone hu']
          · rw [hu.2 i (by simpa using hi), hu'.2 i (by simpa using hi)]
        have key := hsame y
          (closedFace_subset_realization K (K.singleton_mem _) hy₀)
          (closedFace_subset_realization K' (K'.singleton_mem _) hmap)
          (hzero hy₀ (by rw [Finset.image_singleton]; exact K'.singleton_mem _))
        ext q
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨⟨_, closedFace_subset_realization K (K.singleton_mem _) hy₀⟩, hy₀,
            key.trans (congrArg _ (Subtype.ext ?_))⟩
          exact huniq hmap hz
        · rintro ⟨z, hz, rfl⟩
          refine ⟨⟨_, closedFace_subset_realization K' (K'.singleton_mem _) hmap⟩, hmap,
            key.symm.trans (congrArg _ (Subtype.ext ?_))⟩
          exact huniq hy₀ hz
      closure := D }
  refine ⟨T', φ, x, isBistellar_merge hφ hrange hne htri hnot hstar hL, hrange,
    fun i => Fin.lt_succAbove_iff_le_castSucc _ _, hK', hkept, hD,
    fun y hy' hy hnot' => hsame y hy' hy ?_⟩
  by_contra! h
  refine hnot' fun i hi => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  exacts [Finset.mem_image_of_mem φ (mem_carrier.2 h.1),
    Finset.mem_image_of_mem φ (mem_carrier.2 h.2.1),
    Finset.mem_image_of_mem φ (mem_carrier.2 h.2.2)]

/-- **The surface after a split.**  In a triangulated extended surface with a planar model let
`abc` be a triangle.  Then the surface with a new vertex in it, at the place `k` in the order of
the vertices, exists on the same space, with the same points wherever `a`, `b` and `c` do not
all have weight; the old surface is its merge. -/
theorem exists_splitSurface [PreconnectedSpace S.carrier]
    (T : SurfaceTriangulation reversed S p) {f : S.carrier → ℂ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Injective f)
    (hfd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    {a b c : Fin T.triangulation.numVertices} (hne : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (habc : {a, b, c} ∈ T.triangulation.faces) (k : Fin (T.triangulation.numVertices + 1)) :
    ∃ (T' : SurfaceTriangulation reversed S p)
      (φ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices)
      (x : Fin T'.triangulation.numVertices),
      IsBistellar T'.triangulation.complex.toPreAbstractSimplicialComplex
        T.triangulation.complex.toPreAbstractSimplicialComplex {φ a, φ b, φ c} {x} φ ∧
      (∀ i, i ∈ range φ ↔ i ≠ x) ∧
      (∀ i, x < φ i ↔ (k : ℕ) ≤ i) ∧
      (∀ s, s ∈ T'.triangulation.faces ↔
        (∃ t ∈ T.triangulation.faces, ¬{a, b, c} ⊆ t ∧ t.image φ = s) ∨
          s.Nonempty ∧ (s ⊆ {x, φ b, φ c} ∨ s ⊆ {φ a, x, φ c} ∨ s ⊆ {φ a, φ b, x})) ∧
      (∀ t : Fin 3 → Fin T.triangulation.numVertices,
        Finset.univ.image (φ ∘ t) ∈ T'.triangulation.faces →
          (T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) t ↔
            T'.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) (φ ∘ t))) ∧
      (∀ j, (StringNet.walk T.closure.toMap (T.closure.base.1 (Sum.inr j))).map
          (fun y => (φ y.1.1, φ y.1.2)) =
        (StringNet.walk T'.closure.toMap (T'.closure.base.1 (Sum.inr j))).map
          fun y => (y.1.1, y.1.2)) ∧
      ∀ (y : stdSimplex ℝ (Fin T.triangulation.numVertices))
        (hy' : (y : Fin T.triangulation.numVertices → ℝ) ∈
          T.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map φ y : Fin T'.triangulation.numVertices → ℝ) ∈
          T'.triangulation.complex.stdRealization),
        ¬{φ a, φ b, φ c} ⊆ (carrier y).image φ →
          T.triangulation.toHomeomorph ⟨_, hy'⟩ = T'.triangulation.toHomeomorph ⟨_, hy⟩ := by
  obtain ⟨h1, h2, h4⟩ := hne
  have hP := isTriangleOrder_of_isSmoothlyOrientable T.smooth
  rcases hP.positive a b c h1 h2 h4 habc with h | h
  · exact exists_splitSurface_of_positive T hf hfi hfd k h
  · obtain ⟨T', φ, x, hb, hrange, hk, hfaces, hkept, hdisc, hpoint⟩ :=
      exists_splitSurface_of_positive T hf hfi hfd k (hP.rotate _ _ _ (hP.rotate _ _ _ h))
    rw [Finset.insert_comm (φ b) (φ a)] at hb hpoint
    refine ⟨T', φ, x, hb, hrange, hk, fun s => (hfaces s).trans ?_, hkept, hdisc, hpoint⟩
    rw [Finset.insert_comm b a, Finset.insert_comm (φ b) x, Finset.insert_comm (φ b) (φ a),
      Finset.insert_comm x (φ a)]
    exact or_congr Iff.rfl (and_congr Iff.rfl or_left_comm)

end ShortProofs.TuraevViroExtended
