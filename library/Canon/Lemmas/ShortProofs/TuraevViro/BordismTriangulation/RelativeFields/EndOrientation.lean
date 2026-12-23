/-
The orientations of the tetrahedra at the two ends of a collapsed cobordism.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.EndFace
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.PositivePermutation

/-!
# Orientations at the ends

Let a triangulation of a collapsed cobordism restrict to given triangulations of its two surfaces.
A tetrahedron over an increasingly numbered triangle of the source, the vertex off the surface
last, is positive exactly when the triangle is; over a triangle of the target, exactly when the
triangle is not.  These are the two orientation conditions of a relative complex.

## Main results

* `TriangulationB.IsSmoothlyOrientable.isPositiveOrderingOver_or_neg`
* `ShortProofs.TuraevViroExtended.source_orientation`
* `ShortProofs.TuraevViroExtended.target_orientation`
-/

open Set Function TriangulationB
open scoped Manifold ContDiff

noncomputable section

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {π : M → X}
  {o : Manifold.Orientation I M} {d : ℕ}

/-- In a smoothly orientable triangulation every numbering of a top simplex is positive for one
of the two orientations. -/
theorem IsSmoothlyOrientable.isPositiveOrderingOver_or_neg [NeZero d]
    (h : T.IsSmoothlyOrientable o π d) {v : Fin (d + 1) → Fin T.numVertices} (hv : Injective v)
    (hs : Finset.univ.image v ∈ T.faces) :
    T.IsPositiveOrderingOver o π v ∨ T.IsPositiveOrderingOver (-o) π v := by
  classical
  obtain ⟨w, hw, hpos⟩ := (h _ hs).2 (by simp [Finset.card_image_of_injective _ hv])
  have hmem : ∀ i, ∃ j, w j = v i := fun i => by
    have hi : v i ∈ Finset.univ.image w := hw ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hi
    exact ⟨j, hj⟩
  choose f hf using hmem
  have hfi : Injective f := fun i j e => hv (by rw [← hf i, ← hf j, e])
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective f hfi.bijective_of_finite
  rw [show v = w ∘ σ from funext fun i => (hf i).symm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · exact Or.inl ((hpos.comp_perm σ).1 hσ)
  · exact Or.inr ((hpos.comp_perm σ).2 hσ)

end TriangulationB

namespace ShortProofs.TuraevViroExtended

open BordismB TuraevViro

variable {M N M' N' : ClosedOrientedManifold 1} {S S' : BordismB M N} {S₀ : BordismB M' N'}
  (W : BordismB.TwoBordism S S')

/-- Over inner points of the source its collar misses the collapsed side. -/
theorem sourceCollar_notMem_outSide :
    ∀ p ∈ collarInterior S, W.sourceCollar p ∉ outSide W := by
  rintro ⟨s, q⟩ hq ⟨⟨u, y⟩, hu⟩
  have hb : W.sourceCollar (s, q) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary W.carrier := by
    rw [W.boundary_eq]
    exact Or.inr (Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, hu⟩)
  rw [← mem_preimage, W.isLocalDiffeomorph_sourceCollar.preimage_boundary (by simp),
    Manifold.mem_boundary_halfLine_prod_iff] at hb
  obtain rfl := (halfLine_coord_eq_zero_iff s).1 (hb.resolve_right hq)
  obtain ⟨rfl, -⟩ := exists_of_sourceCollar_eq_sidePoint W hu.symm
  refine hq ?_
  show S.outCollar (Manifold.halfLineMk 0, y) ∈ (𝓡∂ (1 + 1)).boundary S.carrier
  rw [S.boundary_eq]
  exact Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩

/-- Over inner points of the target its collar misses the collapsed side. -/
theorem targetCollar_notMem_outSide :
    ∀ p ∈ collarInterior S', W.targetCollar p ∉ outSide W := by
  rintro ⟨s, q⟩ hq ⟨⟨u, y⟩, hu⟩
  have hb : W.targetCollar (s, q) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary W.carrier := by
    rw [W.boundary_eq]
    exact Or.inr (Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, hu⟩)
  rw [← mem_preimage, W.isLocalDiffeomorph_targetCollar.preimage_boundary (by simp),
    Manifold.mem_boundary_halfLine_prod_iff] at hb
  obtain rfl := (halfLine_coord_eq_zero_iff s).1 (hb.resolve_right hq)
  obtain ⟨rfl, -⟩ := exists_of_targetCollar_eq_sidePoint W hu.symm
  refine hq ?_
  show S'.outCollar (Manifold.halfLineMk 0, y) ∈ (𝓡∂ (1 + 1)).boundary S'.carrier
  rw [S'.boundary_eq]
  exact Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩

/-- An increasing triple and a further vertex are four distinct vertices. -/
theorem injective_vecCons {n m : ℕ} {f : Fin n → Fin m} (hf : StrictMono f) {t : Fin 3 → Fin n}
    (ht : StrictMono t) {w : Fin m} (hw : w ∉ range (f ∘ t)) :
    Injective ![f (t 0), f (t 1), f (t 2), w] := by
  have h : ![f (t 0), f (t 1), f (t 2), w] = Fin.snoc (f ∘ t) w := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact Fin.snoc_injective_of_injective (hf.injective.comp ht.injective) hw

variable {κ : EuclideanHalfSpace 1 × S₀.carrier → W.carrier}

/-- A tetrahedron on a positive triangle of an end is not negative when the collar preserves the
orientations. -/
theorem not_isPositiveOrderingOver_neg_of_triangle
    (hκ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ κ)
    (hκi : Injective κ) (hside : ∀ p ∈ collarInterior S₀, κ p ∉ outSide W)
    {oS : Manifold.Orientation (𝓡∂ (1 + 1)) S₀.carrier}
    {oW : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) W.carrier}
    (hor : (BordismB.halfLine.prod oS).Preserves oW κ)
    {U : TriangulationB W.Collapsed} {T : TriangulationB S₀.carrier}
    {f : Fin T.numVertices → Fin U.numVertices}
    (hf : ∀ (x : stdSimplex ℝ (Fin T.numVertices)) (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
      ∃ hy : (stdSimplex.map f x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization,
        U.toHomeomorph ⟨_, hy⟩ =
          Quot.mk _ (κ (⟨0, le_rfl⟩, T.toHomeomorph ⟨_, hx⟩)))
    {t : Fin 3 → Fin T.numVertices} {w : Fin U.numVertices}
    (ht : T.IsPositiveOrdering oS t) :
    ¬ U.IsPositiveOrderingOver (-oW) (Quot.mk W.SameSegment)
      ![f (t 0), f (t 1), f (t 2), w] := by
  obtain ⟨-, hs, a, haT, ha⟩ := ht
  refine not_isPositiveOrderingOver_neg_of_face W hκ hκi hside hor ha fun x => ?_
  obtain ⟨hy, e⟩ := hf (stdSimplex.map t (barycentric x))
    (T.complex.map_mem_realization t hs (fun j => Finset.mem_image_of_mem t (Finset.mem_univ j)) _)
  have hv : ![f (t 0), f (t 1), f (t 2), w] ∘ Fin.castSucc = f ∘ t := by
    funext i
    fin_cases i <;> rfl
  rw [← haT x, ← zero_eq_halfLineMk] at *
  simp only [hv, ← stdSimplex.map_comp_apply]
  exact ⟨hy, e⟩

/-- A tetrahedron on an end is positive exactly when its triangle is, for orientations which the
collar preserves. -/
theorem isPositiveOrderingOver_iff_of_triangle
    (hκ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ κ)
    (hκi : Injective κ) (hside : ∀ p ∈ collarInterior S₀, κ p ∉ outSide W)
    {oS : Manifold.Orientation (𝓡∂ (1 + 1)) S₀.carrier}
    {oW : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) W.carrier}
    (hor : (BordismB.halfLine.prod oS).Preserves oW κ)
    {U : TriangulationB W.Collapsed} {T : TriangulationB S₀.carrier}
    {f : Fin T.numVertices → Fin U.numVertices}
    (hf : ∀ (x : stdSimplex ℝ (Fin T.numVertices)) (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
      ∃ hy : (stdSimplex.map f x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization,
        U.toHomeomorph ⟨_, hy⟩ =
          Quot.mk _ (κ (⟨0, le_rfl⟩, T.toHomeomorph ⟨_, hx⟩)))
    {t : Fin 3 → Fin T.numVertices} {w : Fin U.numVertices}
    (hT : T.IsPositiveOrdering oS t ∨ T.IsPositiveOrdering (-oS) t)
    (hU : U.IsPositiveOrderingOver oW (Quot.mk W.SameSegment) ![f (t 0), f (t 1), f (t 2), w] ∨
      U.IsPositiveOrderingOver (-oW) (Quot.mk W.SameSegment) ![f (t 0), f (t 1), f (t 2), w]) :
    (U.IsPositiveOrderingOver oW (Quot.mk W.SameSegment) ![f (t 0), f (t 1), f (t 2), w] ↔
        T.IsPositiveOrdering oS t) ∧
      (U.IsPositiveOrderingOver (-oW) (Quot.mk W.SameSegment) ![f (t 0), f (t 1), f (t 2), w] ↔
        ¬ T.IsPositiveOrdering oS t) := by
  have hor' : (BordismB.halfLine.prod (-oS)).Preserves (-oW) κ := by
    rw [Manifold.Orientation.prod_neg]
    exact fun p => (hor p).neg_neg
  have h₁ := not_isPositiveOrderingOver_neg_of_triangle W hκ hκi hside hor hf (t := t) (w := w)
  have h₂ := not_isPositiveOrderingOver_neg_of_triangle W hκ hκi hside hor' hf (t := t) (w := w)
  rw [Manifold.Orientation.neg_neg] at h₂
  tauto

variable {N₀ : ClosedOrientedManifold 1} {S₁ S₂ : BordismB (ClosedOrientedManifold.empty 1) N₀}
  {V : BordismB.TwoBordism S₁ S₂} {reversed : Bool} {ι : Type} {p : ι → N₀.carrier}
  {U : TriangulationB V.Collapsed}
  (hU : U.IsSmoothlyOrientable (orientBy reversed V.orientation) (Quot.mk _) 3)

include hU

/-- **A tetrahedron on the source is positive exactly when its triangle is.** -/
theorem source_orientation (T : SurfaceTriangulation reversed S₁ p)
    {src : Fin T.triangulation.numVertices → Fin U.numVertices} (hsm : StrictMono src)
    (hsrc : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      ∃ hy : (stdSimplex.map src x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization,
        U.toHomeomorph ⟨_, hy⟩ =
          Quot.mk _ (V.sourceCollar (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩)))
    (t : Fin 3 → Fin T.triangulation.numVertices) (w : Fin U.numVertices) (ht : StrictMono t)
    (hK : Finset.univ.image t ∈ T.triangulation.faces) (hw : w ∉ range (src ∘ t))
    (hL : Finset.univ.image ![src (t 0), src (t 1), src (t 2), w] ∈ U.faces) :
    ![src (t 0), src (t 1), src (t 2), w] ∈
        {s | U.IsPositiveOrderingOver (orientBy reversed V.orientation) (Quot.mk _) s} ↔
      t ∈ {s | T.triangulation.IsPositiveOrdering (orientBy reversed S₁.orientation) s} := by
  have hor : (BordismB.halfLine.prod (orientBy reversed S₁.orientation)).Preserves
      (orientBy reversed V.orientation) V.sourceCollar := by
    cases reversed
    · exact V.preserves_sourceCollar
    · show (BordismB.halfLine.prod (-S₁.orientation)).Preserves (-V.orientation) V.sourceCollar
      rw [Manifold.Orientation.prod_neg]
      exact fun q => (V.preserves_sourceCollar q).neg_neg
  exact (isPositiveOrderingOver_iff_of_triangle V V.isLocalDiffeomorph_sourceCollar
    V.injective_sourceCollar (sourceCollar_notMem_outSide V) hor hsrc
    (T.smooth.isPositiveOrderingOver_or_neg ht.injective hK)
    (hU.isPositiveOrderingOver_or_neg (injective_vecCons hsm ht hw) hL)).1

/-- **A tetrahedron on the target is positive exactly when its triangle is not.** -/
theorem target_orientation (T : SurfaceTriangulation reversed S₂ p)
    {tgt : Fin T.triangulation.numVertices → Fin U.numVertices} (hsm : StrictMono tgt)
    (htgt : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      ∃ hy : (stdSimplex.map tgt x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization,
        U.toHomeomorph ⟨_, hy⟩ =
          Quot.mk _ (V.targetCollar (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩)))
    (t : Fin 3 → Fin T.triangulation.numVertices) (w : Fin U.numVertices) (ht : StrictMono t)
    (hK : Finset.univ.image t ∈ T.triangulation.faces) (hw : w ∉ range (tgt ∘ t))
    (hL : Finset.univ.image ![tgt (t 0), tgt (t 1), tgt (t 2), w] ∈ U.faces) :
    ![tgt (t 0), tgt (t 1), tgt (t 2), w] ∈
        {s | U.IsPositiveOrderingOver (orientBy reversed V.orientation) (Quot.mk _) s} ↔
      t ∉ {s | T.triangulation.IsPositiveOrdering (orientBy reversed S₂.orientation) s} := by
  have hor : (BordismB.halfLine.prod (orientBy reversed S₂.orientation)).Preserves
      (-orientBy reversed V.orientation) V.targetCollar := by
    cases reversed
    · exact V.reverses_targetCollar
    · show (BordismB.halfLine.prod (-S₂.orientation)).Preserves (- -V.orientation) V.targetCollar
      rw [Manifold.Orientation.prod_neg]
      exact fun q => (V.reverses_targetCollar q).neg_neg
  have hU' := (hU.isPositiveOrderingOver_or_neg (injective_vecCons hsm ht hw) hL).symm
  rw [← Manifold.Orientation.neg_neg (orientBy reversed V.orientation)] at hU' ⊢
  refine (isPositiveOrderingOver_iff_of_triangle V V.isLocalDiffeomorph_targetCollar
    V.injective_targetCollar (targetCollar_notMem_outSide V) hor htgt
    (T.smooth.isPositiveOrderingOver_or_neg ht.injective hK) ?_).2
  simpa only [Manifold.Orientation.neg_neg] using hU'

end ShortProofs.TuraevViroExtended
