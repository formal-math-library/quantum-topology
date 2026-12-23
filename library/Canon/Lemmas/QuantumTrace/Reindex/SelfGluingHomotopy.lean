/-
A homotopy that follows the faces of two ideal triangulations descends to a self-gluing when it
respects the identifications.
-/
import Canon.Lemmas.QuantumTrace.Reindex.FaceIsotopic
import Canon.Lemmas.QuantumTrace.TorusMap

/-!
# Face homotopies and self-gluings

Let two ideal triangulations `T₁`, `T₁'` of a surface `S₁` be given, and let two boundary edges
of each be glued to each other, by self-gluings `G`, `G'` with the same quotient map onto a
surface `S`, triangulated by `T` and `T'`.  A homotopy of `S₁` from the identity which keeps
the boundary edges, whose last stage follows the faces of `T₁` and `T₁'`, and whose stages
respect the identifications of the quotient map, descends to `S`: the triangulations `T` and
`T'` are face-homotopic (`Surface.IdealTriangulation.IsFaceHomotopic`).  The stages respect the
identifications, in particular, when they fix every point of the two glued edges.

## Main results

* `Surface.IdealTriangulation.SelfGluing.exists_homotopy_descent`: a homotopy whose stages
  respect the identifications of a self-gluing descends to the glued surface.
* `Surface.IdealTriangulation.SelfGluing.isFaceHomotopic_of_map_eq`: the glued triangulations
  are face-homotopic, for a homotopy that respects the identifications.
* `Surface.IdealTriangulation.SelfGluing.isFaceHomotopic_of_fixed`: the same for a homotopy
  that fixes the points of the two glued edges.
-/

open Set Topology

namespace Surface.IdealTriangulation.SelfGluing

universe u v w v' w'

variable {S₁ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S] {F₁ F : Type v}
  {E₁ E : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}

/-- **A homotopy that respects the identifications of a self-gluing descends to the glued
surface.**  If the stages of a continuous family of self-maps of the surface, indexed by the
unit interval, send points with the same image in the glued surface to points with the same
image, then the family covers a continuous family of self-maps of the glued surface. -/
theorem exists_homotopy_descent (G : SelfGluing T₁ T) (H : C(unitInterval × S₁, S₁))
    (hglue : ∀ (t : unitInterval) (x y : S₁), G.map x = G.map y →
      G.map (H (t, x)) = G.map (H (t, y))) :
    ∃ H' : C(unitInterval × S, S), ∀ (t : unitInterval) (x : S₁),
      H' (t, G.map x) = G.map (H (t, x)) := by
  have hq := G.isQuotientMap_map
  have hsec : ∀ s : S, G.map (Function.surjInv hq.surjective s) = s :=
    Function.surjInv_eq hq.surjective
  set g : unitInterval × S → S :=
    fun p => G.map (H (p.1, Function.surjInv hq.surjective p.2)) with hg
  have hgq : ∀ (t : unitInterval) (x : S₁), g (t, G.map x) = G.map (H (t, x)) := fun t x =>
    hglue t _ _ (hsec (G.map x))
  have hcont : Continuous g := by
    refine hq.continuous_lift_prod_right ?_
    have e : (fun p : unitInterval × S₁ => g (p.1, G.map p.2)) = fun p => G.map (H p) :=
      funext fun p => hgq p.1 p.2
    rw [e]
    exact hq.continuous.comp H.continuous
  exact ⟨⟨g, hcont⟩, hgq⟩

variable {F₁' F' : Type v'} {E₁' E' : Type w'} {T₁' : IdealTriangulation S₁ F₁' E₁'}
  {T' : IdealTriangulation S F' E'}

/-- **A face homotopy that respects the identifications of a self-gluing descends.**  Let `G`
and `G'` be self-gluings of the triangulations `T₁` and `T₁'` of one surface, with the same
quotient map, into the triangulations `T` and `T'`.  Let `H` be a homotopy of the surface from
the identity whose stages keep the boundary edges other than the two glued ones and respect the
identifications of the quotient map, and whose last stage carries every face `f` of `T₁` into
the face `τ₁ f` of `T₁'`, the side `k` into the side `k + r₁ f`.  Then `T` and `T'` are
face-homotopic, for the map of faces and the rotations that `τ₁` and `r₁` induce. -/
theorem isFaceHomotopic_of_map_eq (G : SelfGluing T₁ T) (G' : SelfGluing T₁' T')
    (hmap : G'.map = G.map) {τ₁ : F₁ → F₁'} {r₁ : F₁ → Fin 3} {τ : F → F'} {r : F → Fin 3}
    (hτ : ∀ f, τ (G.faceMap f) = G'.faceMap (τ₁ f)) (hr : ∀ f, r (G.faceMap f) = r₁ f)
    (H : C(unitInterval × S₁, S₁)) (h0 : ∀ x, H (0, x) = x)
    (hbd : ∀ (t : unitInterval) (e : E₁), T₁.IsBoundaryEdge e → e ≠ G.edge₁ → e ≠ G.edge₂ →
      MapsTo (fun x => H (t, x)) (T₁.edgeSet e) (T₁.edgeSet e))
    (hglue : ∀ (t : unitInterval) (x y : S₁), G.map x = G.map y →
      G.map (H (t, x)) = G.map (H (t, y)))
    (hface : ∀ f, ∃ ψ : idealTriangle → idealTriangle, Continuous ψ ∧
      (∀ x, H (1, T₁.faceMap f x) = T₁'.faceMap (τ₁ f) (ψ x)) ∧
      ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
        ((ψ x : idealTriangle) : Fin 3 → ℝ) (k + r₁ f) = 0) :
    T.IsFaceHomotopic T' τ r := by
  obtain ⟨H', hH'⟩ := G.exists_homotopy_descent H hglue
  refine ⟨H', fun s => ?_, fun t e he s hs => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := G.map_surjective s
    rw [hH', h0]
  · obtain ⟨a, rfl⟩ := edgeMap_surjective G e
    obtain ⟨ha, ha₁, ha₂⟩ := (G.isBoundaryEdge_edgeMap_iff a).1 he
    rw [← G.image_edgeSet] at hs ⊢
    obtain ⟨x, hx, rfl⟩ := hs
    exact ⟨H (t, x), hbd t a ha ha₁ ha₂ hx, (hH' t x).symm⟩
  · obtain ⟨f₁, rfl⟩ := G.faceMap_bijective.2 f
    obtain ⟨ψ, hψc, hψ, hψside⟩ := hface f₁
    refine ⟨ψ, hψc, fun x => ?_, fun k x hx => ?_⟩
    · rw [← G.map_faceMap, hH', hψ, ← hmap, G'.map_faceMap, hτ]
    · rw [hr]
      exact hψside k x hx

/-- **A face homotopy that fixes the two glued edges descends to a self-gluing.**  In the
situation of `Surface.IdealTriangulation.SelfGluing.isFaceHomotopic_of_map_eq`, the stages of
the homotopy respect the identifications of the quotient map as soon as they fix every point of
the two glued edges. -/
theorem isFaceHomotopic_of_fixed (G : SelfGluing T₁ T) (G' : SelfGluing T₁' T')
    (hmap : G'.map = G.map) {τ₁ : F₁ → F₁'} {r₁ : F₁ → Fin 3} {τ : F → F'} {r : F → Fin 3}
    (hτ : ∀ f, τ (G.faceMap f) = G'.faceMap (τ₁ f)) (hr : ∀ f, r (G.faceMap f) = r₁ f)
    (H : C(unitInterval × S₁, S₁)) (h0 : ∀ x, H (0, x) = x)
    (hbd : ∀ (t : unitInterval) (e : E₁), T₁.IsBoundaryEdge e → e ≠ G.edge₁ → e ≠ G.edge₂ →
      MapsTo (fun x => H (t, x)) (T₁.edgeSet e) (T₁.edgeSet e))
    (hfix : ∀ (t : unitInterval), ∀ x ∈ T₁.edgeSet G.edge₁ ∪ T₁.edgeSet G.edge₂, H (t, x) = x)
    (hface : ∀ f, ∃ ψ : idealTriangle → idealTriangle, Continuous ψ ∧
      (∀ x, H (1, T₁.faceMap f x) = T₁'.faceMap (τ₁ f) (ψ x)) ∧
      ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 →
        ((ψ x : idealTriangle) : Fin 3 → ℝ) (k + r₁ f) = 0) :
    T.IsFaceHomotopic T' τ r := by
  refine G.isFaceHomotopic_of_map_eq G' hmap hτ hr H h0 hbd (fun t x y hxy => ?_) hface
  rcases (G.map_eq_map_iff x y).1 hxy with rfl |
    ⟨f, k, g, l, a, b, e₁, e₂, rfl, rfl, ha, hb, -, -⟩ |
    ⟨f, k, g, l, a, b, e₁, e₂, rfl, rfl, ha, hb, -, -⟩
  · rfl
  · rw [hfix t _ (Or.inl ⟨f, k, a, e₁, ha, rfl⟩), hfix t _ (Or.inr ⟨g, l, b, e₂, hb, rfl⟩)]
    exact hxy
  · rw [hfix t _ (Or.inr ⟨g, l, b, e₂, hb, rfl⟩), hfix t _ (Or.inl ⟨f, k, a, e₁, ha, rfl⟩)]
    exact hxy

end Surface.IdealTriangulation.SelfGluing
