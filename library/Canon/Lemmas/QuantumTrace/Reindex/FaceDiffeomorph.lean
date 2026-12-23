/-
A diffeomorphism of the surface that carries the faces of one smooth ideal triangulation to the
faces of another one with the same combinatorics.
-/
import Canon.Lemmas.QuantumTrace.Reindex.RotateReindex
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph
import Canon.Lemmas.Surface.IdealRealization.MapSmooth
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# A face-wise diffeomorphism between two smooth ideal triangulations

Let `lam` and `lam'` be smooth ideal triangulations of an oriented surface `S` with the same
combinatorics: the faces correspond through `τ`, the side `k` of `f` to the side `k + r f` of
`τ f`, and the edges through `σ`.  Each of them identifies `S` with the glued space of its
triangles by a diffeomorphism which is the characteristic map on every triangle, up to a
homeomorphism of the triangle fixing the sides
(`Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_idealRealization_faceMap`), and the
two glued spaces are the same after rotating the triangles.  Composing, one gets an
orientation-preserving diffeomorphism of `S` which carries every face of `lam` onto the
corresponding face of `lam'`, sides to sides.  Nothing is claimed about its isotopy class.

## Main statement

* `Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_faceMap_rotate`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F F' E E' : Type*}
  {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}

/-- **A face-wise diffeomorphism between smooth triangulations with the same combinatorics.**
Let `lam`, `lam'` be ideal triangulations of a surface, smooth for the same orientation, whose
faces correspond through `τ`, the side `k` of a face `f` having the label, through `σ`, of the
side `k + r f` of the face `τ f`.  Then there is an orientation-preserving diffeomorphism `Ψ` of
the surface which carries every face `f` of `lam` onto the face `τ f` of `lam'`: on the ideal
triangle it is a homeomorphism `β` which maps the side `x i = 0` into the side
`y (i + r f) = 0`. -/
theorem IsSmooth.exists_diffeomorph_faceMap_rotate (h : lam.IsSmooth (𝓡∂ 2) o)
    (h' : lam'.IsSmooth (𝓡∂ 2) o) (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k)) :
    ∃ Ψ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, o.Preserves o Ψ ∧
      ∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
        (∀ x, Ψ (lam.faceMap f x) = lam'.faceMap (τ f) (β x)) ∧
        ∀ (i : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) i = 0 →
          ((β x : idealTriangle) : Fin 3 → ℝ) (i + r f) = 0 := by
  have h'' : (lam'.rotateReindex τ r).IsSmooth (𝓡∂ 2) o := h'.rotateReindex τ r
  have : Fact (SideLeTwo lam.side) := ⟨lam.sideLeTwo⟩
  have : Fact (SideLeTwo (lam'.rotateReindex τ r).side) :=
    ⟨(lam'.rotateReindex τ r).sideLeTwo⟩
  obtain ⟨Θ, hΘo, hΘ⟩ := h.exists_diffeomorph_idealRealization_faceMap
  obtain ⟨Θ'', hΘ''o, hΘ''⟩ := h''.exists_diffeomorph_idealRealization_faceMap
  -- the identification of the two glued spaces
  have hM : ∀ f k, (lam'.rotateReindex τ r).side (Equiv.refl F f) k = σ (lam.side f k) :=
    fun f k => hside f k
  have hM' : ∀ f k, lam.side ((Equiv.refl F).symm f) k =
      σ.symm ((lam'.rotateReindex τ r).side f k) := fun f k => by
    rw [Equiv.eq_symm_apply]
    exact (hside f k).symm
  let M : IdealRealization lam.side ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯
      IdealRealization (lam'.rotateReindex τ r).side :=
    { toEquiv := (IdealRealization.mapHomeomorph (Equiv.refl F) σ hM).toEquiv
      contMDiff_toFun := IdealRealization.contMDiff_map _ (Equiv.refl F).injective _ hM ∞
      contMDiff_invFun :=
        IdealRealization.contMDiff_map _ (Equiv.refl F).symm.injective _ hM' ∞ }
  have hMo : (IdealRealization.orientation (side := lam.side)).Preserves
      (IdealRealization.orientation (side := (lam'.rotateReindex τ r).side)) M :=
    IdealRealization.preserves_map _ (Equiv.refl F).injective _ hM
  have hMmk : ∀ f x, M (IdealRealization.mk lam.side f x) =
      IdealRealization.mk (lam'.rotateReindex τ r).side f x := fun f x => rfl
  refine ⟨(Θ.symm.trans M).trans Θ'', (hΘo.diffeomorph_symm.diffeomorph_trans hMo).diffeomorph_trans
    hΘ''o, fun f => ?_⟩
  obtain ⟨κ, hκ, hκs⟩ := hΘ f
  obtain ⟨κ'', hκ'', hκ''s⟩ := hΘ'' f
  refine ⟨(κ.symm.trans κ'').trans (rotateTriangle (r f)), fun x => ?_, fun i x hx => ?_⟩
  · have e1 : Θ.symm (lam.faceMap f x) = IdealRealization.mk lam.side f (κ.symm x) := by
      have e0 := hκ (κ.symm x)
      rw [Homeomorph.apply_symm_apply] at e0
      rw [← e0, Diffeomorph.symm_apply_apply]
    change Θ'' (M (Θ.symm (lam.faceMap f x))) = _
    rw [e1, hMmk, hκ'', rotateReindex_faceMap]
    rfl
  · have e1 : κ.symm x = x := by
      rw [Homeomorph.symm_apply_eq, hκs i x hx]
    change ((rotateTriangle (r f) (κ'' (κ.symm x)) : idealTriangle) : Fin 3 → ℝ) (i + r f) = 0
    rw [e1, hκ''s i x hx, rotateTriangle_apply, add_sub_cancel_right]
    exact hx

end IdealTriangulation

end Surface
