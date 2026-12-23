import Canon.Lemmas.QuantumTrace.Naturality.FaceTrace
import Canon.Lemmas.QuantumTrace.Reindex.FaceIsotopic
import Canon.Lemmas.QuantumTrace.Reindex.FlatModel
import Canon.Lemmas.QuantumTrace.Reindex.RelabelGluing
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.Lemmas.Surface.IdealTriangulation.GlueSide
import Canon.Lemmas.Surface.IdealTriangulation.SameSides

/-!
# Transport of the relabelling relation along a diffeomorphism

Let `lam` and `lam'` be two smooth ideal triangulations of an oriented surface `S` such that the
faces of `lam'` are those of `lam` re-indexed through a bijection `τ`, with their sides
renumbered cyclically by `r` and their edges re-indexed through a bijection `σ`.  The
*relabelling relation* for a quantum trace says that, on the skein of every stated tangle, the
quantum trace of `lam'` is the image of the quantum trace of `lam` under the relabelling map of
the Chekhov–Fock algebras.

This relation is transported by orientation-preserving diffeomorphisms that carry faces to faces:
if `Θ` is such a diffeomorphism from a surface `S₀` with two triangulations `lam₀` and `lam₀'`
to `S`, carrying the faces of `lam₀` to those of `lam` and the faces of `lam₀'` to those of
`lam'` with the same numbering of the sides, then the relabelling relation on `S₀` implies the
relabelling relation on `S`.

A smoothly triangulated surface is diffeomorphic in this way to the space obtained by gluing
its triangles affinely, and a homotopy from the identity that keeps the boundary edges and
follows the faces of the two triangulations is carried along.  So the relabelling relation, for
pairs of triangulations that differ by such a homotopy, follows from its case where the surface
is a glued space of triangles and the first triangulation is the one by these triangles.

## Main statements

* `Skein.IsQuantumTrace.coe_apply_mk_eq_relabel_of_diffeomorph`: transport of the relabelling
  relation along a diffeomorphism that carries faces to faces.
* `Skein.IsQuantumTrace.coe_apply_mk_eq_relabel_of_forall_ofSideEquiv`: the relabelling relation
  for face-homotopic triangulations follows from its case on glued spaces of triangles.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F F' : Type v} {E E' : Type t} [Fintype F] [Fintype F']
  {lam₀ : IdealTriangulation S₀ F E} {lam₀' : IdealTriangulation S₀ F' E'}
  {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}

/-- **The relabelling relation is transported by diffeomorphisms that carry faces to faces.**
Let `Θ` be an orientation-preserving diffeomorphism from the surface `S₀` onto the surface `S`
that carries every face of the smooth ideal triangulation `lam₀` to the face of `lam` with the
same index, and every face of `lam₀'` to the face of `lam'` with the same index, each pair of
faces being matched by a homeomorphism of the ideal triangle that keeps every side; the edges of
corresponding sides carry the same labels.  Suppose that the faces of `lam₀'` are those of `lam₀`
re-indexed through `τ`, with their sides renumbered cyclically by `r` and their edges re-indexed
through `σ`.  If on the skein of every stated tangle of `S₀` the quantum trace of `lam₀'` is the
relabelling of the quantum trace of `lam₀`, then on the skein of every stated tangle of `S` the
quantum trace of `lam'` is the relabelling of the quantum trace of `lam`. -/
theorem IsQuantumTrace.coe_apply_mk_eq_relabel_of_diffeomorph (hTr : IsQuantumTrace w Tr)
    (h₀ : lam₀.IsSmooth (𝓡∂ 2) o₀) (h₀' : lam₀'.IsSmooth (𝓡∂ 2) o₀)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (Θ : S₀ ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (hΘ : o₀.Preserves o Θ)
    (hs : ∀ f k, lam.side f k = lam₀.side f k) (hs' : ∀ f k, lam'.side f k = lam₀'.side f k)
    (hface : ∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
      (∀ x, Θ (lam₀.faceMap f x) = lam.faceMap f (β x)) ∧
      ∀ (i : Fin 3) (x : idealTriangle),
        (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) i = 0)
    (hface' : ∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
      (∀ x, Θ (lam₀'.faceMap f x) = lam'.faceMap f (β x)) ∧
      ∀ (i : Fin 3) (x : idealTriangle),
        (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) i = 0)
    (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (hside₀ : ∀ f k, lam₀'.side (τ f) (k + r f) = σ (lam₀.side f k))
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (hrel : ∀ K₀ : StatedSurfaceTangle (𝓡∂ 2) S₀,
      (Tr S₀ o₀ F' E' lam₀' h₀' (op (CoarseStatedSkein.mk o₀ R (w⁻¹ ^ 2) K₀)) :
          ChekhovFock R w lam₀'.side) =
        ChekhovFock.relabel w lam₀.side lam₀'.side σ τ r hside₀
          (Tr S₀ o₀ F E lam₀ h₀ (op (CoarseStatedSkein.mk o₀ R (w⁻¹ ^ 2) K₀)) :
            ChekhovFock R w lam₀.side))
    (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    (Tr S o F' E' lam' h' (op (CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)) :
        ChekhovFock R w lam'.side) =
      ChekhovFock.relabel w lam.side lam'.side σ τ r hside
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)) :
          ChekhovFock R w lam.side) := by
  have h1 : ∀ x, Θ.symm (Θ x) = x := Θ.symm_apply_apply
  have h2 : ∀ y, Θ (Θ.symm y) = y := Θ.apply_symm_apply
  have hΘ' : o.Preserves o₀ Θ.symm := hΘ.diffeomorph_symm
  have hemb : IsMarkedEmbedding o₀ o ((𝓡∂ 2).boundary S₀) ((𝓡∂ 2).boundary S) Θ :=
    IsMarkedEmbedding.of_inverse h1 h2 Θ.contMDiff Θ.symm.contMDiff hΘ hΘ'
  have hemb' : IsMarkedEmbedding o o₀ ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary S₀) Θ.symm :=
    IsMarkedEmbedding.of_inverse h2 h1 Θ.symm.contMDiff Θ.contMDiff hΘ' hΘ
  -- the tangle of `S₀` whose image is `K`
  have hK : (K.mapEmbedding hemb').mapEmbedding hemb = K :=
    StatedTangle.mapEmbedding_mapEmbedding hemb' hemb h2 K
  -- the two triangulations of `S` carry the labels of those of `S₀`
  have hid : ∀ f k, lam.side (Equiv.refl F f) (k + (fun _ : F => (0 : Fin 3)) f) =
      Equiv.refl E (lam₀.side f k) := fun f k => by
    rw [Equiv.refl_apply, Equiv.refl_apply, add_zero, hs]
  have hid' : ∀ f k, lam'.side (Equiv.refl F' f) (k + (fun _ : F' => (0 : Fin 3)) f) =
      Equiv.refl E' (lam₀'.side f k) := fun f k => by
    rw [Equiv.refl_apply, Equiv.refl_apply, add_zero, hs']
  -- naturality of the two quantum traces under `Θ`
  have e := (hTr.isFaceTrace h₀).coe_apply_mapEmbedding (hTr.isFaceTrace h) (Equiv.refl E)
    (Equiv.refl F) (fun _ => 0) hid h1 h2 Θ.contMDiff Θ.symm.contMDiff hΘ hΘ'
    (fun f => by
      obtain ⟨β, hβ, hβ'⟩ := hface f
      exact ⟨β, hβ, fun i x => by rw [add_zero]; exact hβ' i x⟩) (K.mapEmbedding hemb')
  have e' := (hTr.isFaceTrace h₀').coe_apply_mapEmbedding (hTr.isFaceTrace h') (Equiv.refl E')
    (Equiv.refl F') (fun _ => 0) hid' h1 h2 Θ.contMDiff Θ.symm.contMDiff hΘ hΘ'
    (fun f => by
      obtain ⟨β, hβ, hβ'⟩ := hface' f
      exact ⟨β, hβ, fun i x => by rw [add_zero]; exact hβ' i x⟩) (K.mapEmbedding hemb')
  rw [hK] at e e'
  have hcomp : ∀ f k, lam'.side (τ f) (k + r f) =
      (σ.trans (Equiv.refl E')) (lam₀.side f k) := fun f k => by
    rw [Equiv.trans_apply, Equiv.refl_apply, hside, hs]
  have hcomp' : ∀ f k, lam'.side (τ f) (k + r f) =
      ((Equiv.refl E).trans σ) (lam₀.side f k) := fun f k => by
    rw [Equiv.trans_apply, Equiv.refl_apply, hside, hs]
  rw [e', e, hrel, ChekhovFock.relabel_relabel w lam₀.side lam₀'.side lam'.side σ τ r hside₀
      (Equiv.refl E') (Equiv.refl F') (fun _ => 0) hid' τ r hcomp,
    ChekhovFock.relabel_relabel w lam₀.side lam.side lam'.side (Equiv.refl E) (Equiv.refl F)
      (fun _ => 0) hid σ τ r hside τ r hcomp']
  exact congrArg (fun φ : ChekhovFock R w lam₀.side →ₐ[R] ChekhovFock R w lam'.side =>
      φ (Tr S₀ o₀ F E lam₀ h₀ (op (CoarseStatedSkein.mk o₀ R (w⁻¹ ^ 2)
        (K.mapEmbedding hemb'))) : ChekhovFock R w lam₀.side))
    (ChekhovFock.relabel_congr w lam₀.side lam'.side rfl τ τ r r hcomp hcomp')

/-- **The relabelling relation is a question about glued spaces of triangles.**  Suppose that
the relabelling relation holds on every glued space of triangles, for its triangulation by the
triangles, the faces being named through a bijection, and every smooth ideal triangulation
that is face-homotopic to it: on the skein of every stated tangle, the quantum trace of the
second triangulation is the relabelling of the quantum trace of the first.  Then the relabelling
relation holds for every pair of smooth ideal triangulations `lam`, `lam'` of an oriented
surface with these index types such that `lam` is face-homotopic to `lam'`. -/
theorem IsQuantumTrace.coe_apply_mk_eq_relabel_of_forall_ofSideEquiv (hTr : IsQuantumTrace w Tr)
    (hflat : ∀ (ι : Type u) (side : ι → Fin 3 → E) [hs : Fact (SideLeTwo side)] (ε : F ≃ ι)
      (hsurj : ∀ e, ∃ i k, side i k = e)
      (lam₀' : IdealTriangulation (IdealRealization side) F' E')
      (h₀' : lam₀'.IsSmooth (𝓡∂ 2) IdealRealization.orientation)
      (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
      (hside₀ : ∀ f k, lam₀'.side (τ f) (k + r f) =
        σ ((ofSideEquiv side ε (Finite.of_fintype F) hsurj hs.out).side f k)),
      (ofSideEquiv side ε (Finite.of_fintype F) hsurj hs.out).IsFaceHomotopic lam₀' τ r →
      ∀ K₀ : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side),
        (Tr (IdealRealization side) IdealRealization.orientation F' E' lam₀' h₀'
            (op (CoarseStatedSkein.mk IdealRealization.orientation R (w⁻¹ ^ 2) K₀)) :
            ChekhovFock R w lam₀'.side) =
          ChekhovFock.relabel w (ofSideEquiv side ε (Finite.of_fintype F) hsurj hs.out).side
            lam₀'.side σ τ r hside₀
            (Tr (IdealRealization side) IdealRealization.orientation F E
              (ofSideEquiv side ε (Finite.of_fintype F) hsurj hs.out)
              (isSmooth_ofSideEquiv (Finite.of_fintype F) hsurj)
              (op (CoarseStatedSkein.mk IdealRealization.orientation R (w⁻¹ ^ 2) K₀)) :
              ChekhovFock R w (ofSideEquiv side ε (Finite.of_fintype F) hsurj hs.out).side))
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (hhom : lam.IsFaceHomotopic lam' τ r) (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    (Tr S o F' E' lam' h' (op (CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)) :
        ChekhovFock R w lam'.side) =
      ChekhovFock.relabel w lam.side lam'.side σ τ r hside
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)) :
          ChekhovFock R w lam.side) := by
  obtain ⟨Fm, φ, hs, Θ, hΘ, hκ⟩ := h.exists_diffeomorph_idealRealization_equiv
  choose κ hκ hκfix using hκ
  have hΘ' : o.Preserves IdealRealization.orientation Θ.symm := hΘ.diffeomorph_symm
  have hsurj : ∀ e, ∃ (i : Fm) (k : Fin 3), lam.side (φ i) k = e := fun e => by
    obtain ⟨f, k, hfk⟩ := lam.side_surjective e
    exact ⟨φ.symm f, k, by rw [Equiv.apply_symm_apply]; exact hfk⟩
  -- the two triangulations of the glued space
  set lam₀ : IdealTriangulation (IdealRealization fun (f : Fm) k => lam.side (φ f) k) F E :=
    ofSideEquiv (fun (f : Fm) k => lam.side (φ f) k) φ.symm (Finite.of_fintype F) hsurj hs.out
    with hlam₀
  have h₀ : lam₀.IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
    isSmooth_ofSideEquiv (Finite.of_fintype F) hsurj
  set lam₀' : IdealTriangulation (IdealRealization fun (f : Fm) k => lam.side (φ f) k) F' E' :=
    lam'.congr Θ.symm.toHomeomorph with hlam₀'
  have h₀' : lam₀'.IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
    h'.congr_diffeomorph Θ.symm hΘ'
  have hs₀ : ∀ f k, lam.side f k = lam₀.side f k := fun f k => by
    rw [hlam₀, ofSideEquiv_side, Equiv.apply_symm_apply]
  have hside₀ : ∀ f k, lam₀'.side (τ f) (k + r f) = σ (lam₀.side f k) := fun f k => by
    rw [← hs₀]
    exact hside f k
  -- the faces of the glued space go to the faces of the surface
  have hκiff : ∀ (f : Fm) (i : Fin 3) (x : idealTriangle),
      (x : Fin 3 → ℝ) i = 0 ↔ ((κ f x : idealTriangle) : Fin 3 → ℝ) i = 0 := by
    intro f i x
    constructor
    · intro hx
      rw [hκfix f i x hx]
      exact hx
    · intro hx
      have hfix : κ f (κ f x) = κ f x := hκfix f i (κ f x) hx
      rw [← (κ f).injective hfix]
      exact hx
  have hface : ∀ f : F, ∀ x, Θ (lam₀.faceMap f x) = lam.faceMap f (κ (φ.symm f) x) :=
    fun f x => by
      rw [hlam₀, ofSideEquiv_faceMap, hκ (φ.symm f) x, Equiv.apply_symm_apply]
  have hface' : ∀ (f : F') (x : idealTriangle), Θ (lam₀'.faceMap f x) = lam'.faceMap f x :=
    fun f x => Θ.apply_symm_apply _
  -- the homotopy of the glued space
  have hhom₀ : lam₀.IsFaceHomotopic lam₀' τ r := by
    obtain ⟨H, hH0, hHe, hHf⟩ := hhom
    have hid : ∀ f k, lam.side (Equiv.refl F f) (k + (fun _ : F => (0 : Fin 3)) f) =
        Equiv.refl E (lam₀.side f k) := fun f k => by
      rw [Equiv.refl_apply, Equiv.refl_apply, add_zero, hs₀]
    have hedge : ∀ e, Θ '' lam₀.edgeSet e = lam.edgeSet e := fun e =>
      image_edgeSet_of_faceMap (Equiv.refl E) (Equiv.refl F) (fun _ => 0) hid
        (β := fun f => κ (φ.symm f)) hface
        (fun f i x => by rw [add_zero]; exact hκiff (φ.symm f) i x) e
    refine ⟨⟨fun p => Θ.symm (H (p.1, Θ p.2)), Θ.symm.continuous.comp
      (H.continuous.comp (continuous_fst.prodMk (Θ.continuous.comp continuous_snd)))⟩,
      fun x => ?_, fun t e he x hx => ?_, fun f => ?_⟩
    · change Θ.symm (H (0, Θ x)) = x
      rw [hH0, Θ.symm_apply_apply]
    · have he' : lam.IsBoundaryEdge e :=
        (isBoundaryEdge_relabel_iff (Equiv.refl E) (Equiv.refl F) (fun _ => 0) hid e).2 he
      have hx' : Θ x ∈ lam.edgeSet e := by
        rw [← hedge e]
        exact Set.mem_image_of_mem _ hx
      have hH : H (t, Θ x) ∈ Θ '' lam₀.edgeSet e := by
        rw [hedge e]
        exact hHe t e he' hx'
      obtain ⟨y, hy, hyx⟩ := hH
      change Θ.symm (H (t, Θ x)) ∈ lam₀.edgeSet e
      rw [← hyx, Θ.symm_apply_apply]
      exact hy
    · obtain ⟨ψ, hψc, hψ, hψside⟩ := hHf f
      refine ⟨fun x => ψ (κ (φ.symm f) x), hψc.comp (κ (φ.symm f)).continuous, fun x => ?_,
        fun k x hx => ?_⟩
      · change Θ.symm (H (1, Θ (lam₀.faceMap f x))) = Θ.symm (lam'.faceMap (τ f) _)
        rw [hface f x, hψ]
      · change ((ψ (κ (φ.symm f) x) : idealTriangle) : Fin 3 → ℝ) (k + r f) = 0
        rw [hκfix (φ.symm f) k x hx]
        exact hψside k x hx
  exact hTr.coe_apply_mk_eq_relabel_of_diffeomorph h₀ h₀' h h' Θ hΘ hs₀ (fun _ _ => rfl)
    (fun f => ⟨κ (φ.symm f), hface f, hκiff (φ.symm f)⟩)
    (fun f => ⟨Homeomorph.refl _, hface' f, fun _ _ => Iff.rfl⟩) σ τ r hside₀ hside
    (hflat Fm (fun (f : Fm) k => lam.side (φ f) k) φ.symm hsurj lam₀' h₀' σ τ r hside₀ hhom₀) K

end Skein
