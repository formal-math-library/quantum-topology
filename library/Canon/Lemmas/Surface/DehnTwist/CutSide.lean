/-
The points of a cut closed curve of the punctured surface in the closed triangles of the
triangulation of the closed surface.
-/
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Lemmas.Surface.NormalCurve.ClosedStripHomotopy
import Canon.Lemmas.Surface.NormalCurve.StripHomotopy

/-!
# A cut curve in the closed triangles

Let `T` be a triangulation of a closed surface `S` by closed triangles and `lam` its restriction
to the complement `U` of the vertices (`Surface.IsSmoothClosedTriangulation`), and let `β` be a
closed curve of `U` with a cut structure.  A point of a closed triangle whose image is a point
of `β` is a point of the path of a piece of `β` in that triangle; if it lies on a side of the
triangle, it is an end of such a path, on the side where that piece starts or ends.

## Main statements

* `Surface.IsSmoothClosedTriangulation.exists_lift_of_faceMap_eq`: a point of a closed triangle
  over a point of the curve is a point of a piece.
* `Surface.IsSmoothClosedTriangulation.exists_end_of_faceMap_eq`: a point of a side of a closed
  triangle over a point of the curve is an end of a piece.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S}
  {T : PuncturedIdealTriangulation S V F E} {U : TopologicalSpace.Opens S}
  {lam : IdealTriangulation U F E} {β : ℝ → U} {M : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
  {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- **A point of a closed triangle over a point of a cut curve is a point of a piece.**  If the
image of a point `x` of the closed triangle `g` is the point `β s` of a closed curve of the
punctured surface with a cut structure, then `x` is the point at the time `s` of the path of a
piece of the curve which lies in `g`. -/
theorem IsSmoothClosedTriangulation.exists_lift_of_faceMap_eq
    (hST : IsSmoothClosedTriangulation o T lam) (hβ : lam.IsCutStructure β M t f a b y) {g : F}
    {x : stdSimplex ℝ (Fin 3)} {s : ℝ} (h : T.faceMap g x = (β s : S)) :
    ∃ i, s ∈ Icc (t i) (t (i + 1)) ∧ g = f i ∧ (x : Fin 3 → ℝ) = y i s := by
  -- the point is not a corner
  have hxV : ¬ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
    intro hc
    have h1 : T.faceMap g x ∈ V := (T.faceMap_mem_iff g x).2 hc
    have h2 : (β s : S) ∈ (U : Set S) := (β s).2
    rw [hST.coe_eq] at h2
    exact h2 (h ▸ h1)
  obtain ⟨i₀, hi₀⟩ := hβ.exists_mem_Ico s
  obtain ⟨hmem, hlift⟩ := hβ.lift i₀ s ⟨hi₀.1, hi₀.2.le⟩
  have heq : lam.faceMap g (ofSimplex x hxV) = lam.faceMap (f i₀) ⟨y i₀ s, hmem⟩ := by
    apply Subtype.ext
    rw [hST.faceMap_eq, hlift, toSimplex_ofSimplex, h]
  rcases lam.faceMap_eq_faceMap_iff.1 heq with ⟨hg, hx⟩ | ⟨k, l, hne, hside, hxk, hyl, e1, e2⟩
  · exact ⟨i₀, ⟨hi₀.1, hi₀.2.le⟩, hg, congrArg Subtype.val hx⟩
  · -- the point is glued to the start of the piece: it is the end of the piece before
    simp only at hxk hyl e1 e2 hne hside
    have hs : s = t i₀ := by
      by_contra hne'
      exact (hβ.pos_of_mem_Ioo i₀ s ⟨lt_of_le_of_ne hi₀.1 (Ne.symm hne'), hi₀.2⟩ (l + 2)).ne' hyl
    subst hs
    have hl : l = a i₀ := side_unique hmem hyl (hβ.start i₀)
    subst hl
    have hp : (g, k) = (f (i₀ - 1), b (i₀ - 1)) := by
      have h1 := hβ.side_eq (i₀ - 1)
      have h2 := hβ.side_ne (i₀ - 1)
      rw [sub_add_cancel] at h1 h2
      rcases lam.sideLeTwo (g, k) (f i₀, a i₀) (f (i₀ - 1), b (i₀ - 1)) hside h1.symm
        with h | h | h
      · exact absurd h hne
      · exact absurd h.symm h2
      · exact h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    refine ⟨i₀ - 1, ⟨(hβ.strictMono (by omega)).le, by rw [sub_add_cancel]⟩, rfl, ?_⟩
    have hflip := hβ.isSideFlip_succ (i₀ - 1)
    rw [sub_add_cancel] at hflip
    obtain ⟨f1, -, f3, f4⟩ := hflip
    have hc : ∀ k c : Fin 3, c = k ∨ c = k + 1 ∨ c = k + 2 := by decide
    funext c
    rcases hc (b (i₀ - 1)) c with rfl | rfl | rfl
    · exact e2.symm.trans f4
    · exact e1.symm.trans f3
    · exact hxk.trans f1.symm

/-- **A point of a side over a point of a cut curve is an end of a piece.**  If the image of a
point `x` of the side `k` of the closed triangle `g` is a point of a closed curve of the
punctured surface with a cut structure, then `x` is the start of the path of a piece in `g`
which starts on the side `k`, or the end of the path of a piece in `g` which ends on the side
`k`. -/
theorem IsSmoothClosedTriangulation.exists_end_of_faceMap_eq
    (hST : IsSmoothClosedTriangulation o T lam) (hβ : lam.IsCutStructure β M t f a b y) {g : F}
    {k : Fin 3} {x : stdSimplex ℝ (Fin 3)} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) {s : ℝ}
    (h : T.faceMap g x = (β s : S)) :
    ∃ i, g = f i ∧ ((k = a i ∧ (x : Fin 3 → ℝ) = y i (t i)) ∨
      (k = b i ∧ (x : Fin 3 → ℝ) = y i (t (i + 1)))) := by
  obtain ⟨i, hs, hg, hxy⟩ := hST.exists_lift_of_faceMap_eq hβ h
  obtain ⟨hmem, -⟩ := hβ.lift i s hs
  refine ⟨i, hg, ?_⟩
  rw [hxy] at hx
  rcases eq_or_lt_of_le hs.1 with h1 | h1
  · subst h1
    exact Or.inl ⟨side_unique hmem hx (hβ.start i), hxy⟩
  · rcases eq_or_lt_of_le hs.2 with h2 | h2
    · subst h2
      exact Or.inr ⟨side_unique hmem hx (hβ.stop i), hxy⟩
    · exact absurd hx (hβ.pos_of_mem_Ioo i s ⟨h1, h2⟩ (k + 2)).ne'

end Surface
