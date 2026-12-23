/-
Capping a hole of a surface off by a disc, and the genus of a Seifert surface capped off in the
surgery on a knot.
-/
import Canon.Manifold3.CappedSurface
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.Topology.BallGluing
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Capping a hole off by a disc

Let `D` be an open embedding of the plane into a Hausdorff space `N`, so that `D (ball 0 1)` is an
open disc in `N` with boundary circle `D (sphere 0 1)`.  Suppose that a space `X` is the union of
two closed subsets `A` and `B`, where `A` is homeomorphic to the complement of the open disc in
`N`, the set `B` is a closed disc, and `A` and `B` meet exactly in the boundary circle of the
disc `B`, which corresponds to the circle `D (sphere 0 1)` in `A`.  Then `X` is homeomorphic to
`N`: the disc `B` fills the hole of `A`.

The homeomorphism of the two boundary circles is extended over the discs by coning
(`Homeomorph.radialExtensionClosedBall`), and the two pieces are pasted along the closed cover
(`exists_homeomorph_of_closedCover`).

Applied to a Seifert surface capped off in the surgery on a knot (`Manifold3.IsCappedOff`), this
shows that capping off keeps the genus of the part of the surface in the exterior of the knot.

## Main results

* `Surface.exists_homeomorph_of_cap`: a closed disc glued into a hole gives back the space.
* `Manifold3.IsCappedOff.isOfType_of_isOfType`: if the part of a Seifert surface in the exterior
  of the knot has genus `g` and one boundary circle, on the boundary torus, then the capped-off
  surface is closed of genus `g`.
-/

open Set Metric Topology

namespace Surface

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]

omit [TopologicalSpace N] in
/-- The image of the closed unit disc under a map is the union of the images of the open unit
disc and of the unit circle. -/
theorem image_closedBall_eq_union (D : EuclideanSpace ℝ (Fin 2) → N) :
    D '' closedBall 0 1 = D '' ball 0 1 ∪ D '' sphere 0 1 := by
  rw [← image_union, ball_union_sphere]

omit [TopologicalSpace N] in
/-- Under an injective map the images of the open unit disc and of the unit circle are
disjoint. -/
theorem disjoint_image_ball_image_sphere {D : EuclideanSpace ℝ (Fin 2) → N}
    (hD : Function.Injective D) : Disjoint (D '' ball 0 1) (D '' sphere 0 1) :=
  (disjoint_image_iff hD).2 sphere_disjoint_ball.symm

/-- **Capping a hole off by a disc.**  Let `D` be an open embedding of the plane into a Hausdorff
space `N`.  Let a space `X` be the union of two closed subsets `A` and `B`, with a homeomorphism
`e` from `A` onto the complement of the open disc `D (ball 0 1)` in `N` and a homeomorphism `b`
from the closed unit disc onto `B`, such that the points of `A` that lie in `B` are those that
`e` sends to the circle `D (sphere 0 1)`, and the points of the disc that `b` sends into `A` are
those of its boundary circle.  Then `X` is homeomorphic to `N`, by a homeomorphism that extends
`e`. -/
theorem exists_homeomorph_of_cap [T2Space N] {D : EuclideanSpace ℝ (Fin 2) → N}
    (hD : IsOpenEmbedding D) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) (e : A ≃ₜ ↥(D '' ball 0 1)ᶜ) (b : closedBall (0 : ℂ) 1 ≃ₜ B)
    (heb : ∀ x : A, (x : X) ∈ B ↔ (e x : N) ∈ D '' sphere 0 1)
    (hbA : ∀ z : closedBall (0 : ℂ) 1, (b z : X) ∈ A ↔ ‖(z : ℂ)‖ = 1) :
    ∃ Φ : X ≃ₜ N, ∀ x : A, Φ x = e x := by
  classical
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let Dh : EuclideanSpace ℝ (Fin 2) ≃ₜ range D := hD.isEmbedding.toHomeomorph
  have hz : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ι.symm (v : EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : ℂ) 1 := fun v => by
    rw [mem_closedBall_zero_iff, ι.symm.norm_map, mem_sphere_zero_iff_norm.1 v.2]
  have hzA : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (b ⟨ι.symm (v : EuclideanSpace ℝ (Fin 2)), hz v⟩ : X) ∈ A := fun v => by
    rw [hbA]
    show ‖ι.symm (v : EuclideanSpace ℝ (Fin 2))‖ = 1
    rw [ι.symm.norm_map, mem_sphere_zero_iff_norm.1 v.2]
  have hzD : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (e ⟨b ⟨ι.symm (v : EuclideanSpace ℝ (Fin 2)), hz v⟩, hzA v⟩ : N) ∈ D '' sphere 0 1 :=
    fun v => (heb _).1 (b ⟨ι.symm (v : EuclideanSpace ℝ (Fin 2)), hz v⟩).2
  let θ₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) := fun v =>
    Dh.symm ⟨(e ⟨b ⟨ι.symm (v : EuclideanSpace ℝ (Fin 2)), hz v⟩, hzA v⟩ : N),
      image_subset_range _ _ (hzD v)⟩
  have hθ₀D : ∀ v, D (θ₀ v) =
      (e ⟨b ⟨ι.symm (v : EuclideanSpace ℝ (Fin 2)), hz v⟩, hzA v⟩ : N) := fun v =>
    congrArg Subtype.val (Dh.apply_symm_apply
      ⟨(e ⟨b ⟨ι.symm (v : EuclideanSpace ℝ (Fin 2)), hz v⟩, hzA v⟩ : N),
        image_subset_range _ _ (hzD v)⟩)
  have hθ₀s : ∀ v, θ₀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun v => by
    obtain ⟨w, hw, hwv⟩ := hzD v
    have : θ₀ v = w := hD.injective ((hθ₀D v).trans hwv.symm)
    rwa [this]
  have hθ₀c : Continuous θ₀ := by
    refine Dh.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    refine continuous_subtype_val.comp (e.continuous.comp (Continuous.subtype_mk ?_ _))
    refine continuous_subtype_val.comp (b.continuous.comp (Continuous.subtype_mk ?_ _))
    exact ι.symm.continuous.comp continuous_subtype_val
  let θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun v => ⟨θ₀ v, hθ₀s v⟩
  have hθc : Continuous θ := hθ₀c.subtype_mk _
  have hθinj : Function.Injective θ := by
    intro v v' h
    have h1 : D (θ₀ v) = D (θ₀ v') := congrArg D (congrArg Subtype.val h)
    rw [hθ₀D, hθ₀D] at h1
    have h2 := e.injective (Subtype.ext h1)
    have h2' : ((b ⟨ι.symm (v : EuclideanSpace ℝ (Fin 2)), hz v⟩ : B) : X) =
        (b ⟨ι.symm (v' : EuclideanSpace ℝ (Fin 2)), hz v'⟩ : B) :=
      congrArg (Subtype.val : A → X) h2
    have h3 := b.injective (Subtype.ext h2')
    have h4 : ι.symm (v : EuclideanSpace ℝ (Fin 2)) = ι.symm (v' : EuclideanSpace ℝ (Fin 2)) :=
      congrArg Subtype.val h3
    exact Subtype.ext (ι.symm.injective h4)
  have hcongr : ∀ (x x' : X) (hx : x ∈ A) (hx' : x' ∈ A), x = x' →
      (e ⟨x, hx⟩ : N) = e ⟨x', hx'⟩ := by
    intro x x' hx hx' hxx
    subst hxx
    rfl
  have key : ∀ (z : closedBall (0 : ℂ) 1) (hz1 : ‖(z : ℂ)‖ = 1)
      (hv : ι (z : ℂ) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hzA' : (b z : X) ∈ A),
      D (θ₀ ⟨ι (z : ℂ), hv⟩) = (e ⟨b z, hzA'⟩ : N) := by
    intro z hz1 hv hzA'
    rw [hθ₀D]
    have h1 : (⟨ι.symm (ι (z : ℂ)), hz ⟨ι (z : ℂ), hv⟩⟩ : closedBall (0 : ℂ) 1) = z :=
      Subtype.ext (ι.symm_apply_apply _)
    exact hcongr _ _ _ _ (congrArg (fun t => (b t : X)) h1)
  have hθsurj : Function.Surjective θ := by
    intro w
    have hw1 : D (w : EuclideanSpace ℝ (Fin 2)) ∈ (D '' ball 0 1)ᶜ := fun hmem =>
      (disjoint_image_ball_image_sphere hD.injective).le_bot ⟨hmem, mem_image_of_mem D w.2⟩
    have hxB : ((e.symm ⟨D w, hw1⟩ : A) : X) ∈ B := by
      rw [heb, e.apply_symm_apply]
      exact mem_image_of_mem D w.2
    have hbz : (b (b.symm ⟨(e.symm ⟨D w, hw1⟩ : A), hxB⟩) : X) = (e.symm ⟨D w, hw1⟩ : A) := by
      rw [b.apply_symm_apply]
    have hzA' : (b (b.symm ⟨(e.symm ⟨D w, hw1⟩ : A), hxB⟩) : X) ∈ A := by
      rw [hbz]; exact (e.symm ⟨D w, hw1⟩ : A).2
    have hz1 : ‖((b.symm ⟨(e.symm ⟨D w, hw1⟩ : A), hxB⟩ : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 :=
      (hbA _).1 hzA'
    have hv : ι ((b.symm ⟨(e.symm ⟨D w, hw1⟩ : A), hxB⟩ : closedBall (0 : ℂ) 1) : ℂ) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, ι.norm_map, hz1]
    refine ⟨⟨_, hv⟩, Subtype.ext (hD.injective ?_)⟩
    show D (θ₀ ⟨_, hv⟩) = D w
    rw [key _ hz1 hv hzA']
    have h2 : (⟨b (b.symm ⟨(e.symm ⟨D w, hw1⟩ : A), hxB⟩), hzA'⟩ : A) = e.symm ⟨D w, hw1⟩ :=
      Subtype.ext hbz
    rw [h2, e.apply_symm_apply]
  let Θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ ⟨hθinj, hθsurj⟩) hθc
  let ιb : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ι.toHomeomorph.subtype fun z => by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
      exact (ι.norm_map z).symm ▸ Iff.rfl
  let ψ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ιb.trans (Homeomorph.radialExtensionClosedBall Θ)
  let Dcl : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ ↥(D '' closedBall 0 1) :=
    hD.isEmbedding.homeomorphImage (closedBall 0 1)
  let f₂ : B ≃ₜ ↥(D '' closedBall 0 1) := b.symm.trans (ψ.trans Dcl)
  have hB₁ : IsClosed (D '' ball 0 1)ᶜ := (hD.isOpenMap _ isOpen_ball).isClosed_compl
  have hB₂ : IsClosed (D '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hD.continuous).isClosed
  have hB₁₂ : (D '' ball 0 1)ᶜ ∪ D '' closedBall 0 1 = univ := by
    ext y
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hy : y ∈ D '' ball 0 1
    · exact Or.inr (image_mono ball_subset_closedBall hy)
    · exact Or.inl hy
  have h₁ : ∀ x : A, (x : X) ∈ B ↔ (e x : N) ∈ D '' closedBall 0 1 := fun x => by
    rw [heb, image_closedBall_eq_union]
    exact ⟨Or.inr, fun h => h.resolve_left (e x).2⟩
  have h : ∀ (x : X) (h1 : x ∈ A) (h2 : x ∈ B), (e ⟨x, h1⟩ : N) = f₂ ⟨x, h2⟩ := by
    intro x h1 h2
    have hbz : (b (b.symm ⟨x, h2⟩) : X) = x := by rw [b.apply_symm_apply]
    have hzA' : (b (b.symm ⟨x, h2⟩) : X) ∈ A := by rw [hbz]; exact h1
    have hz1 : ‖((b.symm ⟨x, h2⟩ : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := (hbA _).1 hzA'
    have hv : ι ((b.symm ⟨x, h2⟩ : closedBall (0 : ℂ) 1) : ℂ) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, ι.norm_map, hz1]
    have h3 : (f₂ ⟨x, h2⟩ : N) = D (θ₀ ⟨_, hv⟩) := by
      show D (Homeomorph.radialExtension Θ (ι ((b.symm ⟨x, h2⟩ : closedBall (0 : ℂ) 1) : ℂ))) = _
      rw [Homeomorph.radialExtension_of_mem_sphere Θ ⟨_, hv⟩]
      rfl
    rw [h3, key _ hz1 hv hzA']
    exact hcongr _ _ _ _ hbz.symm
  obtain ⟨Φ, hΦ, -⟩ := exists_homeomorph_of_closedCover hA hB hAB hB₁ hB₂ hB₁₂ e f₂ h₁ h
  exact ⟨Φ, hΦ⟩

end Surface

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M 1} {T : Knot.Tube K}
  {F : Set M} {W : Type*} [TopologicalSpace W] {S : Set W}

/-- A set `F` meets the closed solid torus of a tube exactly in the annulus `S¹ × [0, 1]` between
the knot and the parallel if and only if a point `T (t, w)` of the solid torus lies in `F`
exactly when its disc coordinate `w` is a real number `≥ 0`. -/
theorem inter_closedTube_eq_iff :
    F ∩ T.closedTube = (fun p : ℝ × ℝ => T 0 (p.1, p.2)) '' (univ ×ˢ Icc 0 1) ↔
      ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (T 0 (t, w) ∈ F ↔ w.im = 0 ∧ 0 ≤ w.re) := by
  constructor
  · intro h t w hw
    have hT : T 0 (t, w) ∈ T.closedTube :=
      mem_iUnion.2 ⟨0, (t, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
    constructor
    · intro hF
      have h1 : T 0 (t, w) ∈ F ∩ T.closedTube := ⟨hF, hT⟩
      rw [h] at h1
      obtain ⟨p, ⟨-, hp0, -⟩, hp⟩ := h1
      have h2 : ((p.2 : ℝ) : ℂ) = w := T.disc_eq_of_apply_eq hp
      rw [← h2]
      exact ⟨Complex.ofReal_im _, by simpa using hp0⟩
    · rintro ⟨h1, h2⟩
      have h3 : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h1)
      have hn : w.re ≤ 1 := by
        rw [h3, Complex.norm_real, Real.norm_of_nonneg h2] at hw
        exact hw
      have h4 : T 0 (t, w) ∈ (fun p : ℝ × ℝ => T 0 (p.1, p.2)) '' (univ ×ˢ Icc 0 1) := by
        refine ⟨(t, w.re), ⟨trivial, h2, hn⟩, ?_⟩
        show T 0 (t, ((w.re : ℝ) : ℂ)) = T 0 (t, w)
        rw [← h3]
      rw [← h] at h4
      exact h4.1
  · intro hc
    ext x
    constructor
    · rintro ⟨hx, hxT⟩
      obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hxT
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hn : ‖p.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hp
      obtain ⟨h1, h2⟩ := (hc p.1 p.2 hn).1 hx
      have h3 : p.2 = (p.2.re : ℂ) := Complex.ext rfl (by simpa using h1)
      rw [h3, Complex.norm_real, Real.norm_of_nonneg h2] at hn
      refine ⟨(p.1, p.2.re), ⟨trivial, h2, hn⟩, ?_⟩
      show T 0 (p.1, ((p.2.re : ℝ) : ℂ)) = T 0 p
      rw [← h3]
    · rintro ⟨p, ⟨-, hp0, hp1⟩, rfl⟩
      have hn : ‖((p.2 : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hp0]
        exact hp1
      exact ⟨(hc p.1 p.2 hn).2 ⟨Complex.ofReal_im _, by simpa using hp0⟩,
        mem_iUnion.2 ⟨0, (p.1, (p.2 : ℂ)), ⟨trivial, mem_closedBall_zero_iff.2 hn⟩, rfl⟩⟩

/-- A Seifert surface that is capped off meets the boundary torus of the tube exactly in the
parallel of the tube: inside the solid torus it is the annulus between the knot and the
parallel. -/
theorem IsCappedOff.inter_boundaryTorus_eq (h : IsCappedOff T F S) :
    F ∩ T.boundaryTorus 0 = range fun t : ℝ => T 0 (t, 1) := by
  have hc := inter_closedTube_eq_iff.1 h.2.1
  ext x
  constructor
  · rintro ⟨hx, p, ⟨-, hp⟩, rfl⟩
    have hn : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.1 hp
    obtain ⟨h1, h2⟩ := (hc p.1 p.2 hn.le).1 hx
    have h3 : p.2 = (p.2.re : ℂ) := Complex.ext rfl (by simpa using h1)
    have hw : p.2 = 1 := by
      rw [h3, Complex.norm_real, Real.norm_of_nonneg h2] at hn
      rw [h3, hn, Complex.ofReal_one]
    exact ⟨p.1, by rw [← hw]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(hc t 1 (by simp)).2 ⟨Complex.one_im, by simp⟩, (t, 1), ⟨trivial, by simp⟩, rfl⟩

/-- **Capping off keeps the genus.**  Let `S` be the Seifert surface `F` of a knot, capped off in
the surgery.  Suppose that the part of `F` in the exterior of the knot is a compact connected
orientable surface of genus `g` with one boundary circle, and that its boundary points, the
points without a neighbourhood homeomorphic to an open subset of the plane, are exactly its
points on the boundary torus.  Then `S` is a closed connected orientable surface of genus `g`:
the meridian disc of the new solid torus fills the hole. -/
theorem IsCappedOff.isOfType_of_isOfType {g : ℕ} (h : IsCappedOff T F S)
    (hF : Surface.IsOfType ↥(Subtype.val ⁻¹' F : Set T.exterior) g 1 0)
    (hb : ∀ x : ↥(Subtype.val ⁻¹' F : Set T.exterior),
      ((x : T.exterior) : M) ∈ T.boundaryTorus 0 ↔ ¬ Surface.IsPlanarAt x) :
    Surface.IsOfType S g 0 0 := by
  classical
  have hFT := h.inter_boundaryTorus_eq
  obtain ⟨-, -, j, g', hv, rfl⟩ := h
  rw [← range_tubeCurve_zero_one] at hFT
  obtain ⟨c, hc, hj, hg, -, -, hint, hbd, hmer⟩ := hv
  obtain ⟨D, P, hDo, -, -, hP, ⟨e₀⟩⟩ := hF
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  set Fe : Set T.exterior := Subtype.val ⁻¹' F with hFe
  set cap : Set (closedBall (0 : ℂ) 1 × Circle) := {x | x.2 = 1} with hcap
  have hcF : ∀ u : Circle, c 0 u ∈ Fe := fun u => by
    have h1 : ((c 0 u : T.exterior) : M) ∈ F ∩ T.boundaryTorus 0 := by
      rw [hFT, hc 0 u]; exact mem_range_self u
    exact h1.1
  have hmer' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ∃ u : Circle, g' (z, 1) = j (c 0 u) := by
    intro z hz
    obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = (z : ℂ) :=
      ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
    have hmem : (z, (1 : Circle)) = solidTorusMeridian u := Prod.ext (Subtype.ext hu.symm) rfl
    exact ⟨u, hmem ▸ hmer 0 u⟩
  have hF1 : ∀ y : T.exterior, j y ∈ range g' → (y : M) ∈ T.boundaryTorus 0 := by
    intro y hy
    have h1 : j y ∈ range j ∩ range g' := ⟨mem_range_self y, hy⟩
    rw [hint 0] at h1
    obtain ⟨y', hy', hyy⟩ := h1
    rw [← hj.injective hyy]; exact hy'
  have hF2 : ∀ x : closedBall (0 : ℂ) 1 × Circle, g' x ∈ range j → ‖(x.1 : ℂ)‖ = 1 := by
    intro x hx
    have h1 : g' x ∈ range j ∩ range g' := ⟨hx, mem_range_self x⟩
    rw [hint 0, ← hbd 0] at h1
    obtain ⟨x', hx', hxx⟩ := h1
    rw [← (hg 0).injective hxx]; exact hx'
  have hF3 : ∀ y : T.exterior, y ∈ Fe → (y : M) ∈ T.boundaryTorus 0 →
      ∃ u : Circle, y = c 0 u := by
    intro y hy hyT
    have h1 : (y : M) ∈ F ∩ T.boundaryTorus 0 := ⟨hy, hyT⟩
    rw [hFT] at h1
    obtain ⟨u, hu⟩ := h1
    exact ⟨u, Subtype.ext (hu.symm.trans (hc 0 u).symm)⟩
  have hSj : ∀ w ∈ j '' Fe ∪ g' '' cap, w ∈ range j → w ∈ j '' Fe := by
    rintro w (hw | ⟨x, hx, rfl⟩) hwj
    · exact hw
    · obtain ⟨u, hu⟩ := hmer' x.1 (hF2 x hwj)
      have hx1 : x = (x.1, 1) := Prod.ext rfl hx
      rw [hx1, hu]
      exact mem_image_of_mem j (hcF u)
  have hSg : ∀ w ∈ j '' Fe ∪ g' '' cap, w ∈ range g' → w ∈ g' '' cap := by
    rintro w (⟨y, hy, rfl⟩ | hw) hwg
    · obtain ⟨u, rfl⟩ := hF3 y hy (hF1 y hwg)
      rw [← hmer 0 u]
      exact mem_image_of_mem g' rfl
    · exact hw
  let A : Set ↥(j '' Fe ∪ g' '' cap) := Subtype.val ⁻¹' (j '' Fe)
  let B : Set ↥(j '' Fe ∪ g' '' cap) := Subtype.val ⁻¹' (g' '' cap)
  have hA : IsClosed A := by
    have : A = Subtype.val ⁻¹' (range j) := by
      ext s
      exact ⟨fun hs => image_subset_range _ _ hs, fun hs => hSj s s.2 hs⟩
    rw [this]
    exact hj.isClosed_range.preimage continuous_subtype_val
  have hB : IsClosed B := by
    have : B = Subtype.val ⁻¹' (range g') := by
      ext s
      exact ⟨fun hs => image_subset_range _ _ hs, fun hs => hSg s s.2 hs⟩
    rw [this]
    exact (hg 0).isClosed_range.preimage continuous_subtype_val
  have hAB : A ∪ B = univ := by
    ext s
    simp only [mem_union, mem_univ, iff_true]
    exact s.2
  have hAimg : (Subtype.val : ↥(j '' Fe ∪ g' '' cap) → W) '' A = j '' Fe := by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 subset_union_left
  have hBimg : (Subtype.val : ↥(j '' Fe ∪ g' '' cap) → W) '' B = g' '' cap := by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 subset_union_right
  have hset : ((⋃ i, D i '' ball 0 1) ∪
      ((∅ : Finset (Surface.standard g)) : Set (Surface.standard g)))ᶜ = (D 0 '' ball 0 1)ᶜ := by
    congr 1
    rw [Finset.coe_empty, union_empty]
    ext y
    simp [Fin.exists_fin_one]
  let eA : A ≃ₜ Fe := (IsEmbedding.subtypeVal.homeomorphImage A).trans
    ((Homeomorph.setCongr hAimg).trans (hj.isEmbedding.homeomorphImage Fe).symm)
  have heA : ∀ x : A, j (eA x : T.exterior) = ((x : ↥(j '' Fe ∪ g' '' cap)) : W) := by
    intro x
    have := (hj.isEmbedding.homeomorphImage Fe).apply_symm_apply
      ((Homeomorph.setCongr hAimg) ((IsEmbedding.subtypeVal.homeomorphImage A) x))
    exact congrArg Subtype.val this
  let e : A ≃ₜ ↥(D 0 '' ball 0 1)ᶜ := eA.trans (e₀.trans (Homeomorph.setCongr hset))
  have he : ∀ x : A, (e x : Surface.standard g) = (e₀ (eA x) : Surface.standard g) :=
    fun x => rfl
  have hβ : IsEmbedding (fun z : closedBall (0 : ℂ) 1 => g' (z, 1)) :=
    (hg 0).isEmbedding.comp (isEmbedding_prodMkLeft (1 : Circle))
  have hβr : range (fun z : closedBall (0 : ℂ) 1 => g' (z, 1)) = g' '' cap := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 1), rfl, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, congrArg g' (Prod.ext rfl hx.symm)⟩
  let b : closedBall (0 : ℂ) 1 ≃ₜ B := hβ.toHomeomorph.trans
    ((Homeomorph.setCongr (hβr.trans hBimg.symm)).trans
      (IsEmbedding.subtypeVal.homeomorphImage B).symm)
  have hbv : ∀ z : closedBall (0 : ℂ) 1,
      (((b z : B) : ↥(j '' Fe ∪ g' '' cap)) : W) = g' (z, 1) := by
    intro z
    have := (IsEmbedding.subtypeVal.homeomorphImage B).apply_symm_apply
      ((Homeomorph.setCongr (hβr.trans hBimg.symm)) (hβ.toHomeomorph z))
    exact congrArg Subtype.val this
  have hM : ∀ y : Surface.standard g, Surface.IsPlanarAt y := fun y =>
    Surface.StandardModel.exists_chart g y
  have heb : ∀ x : A, (x : ↥(j '' Fe ∪ g' '' cap)) ∈ B ↔
      (e x : Surface.standard g) ∈ D 0 '' sphere 0 1 := by
    intro x
    have h1 : (x : ↥(j '' Fe ∪ g' '' cap)) ∈ B ↔
        ((eA x : T.exterior) : M) ∈ T.boundaryTorus 0 := by
      constructor
      · intro hx
        apply hF1
        rw [heA x]
        exact image_subset_range _ _ hx
      · intro hx
        obtain ⟨u, hu⟩ := hF3 _ (eA x).2 hx
        show ((x : ↥(j '' Fe ∪ g' '' cap)) : W) ∈ g' '' cap
        rw [← heA x, hu, ← hmer 0 u]
        exact mem_image_of_mem g' rfl
    rw [h1, hb (eA x), ← Surface.isPlanarAt_homeomorph_iff e₀,
      Surface.not_isPlanarAt_compl_discs_iff D _ hM (fun i => (hDo i).continuous)
        (Finset.finite_toSet _) (e₀ (eA x)), he x]
    simp [Fin.exists_fin_one]
  have hbA : ∀ z : closedBall (0 : ℂ) 1,
      ((b z : B) : ↥(j '' Fe ∪ g' '' cap)) ∈ A ↔ ‖(z : ℂ)‖ = 1 := by
    intro z
    show (((b z : B) : ↥(j '' Fe ∪ g' '' cap)) : W) ∈ j '' Fe ↔ _
    rw [hbv z]
    constructor
    · intro hz
      exact hF2 (z, 1) (image_subset_range _ _ hz)
    · intro hz
      obtain ⟨u, hu⟩ := hmer' z hz
      rw [hu]
      exact mem_image_of_mem j (hcF u)
  obtain ⟨Φ, -⟩ := Surface.exists_homeomorph_of_cap (hDo 0) hA hB hAB e b heb hbA
  exact Surface.isOfType_of_homeomorph_standard Φ

end Manifold3
