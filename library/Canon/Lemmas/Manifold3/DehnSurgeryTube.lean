/-
Dehn surgery as a glued space, and its dependence on the tube.
-/
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.DehnFillingBoundary

/-!
# Dehn surgery: the glued space, and changes of the tube

* `Manifold3.isDehnFillingGluing_gluedSpace_of_unique`: the space obtained by gluing a solid torus
  to a space `N` along a closed embedding of the torus is a Dehn filling of `N`, for any index
  type with one element.
* `Manifold3.isDehnSurgery_iff_nonempty_homeomorph_gluedSpace`: for a knot in a second countable
  Hausdorff 3-manifold, the results of a surgery are the spaces homeomorphic to the space
  obtained by gluing a solid torus to the exterior along a homeomorphism of the boundary tori
  that carries the meridian to the surgery curve;
  `Manifold3.IsDehnSurgery.nonempty_homeomorph_gluedSpace` is the direction that holds in every
  Hausdorff 3-manifold.
* `Manifold3.isDehnSurgery_iff_of_homeomorph`: the surgery is invariant under homeomorphisms of
  the manifold; `Manifold3.isDehnSurgery_congr`: it depends only on the open tube, the boundary
  tori and the surgery curves.
* `Manifold3.isDehnSurgery_iff_of_twist`, `Manifold3.isDehnSurgery_iff_of_conj`,
  `Manifold3.isDehnSurgery_iff_of_reverse`: twisting the tube `k` times changes the coefficient
  `p/q` to `(p + k q)/q`, mirroring the discs of the tube changes it to `-p/q`, and reversing
  the direction of the components does not change it.
-/

open scoped Manifold
open Set Metric Topology

namespace Manifold3

/-- The space obtained from the disjoint union of a space `N` and the solid torus `D² × S¹` by
identifying each point `(u, v)` of the boundary torus `∂D² × S¹` with `τ (u, v)`, for a closed
embedding `τ` of the torus into `N`, is a Dehn filling of `N` along the torus `τ (S¹ × S¹)` with
slope the curve `u ↦ τ (u, 1)`; the gluing maps are the two inclusions. -/
theorem isDehnFillingGluing_gluedSpace_of_unique {ι : Type*} [Unique ι] {N : Type*}
    [TopologicalSpace N] {τ : Circle × Circle → N} (hτ : IsClosedEmbedding τ) :
    IsDehnFillingGluing (GluedSpace.inl τ torusToSolidTorus)
      (fun _ : ι => GluedSpace.inr τ torusToSolidTorus) (fun _ => range τ)
      (fun _ u => τ (u, 1)) := by
  have hb : IsClosedEmbedding torusToSolidTorus :=
    ⟨isEmbedding_torusToSolidTorus, by
      rw [range_torusToSolidTorus]
      exact isClosed_eq (by fun_prop) continuous_const⟩
  refine ⟨GluedSpace.isClosedEmbedding_inl hτ hb, fun _ => GluedSpace.isClosedEmbedding_inr hτ hb,
    fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_,
    fun _ u => (GluedSpace.inl_seam (u, 1)).symm⟩
  · rw [iUnion_const]
    refine eq_univ_of_forall fun x => ?_
    rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl (mem_range_self p)
    · exact Or.inr (mem_range_self q)
  · ext x
    constructor
    · rintro ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
      obtain ⟨y, rfl, -⟩ :=
        (GluedSpace.inl_eq_inr_iff hτ.injective hb.injective).mp hq.symm
      exact ⟨τ y, mem_range_self y, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨mem_range_self _, ⟨torusToSolidTorus y, (GluedSpace.inl_seam y).symm⟩⟩
  · rw [← range_torusToSolidTorus]
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨τ y, mem_range_self y, GluedSpace.inl_seam y⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨torusToSolidTorus y, mem_range_self y, (GluedSpace.inl_seam y).symm⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L L' : Knot.Link (𝓡 3) M n}

/-- The space obtained by gluing a solid torus to the exterior of a knot, along a homeomorphism
`φ` from the torus `∂D² × S¹` onto the boundary torus of a tube which carries the meridian
`∂D² × {1}` to the surgery curve of the coefficient `p/q`, is a Dehn filling of the exterior
with that surgery curve as slope, as soon as the exterior is a 3-manifold with the boundary torus
in its boundary. -/
theorem isDehnFilling_gluedSpace_tubeCurve {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) (p q : ℤ)
    {φ : Circle × Circle → T.exterior} (hφ : IsClosedEmbedding φ)
    (hrange : range φ = Subtype.val ⁻¹' T.boundaryTorus 0)
    (hcurve : ∀ u, (φ (u, 1) : M) = tubeCurve T 0 p q u)
    (hN : TopManifold.IsTopologicalManifold 3 T.exterior)
    (hT : (Subtype.val ⁻¹' T.boundaryTorus 0 : Set T.exterior) ⊆
      TopManifold.boundary 3 T.exterior) :
    IsDehnFilling T.exterior (fun i : Fin 1 => Subtype.val ⁻¹' T.boundaryTorus i)
      (fun i u => ⟨tubeCurve T i p q u, tubeCurve_mem_exterior T i p q u⟩)
      (GluedSpace φ torusToSolidTorus) := by
  have h : IsDehnFilling T.exterior (fun _ : Fin 1 => range φ) (fun _ u => φ (u, 1))
      (GluedSpace φ torusToSolidTorus) :=
    (isDehnFillingGluing_gluedSpace_of_unique hφ).isDehnFilling_of_subset_boundary hN
      fun _ => hrange ▸ hT
  have e1 : (fun _ : Fin 1 => range φ) = fun i => Subtype.val ⁻¹' T.boundaryTorus i :=
    funext fun i => by rw [hrange, Subsingleton.elim i 0]
  have e2 : (fun (_ : Fin 1) u => φ (u, 1)) =
      fun i u => ⟨tubeCurve T i p q u, tubeCurve_mem_exterior T i p q u⟩ := by
    funext i u
    exact Subtype.ext (by rw [hcurve, Subsingleton.elim i 0])
  rwa [e1, e2] at h

/-- A result of a Dehn surgery on a knot in a Hausdorff 3-manifold is homeomorphic to the space
obtained from the disjoint union of the exterior and the solid torus `D² × S¹` by identifying
each boundary point `(u, v)` of the solid torus with `φ (u, v)`, for any homeomorphism `φ` from
the torus `∂D² × S¹` onto the boundary torus of the tube which carries the meridian `∂D² × {1}`
to the surgery curve of the coefficient `p/q`. -/
theorem IsDehnSurgery.nonempty_homeomorph_gluedSpace [T2Space M] {K : Knot.Link (𝓡 3) M 1}
    {T : Knot.Tube K} {p q : ℤ} {W : Type*} [TopologicalSpace W]
    (h : IsDehnSurgery T (fun _ => p) (fun _ => q) W) {φ : Circle × Circle → T.exterior}
    (hφ : IsEmbedding φ) (hrange : range φ = Subtype.val ⁻¹' T.boundaryTorus 0)
    (hcurve : ∀ u, (φ (u, 1) : M) = tubeCurve T 0 p q u) :
    Nonempty (GluedSpace φ torusToSolidTorus ≃ₜ W) := by
  rw [isDehnSurgery_iff] at h
  exact IsDehnFilling.nonempty_homeomorph
    (isDehnFilling_gluedSpace_tubeCurve T p q (hφ.continuous.isClosedEmbedding hφ.injective)
      hrange hcurve h.isTopologicalManifold (h.subset_boundary 0)) h

/-- Dehn surgery on a knot as a glued space. Let `φ` be a homeomorphism from the torus
`∂D² × S¹` onto the boundary torus of a tube of a knot in a second countable Hausdorff
3-manifold which carries the meridian `∂D² × {1}` to the surgery curve of the coefficient `p/q`.
Then the results of the surgery are exactly the spaces homeomorphic to the space obtained from
the disjoint union of the exterior and the solid torus `D² × S¹` by identifying each boundary
point `(u, v)` of the solid torus with `φ (u, v)`. -/
theorem isDehnSurgery_iff_nonempty_homeomorph_gluedSpace [T2Space M] [SecondCountableTopology M]
    {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) (p q : ℤ) (φ : Circle × Circle → T.exterior)
    (hφ : IsEmbedding φ) (hrange : range φ = Subtype.val ⁻¹' T.boundaryTorus 0)
    (hcurve : ∀ u, (φ (u, 1) : M) = tubeCurve T 0 p q u) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T (fun _ => p) (fun _ => q) W ↔
      Nonempty (GluedSpace φ torusToSolidTorus ≃ₜ W) := by
  refine ⟨fun h => h.nonempty_homeomorph_gluedSpace hφ hrange hcurve, fun ⟨e⟩ => ?_⟩
  rw [isDehnSurgery_iff]
  exact IsDehnFilling.of_homeomorph_right e
    (isDehnFilling_gluedSpace_tubeCurve T p q (hφ.continuous.isClosedEmbedding hφ.injective)
      hrange hcurve T.isTopologicalManifold_exterior fun _ hy => T.mem_boundary_exterior hy)

/-- Dehn surgery is carried along by homeomorphisms: let `h` be a homeomorphism from `M` onto a
3-manifold `M'` which carries the open tube and the boundary tori of a tube `T` in `M` onto those
of a tube `T'` in `M'`, and the surgery curves of `T` for the coefficients `p i / q i` to those of
`T'` for the coefficients `p' i / q' i`. Then a result of the surgery along `T` is a result of the
surgery along `T'`. -/
theorem IsDehnSurgery.of_ambient_homeomorph {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {L' : Knot.Link (𝓡 3) M' n} {T : Knot.Tube L}
    {T' : Knot.Tube L'} {p q p' q' : Fin n → ℤ} {W : Type*} [TopologicalSpace W]
    (hs : IsDehnSurgery T p q W) (h : M ≃ₜ M')
    (hopen : ∀ x, h x ∈ T'.openTube ↔ x ∈ T.openTube)
    (htorus : ∀ i x, h x ∈ T'.boundaryTorus i ↔ x ∈ T.boundaryTorus i)
    (hcurve : ∀ i u, tubeCurve T' i (p' i) (q' i) u = h (tubeCurve T i (p i) (q i) u)) :
    IsDehnSurgery T' p' q' W := by
  obtain ⟨c, hc, hfill⟩ := hs
  let e : T.exterior ≃ₜ T'.exterior := h.subtype fun x => not_congr (hopen x).symm
  have he : ∀ x, ((e x : T'.exterior) : M') = h x := fun _ => rfl
  refine ⟨fun i u => e (c i u), fun i u => ?_, ?_⟩
  · rw [he, hc, hcurve]
  · have h' := IsDehnFilling.of_homeomorph e hfill
    have hT : (fun i => e '' (Subtype.val ⁻¹' T.boundaryTorus i)) =
        fun i => Subtype.val ⁻¹' T'.boundaryTorus i := by
      funext i
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_preimage, he]
        exact (htorus i x).2 hx
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        rw [mem_preimage, ← htorus, ← he, e.apply_symm_apply]
        exact hy
    rwa [hT] at h'

/-- Dehn surgery is invariant under homeomorphisms: if a homeomorphism `h` from `M` onto a
3-manifold `M'` carries a tube `T` in `M` to a tube `T'` in `M'`, `T' i x = h (T i x)`, then the
surgeries along `T` and along `T'` with the same coefficients have the same results. -/
theorem isDehnSurgery_iff_of_homeomorph {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {L' : Knot.Link (𝓡 3) M' n} {T : Knot.Tube L}
    {T' : Knot.Tube L'} (h : M ≃ₜ M') (hT : ∀ i x, T' i x = h (T i x)) (p q : Fin n → ℤ)
    (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T' p q W ↔ IsDehnSurgery T p q W := by
  have himage : ∀ (i : Fin n) (S : Set (ℝ × ℂ)) (x : M), h x ∈ T' i '' S ↔ x ∈ T i '' S := by
    intro i S x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, hy, h.injective ((hT i y).symm.trans hxy)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, hT i y⟩
  have hopen : ∀ x, h x ∈ T'.openTube ↔ x ∈ T.openTube := fun x => by
    simp only [Knot.Tube.openTube, mem_iUnion, himage]
  have hopen' : ∀ y, h.symm y ∈ T.openTube ↔ y ∈ T'.openTube := fun y => by
    rw [← hopen, h.apply_symm_apply]
  have htorus' : ∀ i y, h.symm y ∈ T.boundaryTorus i ↔ y ∈ T'.boundaryTorus i := fun i y => by
    simp only [Knot.Tube.boundaryTorus, ← himage i, h.apply_symm_apply]
  refine ⟨fun hs => hs.of_ambient_homeomorph h.symm hopen' htorus' fun i u => ?_,
    fun hs => hs.of_ambient_homeomorph h hopen (fun i x => himage i _ x) fun i u => ?_⟩
  · simp only [tubeCurve]
    rw [hT, h.symm_apply_apply]
  · simp only [tubeCurve]
    rw [hT]

/-- The Dehn surgery depends only on the open tube, the boundary tori and the surgery curves. -/
theorem isDehnSurgery_congr {T : Knot.Tube L} {T' : Knot.Tube L'} {p q p' q' : Fin n → ℤ}
    (hopen : T'.openTube = T.openTube) (htorus : ∀ i, T'.boundaryTorus i = T.boundaryTorus i)
    (hcurve : ∀ i u, tubeCurve T' i (p' i) (q' i) u = tubeCurve T i (p i) (q i) u)
    (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T' p' q' W ↔ IsDehnSurgery T p q W :=
  ⟨fun h => h.of_ambient_homeomorph (Homeomorph.refl M) (fun x => by rw [hopen]; rfl)
      (fun i x => by rw [htorus]; rfl) fun i u => (hcurve i u).symm,
    fun h => h.of_ambient_homeomorph (Homeomorph.refl M) (fun x => by rw [hopen]; rfl)
      (fun i x => by rw [htorus]; rfl) hcurve⟩

/-- If a map `f'` of `ℝ × ℂ` is a map `f` after a bijection `g` of `ℝ × ℂ` that preserves the
norm of the second coordinate, the two maps have the same image on `ℝ × S`, for every set `S` of
complex numbers given by a condition on the norm. -/
private theorem image_prod_eq {X : Type*} {f f' : ℝ × ℂ → X} {g g' : ℝ × ℂ → ℝ × ℂ}
    (h : ∀ x, f' x = f (g x)) (hg : ∀ x, ‖(g x).2‖ = ‖x.2‖) (hg' : ∀ x, g (g' x) = x)
    {S : Set ℂ} (hS : ∀ w w' : ℂ, ‖w‖ = ‖w'‖ → w ∈ S → w' ∈ S) :
    f' '' (univ ×ˢ S) = f '' (univ ×ˢ S) := by
  ext y
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact ⟨g x, ⟨mem_univ _, hS _ _ (hg x).symm hx⟩, (h x).symm⟩
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    refine ⟨g' x, ⟨mem_univ _, hS _ _ ?_ hx⟩, ?_⟩
    · rw [← hg (g' x), hg']
    · rw [h, hg']

/-- Reparametrised tubes. Let the tube `T'` be the tube `T` after bijections `g i` of `ℝ × ℂ`
that preserve the norm of the disc coordinate and carry the curve `(q' i θ, e^{i p' i θ})` to the
curve `(q i θ, e^{i p i θ})`. Then the surgery along `T'` with coefficients `p' i / q' i` is the
surgery along `T` with coefficients `p i / q i`. -/
theorem isDehnSurgery_iff_of_comp {T : Knot.Tube L} {T' : Knot.Tube L'}
    {g g' : Fin n → ℝ × ℂ → ℝ × ℂ} (h : ∀ i x, T' i x = T i (g i x))
    (hg : ∀ i x, ‖(g i x).2‖ = ‖x.2‖) (hg' : ∀ i x, g i (g' i x) = x) {p q p' q' : Fin n → ℤ}
    (hcurve : ∀ i (u : Circle), g i (q' i * Complex.arg (u : ℂ), ((u ^ p' i : Circle) : ℂ)) =
      (q i * Complex.arg (u : ℂ), ((u ^ p i : Circle) : ℂ)))
    (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T' p' q' W ↔ IsDehnSurgery T p q W := by
  refine isDehnSurgery_congr ?_ (fun i => ?_) (fun i u => ?_) W
  · exact iUnion_congr fun i => image_prod_eq (h i) (hg i) (hg' i) fun w w' hw hw1 => by
      rw [mem_ball_zero_iff] at hw1 ⊢
      rwa [← hw]
  · exact image_prod_eq (h i) (hg i) (hg' i) fun w w' hw hw1 => by
      rw [mem_sphere_zero_iff_norm] at hw1 ⊢
      rwa [← hw]
  · simp only [tubeCurve]
    rw [h, hcurve]

/-- A power of a point of the circle, in terms of its argument. -/
private theorem coe_zpow_eq_exp (u : Circle) (m : ℤ) :
    ((u ^ m : Circle) : ℂ) = Complex.exp (m * Complex.arg (u : ℂ) * Complex.I) := by
  conv_lhs => rw [← Circle.exp_arg u, ← Circle.exp_intCast_mul, Circle.coe_exp]
  push_cast
  rfl

/-- Change of longitude. If the tube `T'` is the tube `T` twisted `k i` times around the `i`-th
component, `T' i (t, w) = T i (t, e^{i k_i t} w)`, so that its parallels are those of `T` plus
`k i` meridians, then the surgery with coefficients `p i / q i` measured in `T'` is the surgery
with coefficients `(p i + k i q i) / q i` measured in `T`. -/
theorem isDehnSurgery_iff_of_twist {T T' : Knot.Tube L} (k : Fin n → ℤ)
    (hT : ∀ i t w, T' i (t, w) = T i (t, Complex.exp (k i * t * Complex.I) * w))
    (p q : Fin n → ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T' p q W ↔ IsDehnSurgery T (fun i => p i + k i * q i) q W := by
  refine isDehnSurgery_iff_of_comp
    (g := fun i x => (x.1, Complex.exp (k i * x.1 * Complex.I) * x.2))
    (g' := fun i x => (x.1, Complex.exp (-(k i * x.1 * Complex.I)) * x.2))
    (fun i x => hT i x.1 x.2) (fun i x => ?_) (fun i x => ?_) (fun i u => ?_) W
  · have h1 : ((k i : ℂ) * (x.1 : ℂ) * Complex.I) = ((k i * x.1 : ℝ) : ℂ) * Complex.I := by
      push_cast
      rfl
    rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul]
  · refine Prod.ext rfl ?_
    show Complex.exp (k i * x.1 * Complex.I) * (Complex.exp (-(k i * x.1 * Complex.I)) * x.2) =
      x.2
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · refine Prod.ext rfl ?_
    show Complex.exp (k i * ((q i * Complex.arg (u : ℂ) : ℝ) : ℂ) * Complex.I) *
      ((u ^ p i : Circle) : ℂ) = ((u ^ (p i + k i * q i) : Circle) : ℂ)
    rw [coe_zpow_eq_exp, coe_zpow_eq_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Mirror image. If the tube `T'` is the tube `T` with the disc coordinate conjugated,
`T' i (t, w) = T i (t, conj w)`, then the surgery with coefficients `p i / q i` measured in `T'`
is the surgery with coefficients `-p i / q i` measured in `T`. -/
theorem isDehnSurgery_iff_of_conj {T T' : Knot.Tube L}
    (hT : ∀ i t w, T' i (t, w) = T i (t, (starRingEnd ℂ) w))
    (p q : Fin n → ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T' p q W ↔ IsDehnSurgery T (fun i => -p i) q W := by
  refine isDehnSurgery_iff_of_comp
    (g := fun _ x => (x.1, (starRingEnd ℂ) x.2)) (g' := fun _ x => (x.1, (starRingEnd ℂ) x.2))
    (fun i x => hT i x.1 x.2) (fun i x => ?_) (fun i x => ?_) (fun i u => ?_) W
  · exact RCLike.norm_conj x.2
  · exact Prod.ext rfl (Complex.conj_conj x.2)
  · refine Prod.ext rfl ?_
    show (starRingEnd ℂ) ((u ^ p i : Circle) : ℂ) = ((u ^ (-p i) : Circle) : ℂ)
    rw [zpow_neg, Circle.coe_inv_eq_conj]

/-- Independence of the direction of the components. If the tube `T'`, around a link `L'`, is
the tube `T` run backwards, `T' i (t, w) = T i (-t, conj w)`, then the surgeries measured in `T'`
and in `T` with the same coefficients agree. -/
theorem isDehnSurgery_iff_of_reverse {T : Knot.Tube L} {T' : Knot.Tube L'}
    (hT : ∀ i t w, T' i (t, w) = T i (-t, (starRingEnd ℂ) w))
    (p q : Fin n → ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T' p q W ↔ IsDehnSurgery T p q W := by
  have h1 : IsDehnSurgery T' p q W ↔ IsDehnSurgery T (fun i => -p i) (fun i => -q i) W := by
    refine isDehnSurgery_iff_of_comp
      (g := fun _ x => (-x.1, (starRingEnd ℂ) x.2)) (g' := fun _ x => (-x.1, (starRingEnd ℂ) x.2))
      (fun i x => hT i x.1 x.2) (fun i x => ?_) (fun i x => ?_) (fun i u => ?_) W
    · exact RCLike.norm_conj x.2
    · exact Prod.ext (neg_neg x.1) (Complex.conj_conj x.2)
    · refine Prod.ext ?_ ?_
      · show -((q i : ℝ) * Complex.arg (u : ℂ)) = ((-q i : ℤ) : ℝ) * Complex.arg (u : ℂ)
        push_cast
        ring
      · show (starRingEnd ℂ) ((u ^ p i : Circle) : ℂ) = ((u ^ (-p i) : Circle) : ℂ)
        rw [zpow_neg, Circle.coe_inv_eq_conj]
  rw [h1]
  exact ⟨fun h => h.of_neg fun i => Or.inr ⟨by simp, by simp⟩,
    fun h => h.of_neg fun i => Or.inr ⟨rfl, rfl⟩⟩

end Manifold3
