/-
The honest skein triple of `Canon.Skein.HonestTriple` read in the cube `[-1, 1]³` of `ℝ³`, images
of framed links under homeomorphisms, and ambient isotopy.
-/
import Canon.Skein.HonestTriple
import Canon.Lemmas.Topology.ConeExtension
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The honest triple in the cube

`Canon.Skein.HonestTriple` builds three framed links `LxFull`, `La`, `Lb` of `ℝ³` which coincide
outside the cube `[-1, 1]³` and are a crossing and its two smoothings inside.  This file restates
these facts for subsets of `ℝ³`, without the cube as a subtype, and collects the tools used to
move framed links around.

* `ContinuousLinearMap.isOrientationPreservingAt_iff_det_pos_of_normedSpace`: on a
  finite-dimensional normed space a linear map preserves orientation exactly when its
  determinant is positive.
* `Canon.Skein.mirror`, `Canon.Skein.shear`: the reflection `z ↦ -z` of `ℝ³` and a shear of `ℝ³`
  which is the identity on the slab `z ≤ 1`.
* `Canon.Skein.FramedLink.image`: the image of a framed link under a homeomorphism.
* `Canon.Skein.AmbientIsotopic.refl`, `Canon.Skein.AmbientIsotopic.trans`,
  `Canon.Skein.AmbientIsotopic.image_homeomorph`: ambient isotopy is reflexive, transitive and
  carried along by homeomorphisms.
* `Canon.Skein.HonestPort.cube_inter_ribbon_LxFull` and its companions: the honest triple inside
  and outside the cube.
-/

open Set Topology Filter

/-- On a finite-dimensional real normed space, a linear map preserves orientation at a point
if and only if its determinant is positive. -/
theorem ContinuousLinearMap.isOrientationPreservingAt_iff_det_pos_of_normedSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (x : E) :
    IsOrientationPreservingAt L x ↔ 0 < L.det := by
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let L' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (T : E →L[ℝ] _).comp (L.comp (T.symm : _ →L[ℝ] E))
  have hdet : L'.det = L.det := LinearMap.det_conj (L : E →ₗ[ℝ] E) T.toLinearEquiv
  rw [← isOrientationPreservingAt_conj_iff T, ← hdet,
    ← L'.isOrientationPreservingAt_iff_det_pos (T x)]
  rfl

namespace Canon.Skein

/-- The reflection `(x, y, z) ↦ (x, y, -z)` of `ℝ³`, as a linear homeomorphism. -/
def mirror : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ))

/-- The reflection changes the sign of the third coordinate. -/
theorem mirror_apply (p : ℝ × ℝ × ℝ) : mirror p = (p.1, p.2.1, -p.2.2) :=
  rfl

/-- The reflection is an involution. -/
theorem mirror_mirror (p : ℝ × ℝ × ℝ) : mirror (mirror p) = p := by
  simp [mirror_apply]

/-- The reflection has determinant `-1`. -/
theorem det_mirror : (mirror : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).det = -1 := by
  have h : ((mirror : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) =
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
        ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap ((-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))) := by
    ext <;> simp [mirror]
  show LinearMap.det _ = -1
  rw [h, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
    Module.finrank_self]
  norm_num

/-- The reflection of `ℝ³` preserves orientation at no point. -/
theorem not_isOrientationPreservingAt_mirror (p : ℝ × ℝ × ℝ) :
    ¬ IsOrientationPreservingAt mirror p := by
  intro h
  have h1 := (ContinuousLinearMap.isOrientationPreservingAt_iff_det_pos_of_normedSpace
    (mirror : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) p).1 h
  rw [det_mirror] at h1
  norm_num at h1

/-- The shear `(x, y, z) ↦ (x, y + max 0 (z - 1), z)` of `ℝ³`: a homeomorphism which is the
identity on the slab `z ≤ 1`. -/
def shear : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun p := (p.1, p.2.1 + max 0 (p.2.2 - 1), p.2.2)
  invFun p := (p.1, p.2.1 - max 0 (p.2.2 - 1), p.2.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The formula of the shear. -/
theorem shear_apply (p : ℝ × ℝ × ℝ) : shear p = (p.1, p.2.1 + max 0 (p.2.2 - 1), p.2.2) :=
  rfl

/-- The shear fixes the points of the slab `z ≤ 1`. -/
theorem shear_of_le {p : ℝ × ℝ × ℝ} (h : p.2.2 ≤ 1) : shear p = p := by
  rw [shear_apply, max_eq_left (by linarith), add_zero]

/-- A point of `ℝ³` lies in the cube `[-1, 1]³` when its three coordinates are at most `1` in
absolute value. -/
theorem mem_cube_iff (p : ℝ × ℝ × ℝ) :
    p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 ↔ |p.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ |p.2.2| ≤ 1 := by
  obtain ⟨x, y, z⟩ := p
  simp only [mem_Icc, Prod.le_def, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one,
    abs_le]
  tauto

/-- The interior of the cube `[-1, 1]³` is the open cube. -/
theorem mem_interior_cube_iff (p : ℝ × ℝ × ℝ) :
    p ∈ interior (Icc (-1 : ℝ × ℝ × ℝ) 1) ↔ |p.1| < 1 ∧ |p.2.1| < 1 ∧ |p.2.2| < 1 := by
  have h : Icc (-1 : ℝ × ℝ × ℝ) 1 = Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    ext ⟨x, y, z⟩
    simp only [mem_Icc, Prod.le_def, Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one,
      mem_prod]
    tauto
  rw [h, interior_prod_eq, interior_prod_eq, interior_Icc]
  simp only [mem_prod, mem_Ioo, abs_lt]

/-- The shear fixes the points of the cube. -/
theorem shear_of_mem_cube {p : ℝ × ℝ × ℝ} (h : p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1) : shear p = p :=
  shear_of_le (abs_le.1 ((mem_cube_iff p).1 h).2.2).2

/-- The shear maps the cube onto itself. -/
theorem shear_image_cube : shear '' Icc (-1 : ℝ × ℝ × ℝ) 1 = Icc (-1 : ℝ × ℝ × ℝ) 1 := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [shear_of_mem_cube hq]
  · exact fun hp => ⟨p, hp, shear_of_mem_cube hp⟩

/-- In the cube, the image of a subset of `ℝ³` under the shear is the subset. -/
theorem cube_inter_shear_image (S : Set (ℝ × ℝ × ℝ)) :
    Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ shear '' S = Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ S := by
  ext p
  constructor
  · rintro ⟨hp, q, hq, rfl⟩
    have hz : q.2.2 ≤ 1 := (abs_le.1 ((mem_cube_iff _).1 hp).2.2).2
    rw [shear_of_le hz] at hp ⊢
    exact ⟨hp, hq⟩
  · rintro ⟨hp, hpS⟩
    exact ⟨hp, p, hpS, shear_of_mem_cube hp⟩

/-- The reflection maps the cube onto itself. -/
theorem mirror_image_cube : mirror '' Icc (-1 : ℝ × ℝ × ℝ) 1 = Icc (-1 : ℝ × ℝ × ℝ) 1 := by
  have key : ∀ p : ℝ × ℝ × ℝ, p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 →
      mirror p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
    intro p hp
    rw [mem_cube_iff] at hp ⊢
    rw [mirror_apply]
    exact ⟨hp.1, hp.2.1, by simpa using hp.2.2⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact key q hq
  · exact fun hp => ⟨mirror p, key p hp, mirror_mirror p⟩

variable {M : Type*} [TopologicalSpace M]

/-- The image of a framed link under a homeomorphism of the ambient space. -/
noncomputable def FramedLink.image (L : FramedLink M ∅) (h : M ≃ₜ M) : FramedLink M ∅ where
  n := L.n
  toFun := (h : C(M, M)).comp L.toFun
  isEmbedding := h.isEmbedding.comp L.isEmbedding
  notMem _ := notMem_empty _
  tame := by
    obtain ⟨T, hT, hT0⟩ := L.tame
    exact ⟨(h : C(M, M)).comp T, h.isEmbedding.comp hT, fun x u hu => congrArg h (hT0 x u hu)⟩

/-- The ribbon of the image of a framed link is the image of its ribbon. -/
theorem FramedLink.ribbon_image (L : FramedLink M ∅) (h : M ≃ₜ M) :
    (L.image h).ribbon = h '' L.ribbon :=
  range_comp h L.toFun

/-- The image of a framed link has as many components as the link. -/
theorem FramedLink.n_image (L : FramedLink M ∅) (h : M ≃ₜ M) : (L.image h).n = L.n :=
  rfl

/-- Outside the image of a set under `h ∘ φ`, the image of a framed link under the homeomorphism
`h` is the image of what the link has outside the image of the set under `φ`. -/
theorem FramedLink.ribbon_image_diff (L : FramedLink M ∅) (h : M ≃ₜ M) {X : Type*} (φ : X → M)
    (C : Set X) : (L.image h).ribbon \ (h ∘ φ) '' C = h '' (L.ribbon \ φ '' C) := by
  rw [ribbon_image, image_comp, image_sdiff h.injective]

/-- The preimage under `h ∘ φ` of the image of a framed link under the homeomorphism `h` is the
preimage of the link under `φ`. -/
theorem FramedLink.preimage_ribbon_image (L : FramedLink M ∅) (h : M ≃ₜ M) {X : Type*}
    (φ : X → M) : (h ∘ φ) ⁻¹' (L.image h).ribbon = φ ⁻¹' L.ribbon := by
  rw [ribbon_image, preimage_comp, h.injective.preimage_image]

/-- Outside the image of a set under the homeomorphism `h`, the image of a framed link under
`h` is the image of what the link has outside the set. -/
theorem FramedLink.ribbon_image_diff_image (L : FramedLink M ∅) (h : M ≃ₜ M) (C : Set M) :
    (L.image h).ribbon \ h '' C = h '' (L.ribbon \ C) := by
  rw [ribbon_image, image_sdiff h.injective]

/-- The preimage under the homeomorphism `h` of the image of a framed link under `h` is the
link. -/
theorem FramedLink.preimage_ribbon_image_self (L : FramedLink M ∅) (h : M ≃ₜ M) :
    h ⁻¹' (L.image h).ribbon = L.ribbon := by
  rw [ribbon_image, h.injective.preimage_image]

/-- There is a framed link without components, whose ribbon is empty. -/
theorem FramedLink.exists_ribbon_eq_empty (M : Type*) [TopologicalSpace M] :
    ∃ L : FramedLink M ∅, L.n = 0 ∧ L.ribbon = ∅ :=
  ⟨{ n := 0
     toFun := ⟨fun x => x.1.elim0, (IsOpenEmbedding.of_isEmpty _).continuous⟩
     isEmbedding := IsEmbedding.of_subsingleton _
     notMem := fun x => x.1.elim0
     tame := ⟨⟨fun x => x.1.elim0, (IsOpenEmbedding.of_isEmpty _).continuous⟩,
       IsEmbedding.of_subsingleton _, fun x => x.1.elim0⟩ }, rfl, range_eq_empty _⟩

/-- Ambient isotopy of subsets is carried along by a homeomorphism of the ambient space. -/
theorem AmbientIsotopic.image_homeomorph (h : M ≃ₜ M) {S T : Set M}
    (hST : AmbientIsotopic M ∅ S T) : AmbientIsotopic M ∅ (h '' S) (h '' T) := by
  obtain ⟨φ, ⟨H⟩, rfl⟩ := hST
  refine ⟨(h : C(M, M)).comp (φ.comp (h.symm : C(M, M))),
    ⟨⟨⟨⟨fun q => h (H (q.1, h.symm q.2)), by fun_prop⟩, fun x => ?_, fun x => ?_⟩, fun t => ?_⟩⟩,
    ?_⟩
  · show h (H (0, h.symm x)) = x
    rw [H.apply_zero]
    exact h.apply_symm_apply x
  · show h (H (1, h.symm x)) = h (φ (h.symm x))
    rw [H.apply_one]
  · obtain ⟨⟨e, he⟩, -⟩ := H.prop' t
    refine ⟨⟨h.symm.trans (e.trans h), funext fun x => ?_⟩, fun x hx => hx.elim⟩
    show h (e (h.symm x)) = h (H (t, h.symm x))
    rw [he]
    rfl
  · rw [image_image, image_image]
    refine image_congr fun x _ => ?_
    show h (φ (h.symm (h x))) = h (φ x)
    rw [h.symm_apply_apply]

/-- Isotopy of framed links is carried along by a homeomorphism of the ambient space. -/
theorem FramedLink.Isotopic.image {K L : FramedLink M ∅} (hKL : K.Isotopic L) (h : M ≃ₜ M) :
    (K.image h).Isotopic (L.image h) := by
  have := AmbientIsotopic.image_homeomorph h hKL
  rwa [← FramedLink.ribbon_image, ← FramedLink.ribbon_image] at this

variable {bdry : Set M}

/-- Every subset is ambient isotopic to itself. -/
theorem AmbientIsotopic.refl (S : Set M) : AmbientIsotopic M bdry S S :=
  ⟨ContinuousMap.id M, ContinuousMap.HomotopicWith.refl _
    ⟨⟨Homeomorph.refl M, rfl⟩, fun _ _ => rfl⟩, image_id S⟩

/-- Ambient isotopy is transitive: isotopies are composed stage by stage. -/
theorem AmbientIsotopic.trans {S T U : Set M} (h₁ : AmbientIsotopic M bdry S T)
    (h₂ : AmbientIsotopic M bdry T U) : AmbientIsotopic M bdry S U := by
  obtain ⟨φ₁, ⟨H₁⟩, rfl⟩ := h₁
  obtain ⟨φ₂, ⟨H₂⟩, rfl⟩ := h₂
  refine ⟨φ₂.comp φ₁, ⟨⟨⟨⟨fun q => H₂ (q.1, H₁ q), by fun_prop⟩, fun x => ?_, fun x => ?_⟩,
    fun t => ?_⟩⟩, by rw [ContinuousMap.coe_comp, image_comp]⟩
  · show H₂ (0, H₁ (0, x)) = x
    rw [H₁.apply_zero, H₂.apply_zero]
    rfl
  · show H₂ (1, H₁ (1, x)) = φ₂ (φ₁ x)
    rw [H₁.apply_one, H₂.apply_one]
  · obtain ⟨⟨e₁, he₁⟩, hf₁⟩ := H₁.prop' t
    obtain ⟨⟨e₂, he₂⟩, hf₂⟩ := H₂.prop' t
    refine ⟨⟨e₁.trans e₂, funext fun x => ?_⟩, fun x hx => ?_⟩
    · show e₂ (e₁ x) = H₂ (t, H₁ (t, x))
      rw [he₁, he₂]
      rfl
    · show H₂ (t, H₁ (t, x)) = x
      have h1 : H₁ (t, x) = x := hf₁ x hx
      rw [h1]
      exact hf₂ x hx

/-- A set to which a nonempty set is ambient isotopic is nonempty. -/
theorem AmbientIsotopic.nonempty {S T : Set M} (h : AmbientIsotopic M bdry S T)
    (hS : S.Nonempty) : T.Nonempty := by
  obtain ⟨φ, -, rfl⟩ := h
  exact hS.image φ

namespace HonestPort

/-- The range of the inclusion `β` of the cube as a subtype is the cube `[-1, 1]³` of `ℝ³`. -/
theorem range_β : range β = Icc (-1 : ℝ × ℝ × ℝ) 1 := by
  ext q
  rw [mem_range_β, mem_cube_iff]
  simp only [mem_Icc, abs_le]

/-- The part in the cube of a subset of `ℝ³` is the image of its preimage in the cube as a
subtype. -/
theorem cube_inter_eq_image (S : Set (ℝ × ℝ × ℝ)) :
    Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ S = β '' (β ⁻¹' S) := by
  rw [image_preimage_eq_inter_range, range_β, inter_comm]

/-- Inside the cube, the honest crossing link is the union of the overstrand band and the
understrand band. -/
theorem cube_inter_ribbon_LxFull :
    Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ LxFull.ribbon =
      {p | |p.1| ≤ 1 ∧ ((|p.2.1 - p.1 / 2| ≤ 1 / 8 ∧ p.2.2 = (1 - |p.1|) / 2) ∨
        (|p.2.1 + p.1 / 2| ≤ 1 / 8 ∧ p.2.2 = -((1 - |p.1|) / 2)))} := by
  rw [cube_inter_eq_image, honest_triple_facts.2.2.2.2.2.2.1]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨abs_le.2 q.1.2, hq⟩
  · rintro ⟨hx, h⟩
    have hy : |p.2.1| ≤ 1 := by
      have hx' := abs_le.1 hx
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [abs_le] at h ⊢ <;> constructor <;>
        linarith [h.1, h.2, hx'.1, hx'.2]
    have hz : |p.2.2| ≤ 1 := by
      have h0 := abs_nonneg p.1
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h, abs_le] <;> constructor <;> linarith
    exact ⟨(⟨p.1, abs_le.1 hx⟩, ⟨p.2.1, abs_le.1 hy⟩, ⟨p.2.2, abs_le.1 hz⟩), h, rfl⟩

/-- Inside the cube, the honest `a`-smoothing link is the union of the two caps. -/
theorem cube_inter_ribbon_La :
    Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ La.ribbon =
      {p | p.2.2 = 0 ∧ 3 / 8 ≤ |p.1| ∧ |p.1| ≤ 1 ∧ |p.2.1| ≤ 5 / 8 ∧
        ¬(5 / 8 < |p.1| ∧ |p.2.1| < 3 / 8)} := by
  rw [cube_inter_eq_image, honest_triple_facts.2.2.2.2.2.2.2.1]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, hq.2.1, abs_le.2 q.1.2, hq.2.2⟩
  · rintro ⟨hz, h1, hx, hy, h2⟩
    have hy' : |p.2.1| ≤ 1 := hy.trans (by norm_num)
    have hz' : |p.2.2| ≤ 1 := by rw [hz]; norm_num
    exact ⟨(⟨p.1, abs_le.1 hx⟩, ⟨p.2.1, abs_le.1 hy'⟩, ⟨p.2.2, abs_le.1 hz'⟩),
      ⟨hz, h1, hy, h2⟩, rfl⟩

/-- Inside the cube, the honest `b`-smoothing link is the union of the two flat bands. -/
theorem cube_inter_ribbon_Lb :
    Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ Lb.ribbon =
      {p | p.2.2 = 0 ∧ |p.1| ≤ 1 ∧ (|p.2.1 - 1 / 2| ≤ 1 / 8 ∨ |p.2.1 + 1 / 2| ≤ 1 / 8)} := by
  rw [cube_inter_eq_image, honest_triple_facts.2.2.2.2.2.2.2.2]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, abs_le.2 q.1.2, hq.2⟩
  · rintro ⟨hz, hx, h⟩
    have hy : |p.2.1| ≤ 1 := by
      rcases h with h | h <;> rw [abs_le] at h ⊢ <;> constructor <;> linarith [h.1, h.2]
    have hz' : |p.2.2| ≤ 1 := by rw [hz]; norm_num
    exact ⟨(⟨p.1, abs_le.1 hx⟩, ⟨p.2.1, abs_le.1 hy⟩, ⟨p.2.2, abs_le.1 hz'⟩), ⟨hz, h⟩, rfl⟩

/-- Outside the cube the three honest links coincide. -/
theorem ribbon_diff_cube_eq :
    LxFull.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 = La.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 ∧
      LxFull.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 = Lb.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
  rw [← range_β, honest_triple_facts.2.2.2.1, honest_triple_facts.2.2.2.2.1,
    honest_triple_facts.2.2.2.2.2.1]
  exact ⟨rfl, rfl⟩

/-- The point `(0, 3 / 8, 1 + √2)` lies on the three honest links, above the cube. -/
theorem mem_ribbon_Lb_above :
    ((0, 3 / 8, 1 + √2) : ℝ × ℝ × ℝ) ∈ Lb.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
  rw [← range_β, honest_triple_facts.2.2.2.2.2.1]
  exact ⟨0, ⟨by norm_num, by norm_num⟩, 3 / 8, Or.inl (by norm_num [abs_le]), by simp [ret]⟩

/-- Off the cube, the honest links stay in the slab `|y| ≤ 5 / 8`. -/
theorem abs_le_of_mem_ribbon_diff_cube {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Lb.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1) : |q.2.1| ≤ 5 / 8 := by
  rw [← range_β, honest_triple_facts.2.2.2.2.2.1] at hq
  obtain ⟨v, -, y, hy, rfl⟩ := hq
  show |y| ≤ 5 / 8
  rcases hy with hy | hy <;> obtain ⟨h1, h2⟩ := abs_le.1 hy <;>
    exact abs_le.2 ⟨by linarith, by linarith⟩

end HonestPort

end Canon.Skein
