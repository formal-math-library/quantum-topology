/-
Orientations of the image of a complex under a linear map with a linear left inverse.
-/
import Canon.Lemmas.SimplicialComplex.StellarTetrahedron
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryOrientationUnique

/-!
# Orientations of the image of a complex

Let `Φ : E → F` be a linear map with a linear left inverse `Ψ`, and `K` a complex in `E`. The
orientations of `K` and of its image under `Φ` correspond: an ordered face of the image has the
sign of the ordered face of `K` that it comes from.

* `Geometry.SimplicialComplex.isOrderedFace_imageOfInjOn_iff`: the ordered faces of the image.
* `Geometry.SimplicialComplex.Orientation.imageOfInjOn`,
  `Geometry.SimplicialComplex.Orientation.ofImageOfInjOn`: the two transports, and
  `Geometry.SimplicialComplex.Orientation.imageOfInjOn_ofImageOfInjOn`: every orientation of the
  image is an image.
* `Geometry.SimplicialComplex.Orientation.reverse_ne`: the reverse of an orientation differs from
  it when the complex has an ordered face of the top dimension.
* `Geometry.SimplicialComplex.StellarTetra.coarseOrientation`,
  `Geometry.SimplicialComplex.StellarTetra.eq_coarseOrientation_or_eq_reverse`: the boundary of
  the tetrahedron in `ℕ → ℝ` has exactly two orientations.
-/

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [DecidableEq E] [DecidableEq F]

/-- The ordered faces of the image of a complex under a linear map with a linear left inverse
are the lists of images of the ordered faces. -/
theorem isOrderedFace_imageOfInjOn_iff (K : SimplicialComplex ℝ E) (Φ : E →ₗ[ℝ] F)
    (Ψ : F →ₗ[ℝ] E) (hΨ : Function.LeftInverse Ψ Φ) {n : ℕ} (f : Fin (n + 1) → F) :
    (K.imageOfInjOn Φ hΨ.injective.injOn).IsOrderedFace f ↔
      K.IsOrderedFace (Ψ ∘ f) ∧ ∀ i, Φ (Ψ (f i)) = f i := by
  constructor
  · rintro ⟨hinj, s, hs, hsf⟩
    replace hsf : s.image Φ = Finset.univ.image f := hsf
    have hmem : ∀ i, ∃ x ∈ s, Φ x = f i := fun i => by
      have hi : f i ∈ s.image Φ := hsf ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
      exact Finset.mem_image.1 hi
    have hfix : ∀ i, Φ (Ψ (f i)) = f i := fun i => by
      obtain ⟨x, -, hx⟩ := hmem i
      rw [← hx, hΨ x]
    refine ⟨⟨fun i j hij => hinj ?_, ?_⟩, hfix⟩
    · rw [← hfix i, ← hfix j]
      exact congrArg Φ hij
    · have himg : Finset.univ.image (Ψ ∘ f) = s := by
        have h1 : Finset.univ.image (Ψ ∘ f) = (Finset.univ.image f).image Ψ :=
          Finset.image_image.symm
        rw [h1, ← hsf, Finset.image_image]
        exact (Finset.image_congr fun x _ => hΨ x).trans Finset.image_id
      rw [himg]
      exact hs
  · rintro ⟨⟨hinj, hface⟩, hfix⟩
    refine ⟨fun i j hij => hinj (congrArg Ψ hij), Finset.univ.image (Ψ ∘ f), hface, ?_⟩
    show (Finset.univ.image (Ψ ∘ f)).image Φ = Finset.univ.image f
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => hfix i

/-- An orientation of a complex gives one of its image under a linear map with a linear left
inverse: an ordered face of the image has the sign of the ordered face it comes from. -/
noncomputable def Orientation.imageOfInjOn {K : SimplicialComplex ℝ E} {n : ℕ}
    (ω : K.Orientation n) (Φ : E →ₗ[ℝ] F) (Ψ : F →ₗ[ℝ] E) (hΨ : Function.LeftInverse Ψ Φ) :
    (K.imageOfInjOn Φ hΨ.injective.injOn).Orientation n where
  toFun f := by
    classical
    exact if (K.imageOfInjOn Φ hΨ.injective.injOn).IsOrderedFace f then ω.toFun (Ψ ∘ f) else 0
  toFun_eq_zero f hf := by
    simp only [if_neg hf]
  toFun_eq_one_or f hf := by
    simp only [if_pos hf]
    exact ω.toFun_eq_one_or _ ((isOrderedFace_imageOfInjOn_iff K Φ Ψ hΨ f).1 hf).1
  toFun_comp_perm f σ := by
    have hiff : (K.imageOfInjOn Φ hΨ.injective.injOn).IsOrderedFace (f ∘ σ) ↔
        (K.imageOfInjOn Φ hΨ.injective.injOn).IsOrderedFace f := by
      unfold IsOrderedFace
      rw [σ.injective_comp, ← Finset.image_image, Finset.image_univ_equiv]
    by_cases h : (K.imageOfInjOn Φ hΨ.injective.injOn).IsOrderedFace f
    · simp only [if_pos (hiff.2 h), if_pos h]
      exact ω.toFun_comp_perm (Ψ ∘ f) σ
    · simp only [if_neg (fun h' => h (hiff.1 h')), if_neg h, mul_zero]
  opposite a b g hab hg ha hb := by
    simp only [if_pos ha, if_pos hb]
    have ha' := (isOrderedFace_imageOfInjOn_iff K Φ Ψ hΨ _).1 ha
    have hb' := (isOrderedFace_imageOfInjOn_iff K Φ Ψ hΨ _).1 hb
    rw [Fin.comp_cons, Fin.comp_cons] at *
    refine ω.opposite (Ψ a) (Ψ b) (Ψ ∘ g) (fun h => hab ?_) ?_ ha'.1 hb'.1
    · have h1 := ha'.2 0
      have h2 := hb'.2 0
      rw [Fin.cons_zero] at h1 h2
      rw [← h1, ← h2, h]
    · obtain ⟨s, hs, hsg⟩ := hg
      replace hsg : s.image Φ = Finset.univ.image g := hsg
      have himg : Finset.univ.image (Ψ ∘ g) = s := by
        have h1 : Finset.univ.image (Ψ ∘ g) = (Finset.univ.image g).image Ψ :=
          Finset.image_image.symm
        rw [h1, ← hsg, Finset.image_image]
        exact (Finset.image_congr fun x _ => hΨ x).trans Finset.image_id
      rw [himg]
      exact hs

/-- An orientation of the image of a complex under a linear map with a linear left inverse gives
one of the complex: an ordered face has the sign of its image. -/
noncomputable def Orientation.ofImageOfInjOn {K : SimplicialComplex ℝ E} {n : ℕ} (Φ : E →ₗ[ℝ] F)
    (Ψ : F →ₗ[ℝ] E) (hΨ : Function.LeftInverse Ψ Φ)
    (ω : (K.imageOfInjOn Φ hΨ.injective.injOn).Orientation n) : K.Orientation n where
  toFun f := ω.toFun (Φ ∘ f)
  toFun_eq_zero f hf := by
    refine ω.toFun_eq_zero _ fun h => hf ?_
    have h' := ((isOrderedFace_imageOfInjOn_iff K Φ Ψ hΨ _).1 h).1
    rwa [← Function.comp_assoc, hΨ.comp_eq_id, Function.id_comp] at h'
  toFun_eq_one_or f hf := by
    refine ω.toFun_eq_one_or _ ((isOrderedFace_imageOfInjOn_iff K Φ Ψ hΨ _).2 ⟨?_, fun i => ?_⟩)
    · rwa [← Function.comp_assoc, hΨ.comp_eq_id, Function.id_comp]
    · simp only [Function.comp_apply, hΨ (f i)]
  toFun_comp_perm f σ := ω.toFun_comp_perm (Φ ∘ f) σ
  opposite a b g hab hg ha hb := by
    have key : ∀ h : Fin (n + 1) → E, K.IsOrderedFace h →
        (K.imageOfInjOn Φ hΨ.injective.injOn).IsOrderedFace (Φ ∘ h) := fun h hh =>
      (isOrderedFace_imageOfInjOn_iff K Φ Ψ hΨ _).2
        ⟨by rwa [← Function.comp_assoc, hΨ.comp_eq_id, Function.id_comp],
          fun i => by simp only [Function.comp_apply, hΨ (h i)]⟩
    have ha' := key _ ha
    have hb' := key _ hb
    rw [Fin.comp_cons] at ha' hb' ⊢
    rw [Fin.comp_cons]
    refine ω.opposite (Φ a) (Φ b) (Φ ∘ g) (fun h => hab (hΨ.injective h)) ?_ ha' hb'
    exact ⟨Finset.univ.image g, hg, Finset.image_image⟩

/-- An orientation of the image of a complex under a linear map with a linear left inverse is the
image of the orientation that it gives the complex. -/
theorem Orientation.imageOfInjOn_ofImageOfInjOn {K : SimplicialComplex ℝ E} {n : ℕ}
    (Φ : E →ₗ[ℝ] F) (Ψ : F →ₗ[ℝ] E) (hΨ : Function.LeftInverse Ψ Φ)
    (ω : (K.imageOfInjOn Φ hΨ.injective.injOn).Orientation n) :
    (Orientation.ofImageOfInjOn Φ Ψ hΨ ω).imageOfInjOn Φ Ψ hΨ = ω := by
  classical
  ext f
  show (if (K.imageOfInjOn Φ hΨ.injective.injOn).IsOrderedFace f then ω.toFun (Φ ∘ Ψ ∘ f)
    else 0) = ω.toFun f
  by_cases hf : (K.imageOfInjOn Φ hΨ.injective.injOn).IsOrderedFace f
  · rw [if_pos hf]
    congr 1
    funext i
    exact ((isOrderedFace_imageOfInjOn_iff K Φ Ψ hΨ f).1 hf).2 i
  · rw [if_neg hf, ω.toFun_eq_zero f hf]

/-- The image of the reverse of an orientation is the reverse of its image. -/
theorem Orientation.imageOfInjOn_reverse {K : SimplicialComplex ℝ E} {n : ℕ}
    (ω : K.Orientation n) (Φ : E →ₗ[ℝ] F) (Ψ : F →ₗ[ℝ] E) (hΨ : Function.LeftInverse Ψ Φ) :
    ω.reverse.imageOfInjOn Φ Ψ hΨ = (ω.imageOfInjOn Φ Ψ hΨ).reverse := by
  classical
  ext f
  show (if (K.imageOfInjOn Φ hΨ.injective.injOn).IsOrderedFace f then -ω.toFun (Ψ ∘ f) else 0) =
    -(if (K.imageOfInjOn Φ hΨ.injective.injOn).IsOrderedFace f then ω.toFun (Ψ ∘ f) else 0)
  split_ifs <;> simp

/-- Reversing an orientation of a complex with an ordered face of the top dimension changes
it. -/
theorem Orientation.reverse_ne {K : SimplicialComplex ℝ E} {n : ℕ} (ω : K.Orientation n)
    {f : Fin (n + 1) → E} (hf : K.IsOrderedFace f) : ω.reverse ≠ ω := by
  intro h
  have h1 : -ω.toFun f = ω.toFun f := congrArg (fun o : K.Orientation n => o.toFun f) h
  rcases ω.toFun_eq_one_or f hf with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1

namespace StellarTetra

open scoped Classical

/-- The orientation of the boundary of the tetrahedron in `ℕ → ℝ` induced from the tetrahedron
`⟨e₀, e₁, e₂, e₃⟩`. -/
noncomputable def coarseOrientation : coarse.Orientation 2 :=
  (stdSimplexBoundary.orientation 2).imageOfInjOn (toSeq 4) (ofSeq 4) (ofSeq_toSeq 4)

/-- The image of `Fin 3` under `Fin.succ` is the subset `{1, 2, 3}` of `Fin 4`. -/
theorem image_succ_univ : (Finset.univ : Finset (Fin 3)).image Fin.succ = {1, 2, 3} := by
  decide

/-- The triangle `{e₁, e₂, e₃}`, listed in this order, is an ordered face of the boundary of the
tetrahedron. -/
theorem isOrderedFace_coarse : coarse.IsOrderedFace fun i : Fin 3 => vertex (i + 1) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · have h := vertex_injective hij
    exact Fin.ext (by omega)
  · have h : Finset.univ.image (fun i : Fin 3 => vertex (i + 1)) = triangle := by
      rw [triangle, ← image_succ_univ, Finset.image_image]
      rfl
    rw [h]
    exact triangle_mem_faces_coarse

/-- The boundary of the tetrahedron in `ℕ → ℝ` has exactly two orientations: the one induced from
the tetrahedron and its reverse. -/
theorem eq_coarseOrientation_or_eq_reverse (ω : coarse.Orientation 2) :
    ω = coarseOrientation ∨ ω = coarseOrientation.reverse := by
  have h := Orientation.imageOfInjOn_ofImageOfInjOn (toSeq 4) (ofSeq 4) (ofSeq_toSeq 4) ω
  rcases stdSimplexBoundary.eq_orientation_or_eq_reverse
    (Orientation.ofImageOfInjOn (toSeq 4) (ofSeq 4) (ofSeq_toSeq 4) ω) with h' | h'
  · left
    rw [← h, h']
    rfl
  · right
    rw [← h, h', Orientation.imageOfInjOn_reverse]
    rfl

end StellarTetra

end Geometry.SimplicialComplex
