/-
The line with two origins as a union of two circles without a point.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold.TwoOriginLine

/-!
# The line with two origins and two punctured circles

Let `i₁` be a ball chart of the oriented circle with centre `i₁ 0` and image the complement of a
point `v`, and let `i₂ x = i₁ (-x)` be the same ball with the opposite orientation.  The line with
two origins is covered by two copies of the line, each identified with the circle without the
point `i₁ 0`, so that the two origins go to `v`, and the two copies overlap in the punctured ball.
So all that a connected sum of two circles asks for holds, except that the two punctured balls are
not matched by the inversion `x ↦ x / ‖x‖²`, which exchanges the two ends, but by `x ↦ -x`, which
keeps them: `TwoOriginLine.exists_pieces`.  The line with two origins is not Hausdorff
(`TwoOriginLine.not_t2Space`).
-/

open Metric Module Set
open scoped Manifold ContDiff

noncomputable section

namespace TwoOriginLine

/-- The number under a point is a local diffeomorphism from the line with two origins to the
line. -/
theorem isLocalDiffeomorph_coord :
    IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ coord := by
  intro p
  obtain ⟨b, x, rfl⟩ := exists_copy_eq p
  refine ⟨{ toFun := coord
            invFun := copy b
            source := range (copy b)
            target := univ
            map_source' := fun _ _ => mem_univ _
            map_target' := fun y _ => mem_range_self y
            left_inv' := by rintro _ ⟨y, rfl⟩; rfl
            right_inv' := fun _ _ => rfl
            open_source := (isOpenEmbedding_copy b).isOpen_range
            open_target := isOpen_univ
            contMDiffOn_toFun := contMDiffOn_coord b
            contMDiffOn_invFun := (contMDiff_copy b).contMDiffOn }, mem_range_self x,
    fun _ _ => rfl⟩

/-- The map `x ↦ -x` of the line exchanges the two constant orientations. -/
theorem preserves_ofModel_neg
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))) :
    (Manifold.Orientation.ofModel (𝓡 1) w).Preserves (Manifold.Orientation.ofModel (𝓡 1) (-w))
      fun x => -x := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv
    (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 1))) w
  rwa [(w.map_eq_neg_iff_det_neg _ (by simp)).2] at h
  have h1 : ((ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 1))).toLinearEquiv :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = (-1 : ℝ) • LinearMap.id := by
    ext; simp
  rw [h1, LinearMap.det_smul]
  simp

/-- The line with two origins is covered by two pieces that are circles without the centre of a
ball and overlap in the punctured balls, the first ball preserving and the second reversing the
orientation; the punctured balls are not matched by the inversion. -/
theorem exists_pieces (o : Manifold.Orientation (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∃ (oP : Manifold.Orientation (𝓡 1) TwoOriginLine)
      (i₁ i₂ : EuclideanSpace ℝ (Fin 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (U₁ U₂ : Set TwoOriginLine)
      (k₁ k₂ : TwoOriginLine → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ i₁ ∧ Function.Injective i₁ ∧
      IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ i₂ ∧ Function.Injective i₂ ∧
      (∃ oE : Orientation ℝ (EuclideanSpace ℝ (Fin 1))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))),
        (Manifold.Orientation.ofModel (𝓡 1) oE).Preserves o i₁ ∧
          (Manifold.Orientation.ofModel (𝓡 1) oE).Reverses o i₂) ∧
      IsOpen U₁ ∧ IsLocalDiffeomorphOn (𝓡 1) (𝓡 1) ∞ k₁ U₁ ∧ BijOn k₁ U₁ {i₁ 0}ᶜ ∧
      IsOpen U₂ ∧ IsLocalDiffeomorphOn (𝓡 1) (𝓡 1) ∞ k₂ U₂ ∧ BijOn k₂ U₂ {i₂ 0}ᶜ ∧
      (∀ p ∈ U₁, oP.PreservesAt o k₁ p) ∧ (∀ p ∈ U₂, oP.PreservesAt o k₂ p) ∧
      U₁ ∪ U₂ = univ ∧ k₁ '' (U₁ ∩ U₂) = i₁ '' {0}ᶜ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  obtain ⟨v⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hi := Manifold.isLocalDiffeomorph_sphereBall (n := 1) v
  have hinj := Manifold.injective_sphereBall (n := 1) v
  obtain ⟨oE, hoE⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) hi o
  have hneg : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun x : EuclideanSpace ℝ (Fin 1) => -x :=
    (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 1))).toDiffeomorph.isLocalDiffeomorph
  have hk : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (Manifold.sphereBall' (n := 1) v ∘ coord) :=
    fun p => (isLocalDiffeomorph_coord p).comp _ _
      (Manifold.isLocalDiffeomorph_sphereBall' (n := 1) v (coord p))
  have hbij : ∀ b, BijOn (Manifold.sphereBall' (n := 1) v ∘ coord) (range (copy b))
      {Manifold.sphereBall (n := 1) v 0}ᶜ := by
    intro b
    rw [Manifold.sphereBall_zero, ← Manifold.range_sphereBall' (n := 1)]
    refine ⟨fun p _ => mem_range_self _, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
      exact congrArg (copy b) (Manifold.injective_sphereBall' v h)
    · rintro _ ⟨x, rfl⟩
      exact ⟨copy b x, mem_range_self x, rfl⟩
  refine ⟨o.comap _ (hk.contMDiff.of_le (by simp)) fun p =>
      ((hk p).mfderivToContinuousLinearEquiv (by simp)).bijective,
    Manifold.sphereBall v, fun x => Manifold.sphereBall v (-x), range (copy false),
    range (copy true), Manifold.sphereBall' v ∘ coord, Manifold.sphereBall' v ∘ coord,
    hi, hinj, fun x => (hneg x).comp _ _ (hi (-x)), hinj.comp neg_injective, ⟨oE, hoE, ?_⟩,
    (isOpenEmbedding_copy false).isOpen_range, fun p => hk p.1, hbij false,
    (isOpenEmbedding_copy true).isOpen_range, fun p => hk p.1, ?_,
    fun p _ => Manifold.Orientation.preserves_comap _ _ _ _ p,
    fun p _ => Manifold.Orientation.preserves_comap _ _ _ _ p, ?_, ?_⟩
  · intro x
    have h := (hoE (-x)).neg
    rw [Manifold.Orientation.neg_ofModel] at h
    exact h.comp (preserves_ofModel_neg oE x) ((hi (-x)).mdifferentiableAt (by simp))
      ((hneg x).mdifferentiableAt (by simp))
  · simpa using hbij true
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨b, x, rfl⟩ := exists_copy_eq p
    cases b
    · exact Or.inl (mem_range_self x)
    · exact Or.inr (mem_range_self x)
  · have h0 : ∀ x : EuclideanSpace ℝ (Fin 1), x.ofLp 0 = 0 ↔ x = 0 := fun x =>
      ⟨fun h => PiLp.ext fun j => by rw [Fin.eq_zero j]; exact h, fun h => by simp [h]⟩
    have h1 : range (copy false) ∩ range (copy true) = copy false '' {0}ᶜ := by
      ext p
      constructor
      · rintro ⟨⟨x, rfl⟩, y, hy⟩
        obtain ⟨rfl, h⟩ := copy_eq_copy_iff.1 hy
        exact ⟨y, fun hy0 => (h.resolve_left (by simp)) ((h0 y).2 hy0), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_range_self x, x, copy_eq_copy_iff.2 ⟨rfl, Or.inr fun h => hx ((h0 x).1 h)⟩⟩
    rw [h1, ← image_comp, ← Manifold.compl_sphereBall_zero_inter, Manifold.sphereBall_zero,
      ← Manifold.range_sphereBall' (n := 1), ← sdiff_eq]
    have h2 := image_compl_eq_range_sdiff_image (Manifold.injective_sphereBall' (n := 1) v) {0}
    rwa [image_singleton] at h2

end TwoOriginLine

end
