/-
The Clifford splitting read along the whole torus as an open piece of itself.
-/
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.WRT.CliffordVectors
import Canon.Lemmas.WRT.EmptyVector

/-!
# The torus as one piece

* `WRT.Clifford.exists_heegaardSplitting_top`: on the whole torus as an open set of itself there is
  a splitting with the solid torus and the collar of the Clifford torus.
* `WRT.Clifford.nonempty_heegaardSplitting_top`: the whole torus, as an open set of itself with
  the restricted orientation, carries a Heegaard splitting of genus one of the 3-sphere.
-/

open scoped Manifold ContDiff

namespace WRT.Clifford

/-- On the whole torus, as an open set of itself with the restricted orientation, there is a
Heegaard splitting of genus one of the 3-sphere with the first solid torus and the two-sided collar
of the Clifford torus. -/
theorem exists_heegaardSplitting_top :
    ∃ s : HeegaardSplitting
      (Surface.torusOrientation.restrictOpens (⊤ : TopologicalSpace.Opens (Circle × Circle))) 1,
      s.lower = lower ∧ ∀ q, s.bicollar q = bicollar ((q.1 : Circle × Circle), q.2) := by
  obtain ⟨t, hl, -, hb⟩ := exists_heegaardSplitting
  let φ : (↥(⊤ : TopologicalSpace.Opens (Circle × Circle)) × ℝ) ≃ₘ^∞⟮((𝓡 1).prod (𝓡 1)).prod
      𝓘(ℝ, ℝ), ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)⟯ ((Circle × Circle) × ℝ) :=
    ((Manifold.diffeomorphOpensTop ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).symm).prodCongr
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  exact ⟨{ t with
    bicollar := t.bicollar ∘ φ
    isLocalDiffeomorph :=
      φ.isLocalDiffeomorph_comp_diffeomorph_iff.2 t.isLocalDiffeomorph
    injective := t.injective.comp φ.injective
    preserves := fun p => (t.preserves (φ p)).comp
      ((Manifold.Orientation.Preserves.prodMap (Surface.torusOrientation.restrictOpens_preserves ⊤)
        (Manifold.Orientation.preserves_diffeomorph_refl Manifold3.realLine)
        (contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))
        mdifferentiable_id) p)
      (t.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)
      (φ.contMDiff_toFun.mdifferentiable (by simp) _)
    image_zero := by
      rw [← t.image_zero, Set.image_comp]
      refine congrArg _ (Set.ext fun q => ⟨?_, fun hq => ⟨(⟨q.1, trivial⟩, q.2), ?_, rfl⟩⟩)
      · rintro ⟨p, hp, rfl⟩
        exact hp
      · exact hq
    mem_lower := fun p u hu => t.mem_lower p u hu
    mem_upper := fun p u hu => t.mem_upper p u hu }, hl, fun q => congrFun hb (φ q)⟩

/-- The whole torus, as an open set of itself with the restricted orientation, carries a Heegaard
splitting of genus one of the 3-sphere. -/
theorem nonempty_heegaardSplitting_top :
    Nonempty (HeegaardSplitting
      (Surface.torusOrientation.restrictOpens (⊤ : TopologicalSpace.Opens (Circle × Circle))) 1) :=
  ⟨exists_heegaardSplitting_top.choose⟩

end WRT.Clifford
