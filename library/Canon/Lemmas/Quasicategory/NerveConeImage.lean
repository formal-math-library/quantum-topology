import Canon.Lemmas.Quasicategory.NerveCube

/-!
# The image of a cone under a map of nerves of preorders

A map `F : N(P) ⟶ N(Q)` of nerves of preorders sends a cone over a diagram `q : K ⟶ N(P)` to a
cone over `q ≫ F` with the image apex and the image legs (`exists_cone_image`); that cone is a
limit cone exactly when the image of the apex is a greatest lower bound of the image of the
vertices of the diagram (`exists_limitCone_image_iff`).
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

namespace NerveConeImage

open InitialVertex NerveLimit NerveCube

variable {P Q : Type u} [Preorder P] [Preorder Q] {K : SSet.{u}}

/-- Two vertices of `(N(Q)^A)^K` with the same values are equal. -/
lemma vertex_ext {A : SSet.{u}} {v v' : ((ihom K).obj ((ihom A).obj (nerve Q))) _⦋0⦌}
    (h : ∀ (a : A _⦋0⦌) (k : K _⦋0⦌),
      ((ihom.ev A).app (nerve Q)).app _ (a, ((ihom.ev K).app _).app _ (k, v)) =
        ((ihom.ev A).app (nerve Q)).app _ (a, ((ihom.ev K).app _).app _ (k, v'))) : v = v' := by
  refine yonedaEquiv.symm.injective
    ((vertexSeparated_nerve Q).hom_ext_ihom_ihom fun a k t ↦ ?_)
  change ((ihom.ev A).app (nerve Q)).app _
      (a, ((ihom.ev K).app _).app _ (k, (yonedaEquiv.symm v).app _ t)) =
    ((ihom.ev A).app (nerve Q)).app _
      (a, ((ihom.ev K).app _).app _ (k, (yonedaEquiv.symm v').app _ t))
  rw [InitialVertex.yonedaEquiv_symm_app, InitialVertex.yonedaEquiv_symm_app]
  exact h a k

variable (F : nerve P ⟶ nerve Q) (q : K ⟶ nerve P) (c : (coneSpace q) _⦋0⦌)

/-- The image of a cone under a map of nerves of preorders: a cone over the image diagram with
the image apex and the image legs. -/
theorem exists_cone_image :
    ∃ c' : (coneSpace (q ≫ F)) _⦋0⦌, coneApex c' = F.app _ (coneApex c) ∧
      coneLegs c' = ((ihom K).map ((ihom Δ[1]).map F)).app _ (coneLegs c) := by
  have h (x : (nerve P) _⦋0⦌) : nerveEquiv (F.app _ x) = value F (nerveEquiv x) := by
    rw [app_eq_value, Equiv.apply_symm_apply]
  obtain ⟨c', hc'⟩ := (exists_coneApex_eq_iff (q ≫ F) (F.app _ (coneApex c))).2 fun k ↦
    ((h (coneApex c)).trans_le (value_monotone F (coneApex_le q c k))).trans_eq
      (h (q.app _ k)).symm
  refine ⟨c', hc', vertex_ext fun a k ↦ ?_⟩
  have hr : ((ihom.ev Δ[1]).app (nerve Q)).app _ (a,
      ((ihom.ev K).app _).app _ (k, ((ihom K).map ((ihom Δ[1]).map F)).app _ (coneLegs c))) =
        F.app _ (ev₂ (pullback.fst _ _ : coneSpace q ⟶
          (ihom K).obj ((ihom Δ[1]).obj (nerve P))) a k c) :=
    (congrArg (fun z ↦ ((ihom.ev Δ[1]).app (nerve Q)).app (op ⦋0⦌) (a, z))
      (ev_ihom_map K ((ihom Δ[1]).map F) k (coneLegs c))).trans (ev_ihom_map Δ[1] F a _)
  refine Eq.trans ?_ hr.symm
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  fin_cases i
  · exact ((ev₂_coneLegs_zero (q ≫ F) c' k).trans hc').trans
      (congrArg (fun z ↦ F.app (op ⦋0⦌) z) (ev₂_coneLegs_zero q c k)).symm
  · exact (ev₂_coneLegs_one (q ≫ F) c' k).trans
      (congrArg (fun z ↦ F.app (op ⦋0⦌) z) (ev₂_coneLegs_one q c k)).symm

/-- The image of a cone under a map of nerves of preorders is a limit cone exactly when the
image of its apex is a greatest lower bound of the images of the vertices of the diagram. -/
theorem exists_limitCone_image_iff :
    (∃ c' : (coneSpace (q ≫ F)) _⦋0⦌, coneApex c' = F.app _ (coneApex c) ∧
      coneLegs c' = ((ihom K).map ((ihom Δ[1]).map F)).app _ (coneLegs c) ∧ IsLimitCone c') ↔
      IsGLB (value F '' Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (q.app _ k))
        (value F (nerveEquiv (coneApex c))) := by
  have h (x : (nerve P) _⦋0⦌) : nerveEquiv (F.app _ x) = value F (nerveEquiv x) := by
    rw [app_eq_value, Equiv.apply_symm_apply]
  have hr : (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv ((q ≫ F).app _ k)) =
      value F '' Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (q.app _ k) :=
    (congrArg Set.range (funext fun k ↦ h (q.app _ k))).trans (Set.range_comp (value F) _)
  rw [← hr, ← h]
  constructor
  · rintro ⟨c', h1, -, h3⟩
    rw [← h1]
    exact (isLimitCone_iff_isGLB (q ≫ F) c').1 h3
  · intro hg
    obtain ⟨c', h1, h2⟩ := exists_cone_image F q c
    exact ⟨c', h1, h2, (isLimitCone_iff_isGLB (q ≫ F) c').2 (by rw [h1]; exact hg)⟩

end NerveConeImage

end SSet
