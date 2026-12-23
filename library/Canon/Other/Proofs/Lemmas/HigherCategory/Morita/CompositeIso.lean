import Canon.Other.Proofs.HigherCategory.Morita.Composite

/-!
# Composite algebras along isomorphisms of diagrams

A composite algebra stays composite when it is pushed forward along an isomorphism of diagrams.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace SSet

variable {X Y K : SSet.{u}}

/-- An isomorphism sends initial vertices to initial ones. -/
theorem IsInitialVertex_o.map_iso (e : X ≅ Y) {a : X _⦋0⦌} (ha : IsInitialVertex_o a) :
    IsInitialVertex_o (e.hom.app _ a) := fun m φ hφ ↦ by
  obtain ⟨σ, hσ⟩ := ha m (φ ≫ e.inv) ((congrArg (e.inv.app _) hφ).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) a))
  exact ⟨σ ≫ e.hom, by rw [← Category.assoc, hσ, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

/-- Postcomposing cocones with an isomorphism is an isomorphism. -/
theorem coconeSpace_o.isIso_map (F : K ⟶ X) (G : X ⟶ Y) [IsIso G] :
    IsIso (coconeSpace_o.map F G) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  refine ⟨fun s t h ↦ CoconeSimplex.ext ?_ ((cancel_mono G).1 (congrArg CoconeSimplex.hom h)),
    fun t ↦ ?_⟩
  · exact ((asIso G).app m).toEquiv.injective (congrArg CoconeSimplex.apex h)
  · refine ⟨⟨(inv G).app m t.apex, t.hom ≫ inv G, ?_, ?_⟩, CoconeSimplex.ext ?_ ?_⟩
    · rw [← Category.assoc, t.hom_zero, Category.assoc, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    · rw [← Category.assoc, t.hom_one, Category.assoc, yonedaEquiv_symm_comp]
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id G) m) t.apex
    · exact (Category.assoc _ _ _).trans ((congrArg (t.hom ≫ ·) (IsIso.inv_hom_id G)).trans
        (Category.comp_id _))

end SSet

namespace Canon

variable {n : ℕ} {F F' : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k : MultiSimplex n}

open MultiSimplex in
/-- The bar construction of a pushed section is the image of the bar construction. -/
theorem barMap_push (s : NerveSection (nerveMap (Over.forget k).op) F) (φ : F ⟶ F')
    (ψ : one n ⟶ k) : barMap (s.push φ) ψ = barMap s ψ ≫ φ.app (op (one n)) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _) m) _).symm

/-- A composite algebra pushed along an isomorphism is composite. -/
theorem IsCompositeAlgebra.push_iso {s : NerveSection (nerveMap (Over.forget k).op) F}
    (hs : IsCompositeAlgebra s) (φ : F ≅ F') : IsCompositeAlgebra (s.push φ.hom) := by
  intro ψ
  obtain ⟨x, H, hH, hη⟩ := hs ψ
  let G := φ.hom.app (op (MultiSimplex.one n))
  have hG : IsIso G := inferInstance
  have hb := barMap_push s φ.hom ψ
  refine ⟨G.app _ x,
    { h := barMap (s.push φ.hom) ψ
      rel := by ext _ ⟨⟨_, hh⟩, _⟩; exact hh.elim
      h₀ := rfl
      h₁ := by rw [hb, ← hH, ← Category.assoc, H.h₁, SSet.const_comp]; rfl }, rfl, ?_⟩
  have key : ∀ (B : _ ⊗ Δ[1] ⟶ F'.obj (op (MultiSimplex.one n))), B = barMap s ψ ≫ G →
      ∀ H' : SSet.Homotopy (SSet.ι₀ ≫ B) (SSet.const (G.app _ x)), H'.h = B →
        SSet.IsColimitCocone_o (SSet.coconeSpace_o.ofHomotopy H') := by
    rintro _ rfl H' hH'
    have := SSet.coconeSpace_o.isIso_map (SSet.ι₀ ≫ barMap s ψ) G
    have h' := hη.map_iso (asIso (SSet.coconeSpace_o.map (SSet.ι₀ ≫ barMap s ψ) G))
    have e : SSet.coconeSpace_o.ofHomotopy H' =
        (asIso (SSet.coconeSpace_o.map (SSet.ι₀ ≫ barMap s ψ) G)).hom.app (op ⦋0⦌)
          (SSet.coconeSpace_o.ofHomotopy H) :=
      SSet.CoconeSimplex.ext rfl (by
        show fst _ _ ▷ Δ[1] ≫ H'.h = (fst _ _ ▷ Δ[1] ≫ H.h) ≫ G
        rw [hH', hH, Category.assoc])
    exact e ▸ h'
  exact key _ hb _ rfl

end Canon
