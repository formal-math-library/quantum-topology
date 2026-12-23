import Canon.Other.Proofs.Category.DeligneProduct
import Canon.Other.Proofs.Lemmas.Category.ProjectiveGenerator.Extension
import Canon.Other.Proofs.Lemmas.Category.ProjectiveGenerator.Functor
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Deligne products from projective generators

A bilinear right exact bifunctor is a Deligne product as soon as it sends projective generators
`U` and `V` to a projective generator whose endomorphisms have as a basis the products of bases of
those of `U` and `V`. This covers categories of modules over finite-dimensional algebras.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.13.
-/

open CategoryTheory Limits

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P]

/-- The value of a bifunctor at a pair of morphisms. -/
private def both {E : Type*} [Category E] (F : C ⥤ D ⥤ E) {X X' : C} {Y Y' : D} (f : X ⟶ X')
    (g : Y ⟶ Y') : (F.obj X).obj Y ⟶ (F.obj X').obj Y' :=
  (F.map f).app Y ≫ (F.obj X').map g

omit [Abelian C] [Linear k C] [Abelian D] [Linear k D] in
private theorem both_comp {E : Type*} [Category E] (F : C ⥤ D ⥤ E) {X X' X'' : C}
    {Y Y' Y'' : D} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    both F (f ≫ f') (g ≫ g') = both F f g ≫ both F f' g' := by
  simp [both]

/-- A bilinear right exact bifunctor taking projective generators to a projective generator with
the products of their endomorphisms as endomorphisms is a Deligne product. -/
theorem isDeligneProduct_of_projective_generator (B : C ⥤ D ⥤ P) (hB : IsRightExactBilinear k B)
    (U : C) [Projective U] (V : D) [Projective V] [Projective ((B.obj U).obj V)]
    (hU : ∀ X : C, ∃ (n : ℕ) (s : Fin n → (U ⟶ X)), ∀ {Z : C} (f g : X ⟶ Z),
      (∀ i, s i ≫ f = s i ≫ g) → f = g)
    (hV : ∀ X : D, ∃ (n : ℕ) (s : Fin n → (V ⟶ X)), ∀ {Z : D} (f g : X ⟶ Z),
      (∀ i, s i ≫ f = s i ≫ g) → f = g)
    (hW : ∀ X : P, ∃ (n : ℕ) (s : Fin n → ((B.obj U).obj V ⟶ X)), ∀ {Z : P} (f g : X ⟶ Z),
      (∀ i, s i ≫ f = s i ≫ g) → f = g)
    {α β : Type*} (b : Module.Basis α k (U ⟶ U)) (c : Module.Basis β k (V ⟶ V))
    (e : Module.Basis (α × β) k ((B.obj U).obj V ⟶ (B.obj U).obj V))
    (he : ∀ i j, e (i, j) = (B.map (b i)).app V ≫ (B.obj U).map (c j)) :
    IsDeligneProduct k B where
  isRightExactBilinear := hB
  exists_iso A _ _ _ F hF := by
    let Y : A := (F.obj U).obj V
    let φ : ((B.obj U).obj V ⟶ (B.obj U).obj V) →ₗ[k] (Y ⟶ Y) :=
      e.constr k fun p ↦ both F (b p.1) (c p.2)
    -- bilinearity of `both`
    have hlin : ∀ {E : Type (max u₁ u₂ u₃ v₁ v₂ v₃ w)} [Category.{max v₁ v₂ v₃ w} E] [Abelian E]
        [Linear k E] (G : C ⥤ D ⥤ E), IsRightExactBilinear k G →
        ∃ L : (U ⟶ U) →ₗ[k] (V ⟶ V) →ₗ[k] ((G.obj U).obj V ⟶ (G.obj U).obj V),
          ∀ f g, L f g = both G f g := fun {E} _ _ _ G hG ↦ by
      obtain ⟨_, _, -⟩ := hG.rightExactLinear_left U
      obtain ⟨_, _, -⟩ := hG.rightExactLinear_right V
      exact ⟨LinearMap.mk₂ k (fun f g ↦ both G f g)
        (fun f f' g ↦ by
          change (G.flip.obj V).map (f + f') ≫ _ = _
          rw [Functor.map_add, Preadditive.add_comp]
          rfl)
        (fun r f g ↦ by
          change (G.flip.obj V).map (r • f) ≫ _ = _
          rw [Functor.map_smul, Linear.smul_comp]
          rfl)
        (fun f g g' ↦ by simp [both, Functor.map_add])
        (fun r f g ↦ by simp [both, Functor.map_smul]), fun _ _ ↦ rfl⟩
    obtain ⟨LF, hLF⟩ := hlin F hF
    have hφ : ∀ f g, φ (both B f g) = both F f g := by
      obtain ⟨_, _, -⟩ := hB.rightExactLinear_left U
      obtain ⟨_, _, -⟩ := hB.rightExactLinear_right V
      let LB : (U ⟶ U) →ₗ[k] (V ⟶ V) →ₗ[k] _ := LinearMap.mk₂ k (fun f g ↦ both B f g)
        (fun f f' g ↦ by
          change (B.flip.obj V).map (f + f') ≫ _ = _
          rw [Functor.map_add, Preadditive.add_comp]
          rfl)
        (fun r f g ↦ by
          change (B.flip.obj V).map (r • f) ≫ _ = _
          rw [Functor.map_smul, Linear.smul_comp]
          rfl)
        (fun f g g' ↦ by simp [both, Functor.map_add])
        (fun r f g ↦ by simp [both, Functor.map_smul])
      have h : LB.compr₂ φ = LF := b.ext fun i ↦ c.ext fun j ↦ by
        rw [LinearMap.compr₂_apply, hLF]
        change φ (both B (b i) (c j)) = _
        rw [show both B (b i) (c j) = e (i, j) from (he i j).symm, Module.Basis.constr_basis]
      intro f g
      rw [← hLF, ← h]
      rfl
    have hmul : ∀ r r', φ (r ≫ r') = φ r ≫ φ r' := by
      have h : (LinearMap.llcomp k _ _ _ φ).comp (Linear.comp _ _ _) =
          (Linear.comp Y Y Y).compl₁₂ φ φ := e.ext fun p ↦ e.ext fun q ↦ by
        change φ (e p ≫ e q) = φ (e p) ≫ φ (e q)
        rw [he p.1 p.2, he q.1 q.2]
        change φ (both B _ _ ≫ both B _ _) = φ (both B _ _) ≫ φ (both B _ _)
        rw [← both_comp, hφ, hφ, hφ, both_comp]
      exact fun r r' ↦ LinearMap.congr_fun₂ h r r'
    have hone : φ (𝟙 _) = 𝟙 Y := by
      have h := hφ (𝟙 U) (𝟙 V)
      simpa [both] using h
    obtain ⟨G, i, hG, hi⟩ := exists_functor_of_projective_generator hW φ hmul hone
    obtain ⟨_, _, _⟩ := hG
    obtain ⟨hB₁, hB₂⟩ := hB
    obtain ⟨hF₁, hF₂⟩ := hF
    refine ⟨G, ⟨inferInstance, inferInstance, inferInstance⟩, ?_⟩
    let H := B ⋙ (Functor.whiskeringRight D P A).obj G
    have hH : ∀ X, PreservesFiniteColimits (H.obj X) ∧ (H.obj X).Additive := fun X ↦ by
      obtain ⟨_, _, _⟩ := hB₁ X
      exact ⟨comp_preservesFiniteColimits (B.obj X) G, inferInstanceAs (B.obj X ⋙ G).Additive⟩
    have hH' : ∀ Z, PreservesFiniteColimits (H.flip.obj Z) ∧ (H.flip.obj Z).Additive := fun Z ↦ by
      obtain ⟨_, _, _⟩ := hB₂ Z
      exact ⟨comp_preservesFiniteColimits (B.flip.obj Z) G,
        inferInstanceAs (B.flip.obj Z ⋙ G).Additive⟩
    have hkey : ∀ f g, both H f g ≫ i.hom = i.hom ≫ both F f g := fun f g ↦ by
      rw [← hφ, ← hi]
      simp [H, both, G.map_comp]
    -- extend along the first variable at `V`
    obtain ⟨γ, hγ⟩ : ∃ γ : H.flip.obj V ≅ F.flip.obj V, γ.hom.app U = i.hom := by
      have := (hH' V).1
      have := (hH' V).2
      obtain ⟨_, -, _⟩ := hF₂ V
      exact exists_natIso_of_projective_generator (S := H.flip.obj V)
          (T := F.flip.obj V) hU i fun r ↦ by
        simpa [both] using hkey r (𝟙 V)
    have hγV : ∀ X (g : V ⟶ V), (H.obj X).map g ≫ γ.hom.app X = γ.hom.app X ≫ (F.obj X).map g := by
      intro X g
      have := (hH' V).1
      have := (hH' V).2
      obtain ⟨_, -, -⟩ := hF₂ V
      have h : H.flip.map g ≫ γ.hom = γ.hom ≫ F.flip.map g := natTrans_ext_of_generator hU (by
        change (H.obj U).map g ≫ γ.hom.app U = γ.hom.app U ≫ (F.obj U).map g
        rw [hγ]
        simpa [both] using hkey (𝟙 U) g)
      exact congr_app h X
    choose δ hδ using fun X ↦ by
      have := (hH X).1
      have := (hH X).2
      obtain ⟨_, -, _⟩ := hF₁ X
      exact exists_natIso_of_projective_generator (S := H.obj X) (T := F.obj X) hV (γ.app X)
        fun g ↦ hγV X g
    refine ⟨NatIso.ofComponents δ fun {X X'} f ↦ ?_⟩
    have := (hH X).1
    have := (hH X).2
    refine natTrans_ext_of_generator hV ?_
    change (H.map f).app V ≫ (δ X').hom.app V = (δ X).hom.app V ≫ (F.map f).app V
    rw [hδ, hδ]
    exact γ.hom.naturality f
  map_bijective A _ _ _ G G' hG hG' := by
    obtain ⟨_, _, _⟩ := hG
    obtain ⟨_, _, _⟩ := hG'
    obtain ⟨hB₁, hB₂⟩ := hB
    refine ⟨fun η η' h ↦ natTrans_ext_of_generator hW (congr_app (congr_app h U) V), fun θ ↦ ?_⟩
    let θ₀ : G.obj ((B.obj U).obj V) ⟶ G'.obj ((B.obj U).obj V) := (θ.app U).app V
    have hθ₀ : ∀ r, G.map r ≫ θ₀ = θ₀ ≫ G'.map r := fun r ↦ by
      have h : (Linear.rightComp k _ θ₀) ∘ₗ G.mapLinearMap k =
          (Linear.leftComp k _ θ₀) ∘ₗ G'.mapLinearMap k := e.ext fun p ↦ by
        change G.map (e p) ≫ θ₀ = θ₀ ≫ G'.map (e p)
        rw [he p.1 p.2, G.map_comp, G'.map_comp, Category.assoc]
        have h1 := congr_app (θ.naturality (b p.1)) V
        have h2 := (θ.app U).naturality (c p.2)
        simp only [Functor.comp_map, NatTrans.comp_app] at h1 h2
        exact (congrArg (_ ≫ ·) h2).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) h1).trans (Category.assoc _ _ _)))
      exact LinearMap.congr_fun h r
    obtain ⟨η, hη⟩ := exists_natTrans_of_projective_generator hW θ₀ hθ₀
    refine ⟨η, ?_⟩
    have hX : ∀ X, η.app ((B.obj X).obj V) = (θ.app X).app V := by
      obtain ⟨_, -, _⟩ := hB₂ V
      have : PreservesFiniteColimits (B.flip.obj V ⋙ G) := comp_preservesFiniteColimits _ G
      let t : B.flip.obj V ⋙ G ⟶ B.flip.obj V ⋙ G' :=
        { app := fun X ↦ (θ.app X).app V, naturality := fun _ _ f ↦ congr_app (θ.naturality f) V }
      have h : Functor.whiskerLeft (B.flip.obj V) η = t := natTrans_ext_of_generator hU hη
      exact fun X ↦ congr_app h X
    ext X Z
    obtain ⟨_, -, _⟩ := hB₁ X
    have : PreservesFiniteColimits (B.obj X ⋙ G) := comp_preservesFiniteColimits _ G
    have h : Functor.whiskerLeft (B.obj X) η = θ.app X := natTrans_ext_of_generator hV (hX X)
    exact congr_app h Z

end Canon
