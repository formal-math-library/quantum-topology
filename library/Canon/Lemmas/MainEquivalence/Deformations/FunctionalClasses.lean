import Canon.Lemmas.MainEquivalence.Deformations.ClassOperators
import Canon.Lemmas.MainEquivalence.Deformations.ShiftedFunctionals

/-!
# Functionals of classes of degree two

Let the first of two monoidal functors go on to the second up to isomorphism, and let the second end
in the base of a unit triangle.  The deformations of the sheaves along the triangle have classes.
If a functional on a sheaf is universal, then composition with a map of degree two is composition
with the class of the deformation, up to a map of the coefficients.

## Main definitions and results

* `SatakeTheory.MainEquivalence.NaturalDerivation.ofIso`: derivations of isomorphic functors.
* `SatakeTheory.MainEquivalence.IsDeformationClass.map_comp_δ_comp_eq`: classes on isomorphic sheaves.
* `SatakeTheory.MainEquivalence.exists_shiftedFunctional_comp`: composition with maps of degree two.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Limits Pretriangulated
open Functor.LaxMonoidal Functor.OplaxMonoidal LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

section NaturalDerivation

variable {A C : Type*} [Category* A] [Category* C] [MonoidalCategory A] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C]

/-- Maps without coefficients before the Leibniz rule. -/
theorem tensorHom_comp_leibniz {L M M' M'' N N' N'' : C} (f : M ⟶ M') (g : N ⟶ N')
    (f' : M' ⟶ M'') (x : M' ⟶ M'' ⊗ L) (g' : N' ⟶ N'') (y : N' ⟶ N'' ⊗ L) :
    (f ⊗ₘ g) ≫ leibniz f' x g' y = leibniz (f ≫ f') (f ≫ x) (g ≫ g') (g ≫ y) := by
  simp only [leibniz, leibnizLeft, leibnizRight, Preadditive.comp_add, assoc,
    tensorHom_comp_tensorHom_assoc]

/-- Natural derivations of isomorphic monoidal functors. -/
def NaturalDerivation.ofIso {W W' : A ⥤ C} [W.Monoidal] [W'.Monoidal] {L : C}
    (E : NaturalDerivation W L) (e : W' ≅ W) [NatTrans.IsMonoidal e.hom] :
    NaturalDerivation W' L where
  app V := e.hom.app V ≫ E.app V ≫ e.inv.app V ▷ L
  naturality f := by
    rw [e.hom.naturality_assoc, reassoc_of% E.naturality f, assoc, assoc, ← comp_whiskerRight,
      ← comp_whiskerRight, e.inv.naturality]
  tensor V M := by
    have h := NatTrans.IsMonoidal.tensor (τ := e.hom) V M
    have h' : μ W V M ≫ e.inv.app (V ⊗ M) = (e.inv.app V ⊗ₘ e.inv.app M) ≫ μ W' V M := by
      rw [← cancel_mono (e.hom.app (V ⊗ M)), assoc, assoc, h, Iso.inv_hom_id_app,
        tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app, comp_id,
        id_tensorHom_id, id_comp]
    rw [reassoc_of% h, reassoc_of% E.tensor V M, ← comp_whiskerRight, h', comp_whiskerRight,
      ← assoc (leibniz _ _ _ _), leibniz_comp_tensorHom, reassoc_of% tensorHom_comp_leibniz]
    simp

end NaturalDerivation

universe v₁ v₂ u₁ u₂

variable {A : Type*} [Category* A] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {I : D ⥤ C} {S : C ⥤ D} [I.Monoidal] {adj : I ⊣ S} {T : UnitTriangle adj} {R : A ⥤ D}

/-- **The connecting map after a functional**, by the class of the deformation. -/
theorem IsDeformationClass.homEquiv_comp_boundary [MonoidalCategory A] [R.Monoidal] {M : D}
    {x : I.obj M ⟶ I.obj M ⊗ T.degree} (hx : IsDeformationClass T R x) (g : I.obj M ⟶ 𝟙_ C) :
    adj.homEquiv _ _ g ≫ T.boundary =
      adj.homEquiv _ _ (x ≫ g ▷ T.degree ≫ (λ_ _).hom) := by
  have h := ((hx (𝟙_ A) (g ≫ ε I ≫ I.map (ε R))).comp_right (η R)).homEquiv_comp_boundary
  have h' : ((g ≫ ε I ≫ I.map (ε R)) ≫ I.map (η R)) ≫ η I = g := by simp [← Functor.map_comp]
  rw [h'] at h
  rw [h, assoc, assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, h']

/-- Maps that kill the unit factor through the connecting map. -/
theorem exists_boundary_comp (T : UnitTriangle adj) {X : D} (f : S.obj (𝟙_ C) ⟶ X)
    (hf : adj.homEquiv (𝟙_ D) (𝟙_ C) (η I) ≫ f = 0) : ∃ g, f = T.boundary ≫ g := by
  obtain ⟨g : T.fibre⟦(1 : ℤ)⟧ ⟶ X, hg⟩ := Triangle.yoneda_exact₃ _ T.mem f hf
  have h : T.boundary ≫ T.cofibreIso.inv ≫ g = T.connecting ≫ g := by simp [UnitTriangle.boundary]
  exact ⟨_, hg.trans h.symm⟩

variable {B C₀ : Type*} [Category* B] [Category* C₀] [MonoidalCategory C₀] {F : B ⥤ C₀}
  {G : C₀ ⥤ C} [G.Monoidal] {H : B ⥤ D} (i : F ⋙ G ≅ H ⋙ I)

/-- **The functional of a map of degree two.** -/
theorem IsDeformationClass.exists_functional_eq [MonoidalCategory A] [R.Monoidal]
    [HasZeroMorphisms C] [G.Full] {K : B}
    {x : I.obj (H.obj K) ⟶ I.obj (H.obj K) ⊗ T.degree} (hx : IsDeformationClass T R x)
    {κ : F.obj K ⟶ 𝟙_ C₀} (hκ : ∀ f : F.obj K ⟶ 𝟙_ C₀, ∃ s, f = κ ≫ s) {V : C}
    (hV : ∀ f : 𝟙_ C ⟶ V, f = 0)
    (hS : ∀ a : S.obj T.degree ⟶ S.obj V, ∃ l, a = S.map l) {K' : B} {ξ : K ⟶ K'}
    (hξ : ∀ θ : H.obj K' ⟶ S.obj V, ∃ (c : H.obj K ⟶ S.obj (𝟙_ C)) (ζ : _ ⟶ _),
      H.map ξ ≫ θ = c ≫ ζ) (θ : G.obj (F.obj K') ⟶ V) :
    ∃ l : T.degree ⟶ V, (i.hom.app K ≫ x ≫ i.inv.app K ▷ T.degree) ≫ (G.map κ ≫ η G) ▷ T.degree ≫
      (λ_ _).hom ≫ l = G.map (F.map ξ) ≫ θ := by
  obtain ⟨c, ζ, h⟩ := hξ (adj.homEquiv _ _ (i.inv.app K' ≫ θ))
  obtain ⟨c, rfl⟩ := (adj.homEquiv _ _).surjective c
  obtain ⟨f, hf⟩ := G.map_surjective (i.hom.app K ≫ c ≫ ε G)
  obtain ⟨s, rfl⟩ := hκ f
  let κ' : I.obj (H.obj K) ⟶ 𝟙_ C := i.inv.app K ≫ G.map κ ≫ η G
  let s' : 𝟙_ C ⟶ 𝟙_ C := ε G ≫ G.map s ≫ η G
  have hc : c = κ' ≫ s' := by
    rw [← cancel_epi (i.hom.app K), ← cancel_mono (ε G), assoc, ← hf]
    simp [κ', s']
  obtain ⟨g, hg⟩ := exists_boundary_comp T (S.map s' ≫ ζ) ((adj.homEquiv _ _).symm.injective
    ((cancel_epi (ε I)).1 ((hV _).trans (hV _).symm)))
  obtain ⟨l, rfl⟩ := hS g
  refine ⟨l, ?_⟩
  have h₁ : H.map ξ ≫ adj.homEquiv _ _ (i.inv.app K' ≫ θ) =
      adj.homEquiv _ _ (x ≫ κ' ▷ T.degree ≫ (λ_ _).hom ≫ l) := by
    rw [h, hc, adj.homEquiv_naturality_right, assoc, hg, reassoc_of% hx.homEquiv_comp_boundary κ',
      ← adj.homEquiv_naturality_right]
    simp only [assoc]
  rw [← adj.homEquiv_naturality_left] at h₁
  have h₂ := congrArg (i.hom.app K ≫ ·) ((adj.homEquiv _ _).injective h₁)
  have h₃ := i.hom.naturality_assoc ξ (i.inv.app K' ≫ θ)
  rw [Iso.hom_inv_id_app_assoc] at h₃
  simp only [assoc, κ', comp_whiskerRight] at h₂ ⊢
  exact h₂.symm.trans h₃.symm

variable [BraidedCategory C] [Preadditive C] [MonoidalCategory B] [F.Monoidal] [H.Monoidal]
  [NatTrans.IsMonoidal i.hom]

/-- **The class along a deformation** is the value of the natural derivation, on an isomorphic
sheaf. -/
theorem IsDeformationClass.map_comp_δ_comp_eq [(R ⋙ I).EssSurj]
    [∀ a, IsIso (adj.projectionMap (R.obj a) (𝟙_ C))] {E : NaturalDerivation (H ⋙ I) T.degree}
    (hE : ∀ V, IsDeformationClass T R (M := H.obj V) (E.app V)) {V M : B} (r : V ≅ M) {W : D}
    (b : H.obj V ≅ W) {X : C₀} (s : I.obj W ≅ G.obj X) (t : X ≅ F.obj M)
    (ht : i.hom.app V ≫ I.map b.hom ≫ s.hom ≫ G.map t.hom = G.map (F.map r.hom)) {L : C₀}
    {f : X ⟶ X ⊗ L} {l : G.obj L ⟶ T.degree}
    (hx : IsDeformationClass T R (s.hom ≫ G.map f ≫ δ G _ _ ≫ (s.inv ⊗ₘ l))) :
    G.map (t.inv ≫ f ≫ t.hom ▷ L) ≫ δ G _ _ ≫ _ ◁ l = (E.ofIso i).app M := by
  have h₁ := (hE V).naturality hx b.hom
  have h₂ := (E.ofIso i).naturality r.hom
  have h₃ : i.inv.app V ≫ G.map (F.map r.hom) = I.map b.hom ≫ s.hom ≫ G.map t.hom := by
    rw [← ht, Iso.inv_hom_id_app_assoc]
  have h₄ : (s.inv ⊗ₘ l) ≫ (s.hom ≫ G.map t.hom) ▷ T.degree =
      G.map t.hom ▷ G.obj L ≫ G.obj (F.obj M) ◁ l := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, s.inv_hom_id_assoc, comp_id, tensorHom_def]
  refine (cancel_epi ((F ⋙ G).map r.hom)).1 (Eq.trans ?_ h₂.symm)
  change G.map (F.map r.hom) ≫ _ =
    (i.hom.app V ≫ E.app V ≫ i.inv.app V ▷ T.degree) ≫ G.map (F.map r.hom) ▷ T.degree
  rw [assoc, assoc, ← comp_whiskerRight, h₃, comp_whiskerRight, reassoc_of% h₁, h₄, ← ht]
  simp only [assoc, G.map_comp, Iso.map_hom_inv_id_assoc, δ_natural_left_assoc]

variable [MonoidalCategory A] [R.Monoidal] [MonoidalPreadditive C] [HasShift B ℤ] [G.Full]
  [G.Faithful]

/-- **Composition with a class of degree two** is composition with the class of a deformation, up
to a map of the coefficients. -/
theorem exists_shiftedFunctional_comp (E : NaturalDerivation (H ⋙ I) T.degree)
    (hE : ∀ V, IsDeformationClass T R (M := H.obj V) (E.app V)) {P K M : B}
    (hP : ∀ n, E.app (tensorPowers P n) = 0) (j : shiftFunctor B (1 : ℤ) ≅ tensorLeft P)
    {κ : F.obj K ⟶ 𝟙_ C₀} (hκ : ∀ f : F.obj K ⟶ 𝟙_ C₀, ∃ s, f = κ ≫ s)
    (hV : ∀ f : 𝟙_ C ⟶ G.obj (F.obj (P ⊗ P)), f = 0)
    (hS : ∀ a : S.obj T.degree ⟶ S.obj (G.obj (F.obj (P ⊗ P))), ∃ l, a = S.map l)
    {ξ : ShiftedHom K K (2 : ℤ)}
    (hξ : ∀ θ : H.obj (K⟦(2 : ℤ)⟧) ⟶ S.obj (G.obj (F.obj (P ⊗ P))),
      ∃ (c : H.obj K ⟶ S.obj (𝟙_ C)) (ζ : _ ⟶ _), H.map ξ ≫ θ = c ≫ ζ)
    {L : C₀} (l : G.obj L ⟶ T.degree) {f : F.obj M ⟶ F.obj M ⊗ L}
    (hf : G.map f ≫ δ G _ _ ≫ _ ◁ l = (E.ofIso i).app M) :
    ∃ m : L ⟶ F.obj (P ⊗ P), ∀ {n : ℕ} (h : (2 : ℤ) + n = (n + 2 : ℕ))
      (z : ShiftedHom M K (n : ℤ)), shiftedFunctional j F κ (z.comp ξ h) =
        f ≫ shiftedFunctional j F κ z ▷ L ≫ _ ◁ m ≫ μ F _ _ ≫
          F.map (α_ (tensorPowers P n) P P).inv := by
  obtain ⟨l', hl⟩ := (hE K).exists_functional_eq i hκ hV hS hξ
    (G.map (F.map (shiftTwoTensor j K) ≫ δ F _ _ ≫ _ ◁ κ ≫ (ρ_ _).hom))
  obtain ⟨m, hm⟩ := G.map_surjective (l ≫ l')
  have h₀ (n) : (E.ofIso i).app (tensorPowers P n) = 0 := by simp [NaturalDerivation.ofIso, hP]
  have h₁ : (E.ofIso i).app K ≫ (G.map κ ≫ η G) ▷ _ ≫ (λ_ _).hom ≫ l' =
      G.map (functionalOf F κ (ξ ≫ shiftTwoTensor j K)) := by
    refine hl.trans ?_
    simp [functionalOf]
  have h₂ : G.map (f ≫ _ ◁ m) ≫ δ G _ _ = (E.ofIso i).app M ≫ _ ◁ l' := by
    rw [← hf, G.map_comp, assoc, ← δ_natural_right, hm]
    simp
  refine ⟨m, fun {n} h z => ?_⟩
  rw [(E.ofIso i).shiftedFunctional_comp j h₀ l' h₁ h₂ h z]
  simp only [assoc, whisker_exchange_assoc]
  rfl

end SatakeTheory.MainEquivalence
