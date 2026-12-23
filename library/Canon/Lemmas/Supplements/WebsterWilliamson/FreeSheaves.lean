import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.CartesianSheaf

/-!
# Functors of modules and constructible sheaves

Let `G` be a functor of modules that preserves filtered colimits. It takes the stalks of a sheaf `K`
to those of the sheaf of the presheaf `G K`. So this sheaf is locally constant, or compatible with
inverse images, where `K` is.

## Main results

* `Supplements.WebsterWilliamson.isCartesian_of_comp`
* `Supplements.WebsterWilliamson.isConstantOver_of_comp`
-/

open CategoryTheory Limits Opposite WebsterWilliamson

noncomputable section

namespace Supplements.WebsterWilliamson

section

variable {C : Type*} [Category* C] [LocallySmall.{0} C] {J : GrothendieckTopology C}
  {A B : Type*} [Category* A] [Category* B] [HasColimitsOfSize.{0, 0} A]
  [HasColimitsOfSize.{0, 0} B] (G : A ⥤ B) [PreservesFilteredColimitsOfSize.{0, 0} G]
  {K : Sheaf J A} {L : Sheaf J B} (η : K.obj ⋙ G ⟶ L.obj)

/-- The map from the image of a stalk to the stalk of the image. -/
def stalkComparison (Φ : GrothendieckTopology.Point.{0} J) :
    G.obj (Φ.sheafFiber.obj K) ⟶ Φ.sheafFiber.obj L :=
  (Φ.presheafFiberCompIso G).inv.app K.obj ≫ Φ.presheafFiber.map η

theorem map_toPresheafFiber_stalkComparison (Φ : GrothendieckTopology.Point.{0} J) {X : C}
    (x : Φ.fiber.obj X) : G.map (Φ.toPresheafFiber X x K.obj) ≫ stalkComparison G η Φ =
      η.app (op X) ≫ Φ.toPresheafFiber X x L.obj :=
  (congrArg (· ≫ _) (Φ.toPresheafFiber_presheafFiberCompIso_hom_app G X x K.obj).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (Φ.toPresheafFiber X x (K.obj ⋙ G) ≫ ·)
      ((Φ.presheafFiberCompIso G).hom_inv_id_app_assoc K.obj _)).trans
        (Φ.toPresheafFiber_naturality η X x)))

theorem stalkComparison_naturality {Φ Ψ : GrothendieckTopology.Point.{0} J} (π : Φ ⟶ Ψ) :
    G.map (π.sheafFiber.app K) ≫ stalkComparison G η Φ =
      stalkComparison G η Ψ ≫ π.sheafFiber.app L := by
  refine (cancel_epi ((Ψ.presheafFiberCompIso G).hom.app K.obj)).1
    (Ψ.presheafFiber_hom_ext fun X x ↦ ?_)
  refine (Ψ.toPresheafFiber_presheafFiberCompIso_hom_app_assoc G X x K.obj _).trans
    (.trans ?_ (Ψ.toPresheafFiber_presheafFiberCompIso_hom_app_assoc G X x K.obj _).symm)
  refine (G.map_comp_assoc _ _ _).symm.trans ((congrArg (G.map · ≫ _)
    (GrothendieckTopology.Point.toPresheafFiber_comp_presheafFiber π K.obj x)).trans ?_)
  refine (map_toPresheafFiber_stalkComparison G η Φ _).trans (.trans ?_
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (map_toPresheafFiber_stalkComparison G η Ψ x))).symm)
  exact (congrArg (_ ≫ ·)
    (GrothendieckTopology.Point.toPresheafFiber_comp_presheafFiber π L.obj x).symm).trans
      (Category.assoc _ _ _).symm

end

/-- Two quotients by the multiples of `r` are isomorphic, if the objects are. -/
theorem isIso_of_exact {A : Type*} [Category* A] [Abelian A] {r : ℕ} {X Y X' Y' : A} {f : X ⟶ X'}
    {g : Y ⟶ Y'} [Epi f] (hf : (r • 𝟙 X) ≫ f = 0) [Epi g] {hg : (r • 𝟙 Y) ≫ g = 0}
    (hg' : (ShortComplex.mk _ _ hg).Exact) {e : X ⟶ Y} [IsIso e] {h : X' ⟶ Y'}
    (w : f ≫ h = e ≫ g) : IsIso h := by
  have : Epi (ShortComplex.mk _ _ hg).g := ‹Epi g›
  have hk : (r • 𝟙 Y) ≫ inv e ≫ f = 0 := by
    rw [← cancel_epi e, Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul,
      IsIso.hom_inv_id_assoc, comp_zero, ← hf, Preadditive.nsmul_comp, Category.id_comp]
  have hk' : g ≫ hg'.desc (inv e ≫ f) hk = inv e ≫ f := hg'.g_desc _ hk
  refine ⟨hg'.desc (inv e ≫ f) hk, (cancel_epi f).1 ?_, (cancel_epi g).1 ?_⟩
  · rw [reassoc_of% w, hk', IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [reassoc_of% hk', w, IsIso.inv_hom_id_assoc, Category.comp_id]

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R R' : Type} [CommRing R] [CommRing R']
  {G : ModuleCat.{0} R ⥤ ModuleCat.{0} R'} [PreservesFilteredColimitsOfSize.{0, 0} G]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
  {L : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R')} {η : K.obj ⋙ G ⟶ L.obj}

theorem map_germ_stalkComparison {P Q : GeometricPoint S F} (a : Q ⟶ P) :
    G.map (germ K a) ≫ stalkComparison G η P.toPoint = η.app (op Q.scheme) ≫ germ L a :=
  map_toPresheafFiber_stalkComparison G η P.toPoint _

theorem map_valueTrans_stalkComparison {P : GeometricPoint S F} {q : LisseEtale S F}
    (g : P.scheme ⟶ q) : G.map ((valueTrans g).app K) ≫ stalkComparison G η P.toPoint =
      η.app (op q) ≫ (valueTrans g).app L := by
  refine (congrArg (· ≫ _) (G.map_comp _ _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (map_germ_stalkComparison (𝟙 P))).trans ?_))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (η.naturality g.op)).trans
    (Category.assoc _ _ _))

variable {r : ℕ} (hη : ∀ P : GeometricPoint S F, Epi (stalkComparison G η P.toPoint) ∧
  ∃ w, (ShortComplex.mk (r • 𝟙 _) (stalkComparison G η P.toPoint) w).Exact)
include hη

theorem isCartesian_of_comp (hK : IsCartesian S F R K) : IsCartesian S F R' L :=
  isCartesian_of_isIso fun {P Q} π ↦ by
    obtain ⟨_, _, hP⟩ := hη P
    obtain ⟨_, hQ, _⟩ := hη Q
    have := hK.isIso π
    exact isIso_of_exact hQ hP (stalkComparison_naturality G η π).symm

theorem isConstantOver_of_comp (hL : r • 𝟙 L = 0) {p : LisseEtale S F}
    {D : Set (PrimeSpectrum p.ring)} (hK : IsConstantOver D K)
    (hK' : ∀ P : GeometricPoint S F, Finite (P.toPoint.sheafFiber.obj K : ModuleCat.{0} R) →
      Finite (P.toPoint.sheafFiber.obj L : ModuleCat.{0} R')) :
    IsConstantOver D L := fun P f hf hf' ↦ by
  obtain ⟨_, w, hP⟩ := hη P
  have : Epi (ShortComplex.mk _ _ w).g := ‹Epi _›
  obtain ⟨h₀, Q, a, σ, hσ, h⟩ := hK P f hf hf'
  let τ : G.obj (P.toPoint.sheafFiber.obj K) ⟶ (sectionsAt Q.scheme).obj L := G.map σ ≫ η.app _
  have hτ : (r • 𝟙 _) ≫ τ = 0 := by
    have h₁ : r • 𝟙 ((sectionsAt Q.scheme).obj L) = 0 := by
      rw [← (sectionsAt _).map_id, ← Functor.map_nsmul, hL, Functor.map_zero]
    rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id τ, ← Preadditive.comp_nsmul,
      h₁, comp_zero]
  have h₁ : stalkComparison G η P.toPoint ≫ hP.desc τ hτ = τ := hP.g_desc τ hτ
  refine ⟨hK' P h₀, Q, a, hP.desc τ hτ, (cancel_epi (stalkComparison G η P.toPoint)).1 ?_,
    fun P' g hg ↦ ?_⟩
  · rw [reassoc_of% h₁, Category.assoc]
    refine (congrArg (_ ≫ ·) (map_germ_stalkComparison a).symm).trans ?_
    rw [← G.map_comp_assoc, hσ, G.map_id, Category.id_comp, Category.comp_id]
  · obtain ⟨_, _, hP'⟩ := hη P'
    have := h P' g hg
    refine isIso_of_exact w hP' (e := G.map (σ ≫ (valueTrans g).app K)) ?_
    rw [reassoc_of% h₁, Category.assoc, G.map_comp_assoc, map_valueTrans_stalkComparison]

end Supplements.WebsterWilliamson
