import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.Source
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Counit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.TripleProjection
import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition

/-!
# The second whiskering of the second triangle

In the whiskering of the counit by `D`, translates of values by triples and by `D` are values at
translates, triples acting on pairs through the regrouping of the iterated composites. On the pair
of units the central images act by the centred structures.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] endofunctorMonoidalCategory CenteredBimodule.outerRightAction
  CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}

namespace CentralAlgebraComposition

variable {E F : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {G : CentralAlgebra E F}
  {P : CentralAlgebra A E} {Q : CentralAlgebra B F} {T : CentralAlgebra A F}
  {γP : CentralAlgebraComposition C D P} {γT : CentralAlgebraComposition P G T}
  {γQ : CentralAlgebraComposition D G Q} {γT' : CentralAlgebraComposition C Q T}
  {α : ∀ (c : C.carrier) (d : D.carrier) (g : G.carrier),
      γT.proj.obj (γP.proj.obj (c, d), g) ≅ γT'.proj.obj (c, γQ.proj.obj (d, g))}
  (hα : IsAssociativity γP γT γQ γT' α)

/-- Associativity matches the two projections of triples to the iterated composites. -/
noncomputable def IsAssociativity.tripleProjIso :
    (prodLeftBracket C.carrier D.carrier G.carrier ⋙ γP.proj.prod (𝟭 G.carrier)) ⋙ γT.proj ≅
      (𝟭 C.carrier).prod γQ.proj ⋙ γT'.proj :=
  NatIso.ofComponents (fun q ↦ α q.1 q.2.1 q.2.2) fun f ↦ hα.naturality f.1 f.2.1 f.2.2

instance : NatTrans.IsMonoidal hα.tripleProjIso.hom where
  unit := by
    have e₁ : ε (γP.proj.prod (𝟭 G.carrier)) ≫ (γP.proj.prod (𝟭 G.carrier)).map
        (ε (prodLeftBracket C.carrier D.carrier G.carrier)) = ε γP.proj ×ₘ 𝟙 (𝟙_ G.carrier) := by
      refine Prod.ext ?_ (Category.comp_id _)
      change ε γP.proj ≫ γP.proj.map (𝟙 _) = ε γP.proj
      simp
    have e₂ : ε ((𝟭 C.carrier).prod γQ.proj) = 𝟙 (𝟙_ C.carrier) ×ₘ ε γQ.proj := rfl
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, e₁,
      e₂, Category.assoc]
    exact hα.unit
  tensor p q := by
    have e₁ : μ (γP.proj.prod (𝟭 G.carrier)) ((p.1, p.2.1), p.2.2) ((q.1, q.2.1), q.2.2) ≫
        (γP.proj.prod (𝟭 G.carrier)).map
          (μ (prodLeftBracket C.carrier D.carrier G.carrier) p q) =
        μ γP.proj (p.1, p.2.1) (q.1, q.2.1) ×ₘ 𝟙 (p.2.2 ⊗ q.2.2) := by
      refine Prod.ext ?_ (Category.comp_id _)
      change μ γP.proj _ _ ≫ γP.proj.map (𝟙 _) = μ γP.proj _ _
      simp
    have e₂ : μ ((𝟭 C.carrier).prod γQ.proj) p q =
        𝟙 (p.1 ⊗ q.1) ×ₘ μ γQ.proj p.2 q.2 := rfl
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    erw [e₁, e₂]
    rw [Category.assoc]
    exact hα.tensor p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2

end CentralAlgebraComposition

namespace CentralAlgebra.MopPairing

variable {C : CentralAlgebra A B} {D S : CentralAlgebra B A} (h : MopPairing C D)
  {P : CentralAlgebra A A} {Q : CentralAlgebra B B}
  {γP : CentralAlgebraComposition C D P} {γQ : CentralAlgebraComposition D C Q}
  {γS : CentralAlgebraComposition Q D S} {γS' : CentralAlgebraComposition D P S}
  {l : CentralAlgebraComposition (CentralAlgebra.id B) D D}
  (G : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G.Monoidal]
  (α : γQ.proj ⋙ G ≅ h.copairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k
    ((G ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))

omit [G.Monoidal] in
/-- The unit acting from the right as a product of units acts trivially. -/
private theorem rightUnitor_assoc {C : Type*} [Category C] [MonoidalCategory C]
    {D : Type*} [Category D]
    [MonoidalRightAction C D] (d : D) :
    (ρᵣ d).hom = d ⊴ᵣ (λ_ (𝟙_ C)).inv ≫ (αᵣ d (𝟙_ C) (𝟙_ C)).hom ≫ (ρᵣ d).hom ⊵ᵣ 𝟙_ C ≫
      (ρᵣ d).hom := by
  rw [← MonoidalRightAction.actionHom_leftUnitor_assoc,
    ← MonoidalRightAction.actionHomRight_comp_assoc]
  simp

omit [G.Monoidal] in
/-- The comparison of tensor products of an embedding as pairs with unit first entry. -/
private theorem inclRight_δ {X : Type*} [Category X] [MonoidalCategory X] {Y : Type*} [Category Y]
    [MonoidalCategory Y] (y y' : Y) :
    δ (inclRight X Y) y y' = (λ_ (𝟙_ X)).inv ×ₘ 𝟙 (y ⊗ y') :=
  Prod.ext (by simp; rfl) (by simp)

/-- A monoidal isomorphism of reversed endofunctor-valued functors, read backwards at an
object. -/
private theorem monoidalIso_δ_app_mop {W : Type*} [Category W] [MonoidalCategory W] {X : Type*}
    [Category X] {F F' : W ⥤ (X ⥤ X)ᴹᵒᵖ} [F.Monoidal] [F'.Monoidal] (σ : F ≅ F')
    [NatTrans.IsMonoidal σ.hom] (a b : W) (c : X) :
    (σ.hom.app (a ⊗ b)).unmop.app c ≫ (δ F' a b).unmop.app c =
      (δ F a b).unmop.app c ≫ (F.obj a).unmop.map ((σ.hom.app b).unmop.app c) ≫
        (σ.hom.app a).unmop.app ((F'.obj b).unmop.obj c) := by
  have e : σ.hom.app (a ⊗ b) ≫ δ F' a b = δ F a b ≫ (σ.hom.app a ⊗ₘ σ.hom.app b) := by
    rw [← cancel_epi (μ F a b), ← Category.assoc, NatTrans.IsMonoidal.tensor]
    simp
  refine (NatTrans.congr_app (congrArg Quiver.Hom.unmop e) c).trans (congrArg (_ ≫ ·) ?_)
  exact ((σ.hom.app a).unmop.naturality ((σ.hom.app b).unmop.app c)).symm

/-- Bookkeeping for moving past the pair of units, seen from the right. -/
private theorem counitMove_algebra {X : Type*} [Category X] {Y : Type*} [Category Y] {Z : Type*}
    [Category Z] (F : X ⥤ Y ⥤ Z) {a a₁ a₂ : X} {y y' : Y} {z₀ z₁ z₂ z₃ : Z} {v : z₀ ⟶ z₁}
    {L : z₁ ⟶ (F.obj a).obj y} {p : a ⟶ a₁} {q : a₁ ⟶ a₂} {b : y ⟶ y'} {a₃ : X} {t : a₃ ≅ a₂}
    {R : z₂ ≅ (F.obj a₃).obj y'} {i : z₂ ⟶ z₃} {i' : z₃ ⟶ z₂} (hi : i ≫ i' = 𝟙 z₂)
    {a' : X} {p' : a ⟶ a'} {q' : a' ⟶ a₂} (hpq : p ≫ q = p' ≫ q') :
    ((v ≫ L ≫ (Functor.uncurry.obj F).map (p ×ₘ 𝟙 y)) ≫
        (Functor.uncurry.obj F).map (q ×ₘ b) ≫
          (((Functor.uncurry.obj F).map (t.inv ×ₘ 𝟙 y') ≫ R.inv) ≫ i)) ≫
      i' ≫ R.hom ≫ (F.map t.hom).app y' =
    v ≫ L ≫ (F.map p').app y ≫ (F.map q').app y ≫ (F.obj a₂).map b := by
  have e : (F.map p').app y ≫ (F.map q').app y = (F.map (p ≫ q)).app y := by
    rw [← NatTrans.comp_app, ← F.map_comp, hpq]
  rw [reassoc_of% e]
  simp [reassoc_of% hi]

/-- Moving an identification to the other side. -/
private theorem shift_image {T : Type*} [Category T] {s t u v : T} {S : s ⟶ t}
    {r : s ⟶ u} {e : u ⟶ v}
    {A : v ≅ t} {e' : v ⟶ u} (h : S = r ≫ e ≫ A.hom) (he : e ≫ e' = 𝟙 u) :
    S ≫ A.inv ≫ e' = r := by
  simp [h, he]

/-- Bookkeeping for the centred structure on an image, seen from the right. -/
private theorem move_image {T : Type*} [Category T] [MonoidalCategory T] {M : Type*} [Category M]
    [MonoidalLeftAction T M] {X : Type*} [Category X] {Y : Type*} [Category Y] {s t u : T}
    (i : s ⟶ t) (r : t ⟶ u) (F : X ⥤ Y ⥤ M) {a a' : X} {y y' : Y} {e : M}
    (L : u ⊙ₗ e ⟶ (F.obj a).obj y) (f : a ⟶ a') (g : y ⟶ y') :
    (i ≫ r) ⊵ₗ e ≫ L ≫ (F.map f).app y ≫ (F.obj a').map g =
      i ⊵ₗ e ≫ r ⊵ₗ e ≫ L ≫ (F.obj a).map g ≫ (F.map f).app y' := by
  simp

/-- Bookkeeping for an agreement on the pair of units, seen from the right. -/
private theorem coagree_algebra {X : Type*} [Category X] {Y : Type*} [Category Y] {Z : Type*}
    [Category Z] (F : X ⥤ Y ⥤ Z) {a₁ a₂ a₃ a₄ : X} {y : Y} {z₀ z₁ z₂ z₃ : Z} {v : z₀ ⟶ z₁}
    {v' : z₂ ⟶ z₃} {L : z₁ ⟶ (F.obj a₁).obj y} {L' : z₂ ≅ (F.obj a₄).obj y} {w : z₁ ⟶ z₂}
    {p : a₁ ⟶ a₂} {c : a₂ ⟶ a₃} {q : a₄ ≅ a₃} {f : a₁ ⟶ a₄}
    (hw : w ≫ L'.hom = L ≫ (F.map f).app y) (hf : f ≫ q.hom = p ≫ c) :
    (v ≫ L ≫ (Functor.uncurry.obj F).map (p ×ₘ 𝟙 y)) ≫
        (Functor.uncurry.obj F).map (c ×ₘ 𝟙 y) ≫
          (((Functor.uncurry.obj F).map (q.inv ×ₘ 𝟙 y) ≫ L'.inv) ≫ v') =
      v ≫ w ≫ v' := by
  have e : p ≫ c ≫ q.inv = f := by rw [← Category.assoc, ← hf, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  have hw' : L ≫ (F.map f).app y ≫ L'.inv = w := by
    rw [← Category.assoc, ← hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← hw', ← e]
  simp

/-- A morphism moved round a unit and back. -/
private theorem shift_middle {V : Type*} [Category V] [MonoidalCategory V] {z I J : V} {g : z ⟶ I}
    {g' : I ⟶ z} (hg : g' ≫ g = 𝟙 I) {e : 𝟙_ V ⟶ J} {η' : J ⟶ 𝟙_ V} (he : e ≫ η' = 𝟙 _)
    {t : (I ⊗ 𝟙_ V) ⊗ J ⟶ I ⊗ 𝟙_ V} (ht : t = (I ⊗ 𝟙_ V) ◁ η' ≫ (ρ_ _).hom) :
    (𝟙_ V ⊗ 𝟙_ V) ◁ g' ≫ (λ_ (𝟙_ V)).hom ▷ z ≫ (λ_ z).hom ≫ (ρ_ z).inv ≫ (ρ_ (z ⊗ 𝟙_ V)).inv ≫
        (z ⊗ 𝟙_ V) ◁ e ≫ (g ▷ 𝟙_ V) ▷ J ≫ t =
      (λ_ (𝟙_ V)).hom ▷ I ≫ (λ_ I).hom ≫ (ρ_ I).inv := by
  subst ht
  rw [← whisker_exchange_assoc (g ▷ 𝟙_ V) η', ← MonoidalCategory.whiskerLeft_comp_assoc, he,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, rightUnitor_naturality,
    Iso.inv_hom_id_assoc, ← rightUnitor_inv_naturality, whisker_exchange_assoc,
    leftUnitor_naturality_assoc, reassoc_of% hg]

/-- Bookkeeping for the middle isomorphism on the unit, acting from the left. -/
private theorem mid_coalgebra {k : Type*} [CommRing k] {W V : Type*} [Category W] [Category V]
    {P : Type*} [Category P] [Preadditive P] [Linear k P]
    (G : W ⥤ (CocontinuousLinearFunctor k P P)ᴹᵒᵖ)
    {j : V ⥤ W} {F : V ⥤ (CocontinuousLinearFunctor k P P)ᴹᵒᵖ} (α : j ⋙ G ⟶ F) {v v' v'' : V}
    (g : v' ⟶ v'') {c : P} (u : (F.obj v).unmop.obj.obj c ⟶ (F.obj v'').unmop.obj.obj c)
    {m : j.obj v ⟶ j.obj v'} {μ' : F.obj v ⟶ F.obj v'}
    (hm : G.map m ≫ α.app v' = α.app v ≫ μ')
    (hu : μ'.unmop.hom.app c ≫ (F.map g).unmop.hom.app c = u) :
    (cocontinuousMopι.map (G.map (m ≫ j.map g))).unmop.app c ≫ (α.app v'').unmop.hom.app c =
      (α.app v).unmop.hom.app c ≫ u := by
  have h : G.map (m ≫ j.map g) ≫ α.app v'' = α.app v ≫ μ' ≫ F.map g := by
    have := α.naturality g
    simp only [Functor.comp_map] at this
    rw [G.map_comp, Category.assoc, this, reassoc_of% hm]
  rw [← hu]
  exact NatTrans.congr_app (congrArg (fun t ↦ t.unmop.hom) h) c

/-- Bookkeeping for a middle isomorphism carried through associativity. -/
private theorem assoc_middleImage {T : Type*} [Category T] [MonoidalCategory T]
    {S' : Type*} [Category S']
    {M : Type*} [Category M] [MonoidalLeftAction T M] {j : S' ⥤ T}
    {s₀ s₁ s₂ : S'} {t₀ t₁ t₂ t₃ : T} {A₀ : j.obj s₀ ≅ t₀} {A₁ : j.obj s₁ ⟶ t₂}
    {A₂ : j.obj s₂ ⟶ t₃} {m : s₀ ⟶ s₁} {g : s₁ ⟶ s₂} {η' : t₀ ⟶ t₁} {R : t₁ ⟶ t₂}
    {g' : t₂ ⟶ t₃} {e : M} (hm : j.map m ≫ A₁ = A₀.hom ≫ η' ≫ R) (hg : j.map g ≫ A₂ = A₁ ≫ g')
    {f : s₀ ⟶ s₂} {r : t₀ ⟶ t₃} (hf : f = m ≫ g) (hr : r = η' ≫ R ≫ g') :
    A₀.inv ⊵ₗ e ≫ j.map f ⊵ₗ e ≫ A₂ ⊵ₗ e = r ⊵ₗ e := by
  subst hf hr
  rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
    j.map_comp, Category.assoc, hg, reassoc_of% hm, Iso.inv_hom_id_assoc]

/-- Bookkeeping for two centred structures carried by one action from the left. -/
private theorem centered_coalgebra {X : Type*} [Category X] {x₀ x₁ t₁ zl zl' w₁ w₂ w₃ u₁ u₂ m : X}
    {σ : x₀ ⟶ x₁} {co : x₁ ⟶ t₁} {s : w₁ ≅ t₁} {Pgr : w₁ ⟶ zl'} {Pg : w₁ ⟶ w₂} {rI : zl' ≅ w₂}
    {σz : w₂ ⟶ w₃} {Fg : t₁ ⟶ w₃} {TR : w₃ ⟶ u₁} {R : u₁ ⟶ m} {cR : zl' ⟶ m}
    {lI : zl ≅ x₀} {T : x₁ ⟶ u₂} {L : u₂ ⟶ m} {cL : zl ⟶ m}
    (hP : Pgr = Pg ≫ rI.inv) (nat : Pg ≫ σz = s.hom ≫ Fg)
    (hR : cR = (rI.hom ≫ σz ≫ TR) ≫ R) (hL : cL = (lI.hom ≫ σ ≫ T) ≫ L)
    (core : co ≫ Fg ≫ TR ≫ R = T ≫ L) :
    σ ≫ co ≫ s.inv ≫ Pgr ≫ cR = lI.inv ≫ cL := by
  subst hP hR hL
  simp [reassoc_of% nat, core]

/-- Moving a morphism to the other side of a unit through a half-braiding with the unit. -/
private theorem centered_cocore {V : Type*} [Category V] [MonoidalCategory V]
    {I J z : V} (g' : I ⟶ z)
    {η' : J ⟶ 𝟙_ V} {co : (𝟙_ V ⊗ 𝟙_ V) ⊗ I ⟶ (I ⊗ 𝟙_ V) ⊗ J}
    (hco : co ≫ (I ⊗ 𝟙_ V) ◁ η' ≫ (ρ_ _).hom = (λ_ (𝟙_ V)).hom ▷ I ≫ (λ_ I).hom ≫ (ρ_ I).inv)
    {β : z ⊗ 𝟙_ V ⟶ 𝟙_ V ⊗ z} (hβ : β = (ρ_ z).hom ≫ (λ_ z).inv) :
    co ≫ (g' ▷ 𝟙_ V) ▷ J ≫ (z ⊗ 𝟙_ V) ◁ η' ≫ (ρ_ _).hom ≫ β =
      (𝟙_ V ⊗ 𝟙_ V) ◁ g' ≫ (λ_ (𝟙_ V)).hom ▷ z := by
  subst hβ
  rw [← whisker_exchange_assoc (g' ▷ 𝟙_ V) η', rightUnitor_naturality_assoc, reassoc_of% hco,
    rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc, ← leftUnitor_naturality_assoc,
    Iso.hom_inv_id, Category.comp_id, whisker_exchange]

/-- Bookkeeping for the centred structure on the first central image. -/
private theorem leftImage_algebra {X : Type*} [Category X] {Y : Type*} [Category Y] {Z : Type*}
    [Category Z] (F : X ⥤ Y ⥤ Z) {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : X} {y : Y}
    {z₀ z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ : Z}
    {v : z₀ ⟶ z₁} {L : z₁ ⟶ (F.obj a₁).obj y} {p : a₁ ⟶ a₂} {c : a₂ ⟶ a₃} {q : a₃ ⟶ a₄}
    {L' : z₂ ≅ (F.obj a₄).obj y} {w : z₂ ⟶ z₃} {m : z₃ ⟶ z₄} {mv : z₄ ⟶ z₅} {F' : z₅ ⟶ z₆}
    {A : z₄ ⟶ z₇} {w' : z₃ ⟶ z₂} {gS : z₂ ⟶ z₈} {M : z₈ ⟶ z₇} {L₁ : z₇ ⟶ z₉} {β : z₁₀ ⟶ z₆}
    {Λ : z₉ ⟶ z₁₀} {r : a₄ ⟶ a₅} {L'' : z₈ ⟶ (F.obj a₅).obj y} {cR : a₅ ⟶ a₆}
    {lam : (F.obj a₆).obj y ⟶ z₁₁} {bal : z₁₁ ⟶ z₁₀} {r' : a₁ ⟶ a₇} {cL : a₇ ⟶ a₆}
    {f₀ : z₀ ⟶ z₁₂} {cV : z₁₂ ⟶ z₅} {lS : z₁₂ ⟶ z₁₃} {gS' : z₁ ⟶ z₁₃}
    {Ll : z₁₃ ⟶ (F.obj a₇).obj y} {ia : z₅ ⟶ z₁₄} {RR : z₁₄ ⟶ z₁₁}
    (hmv : mv ≫ F' = A ≫ L₁ ≫ Λ ≫ β) (hm : m ≫ A = w' ≫ gS ≫ M) (hw : w ≫ w' = 𝟙 z₂)
    (hg : gS ≫ L'' = L'.hom ≫ (F.map r).app y)
    (hmid : L'' ≫ (F.map cR).app y ≫ lam ≫ bal = M ≫ L₁ ≫ Λ)
    (hkey : p ≫ c ≫ q ≫ r ≫ cR = r' ≫ cL) (hv : f₀ ≫ lS = v ≫ gS')
    (hg' : gS' ≫ Ll = L ≫ (F.map r').app y)
    (hcV : cV ≫ ia ≫ RR = lS ≫ Ll ≫ (F.map cL).app y ≫ lam)
    (hF : F' = ia ≫ RR ≫ bal ≫ β) :
    (((v ≫ L ≫ (Functor.uncurry.obj F).map (p ×ₘ 𝟙 y)) ≫
        (Functor.uncurry.obj F).map (c ×ₘ 𝟙 y) ≫
          (((Functor.uncurry.obj F).map (q ×ₘ 𝟙 y) ≫ L'.inv) ≫ w)) ≫ m ≫ mv) ≫ F' =
      (f₀ ≫ cV) ≫ F' := by
  have hk : (F.map p).app y ≫ (F.map c).app y ≫ (F.map q).app y ≫ (F.map r).app y ≫
      (F.map cR).app y = (F.map r').app y ≫ (F.map cL).app y := by
    simp only [← NatTrans.comp_app, ← F.map_comp, hkey]
  have hR : (f₀ ≫ cV) ≫ F' =
      v ≫ L ≫ (F.map r').app y ≫ (F.map cL).app y ≫ lam ≫ bal ≫ β := by
    rw [hF, Category.assoc, reassoc_of% hcV, reassoc_of% hv, reassoc_of% hg']
  rw [hR]
  simp only [Category.assoc, hmv]
  rw [reassoc_of% hm, reassoc_of% hw, ← reassoc_of% hmid, reassoc_of% hg]
  simp [reassoc_of% hk]

/-- Bookkeeping for a second middle isomorphism carried through associativity. -/
private theorem shift_middleSnd {T : Type*} [Category T]
    {s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₄ : T} {A₁ : s₁ ≅ t₁}
    {A₃ : s₃ ≅ t₂} {rI : s₀ ⟶ s₁} {P : t₁ ⟶ t₂} {M : s₀ ⟶ s₂} {e : s₂ ⟶ s₃} {A₀ : t₄ ≅ t₀}
    {g₁ : t₄ ⟶ s₁} {g₂ : t₀ ⟶ t₁} {m : t₀ ⟶ t₂} {rI' : s₁ ⟶ s₀} {η' : s₃ ⟶ s₂}
    (h : rI ≫ A₁.hom ≫ P = M ≫ e ≫ A₃.hom) (hg : g₁ ≫ A₁.hom = A₀.hom ≫ g₂)
    (hm : m = g₂ ≫ P) (hrI : rI' ≫ rI = 𝟙 s₁) (he : e ≫ η' = 𝟙 s₂) {gr : t₄ ⟶ s₀}
    (hgr : gr = g₁ ≫ rI') :
    m ≫ (A₃.inv ≫ η') = A₀.inv ≫ gr ≫ M := by
  subst hm hgr
  have h₁ : M = rI ≫ A₁.hom ≫ P ≫ A₃.inv ≫ η' := by rw [reassoc_of% h]; simp [he]
  simp [h₁, reassoc_of% hrI, reassoc_of% hg]

/-- Composites in the second entry of a pair. -/
private theorem map_snd_comp {X : Type*} [Category X] {Y : Type*} [Category Y]
    {T : Type*} [Category T]
    (F : X × Y ⥤ T) (x : X) {y y' y'' : Y} (f : y ⟶ y') (g : y' ⟶ y'') :
    F.map (𝟙 x ×ₘ (f ≫ g)) = F.map (𝟙 x ×ₘ f) ≫ F.map (𝟙 x ×ₘ g) := by
  rw [← F.map_comp]
  exact congrArg F.map (Prod.ext (Category.id_comp _).symm rfl)

/-- Composites in the first entry of a pair. -/
private theorem map_fst_comp {X : Type*} [Category X] {Y : Type*} [Category Y]
    {T : Type*} [Category T]
    (F : X × Y ⥤ T) {x x' x'' : X} (f : x ⟶ x') (g : x' ⟶ x'') (y : Y) :
    F.map ((f ≫ g) ×ₘ 𝟙 y) = F.map (f ×ₘ 𝟙 y) ≫ F.map (g ×ₘ 𝟙 y) := by
  rw [← F.map_comp]
  exact congrArg F.map (Prod.ext rfl (Category.id_comp _).symm)

/-- A morphism paired with an identity, composed with its inverse. -/
private theorem map_prod_inv {X : Type*} [Category X] {Y : Type*} [Category Y]
    {T : Type*} [Category T]
    (F : X × Y ⥤ T) {x x' : X} (i : x ≅ x') (y : Y) :
    F.map (i.hom ×ₘ 𝟙 y) ≫ F.map (i.inv ×ₘ 𝟙 y) = 𝟙 _ := by
  simp [← Functor.map_comp]

/-- Equal morphisms act equally. -/
private theorem image_square {T : Type*} [Category T] [MonoidalCategory T] {M : Type*} [Category M]
    [MonoidalLeftAction T M] {a b c b' : T} (e : M) {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'}
    {g' : b' ⟶ c} (h : f ≫ g = f' ≫ g') : f ⊵ₗ e ≫ g ⊵ₗ e = f' ⊵ₗ e ≫ g' ⊵ₗ e := by
  rw [← MonoidalLeftAction.comp_actionHomLeft, h, MonoidalLeftAction.comp_actionHomLeft]

/-- Equal morphisms act equally, for chains. -/
private theorem image_chain {T : Type*} [Category T] [MonoidalCategory T] {M : Type*} [Category M]
    [MonoidalLeftAction T M] {a b c b' b'' : T} (e : M) {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'}
    {g' : b' ⟶ b''} {k' : b'' ⟶ c} (h : f ≫ g = f' ≫ g' ≫ k') :
    f ⊵ₗ e ≫ g ⊵ₗ e = f' ⊵ₗ e ≫ g' ⊵ₗ e ≫ k' ⊵ₗ e := by
  rw [← MonoidalLeftAction.comp_actionHomLeft, h]
  simp

/-- A translate by a pair through the composite, from the left, is the translate by the pair. -/
noncomputable def counitTranslate :
    γQ.proj ⋙ leftEndofunctor G ≅ h.copairAction ⋙ cocontinuousMopι :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α cocontinuousMopι

attribute [local instance] copairsRightAction

/-- Pairs of `C` and `D` as pairs of objects of the whiskered bimodules. -/
noncomputable def copairValues :
    C.carrier × D.carrier ⥤ (h.counit G α hG).carrier × D.identityBimodule.carrier :=
  𝟭 _

/-- On pairs of `C` and `D`, the actions of triples and of `D` are componentwise, pairs acting
through the composite and the unit of `B` trivially. -/
noncomputable def targetComparison :
    letI := h.copairsLeftAction
    letI := prodLeftAction Q.carrier D.carrier (h.counit G α hG).carrier
      D.identityBimodule.carrier
    letI : MonoidalRightAction ((CentralAlgebra.id B).carrier × D.carrier)
        ((h.counit G α hG).carrier × D.identityBimodule.carrier) :=
      prodRightAction (CentralAlgebra.id B).carrier D.carrier
    BimoduleMapAlong
      (prodLeftBracket D.carrier C.carrier D.carrier ⋙ γQ.proj.prod (𝟭 D.carrier))
      (inclRight (CentralAlgebra.id B).carrier D.carrier) (h.copairValues G α hG) h.copairsMiddle
      (fun p m q ↦ Iso.prod (BimoduleCategory.middle k p.1 m.1 q.1)
        (BimoduleCategory.middle k p.2 m.2 q.2)) :=
  letI := h.copairsLeftAction
  letI := prodLeftAction Q.carrier D.carrier (h.counit G α hG).carrier
    D.identityBimodule.carrier
  letI : MonoidalRightAction ((CentralAlgebra.id B).carrier × D.carrier)
      ((h.counit G α hG).carrier × D.identityBimodule.carrier) :=
    prodRightAction (CentralAlgebra.id B).carrier D.carrier
  { left := fun q m ↦ Iso.prod
      (((unmopFunctor _).mapIso ((h.counitTranslate G α).app (q.1, q.2.1))).app m.1)
      (Iso.refl _)
    right := fun m y ↦ Iso.prod
      (MonoidalRightAction.actionUnitIso (C := (CentralAlgebra.id B).carrier)
        (D := (h.counit G α hG).carrier) m.1)
      (Iso.refl _)
    left_natural_left := fun {q q'} f c ↦ Prod.ext
      (NatTrans.congr_app (congrArg Quiver.Hom.unmop
        ((h.counitTranslate G α).hom.naturality (f.1 ×ₘ f.2.1))) c.1)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    left_natural_right := fun q {c c'} g ↦ Prod.ext
      (((h.counitTranslate G α).hom.app (q.1, q.2.1)).unmop.naturality g.1)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    right_natural_right := fun c {y y'} f ↦ Prod.ext
      ((congrArg (· ≫ _) (MonoidalRightAction.actionHomRight_id
        (C := (CentralAlgebra.id B).carrier) (D := (h.counit G α hG).carrier) (𝟙_ _) c.1)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    right_natural_left := fun {c c'} g y ↦ Prod.ext
      (MonoidalRightAction.actionUnitIso_hom_naturality (C := (CentralAlgebra.id B).carrier)
        (D := (h.counit G α hG).carrier) g.1).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    left_assoc := fun q q' c ↦ by
      rw [h.copairsLeftAction_assoc, Functor.OplaxMonoidal.comp_δ]
      refine Prod.ext ?_ ?_
      · have : NatTrans.IsMonoidal (h.counitTranslate G α).hom := by
          dsimp only [counitTranslate]
          simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
          infer_instance
        refine (monoidalIso_δ_app_mop (h.counitTranslate G α) (q.1, q.2.1) (q'.1, q'.2.1)
          c.1).trans ?_
        have e : δ γQ.proj (q.1, q.2.1) (q'.1, q'.2.1) =
            γQ.proj.map (𝟙 ((q.1, q.2.1) ⊗ (q'.1, q'.2.1))) ≫
              δ γQ.proj (q.1, q.2.1) (q'.1, q'.2.1) := by simp
        rw [Functor.OplaxMonoidal.comp_δ]
        exact (Category.assoc _ _ _).trans (congrArg (· ≫ _)
          (congrArg (fun t ↦ ((leftEndofunctor G).map t).unmop.app c.1) e))
      · change 𝟙 _ ≫ (α_ q.2.2 q'.2.2 c.2).hom =
          (𝟙 (q.2.2 ⊗ q'.2.2) ≫ 𝟙 _) ▷ c.2 ≫ (α_ q.2.2 q'.2.2 c.2).hom ≫
            q.2.2 ◁ 𝟙 (q'.2.2 ⊗ c.2) ≫ 𝟙 _
        simp
    right_assoc := fun c y y' ↦ by
      rw [inclRight_δ]
      refine Prod.ext ?_ ?_
      · exact (Category.comp_id _).trans (rightUnitor_assoc (C := (CentralAlgebra.id B).carrier)
          (D := (h.counit G α hG).carrier) c.1)
      · change 𝟙 _ ≫ (α_ c.2 y y').inv =
          c.2 ◁ 𝟙 (y ⊗ y') ≫ (α_ c.2 y y').inv ≫ 𝟙 (c.2 ⊗ y) ▷ y' ≫ 𝟙 _
        simp
    left_right := fun q c y ↦ by
      refine Prod.ext ?_ ?_
      · have e := BimoduleCategory.triangle_right (k := k) (C := Q.carrier)
          (D := (CentralAlgebra.id B).carrier) (M := (h.counit G α hG).carrier)
          (γQ.proj.obj (q.1, q.2.1)) c.1
        have n := MonoidalRightAction.actionUnitIso_hom_naturality
          (C := (CentralAlgebra.id B).carrier) (D := (h.counit G α hG).carrier)
          (((h.counitTranslate G α).hom.app (q.1, q.2.1)).unmop.app c.1)
        exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
          ((n.symm.trans (congrArg (· ≫ _) e.symm)).trans (Category.assoc _ _ _))
      · change 𝟙 (q.2.2 ⊗ c.2) ▷ y ≫ 𝟙 _ ≫ (α_ q.2.2 c.2 y).hom =
          (α_ q.2.2 c.2 y).hom ≫ q.2.2 ◁ 𝟙 _ ≫ 𝟙 _
        simp }

/-- On the unit, the middle isomorphism is the agreement on the images. -/
theorem middle_unitCoagree (a : A.carrier) :
    (h.comiddle.hom.app a).unmop.hom.app (𝟙_ C.carrier) ≫
        (h.copairAction.map (𝟙 (𝟙_ D.carrier) ×ₘ
          ((unmopFunctor C.carrier).mapIso (h.rightIso.app a).symm).hom)).unmop.hom.app
            (𝟙_ C.carrier) =
      (h.unitCoagree (D.rightFunctor.obj a)).hom := by
  let c₁ := 𝟙_ C.carrier
  let x := D.rightFunctor.obj a
  let z := C.central.left.obj a
  let g : z.1 ⟶ h.image x := (h.rightIso.inv.app a).unmop
  let g' : h.image x ⟶ z.1 := (h.rightIso.hom.app a).unmop
  have hg : g' ≫ g = 𝟙 _ :=
    congrArg Quiver.Hom.unmop (h.rightIso.hom_inv_id_app a)
  have hβ : (z.2.β c₁).inv = (λ_ z.1).hom ≫ (ρ_ z.1).inv := by
    rw [← cancel_epi (z.2.β c₁).hom, Iso.hom_inv_id, DrinfeldCenter.halfBraiding_unit z.2]
    simp [c₁]
  rw [h.comiddle_hom_app]
  refine (cancel_mono (h.sndTranslate (h.image x) c₁).hom).1 ?_
  change (((((𝟙 c₁ ≫ 𝟙 c₁) ▷ c₁) ⊗ₘ (𝟙 _ ≫ g')) ≫
      ((λ_ c₁).hom ▷ z.1 ≫ (z.2.β c₁).inv ≫ (ρ_ _).inv) ≫
        ((𝟙 z.1 ▷ c₁) ⊗ₘ (ε h.functor).unmop)) ≫
      (g ▷ c₁ ⊗ₘ (h.functor.map (𝟙 (𝟙_ D.carrier))).unmop)) ≫ _ = _
  rw [hβ, CategoryTheory.Functor.map_id, unmop_id]
  simp only [c₁, unitCoagree, Category.assoc, Iso.trans_hom, Iso.symm_hom, Category.id_comp,
    Category.comp_id, MonoidalCategory.id_whiskerRight, id_tensorHom, tensorHom_id,
    whiskerRightIso_hom]
  refine (shift_middle hg (h.ε_η_unmop) (h.sndTranslate_hom _ _)).trans ?_
  have key : ∀ {o₁ o₂ o₃ o₄ o₅ : C.carrier} (p : o₁ ⟶ o₂) (q : o₂ ⟶ o₃) (r : o₃ ⟶ o₄)
      (i : o₅ ≅ o₄), p ≫ q ≫ r = (p ≫ q ≫ r ≫ i.inv) ≫ i.hom := fun p q r i ↦ by simp
  exact key _ _ _ (h.sndTranslate (h.image x) (𝟙_ C.carrier))

/-- On the unit, the two centred structures of the counit bimodule differ by the agreement. -/
theorem centered_unitCoagree (b : B.carrier) :
    ((h.counitTranslate G α).hom.app (D.leftFunctor.obj b, 𝟙_ C.carrier)).unmop.app (𝟙_ C.carrier) ≫
        (h.unitCoagree (D.leftFunctor.obj b)).hom ≫
          ((h.counitTranslate G α).inv.app
            (𝟙_ D.carrier, h.image (D.leftFunctor.obj b))).unmop.app (𝟙_ C.carrier) ≫
            ((leftEndofunctor G).map (γQ.proj.map (𝟙 (𝟙_ D.carrier) ×ₘ
              ((unmopFunctor C.carrier).mapIso (h.leftIso.app b)).hom) ≫
                γQ.rightIso.inv.app b)).unmop.app (𝟙_ C.carrier) ≫
              ((h.counit G α hG).centeredRight.iso b (𝟙_ C.carrier)).hom =
      ((leftEndofunctor G).map (γQ.leftIso.inv.app b)).unmop.app (𝟙_ C.carrier) ≫
        ((h.counit G α hG).centeredLeft.iso b (𝟙_ C.carrier)).hom := by
  let c₁ := 𝟙_ C.carrier
  let x := D.leftFunctor.obj b
  let z := C.central.right.obj b
  let g' : h.image x ⟶ z.1 := (h.leftIso.hom.app b).unmop
  have hσ : ∀ v, ((h.counitTranslate G α).hom.app v).unmop.app c₁ =
      (α.hom.app v).unmop.hom.app c₁ := fun v ↦ by
    simp [counitTranslate]
    rfl
  have eR := NatTrans.congr_app (congrArg Quiver.Hom.unmop (h.counitRightIso_hom_app G α b)) c₁
  have eL := NatTrans.congr_app (congrArg Quiver.Hom.unmop (h.counitLeftIso_hom_app G α b)) c₁
  have nat := NatTrans.congr_app (congrArg Quiver.Hom.unmop
    ((h.counitTranslate G α).hom.naturality (X := (𝟙_ D.carrier, h.image x))
      (𝟙 (𝟙_ D.carrier) ×ₘ ((unmopFunctor C.carrier).mapIso (h.leftIso.app b)).hom))) c₁
  refine centered_coalgebra
    (s := ((unmopFunctor _).mapIso ((h.counitTranslate G α).app (𝟙_ D.carrier, h.image x))).app c₁)
    (rI := ((unmopFunctor _).mapIso ((leftEndofunctor G).mapIso (γQ.rightIso.app b))).app c₁)
    (lI := ((unmopFunctor _).mapIso ((leftEndofunctor G).mapIso (γQ.leftIso.app b))).app c₁)
    (TR := (C.toTensorCat.twoSidedTensorMop.map
      (h.coinclRightIso.hom.app (C.rightFunctor.obj b))).unmop.hom.app c₁)
    (T := (C.toTensorCat.twoSidedTensorMop.map (h.coinclLeftIso.hom.app x ≫
      (inclLeft C.carrierᴹᵒᵖ C.carrier).map (h.leftIso.hom.app b))).unmop.hom.app c₁)
    (R := (C.toTensorCat.ofCoCentralLeft C.central.right b c₁).hom)
    (L := (C.toTensorCat.ofCoCentralRight C.central.right b c₁).hom)
    (NatTrans.congr_app (congrArg Quiver.Hom.unmop ((leftEndofunctor G).map_comp _ _)) c₁) nat
    ?_ ?_ ?_
  · exact (congrArg (· ≫ _) eR).trans (congrArg (fun t ↦ (_ ≫ t ≫ _) ≫ _) (hσ _).symm)
  · exact (congrArg (· ≫ _) eL).trans (congrArg (fun t ↦ (_ ≫ t ≫ _) ≫ _) (hσ _).symm)
  · have hco : (h.unitCoagree x).hom ≫ (h.image x ⊗ c₁) ◁ (η h.functor).unmop ≫ (ρ_ _).hom =
        (λ_ c₁).hom ▷ h.image x ≫ (λ_ (h.image x)).hom ≫ (ρ_ (h.image x)).inv := by
      rw [← h.sndTranslate_hom]
      simp [unitCoagree, c₁]
    change (h.unitCoagree x).hom ≫
        (g' ▷ c₁ ⊗ₘ (h.functor.map (𝟙 (𝟙_ D.carrier))).unmop) ≫
          ((𝟙 z.1 ▷ c₁) ⊗ₘ (η h.functor).unmop) ≫ (ρ_ _).hom ≫ (z.2.β c₁).hom =
      (((𝟙 c₁ ≫ 𝟙 c₁) ▷ c₁) ⊗ₘ (𝟙 _ ≫ g')) ≫ (λ_ c₁).hom ▷ z.1
    rw [CategoryTheory.Functor.map_id, unmop_id]
    simp only [MonoidalCategory.id_whiskerRight, id_tensorHom, tensorHom_id, Category.comp_id,
      Category.id_comp]
    exact centered_cocore g' hco (DrinfeldCenter.halfBraiding_unit z.2)

section

variable {α₀ : ∀ (d : D.carrier) (c : C.carrier) (g : D.carrier),
      γS.proj.obj (γQ.proj.obj (d, c), g) ≅ γS'.proj.obj (d, γP.proj.obj (c, g))}
  (hα₀ : CentralAlgebraComposition.IsAssociativity γQ γS γP γS' α₀)
  (hl : l.IsLeftUnitor)
  {VD : CenteredBimodule S D}
  (n : HorizontalComposition γS l (h.counit G α hG) D.identityBimodule VD)

/-- Translates of values by triples and by `D` are values at translates. -/
noncomputable def targetLinear
    (hα₀ : CentralAlgebraComposition.IsAssociativity γQ γS γP γS' α₀) (hl : l.IsLeftUnitor)
    {VD : CenteredBimodule S D}
    (n : HorizontalComposition γS l (h.counit G α hG) D.identityBimodule VD) :
    letI := h.copairsLeftAction
    BimoduleMapAlong (tripleProjRight γP γS') (𝟭 D.carrier)
      (Functor.uncurry.obj n.toFunctor : C.carrier × D.carrier ⥤ VD.carrier) h.copairsMiddle
      (BimoduleCategory.middle k) :=
  letI := h.copairsLeftAction
  letI := prodLeftAction Q.carrier D.carrier (h.counit G α hG).carrier
    D.identityBimodule.carrier
  letI : MonoidalRightAction ((CentralAlgebra.id B).carrier × D.carrier)
      ((h.counit G α hG).carrier × D.identityBimodule.carrier) :=
    prodRightAction (CentralAlgebra.id B).carrier D.carrier
  have : NatTrans.IsMonoidal hα₀.tripleProjIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal hα₀.tripleProjIso.inv)
  have := hl.choose_spec.fst
  have : NatTrans.IsMonoidal hl.choose.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal hl.choose.inv)
  ((h.targetComparison G α hG).comp n.linearAlong).ofIso hα₀.tripleProjIso.symm hl.choose.symm

/-- The pair of units of `C` and `D`, moved past `D` and agreeing, carried to the whiskering. -/
noncomputable abbrev targetElement :=
  letI := h.copairsLeftAction
  CrossingFrame.Right.map (h.targetLinear G α hG hα₀ hl n) h.unitPairRight

/-- The action of triples from the left is natural in the composite. -/
theorem leftIso_map {y : D.carrier} {q q' : Q.carrier} (f : q ⟶ q') :
    γS.proj.map (f ×ₘ 𝟙 y) ⊵ₗ (n.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ D.carrier) ≫
        (n.leftIso (q', y) (𝟙_ C.carrier) (𝟙_ D.carrier)).hom =
      (n.leftIso (q, y) (𝟙_ C.carrier) (𝟙_ D.carrier)).hom ≫
        (n.toFunctor.map (((leftEndofunctor G).map f).unmop.app (𝟙_ C.carrier))).app _ := by
  let m₁ : (h.counit G α hG).carrier := 𝟙_ C.carrier
  let c₁ : D.identityBimodule.carrier := 𝟙_ D.carrier
  have := n.leftIso_naturality (f := (f ×ₘ 𝟙 y)) (𝟙 m₁) (𝟙 c₁)
  simp at this
  exact this

/-- The unit of the composite acts from the left on the unit as the pair of units. -/
theorem counitTranslate_unit :
    ((h.counitTranslate G α).hom.app (𝟙_ _)).unmop.app (𝟙_ C.carrier) ≫
        (η (h.copairAction ⋙ cocontinuousMopι)).unmop.app (𝟙_ C.carrier) =
      ((leftEndofunctor G).map (η γQ.proj)).unmop.app (𝟙_ C.carrier) ≫
        (η (leftEndofunctor G)).unmop.app (𝟙_ C.carrier) := by
  let σ := h.counitTranslate G α
  have : NatTrans.IsMonoidal σ.hom := by
    dsimp only [σ, counitTranslate]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  have e : σ.hom.app (𝟙_ _) ≫ η (h.copairAction ⋙ cocontinuousMopι) =
      (leftEndofunctor G).map (η γQ.proj) ≫ η (leftEndofunctor G) :=
    (natTrans_isMonoidal_η σ.hom).trans (Functor.OplaxMonoidal.comp_η γQ.proj (leftEndofunctor G))
  exact NatTrans.congr_app (congrArg Quiver.Hom.unmop e) (𝟙_ C.carrier)

/-- Moving an object past the pair of units, up to the unit of the composite. -/
theorem target_move_counit (x : D.carrier) :
    ((h.targetElement G α hG hα₀ hl n).move x).hom ≫
        _ ⊴ᵣ hl.choose.inv.app x ≫
          (n.rightIso (𝟙_ C.carrier) (𝟙_ D.carrier) (𝟙_ (CentralAlgebra.id B).carrier, x)).hom ≫
            (n.toFunctor.map (MonoidalRightAction.actionUnitIso
              (C := (CentralAlgebra.id B).carrier) (D := (h.counit G α hG).carrier)
                (𝟙_ C.carrier)).hom).app _ =
      ((α₀ (𝟙_ D.carrier) (𝟙_ C.carrier) x).inv ≫ γS.proj.map (η γQ.proj ×ₘ 𝟙 x)) ⊵ₗ _ ≫
        (n.leftIso (𝟙_ Q.carrier, x) (𝟙_ C.carrier) (𝟙_ D.carrier)).hom ≫
          (n.toFunctor.map (MonoidalLeftAction.actionUnitIso (C := Q.carrier)
            (D := (h.counit G α hG).carrier) (𝟙_ C.carrier)).hom).app _ ≫
            (n.toFunctor.obj _).map ((ρ_ x).hom ≫ (λ_ x).inv) := by
  let m₁ : (h.counit G α hG).carrier := 𝟙_ C.carrier
  let c₁ : D.identityBimodule.carrier := 𝟙_ D.carrier
  let e₁ := (n.toFunctor.obj m₁).obj c₁
  let U := Functor.uncurry.obj n.toFunctor
  let R := n.rightIso m₁ c₁ (𝟙_ (CentralAlgebra.id B).carrier, x)
  let L := n.leftIso (γQ.proj.obj (𝟙_ (D.carrier × C.carrier)), x) m₁ c₁
  let t := MonoidalRightAction.actionUnitIso (C := (CentralAlgebra.id B).carrier) m₁
  change (((α₀ (𝟙_ D.carrier) (𝟙_ C.carrier) x).inv ⊵ₗ e₁ ≫ L.hom ≫
      U.map (((h.counitTranslate G α).hom.app (𝟙_ _)).unmop.app m₁ ×ₘ 𝟙 _)) ≫
    U.map ((η (h.copairAction ⋙ cocontinuousMopι)).unmop.app (𝟙_ C.carrier) ×ₘ
      ((ρ_ x).hom ≫ (λ_ x).inv)) ≫
    ((U.map (t.inv ×ₘ 𝟙 _) ≫ R.inv) ≫ e₁ ⊴ᵣ hl.choose.hom.app x)) ≫
      e₁ ⊴ᵣ hl.choose.inv.app x ≫ R.hom ≫ (n.toFunctor.map t.hom).app _ = _
  refine (counitMove_algebra n.toFunctor
    (((MonoidalRightAction.actionHomRight_comp _ _ _).symm.trans
      (congrArg (e₁ ⊴ᵣ ·) (hl.choose.hom_inv_id_app x))).trans
        (MonoidalRightAction.actionHomRight_id _ _)) (h.counitTranslate_unit G α)).trans ?_
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (h.leftIso_map G α hG n (y := x) (η γQ.proj)).symm)).trans
      (Category.assoc _ _ _)

theorem target_leftImage
    (b : B.carrier) :
    ((h.targetElement G α hG hα₀ hl n).agree (D.leftFunctor.obj b)).hom ≫
      (h.leftImageMid γP γS' b).inv ⊵ₗ _ ≫
        ((h.targetElement G α hG hα₀ hl n).move (D.leftFunctor.obj b)).hom =
      (h.leftImageFst γP γS' b).inv ⊵ₗ _ ≫ (VD.centeredLeft.iso b
        ((n.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ D.carrier))).hom := by
  let m₁ : (h.counit G α hG).carrier := 𝟙_ C.carrier
  let c₁ : D.identityBimodule.carrier := 𝟙_ D.carrier
  let e₁ := (n.toFunctor.obj m₁).obj c₁
  let x := D.leftFunctor.obj b
  let gi := ((unmopFunctor C.carrier).mapIso (h.leftIso.app b)).hom
  let gr : γQ.proj.obj (𝟙_ D.carrier, h.image x) ⟶ (Q.central.right.obj b).1 :=
    γQ.proj.map (𝟙 (𝟙_ D.carrier) ×ₘ gi) ≫ γQ.rightIso.inv.app b
  obtain ⟨-, hι, -⟩ := hl.choose_spec
  have hl' : l.leftIso.hom.app b ≫ l.middle.hom.app b = hl.choose.inv.app x :=
    (cancel_mono (hl.choose.hom.app x)).1 (((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (hι b)).trans (l.leftIso.hom_inv_id_app b))).trans
        (hl.choose.inv_hom_id_app _).symm)
  let F := (MonoidalRightAction.actionLeft D.carrier e₁).mapIso (hl.choose.app x).symm ≪≫
    n.rightIso m₁ c₁ (𝟙_ (CentralAlgebra.id B).carrier, x) ≪≫
      (n.toFunctor.mapIso (MonoidalRightAction.actionUnitIso
        (C := (CentralAlgebra.id B).carrier) m₁)).app _
  have hβ : (D.identityBimodule.centeredLeft.iso b c₁).hom = (ρ_ x).hom ≫ (λ_ x).inv :=
    DrinfeldCenter.halfBraiding_unit (D.central.left.obj b).2
  have hA : (h.leftImageMid γP γS' b).inv ≫
      ((α₀ (𝟙_ D.carrier) (𝟙_ C.carrier) x).inv ≫ γS.proj.map (η γQ.proj ×ₘ 𝟙 x)) =
      (α₀ (𝟙_ D.carrier) (h.image x) (𝟙_ D.carrier)).inv ≫
        γS.proj.map (gr ×ₘ 𝟙 (𝟙_ D.carrier)) ≫ γS.middle.hom.app b :=
    shift_middleSnd (hα₀.middle_snd b) (hα₀.naturality (𝟙 (𝟙_ D.carrier)) gi (𝟙 (𝟙_ D.carrier)))
      (map_snd_comp γS'.proj (𝟙_ D.carrier) _ (γP.middle.hom.app b))
      (map_prod_inv γS.proj (γQ.rightIso.app b).symm _)
      (map_prod_inv γS.proj (Functor.Monoidal.εIso γQ.proj) x)
      (map_fst_comp γS.proj _ (γQ.rightIso.inv.app b) _)
  have hv : (h.leftImageFst γP γS' b).inv ≫ γS.leftIso.hom.app b =
      (α₀ x (𝟙_ C.carrier) (𝟙_ D.carrier)).inv ≫
        γS.proj.map (γQ.leftIso.inv.app b ×ₘ 𝟙 (𝟙_ D.carrier)) := by
    refine ((h.leftImageFst γP γS' b).inv_comp_eq).2 ?_
    exact (shift_image (hα₀.leftIso b).symm
      (map_prod_inv γS.proj (γQ.leftIso.app b) _)).symm
  refine (cancel_mono F.hom).1 ?_
  exact leftImage_algebra n.toFunctor
    (w := (α₀ (𝟙_ D.carrier) (h.image x) (𝟙_ D.carrier)).hom ⊵ₗ e₁)
    (h.target_move_counit G α hG hα₀ hl n x)
    (image_chain e₁ hA)
    (MonoidalLeftAction.hom_inv_actionHomLeft _ _) (h.leftIso_map G α hG n gr)
    (n.leftIso_middle b m₁ c₁) (h.centered_unitCoagree G α hG b)
    (image_square e₁ hv) (h.leftIso_map G α hG n (γQ.leftIso.inv.app b))
    (n.centeredLeft b m₁ c₁)
    ((congrArg (fun t ↦ e₁ ⊴ᵣ t ≫ _) hl'.symm).trans
      ((congrArg (· ≫ _) (MonoidalRightAction.actionHomRight_comp _ _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((congrArg (fun t ↦ _ ≫ t) rfl).trans
          ((n.rightIso_middle b m₁ c₁).symm.trans
            ((congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ (n.toFunctor.obj m₁).map t) hβ).trans
              (Category.assoc _ _ _).symm)))))))

theorem target_rightImage_move (a : A.carrier) :
    ((h.targetElement G α hG hα₀ hl n).move (D.rightFunctor.obj a)).hom =
      (h.rightImageSnd γP γS' a).inv ⊵ₗ _ ≫ (VD.centeredRight.iso a
        ((n.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ D.carrier))).hom := by
  let m₁ : (h.counit G α hG).carrier := 𝟙_ C.carrier
  let c₁ : D.identityBimodule.carrier := 𝟙_ D.carrier
  let e₁ := (n.toFunctor.obj m₁).obj c₁
  let x := D.rightFunctor.obj a
  obtain ⟨-, -, hι⟩ := hl.choose_spec
  have hr : l.rightIso.hom.app a = hl.choose.inv.app x :=
    (cancel_mono (hl.choose.hom.app x)).1 ((hι a).trans (hl.choose.inv_hom_id_app _).symm)
  let F := (MonoidalRightAction.actionLeft D.carrier e₁).mapIso (l.rightIso.app a) ≪≫
    n.rightIso m₁ c₁ (𝟙_ (CentralAlgebra.id B).carrier, x) ≪≫
      (n.toFunctor.mapIso (MonoidalRightAction.actionUnitIso
        (C := (CentralAlgebra.id B).carrier) m₁)).app _
  have hβ : (D.identityBimodule.centeredRight.iso a c₁).hom = (ρ_ x).hom ≫ (λ_ x).inv :=
    DrinfeldCenter.halfBraiding_unit (D.central.right.obj a).2
  have hs : (α₀ (𝟙_ D.carrier) (𝟙_ C.carrier) x).inv ≫ γS.proj.map (η γQ.proj ×ₘ 𝟙 x) =
      (h.rightImageSnd γP γS' a).inv ≫ γS.rightIso.hom.app a := by
    refine ((h.rightImageSnd γP γS' a).eq_inv_comp).2 ?_
    refine shift_image (hα₀.rightIso a).symm ?_
    exact (γS.proj.map_comp _ _).symm.trans ((congrArg γS.proj.map
      (Prod.ext (Functor.Monoidal.ε_η γQ.proj) (Category.comp_id _))).trans (γS.proj.map_id _))
  refine (cancel_mono F.hom).1 (Eq.trans (Eq.trans ?_ (congrArg
    ((h.rightImageSnd γP γS' a).inv ⊵ₗ e₁ ≫ ·) (n.centeredRight a m₁ c₁).symm))
      (Category.assoc _ _ _).symm)
  change ((h.targetElement G α hG hα₀ hl n).move x).hom ≫
      e₁ ⊴ᵣ l.rightIso.hom.app a ≫ _ ≫ _ = _
  rw [hr, hβ]
  refine (h.target_move_counit G α hG hα₀ hl n x).trans ?_
  rw [hs]
  exact move_image _ _ n.toFunctor _ _ _

/-- The agreement on the pair of units comes from a morphism of values acting as that agreement. -/
theorem target_agree (x : D.carrier)
    (f : γQ.proj.obj (x, 𝟙_ C.carrier) ⟶ γQ.proj.obj (𝟙_ D.carrier, h.image x))
    (hf : ((leftEndofunctor G).map f).unmop.app (𝟙_ C.carrier) ≫
        ((h.counitTranslate G α).hom.app (𝟙_ D.carrier, h.image x)).unmop.app (𝟙_ C.carrier) =
      ((h.counitTranslate G α).hom.app (x, 𝟙_ C.carrier)).unmop.app (𝟙_ C.carrier) ≫
        (h.unitCoagree x).hom) :
    ((h.targetElement G α hG hα₀ hl n).agree x).hom =
      (α₀ x (𝟙_ C.carrier) (𝟙_ D.carrier)).inv ⊵ₗ _ ≫ γS.proj.map (f ×ₘ 𝟙 (𝟙_ D.carrier)) ⊵ₗ _ ≫
        (α₀ (𝟙_ D.carrier) (h.image x) (𝟙_ D.carrier)).hom ⊵ₗ _ := by
  let m₁ : (h.counit G α hG).carrier := 𝟙_ C.carrier
  let c₁ : D.identityBimodule.carrier := 𝟙_ D.carrier
  let e₁ := (n.toFunctor.obj m₁).obj c₁
  let U := Functor.uncurry.obj n.toFunctor
  let L := n.leftIso (γQ.proj.obj (x, 𝟙_ C.carrier), 𝟙_ D.carrier) m₁ c₁
  let L' := n.leftIso (γQ.proj.obj (𝟙_ D.carrier, h.image x), 𝟙_ D.carrier) m₁ c₁
  let q : _ ≅ ((h.copairAction ⋙ cocontinuousMopι).obj (𝟙_ D.carrier, h.image x)).unmop.obj m₁ :=
    ((unmopFunctor _).mapIso
      ((h.counitTranslate G α).app (𝟙_ D.carrier, h.image x))).app m₁
  change ((α₀ x (𝟙_ C.carrier) (𝟙_ D.carrier)).inv ⊵ₗ e₁ ≫ L.hom ≫
      U.map (((h.counitTranslate G α).hom.app (x, 𝟙_ C.carrier)).unmop.app m₁ ×ₘ 𝟙 _)) ≫
    U.map ((h.unitCoagree x).hom ×ₘ 𝟙 _) ≫
      ((U.map (q.inv ×ₘ 𝟙 _) ≫ L'.inv) ≫
        (α₀ (𝟙_ D.carrier) (h.image x) (𝟙_ D.carrier)).hom ⊵ₗ e₁) = _
  exact coagree_algebra n.toFunctor (h.leftIso_map G α hG n f) hf

theorem target_rightImage_agree
    (hmid : ∀ a, G.map (γQ.middle.hom.app a) ≫
      α.hom.app (𝟙_ D.carrier, (C.central.left.obj a).1) =
        α.hom.app ((D.central.right.obj a).1, 𝟙_ C.carrier) ≫ h.comiddle.hom.app a)
    (a : A.carrier) :
    ((h.targetElement G α hG hα₀ hl n).agree (D.rightFunctor.obj a)).hom =
      (h.rightImageMid γP γS' a).hom ⊵ₗ _ := by
  let x := D.rightFunctor.obj a
  let g := 𝟙 (𝟙_ D.carrier) ×ₘ ((unmopFunctor C.carrier).mapIso (h.rightIso.app a).symm).hom
  refine (h.target_agree G α hG hα₀ hl n x (γQ.middle.hom.app a ≫ γQ.proj.map g) ?_).trans ?_
  · have hσ : ∀ v, ((h.counitTranslate G α).hom.app v).unmop.app (𝟙_ C.carrier) =
        (α.hom.app v).unmop.hom.app (𝟙_ C.carrier) := fun v ↦ by
      simp [counitTranslate]
      rfl
    erw [hσ, hσ]
    exact mid_coalgebra G α.hom g _ (hmid a) (h.middle_unitCoagree a)
  · refine assoc_middleImage (M := VD.carrier) (j := γS.proj)
      (m := (γQ.middle.hom.app a ×ₘ 𝟙 (𝟙_ D.carrier))) (g := (γQ.proj.map g ×ₘ 𝟙 (𝟙_ D.carrier)))
      (g' := γS'.proj.map (g.1 ×ₘ γP.proj.map (g.2 ×ₘ 𝟙 (𝟙_ D.carrier))))
      (hα₀.middle_fst a) ?_ (Prod.ext rfl (Category.comp_id _).symm) ?_
    · exact hα₀.naturality g.1 g.2 (𝟙 (𝟙_ D.carrier))
    · refine congrArg (_ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (_ ≫ ·) ((congrArg γS'.proj.map ?_).trans (γS'.proj.map_comp _ _))
      exact Prod.ext (Category.comp_id _).symm rfl

end

end CentralAlgebra.MopPairing

end Canon
