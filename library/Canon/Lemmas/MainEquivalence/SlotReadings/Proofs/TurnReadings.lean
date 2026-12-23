import Canon.Lemmas.MainEquivalence.Commutators.ValueFunctors
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.LeibnizAlong
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LanglandsTurns

/-!
# Values of colours, read as sheaves

The values of colours on a module without labels are read as sheaves on spectral spaces.  Let two
colours act in turn.  The value of their join is the tensor product of the sheaf of the second
colour and of the value of the first one.  This holds for the maps of the first colours, and for the
maps of their joins.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ReadValues`: values of colours, read as sheaves.
* `SatakeTheory.MainEquivalence.ReadValues.iso`: they are tensor products.
* `SatakeTheory.MainEquivalence.exists_turnReadings`: **colours that act in turn.**
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

private theorem valueAt_hom {𝒟 𝒟₁ : Type*} [Category* 𝒟] [Category* 𝒟₁] [MonoidalCategory 𝒟]
    [MonoidalCategory 𝒟₁] (P : 𝒟 ⥤ 𝒟₁) [P.Monoidal] {A F K : 𝒟} {B G : 𝒟₁} (a : B = P.obj A)
    (f : G = P.obj F) (α : A ⊗ F ≅ K) :
    (valueAt P a f α).hom = (eqToHom a ⊗ₘ eqToHom f) ≫ μ P A F ≫ P.map α.hom :=
  rfl

/-- Objects that act in turn on `D`, and a map of their tensor products. -/
private theorem turn_comp {𝒜 𝒟 : Type*} [Category* 𝒜] [Category* 𝒟] [MonoidalCategory 𝒜]
    [MonoidalCategory 𝒟] (R : 𝒜 ⥤ 𝒟) [R.Monoidal] {V A A' O O' : 𝒜} {D M M' N N' : 𝒟}
    (e : O = V ⊗ A) (e' : O' = V ⊗ A') {f : V ⊗ A ⟶ V ⊗ A'} {i : O ⟶ O'}
    (hi : i ≫ eqToHom e' = eqToHom e ≫ f) {x : R.obj A ⊗ D ⟶ M} {x' : R.obj A' ⊗ D ⟶ M'}
    {y : R.obj V ⊗ M ⟶ N} {y' : R.obj V ⊗ M' ⟶ N'} {v : R.obj O ⊗ D ⟶ N} {v' : R.obj O' ⊗ D ⟶ N'}
    {d : N ⟶ N'} (hv : v = (R.map (eqToHom e) ≫ δ R V A) ▷ D ≫ (α_ _ _ _).hom ≫ R.obj V ◁ x ≫ y)
    (hv' : v' = (R.map (eqToHom e') ≫ δ R V A') ▷ D ≫ (α_ _ _ _).hom ≫ R.obj V ◁ x' ≫ y')
    (h : v ≫ d = R.map i ▷ D ≫ v') :
    ((α_ _ _ _).hom ≫ R.obj V ◁ x ≫ y) ≫ d =
      (μ R V A ≫ R.map f ≫ δ R V A') ▷ D ≫ (α_ _ _ _).hom ≫ R.obj V ◁ x' ≫ y' := by
  subst e e' hv hv'
  obtain rfl : i = f := by simpa using hi
  rw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.id_comp, Category.assoc] at h
  rw [← cancel_epi (δ R V A ▷ D), h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Functor.Monoidal.δ_μ_assoc]

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
  {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P' O}
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P c Z} {P₀ : 𝒵 ⥤ PlainOperator.{u + 1}}
  {c₀ : 𝒵 ⥤ 𝒳} {S : 𝒵 ⥤ 𝒴} {r q n : ℕ} (hS : ColouredFunctor P' P₀ c₀ P c S)

/-- The colour of a sheaf lies over the colour of its labels. -/
theorem isHomLift_colour_refl (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))) :
    P'.IsHomLift (𝟙 (wholeObj.{u} n)) (Iso.refl ((R.colour n).obj A)).hom :=
  IsHomLift.id ((R.point n).obj A).obj_total

variable {𝒳₁ 𝒵₁ : Type*} [Category* 𝒳₁] [Category* 𝒵₁] {Q₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₁ : 𝒵₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒵₁ ⥤ 𝒳₁} {G : 𝒳 ⥤ 𝒳₁} {H : 𝒵 ⥤ 𝒵₁} {F : 𝒵}
  {ℬ ℬ₀ : Type*} [Category* ℬ] [Category* ℬ₀] {ι : ℬ ⥤ Q₁.Fiber (wholeObj.{u} n)}
  {ι₀ : ℬ₀ ⥤ Q₁.Fiber (wholeObj.{u} r)} {hH : KeepsActions P' P₀ c₀ Q₁ P₁ c₁ G H}

variable (S T) in
/-- The values of colours on a module, read as sheaves. -/
structure ReadValues (Y : ValueFunctor P₀ Q₁ P₁ c₁ H F ι) where
  /-- The sheaves. -/
  sheaf : ℬ ⥤ ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (n + 1))))
  /-- The reading. -/
  read : Y.value ⋙ S ≅ sheaf ⋙ T.module (n + 1)
  isHomLift_read (B : ℬ) :
    P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) (read.app B).hom

/-- Values that are given by a functor to modules with known sheaves. -/
theorem exists_readValues_of_eq {Y : ValueFunctor P₀ Q₁ P₁ c₁ H F ι} {𝒱 : Type*} [Category* 𝒱]
    {V : ℬ ⥤ 𝒱} {N : 𝒱 ⥤ 𝒵} (hY : Y.value = V ⋙ N)
    {M : 𝒱 ⥤ ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (n + 1))))}
    (e : N ⋙ S ≅ M ⋙ T.module (n + 1)) (he : ∀ x,
      P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) (e.hom.app x)) :
    ∃ K : ReadValues T S Y, K.sheaf = V ⋙ M := by
  obtain ⟨v, _, _, _⟩ := Y
  obtain rfl : v = V ⋙ N := hY
  exact ⟨⟨V ⋙ M, Functor.isoWhiskerLeft V e, fun B => he (V.obj B)⟩, rfl⟩

variable {Y : ValueFunctor P₀ Q₁ P₁ c₁ H F ι} {Y₀ : ValueFunctor P₀ Q₁ P₁ c₁ H F ι₀}
  (K : ReadValues T S Y) (K₀ : ReadValues T S Y₀)
  {D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin 0)))}
  {j : S.obj F ≅ (T.module 0).obj D}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) j.hom)

/-- The sheaf of a value. -/
def ReadValues.iso {B : ℬ} {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
    (E : ModuleAction P' P₀ c₀ (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 ((R.colour n).obj A) F
      (Y.value.obj B)) :
    (systemRestrict _ X W n).obj ((sheafRelabel id).obj A) ⊗ (systemRelabel Fin.elim0).obj D ≅
      K.sheaf.obj B :=
  hS.valueIso E (isHomLift_colour_refl A) hj (K.isHomLift_read B)

/-- Maps of colours and the maps of their values. -/
theorem ReadValues.iso_comp_map {B B' : ℬ}
    {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
    {E : ModuleAction P' P₀ c₀ (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 ((R.colour n).obj A) F
      (Y.value.obj B)}
    {E' : ModuleAction P' P₀ c₀ (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 ((R.colour n).obj A') F
      (Y.value.obj B')} {f : A ⟶ A'} {d : B ⟶ B'}
    (h : E.IsMap E' ((R.colour n).map f) (𝟙 F) (Y.value.map d)) :
    (K.iso hS hj E).hom ≫ K.sheaf.map d =
      (systemRestrict _ X W n).map ((sheafRelabel id).map f) ▷ _ ≫ (K.iso hS hj E').hom := by
  have := hS.valueIso_naturality (isHomLift_colour_refl A) hj (K.isHomLift_read B) h
    (isHomLift_colour_refl A') hj (K.isHomLift_read B') (α := f)
    ((Category.id_comp _).trans (Category.comp_id _).symm) (β := 𝟙 D) (by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id])
    (κ := K.sheaf.map d) (K.read.hom.naturality d).symm
  rwa [CategoryTheory.Functor.map_id, tensorHom_id] at this

variable {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} q))} {φ : Fin (r + 1) → Fin (n + 1)}
  {ψ : Fin (q + 1) → Fin (n + 1)} {U U' : ℬ₀} {B B' : ℬ}

/-- The sheaves of the values of two colours that act in turn. -/
theorem ReadValues.iso_turn (E : SheafPair R A V) {h : AreJointlySurjective φ ψ}
    {E₁ : ModuleAction P' P₀ c₀ (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0 ((R.colour r).obj A) F
      (Y₀.value.obj U)}
    {E₂ : ModuleAction P' P₀ c₀ ψ φ ((R.colour q).obj V) (Y₀.value.obj U) (Y.value.obj B)}
    {E₃ : ModuleAction P' P₀ c₀ (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0
      ((R.colour n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A)) F (Y.value.obj B)}
    (hE : ActInTurn E.fst E.snd (E.join h (Equiv.refl _)).total E₁ E₂ E₃) :
    (K.iso hS hj E₃).hom = ((systemRestrict _ X W n).map (eqToHom (obj_sheafRelabel_id _)) ≫
      δ _ _ _) ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (valueAt _ (restrict_relabel_id φ A)
        (relabel_elim0 φ D) (K₀.iso hS hj E₁)).hom ≫ (hS.valueIso E₂ (isHomLift_colour_refl V)
          (K₀.isHomLift_read U) (K.isHomLift_read B)).hom := by
  rw [valueAt_hom]
  exact hS.valueIso_turn h hj (K₀.isHomLift_read U) (K.isHomLift_read B) hE
    (isHomLift_colour_refl A) (isHomLift_colour_refl V) (isHomLift_colour_refl _)

/-- **Colours that act in turn**, and maps of the first colours and of the joins. -/
theorem exists_turnReadings (hc : IsColouring P' P₀ c₀) (hc₁ : IsColouring Q₁ P₁ c₁)
    (hi : IdentifiesModules P₀ P₁ H) (hP : HasTuples P') (hP₁ : HasTuples Q₁)
    (hΦ : KeepsOperations P' Q₁ G) {h : AreJointlySurjective φ ψ} (E : SheafPair R A V)
    (E' : SheafPair R A' V) {a : G.obj ((R.colour r).obj A) ≅ (ι₀.obj U).1}
    {a' : G.obj ((R.colour r).obj A') ≅ (ι₀.obj U').1}
    {E₁ : ModuleAction P' P₀ c₀ (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0 ((R.colour r).obj A) F
      (Y₀.value.obj U)}
    {E₁' : ModuleAction P' P₀ c₀ (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0 ((R.colour r).obj A') F
      (Y₀.value.obj U')}
    (h₁ : Y₀.IsValue hH a E₁) (h₁' : Y₀.IsValue hH a' E₁')
    {b : G.obj ((R.colour n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A)) ≅ (ι.obj B).1}
    (hb : Q₁.IsHomLift (𝟙 (wholeObj.{u} n)) b.hom)
    {b' : G.obj ((R.colour n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A')) ≅
      (ι.obj B').1} (hb' : Q₁.IsHomLift (𝟙 (wholeObj.{u} n)) b'.hom)
    {κ : U ⟶ U'} {g : B ⟶ B'} {κ' g'}
    (hκ : κ'.1 = a.hom ≫ (ι₀.map κ).1 ≫ a'.inv) (hg : g'.1 = b.hom ≫ (ι.map g).1 ≫ b'.inv)
    (hE : (E.image hΦ h (Equiv.refl _)).IsMap (E'.image hΦ h (Equiv.refl _)) κ' g') :
    ∃ (γ : (systemRestrict _ X W n).obj ((sheafRelabel ψ).obj V) ⊗
          (systemRelabel φ).obj (K₀.sheaf.obj U) ≅ K.sheaf.obj B)
      (γ' : (systemRestrict _ X W n).obj ((sheafRelabel ψ).obj V) ⊗
          (systemRelabel φ).obj (K₀.sheaf.obj U') ≅ K.sheaf.obj B'),
      γ.hom ≫ K.sheaf.map g = _ ◁ (systemRelabel φ).map (K₀.sheaf.map κ) ≫ γ'.hom ∧
        ∀ (d : B ⟶ B') (f : (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A ⟶
            (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A')
          (_ : b.hom ≫ (ι.map d).1 ≫ b'.inv = G.map ((R.colour n).map f)),
          ((α_ _ _ _).hom ≫ _ ◁ (valueAt _ (restrict_relabel_id φ A) (relabel_elim0 φ D)
              (K₀.iso hS hj E₁)).hom ≫ γ.hom) ≫ K.sheaf.map d =
            (μ _ _ _ ≫ (systemRestrict _ X W n).map f ≫ δ _ _ _) ▷ _ ≫ (α_ _ _ _).hom ≫
              _ ◁ (valueAt _ (restrict_relabel_id φ A') (relabel_elim0 φ D)
                (K₀.iso hS hj E₁')).hom ≫ γ'.hom := by
  obtain ⟨w, ⟨-, hwx, hwy⟩, hwo⟩ := hE
  have hF : P₀.obj F = PlainOperator.moduleObject 0 :=
    have := E₁.isStronglyCocartesian_module
    IsHomLift.codomain_eq P₀ (PlainOperator.toModule ⟨wholeObj.{u} r, 0⟩) E₁.module
  have hO (M) : P'.obj ((R.colour n).obj M) = wholeObj.{u} n := ((R.point n).obj M).obj_total
  obtain ⟨E₃, h₃⟩ := Y.exists_isValue hc hc₁ hi (hO _) hb
  obtain ⟨E₃', h₃'⟩ := Y.exists_isValue hc hc₁ hi (hO _) hb'
  obtain ⟨E₂, E₂', h₂, h₂', hE₂⟩ := ValueFunctor.exists_turnValues hc hc₁ hi hP hP₁
    E.isStronglyCocartesian_fst E.isStronglyCocartesian_snd (E.isStronglyCocartesian_join h _)
    E'.isStronglyCocartesian_fst E'.isStronglyCocartesian_snd (E'.isStronglyCocartesian_join h _)
    h₁ h₁' h₃ h₃' (κ := κ) (g := g) (w := w) (hwx.trans (congrArg _ hκ))
    (hwy (1 : Fin 2) (by decide : (1 : Fin 2) ≠ 0)) (hwo.symm.trans (congrArg _ hg))
  refine ⟨hS.valueIso E₂ (isHomLift_colour_refl V) (K₀.isHomLift_read U) (K.isHomLift_read B),
    hS.valueIso E₂' (isHomLift_colour_refl V) (K₀.isHomLift_read U') (K.isHomLift_read B'), ?_,
    fun d f hd => ?_⟩
  · have := hS.valueIso_naturality (isHomLift_colour_refl V) (K₀.isHomLift_read U)
      (K.isHomLift_read B) hE₂ (isHomLift_colour_refl V) (K₀.isHomLift_read U')
      (K.isHomLift_read B') (α := 𝟙 V) ((Category.id_comp _).trans
        ((CategoryTheory.Functor.map_id _ _).trans (Category.comp_id _).symm))
      (β := K₀.sheaf.map κ) (K₀.read.hom.naturality κ).symm (κ := K.sheaf.map g)
      (K.read.hom.naturality g).symm
    rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom] at this
  · have hf : E₃.IsMap E₃' ((R.colour n).map f) (𝟙 F) (Y.value.map d) := by
      refine ModuleAction.isMap_of_image hH hc hc₁ hi (R.isHomLift_colour f) (IsHomLift.id hF)
        (Y.isHomLift_value d) ?_
      have := h₃.isMap hc₁ h₃' d
      rwa [hd, ← H.map_id] at this
    refine turn_comp (systemRestrict hm X W n) (obj_sheafRelabel_id _) (obj_sheafRelabel_id _) ?_
      (K.iso_turn hS K₀ hj E h₂) (K.iso_turn hS K₀ hj E' h₂') (K.iso_comp_map hS hj hf)
    rw [← relabelId_hom_app, ← relabelId_hom_app]
    exact relabelId.hom.naturality f

end SatakeTheory.MainEquivalence

end
