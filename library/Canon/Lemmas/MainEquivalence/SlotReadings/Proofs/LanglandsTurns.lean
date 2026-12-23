import Canon.Lemmas.MainEquivalence.Commutators.TurnMaps
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LanglandsPairs
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.PairTurns
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.TurnSlots

/-!
# Colours that act in turn, read as sheaves

Let a functor take modules with colours to sheaves on spectral spaces, and keep the colours.  If two
colours act in turn as their join, then the value of the join is the composite of the two values.

## Main results

* `SatakeTheory.MainEquivalence.ColouredFunctor.valueIso_inTurn`: two colours that act in turn.
* `SatakeTheory.MainEquivalence.ColouredFunctor.valueIso_turn`: two colours of sheaves.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor LanglandsTheory
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (pairObject actFirstMap)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots SystemOp

section Parts

variable {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
  {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {P₀ : 𝒵 ⥤ PlainOperator.{u + 1}} {c₀ : 𝒵 ⥤ 𝒳} {F : 𝒵 ⥤ 𝒴}

/-- The operation of an arrow is known by its colours and its module. -/
theorem ColouredFunctor.isHomLift_of_parts (hF : KeepsLifts P₀ P PlainOperator.toHecke F)
    (hc : KeepsLifts P P' HeckeActionOperad.algebraPart c) {U Y : PlainOperator.{u + 1}}
    {g : U ⟶ Y} {v w z : 𝒵} {d : v ⟶ w} {e : w ⟶ z} (he : P₀.IsHomLift Y.toModule e)
    (hv : P₀.obj v = U) (h : P'.IsHomLift (PlainOperator.colours.map g) (c.map (F.map d)))
    (h' : P₀.IsHomLift (g ≫ Y.toModule) (d ≫ e)) : P₀.IsHomLift g d := by
  obtain rfl := hv
  obtain rfl := IsHomLift.domain_eq P₀ Y.toModule e
  have h₁ : P'.IsHomLift (PlainOperator.colours.map (P₀.map d)) (c.map (F.map d)) :=
    hc.isHomLift (hF.isHomLift inferInstance)
  have h₂ : P₀.IsHomLift (P₀.map d ≫ (P₀.obj w).toModule) (d ≫ e) := inferInstance
  rw [PlainOperator.hom_ext (base_eq_of_total_eq h h₁ rfl) (base_eq_of_total_eq h' h₂ rfl)]
  infer_instance

/-- The operation of the arrow to the join of two colours. -/
theorem ColouredFunctor.isHomLift_join (hF : ColouredFunctor P' P₀ c₀ P c F)
    (hc : KeepsLifts P P' HeckeActionOperad.algebraPart c) {r q n : ℕ}
    {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (q + 1) → Fin (n + 1)} {h : AreJointlySurjective φ ψ}
    {A₀ O₀ U : 𝒳} {N M₁ M v : 𝒵}
    {E₁ : ModuleAction P' P₀ c₀ (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0 A₀ N M₁}
    {E : ModuleAction P' P₀ c₀ (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 O₀ N M} {a : v ⟶ E₁.pair}
    (ha : P₀.IsHomLift (PlainOperator.besideModule.map (keepFirst r q)) a) {t : c₀.obj v ⟶ U}
    (ht : P'.IsHomLift (actingPair r q) t) {o : U ⟶ O₀}
    (ho : P'.IsHomLift (joinPair.{u + 1} h (Equiv.refl _)) o) {d : v ⟶ E.pair}
    (hd : c₀.map d ≫ E.colour.hom = t ≫ o) (had : a ≫ E₁.module = d ≫ E.module) :
    P₀.IsHomLift (PlainOperator.besideModule.map (actingPair r q ≫ joinPair h (Equiv.refl _)))
      d := by
  have hk : P'.IsHomLift (actingPair r q ≫ joinPair h (Equiv.refl _)) (c.map (F.map d)) := by
    have e : c.map (F.map d) = (hF.colours.hom.app v ≫ t ≫ o) ≫ E.colour.inv ≫
        hF.colours.inv.app E.pair := by
      rw [← hd]
      simp
    have h₁ := E.isHomLift_colour
    have h₂ : P'.IsHomLift (𝟙 (wholeObj.{u} n)) E.colour.inv := inferInstance
    have h₃ := hF.isHomLift_colours E.pair
    rw [IsHomLift.domain_eq P' (𝟙 (wholeObj.{u} n)) E.colour.hom] at h₃
    have h₃ : P'.IsHomLift (𝟙 (wholeObj.{u} n)) (hF.colours.app E.pair).hom := h₃
    have h₄ : P'.IsHomLift (𝟙 (wholeObj.{u} n)) (hF.colours.app E.pair).inv := inferInstance
    rw [e]
    exact ((ht.comp_of_eq ho rfl).comp_left_id (hF.isHomLift_colours v)).comp_right_id
      (h₂.comp_right_id h₄)
  have hm {U Y : FactorisationOperad.{u + 1}} (f : U ⟶ Y) : PlainOperator.besideModule.map f ≫
      PlainOperator.toModule ⟨Y, 0⟩ = PlainOperator.toModule ⟨U, 0⟩ :=
    (PlainOperator.forgetColours.naturality f).trans (Category.comp_id _)
  refine isHomLift_of_parts hF.keepsLifts hc E.isStronglyCocartesian_module.toIsHomLift
    (@IsHomLift.domain_eq _ _ _ _ P₀ _ _ _ _ _ _ ha) hk ?_
  rw [← had]
  exact ha.comp_of_eq E₁.isStronglyCocartesian_module.toIsHomLift
    ((hm (keepFirst r q)).trans (hm (actingPair r q ≫ joinPair h (Equiv.refl _))).symm)

private theorem isStronglyCocartesian_of_isHomLift {C D : Type*} [Category* C] [Category* D]
    {p : C ⥤ D} {r s : D} {f g : r ⟶ s} {a b : C} {θ : a ⟶ b} (hf : p.IsStronglyCocartesian f θ)
    (hg : p.IsHomLift g θ) : p.IsStronglyCocartesian g θ :=
  base_eq_of_total_eq hf.toIsHomLift hg rfl ▸ hf

private theorem total_eqToHom {D C S : Type*} [Category* D] [Category* C] [Category* S] {κ : D ⥤ S}
    {p : C ⥤ S} {x y : BaseChange κ p} (e : x = y) :
    (eqToHom e).total = eqToHom (congrArg BaseChange.total e) := by
  subst e
  rfl

end Parts

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
  {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P' O}
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P c Z} {P₀ : 𝒵 ⥤ PlainOperator.{u + 1}}
  {c₀ : 𝒵 ⥤ 𝒳} {F : 𝒵 ⥤ 𝒴} {r q n : ℕ}

/-- The restriction of a pullback, with the same labels first. -/
theorem restrict_relabel_id (φ : Fin (r + 1) → Fin (n + 1))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))) :
    (systemRestrict hm X W n).obj ((sheafRelabel φ).obj A) =
      (systemRelabel φ).obj ((systemRestrict hm X W r).obj ((sheafRelabel id).obj A)) :=
  (congrArg (fun B => (systemRestrict hm X W n).obj ((sheafRelabel φ).obj B))
    (obj_sheafRelabel_id A).symm).trans (relabel_restrict φ _)

/-- The pullback of a module without labels. -/
theorem relabel_elim0 (φ : Fin (r + 1) → Fin (n + 1))
    (D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin 0)))) :
    (systemRelabel (Fin.elim0 : Fin 0 → Fin (n + 1))).obj D =
      (systemRelabel φ).obj ((systemRelabel (Fin.elim0 : Fin 0 → Fin (r + 1))).obj D) :=
  systemRelabel_comp (fun i => i.elim0) D

namespace ColouredFunctor

variable (hF : ColouredFunctor P' P₀ c₀ P c F) {φ : Fin (r + 1) → Fin (n + 1)}
  {ψ : Fin (q + 1) → Fin (n + 1)} (h : AreJointlySurjective φ ψ)
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} q))}
  {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} {S : SheafPair R A V} {A₀ V₀ O₀ : 𝒳}
  {N M₁ M : 𝒵} {x : S.tuple ⟶ A₀} {y : S.tuple ⟶ V₀} {o : S.tuple ⟶ O₀}
  {E₁ : ModuleAction P' P₀ c₀ (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0 A₀ N M₁}
  {E₂ : ModuleAction P' P₀ c₀ ψ φ V₀ M₁ M}
  {E : ModuleAction P' P₀ c₀ (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 O₀ N M}
  (hE : ActInTurn x y o E₁ E₂ E) {i₁ : A₀ ≅ (R.colour r).obj A}
  (hi₁ : P'.IsHomLift (𝟙 (wholeObj.{u} r)) i₁.hom) (hx : x ≫ i₁.hom = S.fst)
  {i₂ : V₀ ≅ (R.colour q).obj V} (hi₂ : P'.IsHomLift (𝟙 (wholeObj.{u} q)) i₂.hom)
  (hy : y ≫ i₂.hom = S.snd) {i₃ : O₀ ≅ (R.colour n).obj B}
  (hi₃ : P'.IsHomLift (𝟙 (wholeObj.{u} n)) i₃.hom)
  {b : (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A ⟶ B}
  (ho : o ≫ i₃.hom = (S.join h (Equiv.refl _)).total ≫ (R.colour n).map b)
  {D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin 0)))}
  {j : F.obj N ≅ (T.module 0).obj D}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) j.hom)
  {K₁ : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (r + 1))))}
  {m₁ : F.obj M₁ ≅ (T.module (r + 1)).obj K₁}
  (hm₁ : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (r + 1))) m₁.hom)
  {K : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (n + 1))))}
  {m : F.obj M ≅ (T.module (n + 1)).obj K}
  (hk : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) m.hom)

include hE hx hy ho in
/-- **Two colours that act in turn**: the value of their join is the composite of the values. -/
theorem valueIso_inTurn :
    (systemRestrict hm X W n).map (b ≫ eqToHom (obj_sheafRelabel_id B).symm) ▷ _ ≫
        (hF.valueIso E hi₃ hj hk).hom =
      δ (systemRestrict hm X W n) _ _ ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((eqToHom (restrict_relabel_id φ A) ⊗ₘ eqToHom (relabel_elim0 φ D)) ≫
          μ (systemRelabel φ) _ _ ≫ (systemRelabel φ).map (hF.valueIso E₁ hi₁ hj hm₁).hom) ≫
            (hF.valueIso E₂ hi₂ hm₁ hk).hom := by
  obtain ⟨W₀, a, a', d, t, ha, ha', ht, hat, hat', hdt, haa', had, ha'd⟩ := hE
  let x₁ := hF.pair (T := T) E₁ hi₁ hj
  let x₂ := hF.pair (T := T) E₂ hi₂ hm₁
  let x₃ := hF.pair (T := T) E hi₃ hj
  have hFa := hF.keepsLifts.isStronglyCocartesian ha
  have hFa' := hF.keepsLifts.isStronglyCocartesian ha'
  have ho' : P'.IsHomLift (joinPair.{u + 1} h (Equiv.refl _)) o := by
    have h₁ := (S.isStronglyCocartesian_join h (Equiv.refl _)).toIsHomLift.comp_right_id
      (R.isHomLift_colour b)
    rw [← ho] at h₁
    have h₂ : P'.IsHomLift (𝟙 (wholeObj.{u} n)) i₃.inv := inferInstance
    simpa using h₁.comp_right_id h₂
  have hd := hF.isHomLift_join T.keepsLifts ha.toIsHomLift ht ho' hdt had
  let w : BaseChange (forget.{u + 1} (Fin (n + 1))) P :=
    ⟨turnSlots φ ψ, F.obj W₀, @IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ hFa.toIsHomLift⟩
  let p₁ : w ⟶ (relabelModules P φ).obj x₁.object := ⟨turnToFirst, F.map a, hFa.toIsHomLift⟩
  let p₂ : w ⟶ x₂.object := ⟨turnToSecond, F.map a', hFa'.toIsHomLift⟩
  let p₃ : w ⟶ x₃.object := ⟨turnToJoin h, F.map d, hF.keepsLifts.isHomLift hd⟩
  let τ : (colourObjects T.keepsLifts (n + 1)).obj w ⟶ S.labelled φ ψ :=
    ⟨turnToPair, hF.colours.hom.app W₀ ≫ t, ht.comp_left_id (hF.isHomLift_colours W₀)⟩
  have hc {w' : 𝒵} {v₀ v₁ : 𝒳} {f : W₀ ⟶ w'} {g : c₀.obj w' ⟶ v₀} {x' : S.tuple ⟶ v₀}
      (e : c₀.map f ≫ g = t ≫ x') (s : v₀ ⟶ v₁) : c.map (F.map f) ≫ hF.colours.hom.app w' ≫ g ≫ s =
        (hF.colours.hom.app W₀ ≫ t) ≫ x' ≫ s := by
    rw [Category.assoc, ← reassoc_of% e]
    exact hF.colours.hom.naturality_assoc f _
  let u₁ : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj w) ((sheafRelabel φ).obj A) :=
    SheafOp.ofPart R φ (τ ≫ S.fstHom φ ψ)
  let u₂ : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj w) ((sheafRelabel ψ).obj V) :=
    SheafOp.ofPart R ψ (τ ≫ S.sndHom φ ψ)
  have hu₁ : u₁ = OpTo.comp ((R.read n).map τ) (S.fstOp φ ψ) := SheafOp.ofPart_comp R φ τ _
  have hu₂ : u₂ = OpTo.comp ((R.read n).map τ) (S.sndOp φ ψ) := SheafOp.ofPart_comp R ψ τ _
  have H : Operators.Disjoint u₂.positions u₁.positions := by
    rw [hu₁, hu₂]
    exact OpTo.disjoint_comp _ (S.disjoint φ ψ)
  have t₁ : c.map (F.map a) ≫ hF.colours.hom.app E₁.pair ≫ E₁.colour.hom ≫ i₁.hom =
      (hF.colours.hom.app W₀ ≫ t) ≫ S.fst := (hc hat i₁.hom).trans (congrArg _ hx)
  have t₂ : c.map (F.map a') ≫ hF.colours.hom.app E₂.pair ≫ E₂.colour.hom ≫ i₂.hom =
      (hF.colours.hom.app W₀ ≫ t) ≫ S.snd := (hc hat' i₂.hom).trans (congrArg _ hy)
  have hU₁ : IsUniversalArrow (O n) u₁ :=
    SheafOp.isUniversalArrow_ofPart R (isStronglyCocartesian_of_isHomLift (t₁ ▸
      (T.keepsLifts.isStronglyCocartesian hFa).comp_right_id
        (hF.isStronglyCocartesian_colour E₁ hi₁)) (τ ≫ S.fstHom φ ψ).isHomLift)
  have hU₂ : IsUniversalArrow (O n) u₂ :=
    SheafOp.isUniversalArrow_ofPart R (isStronglyCocartesian_of_isHomLift (t₂ ▸
      (T.keepsLifts.isStronglyCocartesian hFa').comp_right_id
        (hF.isStronglyCocartesian_colour E₂ hi₂)) (τ ≫ S.sndHom φ ψ).isHomLift)
  have h₁ : OpTo.comp ((R.read n).map ((colourObjects T.keepsLifts (n + 1)).map p₁))
      (SheafOp.relabel R φ x₁.colour) = OpTo.map u₁ (eqToHom (congrArg (sheafRelabel φ).obj
        (obj_sheafRelabel_id A).symm)) := by
    refine (congrArg (OpTo.comp _) (SheafOp.relabel_ofPart R (φ := id) (χ := φ) (ω := φ)
      (fun _ => rfl) (SystemPair.colourMap (T := T) x₁.obj_eq
        (hF.isStronglyCocartesian_colour E₁ hi₁).toIsHomLift))).trans
      ((OpTo.comp_map _ _ _).symm.trans (congrArg₂ OpTo.map ?_ (SheafOp.relabelIso_hom _ _)))
    exact (SheafOp.ofPart_comp R φ _ _).symm.trans (congrArg (SheafOp.ofPart R φ)
      (labelledColour_ext ((congrArg (c.map (F.map a) ≫ ·) (Category.comp_id _)).trans t₁)))
  have h₂ : OpTo.comp ((R.read n).map ((colourObjects T.keepsLifts (n + 1)).map p₂)) x₂.colour =
      u₂ :=
    (SheafOp.ofPart_comp R ψ _ _).symm.trans (congrArg (SheafOp.ofPart R ψ) (labelledColour_ext t₂))
  have h₃ : OpTo.comp ((R.read n).map ((colourObjects T.keepsLifts (n + 1)).map p₃)) x₃.colour =
      OpTo.map (OpTo.tensor u₂ u₁ H) (b ≫ eqToHom (obj_sheafRelabel_id B).symm) := by
    have t₃ : c.map (F.map d) ≫ hF.colours.hom.app E.pair ≫ E.colour.hom ≫ i₃.hom =
        (hF.colours.hom.app W₀ ≫ t) ≫ (S.join h (Equiv.refl _)).total ≫ (R.colour n).map b :=
      (hc hdt i₃.hom).trans (congrArg _ ho)
    refine (SheafOp.ofPart_comp R id _ _).symm.trans ((congrArg (SheafOp.ofPart R id)
      (labelledColour_ext (g := τ ≫ S.join h (Equiv.refl _) ≫ (R.point n).map b) t₃)).trans ?_)
    refine (SheafOp.ofPart_id _).trans
      ((congrArg (OpTo.map · _) ?_).trans (OpTo.map_comp _ _ _).symm)
    refine (SheafOp.ofHom_comp R τ _).trans ((congrArg (OpTo.comp _)
      ((SheafOp.ofHom_map R _ b).trans (congrArg (OpTo.map · b) (S.ofHom_join h _)))).trans
        ((OpTo.comp_map _ _ _).symm.trans
          (congrArg (OpTo.map · b) ((OpTo.comp_tensor _ _).trans ?_))))
    exact OpTo.tensor_congr hu₂.symm hu₁.symm _
  have t₀ : F.map a ≫ F.map E₁.module ≫ j.hom = F.map d ≫ F.map E.module ≫ j.hom := by
    rw [← F.map_comp_assoc, had, F.map_comp_assoc]
  have hd₁ : OpTo.comp ((T.slots (n + 1)).map p₁) (relabel T φ x₁.moduleOp) =
      OpTo.map (OpTo.comp ((T.slots (n + 1)).map p₃) x₃.moduleOp)
        (eqToHom (relabel_elim0 φ D)) := by
    refine (congrArg (OpTo.comp _) (relabel_ofHom T (fun i => i.elim0) _
      (congrArg (fun l => (relabelModules P l).obj ((T.point 0).obj D))
        (funext fun i => i.elim0 : φ ∘ Fin.elim0 = Fin.elim0)))).trans
      ((OpTo.comp_map _ _ _).symm.trans (congrArg (OpTo.map · _) ?_))
    refine (ofHom_comp T p₁ _).symm.trans ((congrArg (ofHom T Fin.elim0) (labelledHom_ext ?_)).trans
      (ofHom_comp T p₃ _))
    exact (congrArg (F.map a ≫ (F.map E₁.module ≫ j.hom) ≫ ·) (total_eqToHom _)).trans
      ((congrArg (F.map a ≫ ·) (Category.comp_id _)).trans t₀)
  have hU : IsUniversalArrow (Z (n + 1)) (OpTo.comp ((T.slots (n + 1)).map p₃) x₃.moduleOp) := by
    have hs := @Functor.IsStronglyCocartesian.comp _ _ _ _ P _ _ _ _ _ _ _ _ _ _ hFa
      (hF.isStronglyCocartesian_module E₁ hj)
    rw [t₀] at hs
    exact (ofHom_comp T p₃ _) ▸ isUniversalArrow_ofHom T
      (isStronglyCocartesian_of_isHomLift hs (p₃ ≫ _).isHomLift)
  have e₁ : F.map a ≫ F.map E₁.value ≫ m₁.hom = F.map a' ≫ F.map E₂.module ≫ m₁.hom := by
    rw [← F.map_comp_assoc, haa', F.map_comp_assoc]
  have e₂ : F.map a' ≫ F.map E₂.value ≫ m.hom = F.map d ≫ F.map E.value ≫ m.hom := by
    rw [← F.map_comp_assoc, ha'd, F.map_comp_assoc]
  have key := SystemPair.value_inTurn x₁ x₂ x₃ H hU₁ hU₂ p₁ p₂ p₃ h₁ h₂ h₃ hU rfl hd₁
    (hF.isStronglyCocartesian_value E₁ hm₁).toIsHomLift
    (hF.isStronglyCocartesian_value E₂ hk).toIsHomLift
    (hF.isStronglyCocartesian_value E hk).toIsHomLift e₁ e₂
  rw [eqToHom_map, eqToHom_trans] at key
  exact key

/-- Two colours of sheaves that act in turn, with their exterior product as the join. -/
theorem valueIso_turn {E₁ : ModuleAction P' P₀ c₀ (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0
      ((R.colour r).obj A) N M₁} {E₂ : ModuleAction P' P₀ c₀ ψ φ ((R.colour q).obj V) M₁ M}
    {E : ModuleAction P' P₀ c₀ (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0
      ((R.colour n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A)) N M}
    (hE : ActInTurn S.fst S.snd (S.join h (Equiv.refl _)).total E₁ E₂ E)
    (hA : P'.IsHomLift (𝟙 (wholeObj.{u} r)) (Iso.refl ((R.colour r).obj A)).hom)
    (hV : P'.IsHomLift (𝟙 (wholeObj.{u} q)) (Iso.refl ((R.colour q).obj V)).hom)
    (hO : P'.IsHomLift (𝟙 (wholeObj.{u} n)) (Iso.refl ((R.colour n).obj
      ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A))).hom) :
    (hF.valueIso E hO hj hk).hom =
      ((systemRestrict hm X W n).map (eqToHom (obj_sheafRelabel_id _)) ≫ δ _ _ _) ▷ _ ≫
        (α_ _ _ _).hom ≫
          _ ◁ ((eqToHom (restrict_relabel_id φ A) ⊗ₘ eqToHom (relabel_elim0 φ D)) ≫
            μ (systemRelabel φ) _ _ ≫ (systemRelabel φ).map (hF.valueIso E₁ hA hj hm₁).hom) ≫
              (hF.valueIso E₂ hV hm₁ hk).hom := by
  have key := hF.valueIso_inTurn h hE hA (Category.comp_id _) hV (Category.comp_id _) hO
    (b := 𝟙 _) ((Category.comp_id _).trans ((congrArg (_ ≫ ·)
      ((R.colour n).map_id _)).trans (Category.comp_id _)).symm) hj hm₁ hk
  rw [comp_whiskerRight, Category.assoc, ← key, ← comp_whiskerRight_assoc, ← Functor.map_comp,
    Category.id_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, id_whiskerRight,
    Category.id_comp]
  rfl

end ColouredFunctor

end SatakeTheory.MainEquivalence

end
