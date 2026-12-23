import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SamePairs

/-!
# Colours with their own labels that act in turn

Let a functor take modules with colours to sheaves on spectral spaces, and keep the colours.  Let a
colour act on a module at the labels of both, and then a further colour act on the value, among
whose labels those of the first are marked.  Then the value of their product is the composite of the
two values.

## Main definitions and results

* `SatakeTheory.MainEquivalence.CommonSlots.markedSlots`: two colours beside a module.
* `SatakeTheory.MainEquivalence.ColouredFunctor.sameIso_inTurn`: two colours that act in turn.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor LanglandsTheory
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open SatakeTheory.NewLabels (markedPairs keepFirstMarked actFirstMarked joinMarked)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace CommonSlots

variable {r n : ℕ} (φ : Fin (r + 1) → Fin (n + 1))

/-- Two colours beside a module whose labels are those of the first, marked among the second. -/
@[simps operator]
def markedSlots : CommonSlots.{u + 1} (Fin (n + 1)) where
  operator := PlainOperator.toHecke.obj ((PlainOperator.besideLabels (r + 1)).obj
    ((markedPairs r).obj ⟨n, φ⟩))
  cluster p := match p with
    | .colour (0 : Fin 2) => fun _ _ => trivial
    | .colour (1 : Fin 2) => fun _ _ => trivial
    | .module => fun _ _ => trivial
  mark p := match p with
    | .colour (0 : Fin 2) => φ
    | .colour (1 : Fin 2) => id
    | .module => φ

/-- The first colour is kept. -/
def markedToFirst : markedSlots φ ⟶ (relabel φ).obj (pairSlots true id id) :=
  ⟨PlainOperator.toHecke.map ((keepFirstMarked r).app ⟨n, φ⟩), fun p p' h i => by
    match p, p', h with
    | .colour (0 : Fin 2), .colour _, _ => rfl
    | .module, .module, _ => rfl⟩

/-- The first colour acts. -/
def markedToSecond : markedSlots φ ⟶ pairSlots true id φ :=
  ⟨PlainOperator.toHecke.map ((actFirstMarked r).app ⟨n, φ⟩), fun p p' h i => by
    match p, p', h with
    | .colour (0 : Fin 2), .module, _ => rfl
    | .colour (1 : Fin 2), .colour _, _ => rfl
    | .module, .module, _ => rfl⟩

/-- The colours as a couple. -/
def markedToPair : colours.obj (markedSlots φ) ⟶ pairLabels φ id :=
  ⟨actingPair r n, fun (a : Fin 2) (b : Fin 2) h i => by
    match a, b, h with
    | 0, 0, _ => rfl
    | 1, 1, _ => rfl⟩

/-- Both colours are joined. -/
def markedToJoin : markedSlots.{u} φ ⟶ pairSlots true id φ :=
  ⟨PlainOperator.toHecke.map ((PlainOperator.besideLabels (r + 1)).map ((joinMarked r).app ⟨n, φ⟩)),
    fun p p' h i => by
      match p, p', h with
      | .colour (0 : Fin 2), .colour (0 : Fin 1), _ =>
        exact label_joinMarks_leftLabel.{u + 1} ⟨n, φ⟩ i
      | .colour (1 : Fin 2), .colour (0 : Fin 1), _ =>
        exact label_joinMarks_rightLabel.{u + 1} ⟨n, φ⟩ i
      | .module, .module, _ => rfl⟩

end CommonSlots

open CommonSlots SystemOp SystemReading

private theorem isStronglyCocartesian_of_isHomLift {C D : Type*} [Category* C] [Category* D]
    {p : C ⥤ D} {r s : D} {f g : r ⟶ s} {a b : C} {θ : a ⟶ b} (hf : p.IsStronglyCocartesian f θ)
    (hg : p.IsHomLift g θ) : p.IsStronglyCocartesian g θ :=
  base_eq_of_total_eq hf.toIsHomLift hg rfl ▸ hf

private theorem total_eqToHom {D C S : Type*} [Category* D] [Category* C] [Category* S] {κ : D ⥤ S}
    {p : C ⥤ S} {x y : BaseChange κ p} (e : x = y) :
    (eqToHom e).total = eqToHom (congrArg BaseChange.total e) := by
  subst e
  rfl

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 𝒵 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵]
  {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P' O}
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P c Z} {P₀ : 𝒵 ⥤ PlainOperator.{u + 1}}
  {c₀ : 𝒵 ⥤ 𝒳} {F : 𝒵 ⥤ 𝒴}

/-- The pullback of a module with its own labels. -/
theorem relabel_own {r n : ℕ} (φ : Fin (r + 1) → Fin (n + 1))
    (D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (r + 1))))) :
    (systemRelabel φ).obj D = (systemRelabel φ).obj ((systemRelabel id).obj D) :=
  systemRelabel_comp (fun _ => rfl) D

namespace ColouredFunctor

variable (hF : ColouredFunctor P' P₀ c₀ P c F) {r n : ℕ} {φ : Fin (r + 1) → Fin (n + 1)}
  (h : AreJointlySurjective φ id) {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} {S : SheafPair R A V}
  {N M₁ M M' W₀ : 𝒵}
  (E₁ : ModuleAction P' P₀ c₀ (id : Fin (r + 1) → Fin (r + 1)) (id : Fin (r + 1) → Fin (r + 1))
    ((R.colour r).obj A) N M₁)
  (E₂ : ModuleAction P' P₀ c₀ (id : Fin (n + 1) → Fin (n + 1)) φ ((R.colour n).obj V) M₁ M)
  (E : ModuleAction P' P₀ c₀ (id : Fin (n + 1) → Fin (n + 1)) φ ((R.colour n).obj B) N M')
  {a : W₀ ⟶ E₁.pair} (ha : P₀.IsStronglyCocartesian ((keepFirstMarked r).app ⟨n, φ⟩) a)
  {a' : W₀ ⟶ E₂.pair} (ha' : P₀.IsStronglyCocartesian ((actFirstMarked r).app ⟨n, φ⟩) a')
  {d : W₀ ⟶ E.pair} (hd : P₀.IsHomLift
    ((PlainOperator.besideLabels (r + 1)).map ((joinMarked r).app ⟨n, φ⟩)) d)
  {t : c₀.obj W₀ ⟶ S.tuple} (ht : P'.IsHomLift (actingPair r n) t)
  (hat : c₀.map a ≫ E₁.colour.hom = t ≫ S.fst) (hat' : c₀.map a' ≫ E₂.colour.hom = t ≫ S.snd)
  {b : (sheafRelabel id).obj V ⊗ (sheafRelabel φ).obj A ⟶ B}
  (hdt : c₀.map d ≫ E.colour.hom = t ≫ (S.join h (Equiv.refl _)).total ≫ (R.colour n).map b)
  (haa' : a ≫ E₁.value = a' ≫ E₂.module) (had : a ≫ E₁.module = d ≫ E.module)
  {D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (r + 1))))}
  {j : F.obj N ≅ (T.module (r + 1)).obj D}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (r + 1))) j.hom)
  {K₁ : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (r + 1))))}
  {m₁ : F.obj M₁ ≅ (T.module (r + 1)).obj K₁}
  (hm₁ : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (r + 1))) m₁.hom)
  {K : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (n + 1))))}
  {m : F.obj M ≅ (T.module (n + 1)).obj K}
  (hk : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) m.hom)
  {m' : F.obj M' ≅ (T.module (n + 1)).obj K}
  (hk' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) m'.hom)
  (ha'd : F.map (a' ≫ E₂.value) ≫ m.hom = F.map (d ≫ E.value) ≫ m'.hom)

include ha ha' hd ht hat hat' hdt haa' had ha'd in
/-- **Two colours that act in turn**: the value of their join is the composite of the values. -/
theorem sameIso_inTurn :
    (systemRestrict hm X W n).map ((eqToHom (obj_sheafRelabel_id V).symm ⊗ₘ 𝟙 _) ≫ b) ▷ _ ≫
        (hF.sameIso E hj hk').hom =
      δ (systemRestrict hm X W n) V ((sheafRelabel φ).obj A) ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((eqToHom (relabel_restrict φ A) ⊗ₘ
            eqToHom (relabel_own φ D)) ≫
          μ (systemRelabel φ) _ _ ≫ (systemRelabel φ).map (hF.sameIso E₁ hj hm₁).hom) ≫
            (hF.sameIso E₂ hm₁ hk).hom := by
  let x₁ := hF.samePair (T := T) E₁ hj
  let x₂ := hF.samePair (T := T) E₂ hm₁
  let x₃ := hF.samePair (T := T) E hj
  have hFa := hF.keepsLifts.isStronglyCocartesian ha
  have hFa' := hF.keepsLifts.isStronglyCocartesian ha'
  let w : BaseChange (forget.{u + 1} (Fin (n + 1))) P :=
    ⟨markedSlots φ, F.obj W₀, @IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ hFa.toIsHomLift⟩
  let p₁ : w ⟶ (relabelModules P φ).obj x₁.object := ⟨markedToFirst φ, F.map a, hFa.toIsHomLift⟩
  let p₂ : w ⟶ x₂.object := ⟨markedToSecond φ, F.map a', hFa'.toIsHomLift⟩
  let p₃ : w ⟶ x₃.object := ⟨markedToJoin φ, F.map d, hF.keepsLifts.isHomLift hd⟩
  let τ : (colourObjects T.keepsLifts (n + 1)).obj w ⟶ S.labelled φ id :=
    ⟨markedToPair φ, hF.colours.hom.app W₀ ≫ t, ht.comp_left_id (hF.isHomLift_colours W₀)⟩
  have hc {w' : 𝒵} {v₀ : 𝒳} {f : W₀ ⟶ w'} {g : c₀.obj w' ⟶ v₀} {x' : S.tuple ⟶ v₀}
      (e : c₀.map f ≫ g = t ≫ x') : c.map (F.map f) ≫ hF.colours.hom.app w' ≫ g =
        (hF.colours.hom.app W₀ ≫ t) ≫ x' := by
    rw [Category.assoc, ← e]
    exact hF.colours.hom.naturality_assoc f _
  let u₁ : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj w) ((sheafRelabel φ).obj A) :=
    SheafOp.ofPart R φ (τ ≫ S.fstHom φ id)
  let τ₂ : (colourObjects T.keepsLifts (n + 1)).obj w ⟶ (R.point n).obj V := τ ≫ S.sndHom φ id
  let u₂ : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj w) V := SheafOp.ofHom R τ₂
  have hu₁ : u₁ = OpTo.comp ((R.read n).map τ) (S.fstOp φ id) := SheafOp.ofPart_comp R φ τ _
  have hu₂ : OpTo.map u₂ (eqToHom (obj_sheafRelabel_id V).symm) =
      OpTo.comp ((R.read n).map τ) (S.sndOp φ id) :=
    (SheafOp.ofPart_id τ₂).symm.trans (SheafOp.ofPart_comp R id τ _)
  have H : Operators.Disjoint u₂.positions u₁.positions := by
    have h₀ : Operators.Disjoint (OpTo.map u₂ (eqToHom (obj_sheafRelabel_id V).symm)).positions
        u₁.positions := by
      rw [hu₁, hu₂]
      exact OpTo.disjoint_comp _ (S.disjoint φ id)
    rwa [OpTo.positions_map] at h₀
  have t₁ : c.map (F.map a) ≫ hF.colours.hom.app E₁.pair ≫ E₁.colour.hom =
      (hF.colours.hom.app W₀ ≫ t) ≫ S.fst := hc hat
  have t₂ : c.map (F.map a') ≫ hF.colours.hom.app E₂.pair ≫ E₂.colour.hom =
      (hF.colours.hom.app W₀ ≫ t) ≫ S.snd := hc hat'
  have hU₁ : IsUniversalArrow (O n) u₁ :=
    SheafOp.isUniversalArrow_ofPart R (isStronglyCocartesian_of_isHomLift (t₁ ▸
      (T.keepsLifts.isStronglyCocartesian hFa).comp_right_id
        (hF.isStronglyCocartesian_own E₁)) (τ ≫ S.fstHom φ id).isHomLift)
  have hU₂ : IsUniversalArrow (O n) u₂ :=
    SheafOp.isUniversalArrow_ofHom R (isStronglyCocartesian_of_isHomLift (t₂ ▸
      (T.keepsLifts.isStronglyCocartesian hFa').comp_right_id
        (hF.isStronglyCocartesian_own E₂)) τ₂.isHomLift)
  have h₁ : OpTo.comp ((R.read n).map ((colourObjects T.keepsLifts (n + 1)).map p₁))
      (SheafOp.relabel R φ x₁.colour) = OpTo.map u₁ (𝟙 _) := by
    refine (congrArg (OpTo.comp _) (SheafOp.relabel_ofHom R φ (SystemPair.sameMap (T := T) (l := id)
      x₁.obj_eq (hF.isStronglyCocartesian_own E₁).toIsHomLift))).trans (Eq.trans ?_
        (OpTo.map_id u₁).symm)
    exact (SheafOp.ofPart_comp R φ _ _).symm.trans (congrArg (SheafOp.ofPart R φ)
      (labelledColour_ext t₁))
  have h₂ : OpTo.comp ((R.read n).map ((colourObjects T.keepsLifts (n + 1)).map p₂)) x₂.colour =
      u₂ :=
    (SheafOp.ofHom_comp R _ _).symm.trans (congrArg (SheafOp.ofHom R) (labelledColour_ext t₂))
  have h₃ : OpTo.comp ((R.read n).map ((colourObjects T.keepsLifts (n + 1)).map p₃)) x₃.colour =
      OpTo.map (OpTo.tensor u₂ u₁ H) ((eqToHom (obj_sheafRelabel_id V).symm ⊗ₘ 𝟙 _) ≫ b) := by
    have t₃ : c.map (F.map d) ≫ hF.colours.hom.app E.pair ≫ E.colour.hom =
        (hF.colours.hom.app W₀ ≫ t) ≫ (S.join h (Equiv.refl _)).total ≫ (R.colour n).map b :=
      hc hdt
    refine (SheafOp.ofHom_comp R _ _).symm.trans ((congrArg (SheafOp.ofHom R)
      (labelledColour_ext (g := τ ≫ S.join h (Equiv.refl _) ≫ (R.point n).map b) t₃)).trans ?_)
    refine (SheafOp.ofHom_comp R τ _).trans ((congrArg (OpTo.comp _)
      ((SheafOp.ofHom_map R _ b).trans (congrArg (OpTo.map · b) (S.ofHom_join h _)))).trans
        ((OpTo.comp_map _ _ _).symm.trans
          ((congrArg (OpTo.map · b) ((OpTo.comp_tensor _ _).trans ?_)).trans
            (OpTo.map_comp _ _ _).symm)))
    exact (OpTo.tensor_congr hu₂.symm (hu₁.symm.trans (OpTo.map_id u₁).symm) _).trans
      (OpTo.tensor_map H _ _).symm
  have t₀ : F.map a ≫ F.map E₁.module ≫ j.hom = F.map d ≫ F.map E.module ≫ j.hom := by
    rw [← F.map_comp_assoc, had, F.map_comp_assoc]
  have hd₁ : OpTo.comp ((T.slots (n + 1)).map p₁) (relabel T φ x₁.moduleOp) =
      OpTo.map (OpTo.comp ((T.slots (n + 1)).map p₃) x₃.moduleOp) (eqToHom (relabel_own φ D)) := by
    have e : (relabelModules P φ).obj ((relabelModules P id).obj ((T.point (r + 1)).obj D)) =
        (relabelModules P φ).obj ((T.point (r + 1)).obj D) := rfl
    refine (congrArg (OpTo.comp _) (relabel_ofHom T (φ := id) (χ := φ) (ω := φ) (fun _ => rfl) _
      e)).trans ((OpTo.comp_map _ _ _).symm.trans (congrArg (OpTo.map · _) ?_))
    refine (ofHom_comp T p₁ _).symm.trans ((congrArg (ofHom T φ) (labelledHom_ext ?_)).trans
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
  have e₂ : F.map a' ≫ F.map E₂.value ≫ m.hom = F.map d ≫ F.map E.value ≫ m'.hom := by
    rw [← F.map_comp_assoc, ha'd, F.map_comp_assoc]
  have key := SystemPair.value_inTurn x₁ x₂ x₃ H hU₁ hU₂ p₁ p₂ p₃ h₁ h₂ h₃ hU rfl hd₁
    (hF.isStronglyCocartesian_value E₁ hm₁).toIsHomLift
    (hF.isStronglyCocartesian_value E₂ hk).toIsHomLift
    (hF.isStronglyCocartesian_value E hk').toIsHomLift e₁ e₂
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at key
  exact key

end ColouredFunctor

end SatakeTheory.MainEquivalence

end
