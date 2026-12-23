import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation

/-!
# Actions of colours with right adjoints

Let the actions of the colours with given labels on modules have universal values `T`, and let these
have right adjoints `R`.  Then `R F` has a universal action to `F`, naturally in the colour and in
the module `F`.

## Main results

* `SatakeTheory.exists_actionArrows`: the universal actions.
-/

universe w

open CategoryTheory LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

open NewLabels

/-- An operation on a colour beside the module that does not change the action is the identity. -/
theorem eq_id_of_comp_actOnModule {Q : NewLabels.{w} 0}
    {φ : PlainOperator.besideModule.obj (NewLabels.colour.obj Q) ⟶
      PlainOperator.besideModule.obj (NewLabels.colour.obj Q)}
    (h : φ ≫ actOnModule Q = actOnModule Q) : φ = 𝟙 _ := by
  let f : HeckeActionOperad.Hom (heckeObject Q.card) (heckeObject Q.card) := φ
  have hact (a : Fin 1) : f.act a = none := by
    rcases h : f.act a with _ | l
    · rfl
    · exact Fin.elim0 (l (0 : Fin (Q.card + 1)))
  have hc (a : Fin 1) : compAct f (heckeMap Q.card) a = some fun i => i :=
    congrFun (congrArg HeckeActionOperad.Hom.act h) a
  have hi (a : Fin 1) : f.points.index a = some (0 : Fin 1) := by
    rcases h : f.points.index a with _ | b
    · exact nomatch (hc a).symm.trans ((compAct_of_none f (heckeMap Q.card) h).trans
        (congrArg (Option.map _) (hact a)))
    · exact congrArg some (Subsingleton.elim (α := Fin 1) b 0)
  refine action_hom_ext (factorisation_hom_ext (funext fun (a : Fin 1) => (hi a).trans
      (congrArg some (Subsingleton.elim (α := Fin 1) 0 a))) (fun (a : Fin 1) (b : Fin 1) h h' i =>
        ?_) fun (b : Fin 1) j (a : Fin 1) (a' : Fin 1) _ _ h => ?_) (funext fun i => Fin.elim0 i)
          hact (funext fun i => Fin.elim0 i) fun (a : Fin 1) (a' : Fin 1) _ _ h => ?_
  · obtain rfl := Subsingleton.elim b a
    exact congrFun (Option.some_injective _ ((compAct_of_index f (heckeMap Q.card) h).symm.trans
      (hc b))) i
  · rw [Subsingleton.elim a' a] at h
    exact absurd h (FactorisationOperad.Hom.before_irrefl _ _ _ _)
  · rw [Subsingleton.elim a' a] at h
    exact absurd h (HeckeActionOperad.Hom.before_irrefl _ _)

variable {𝒟 𝒬 𝒳 𝒴 : Type*} [Category* 𝒟] [Category* 𝒬] [Category* 𝒳] [Category* 𝒴]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {B : 𝒳 ⥤ 𝒴} {D : 𝒟 ⥤ 𝒴}
  {S : SheafEvaluation P P' B D} {c : 𝒴 ⥤ 𝒳} {Q : NewLabels.{w} 0} {σ : 𝒬 ⥤ 𝒳}

/-- An arrow that does not change the operation of a colour lies over the identity. -/
theorem isHomLift_id_of_comp {a b z : 𝒴} {e : a ⟶ b} {ω : b ⟶ z}
    (hω : P'.IsHomLift (actOnModule Q) ω) (h : P'.IsHomLift (actOnModule Q) (e ≫ ω)) :
    P'.IsHomLift (𝟙 (PlainOperator.besideModule.obj (NewLabels.colour.obj Q))) e := by
  have ha := IsHomLift.domain_eq P' (actOnModule Q) (e ≫ ω)
  have hb := IsHomLift.domain_eq P' (actOnModule Q) ω
  let φ := eqToHom ha.symm ≫ P'.map e ≫ eqToHom hb
  have he : P'.IsHomLift φ e := IsHomLift.of_fac P' φ e ha hb rfl
  have hφ : φ = 𝟙 _ := eq_id_of_comp_actOnModule
    ((IsHomLift.fac P' (φ ≫ actOnModule Q) (e ≫ ω)).trans
      (IsHomLift.fac P' (actOnModule Q) (e ≫ ω)).symm)
  rwa [hφ] at he

/-- A map of modules does not change the labels. -/
theorem isHomLift_pull_comp {a : 𝒴} {M F : 𝒟} {ω : a ⟶ S.pull.obj (M, Q)}
    (hω : P'.IsHomLift (actOnModule Q) ω) (f : M ⟶ F) :
    P'.IsHomLift (actOnModule Q) (ω ≫ S.pull.map ((f, 𝟙 Q) : (M, Q) ⟶ (F, Q))) := by
  have h : P'.IsHomLift (labelledModule.map (𝟙 Q)) (S.pull.map ((f, 𝟙 Q) : (M, Q) ⟶ (F, Q))) :=
    S.isHomLift_pull ((f, 𝟙 Q) : (M, Q) ⟶ (F, Q))
  rw [labelledModule.map_id] at h
  infer_instance

variable {W : 𝒬 × 𝒟 ⥤ 𝒴} {t : W ⟶ CategoryTheory.Prod.snd _ _ ⋙ D}
  (ht : ∀ Z, P'.IsStronglyCocartesian
    (PlainOperator.toModule (PlainOperator.besideModule.obj (NewLabels.colour.obj Q))) (t.app Z))
  {γ : W ⋙ c ≅ CategoryTheory.Prod.fst _ _ ⋙ σ}
  (hγ : ∀ Z, P.IsHomLift (𝟙 (NewLabels.colour.obj Q)) (γ.hom.app Z)) {T : 𝒬 ⥤ 𝒟 ⥤ 𝒟}
  {ω : W ⟶ Functor.uncurry.obj T ⋙ CategoryTheory.Prod.sectL _ Q ⋙ S.pull}
  (hω : ∀ Z, P'.IsHomLift (actOnModule Q) (ω.app Z))

/-- The actions with arrows from the values are natural. -/
theorem map_comp_value {C C' : 𝒬} {M M' F F' : 𝒟} (a : C ⟶ C') (g : M ⟶ M') (h : F ⟶ F')
    {f : (T.obj C).obj M ⟶ F} {f' : (T.obj C').obj M' ⟶ F'}
    (hf : (T.map a).app M ≫ (T.obj C').map g ≫ f' = f ≫ h) :
    W.map ((a, g) : (C, M) ⟶ (C', M')) ≫ ω.app (C', M') ≫
        S.pull.map ((f', 𝟙 Q) : ((T.obj C').obj M', Q) ⟶ (F', Q)) =
      (ω.app (C, M) ≫ S.pull.map ((f, 𝟙 Q) : ((T.obj C).obj M, Q) ⟶ (F, Q))) ≫
        S.pull.map ((h, 𝟙 Q) : (F, Q) ⟶ (F', Q)) := by
  have h₁ : (((T.map a).app M ≫ (T.obj C').map g, 𝟙 Q) :
      ((T.obj C).obj M, Q) ⟶ ((T.obj C').obj M', Q)) ≫ ((f', 𝟙 Q) : (_, Q) ⟶ (F', Q)) =
        ((f, 𝟙 Q) : (_, Q) ⟶ (F, Q)) ≫ ((h, 𝟙 Q) : (F, Q) ⟶ (F', Q)) :=
    CategoryTheory.Prod.hom_ext ((Category.assoc _ _ _).trans hf) rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.pull.map _)
    (ω.naturality ((a, g) : (C, M) ⟶ (C', M')))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (ω.app (C, M) ≫ ·)
    ((S.pull.map_comp _ _).symm.trans ((congrArg S.pull.map h₁).trans
      (S.pull.map_comp _ _)))).trans (Category.assoc _ _ _).symm)

include hω in
/-- Maps of colours and modules do not change the operations. -/
theorem isHomLift_id_map {Z Z' : 𝒬 × 𝒟} (f : Z ⟶ Z') :
    P'.IsHomLift (𝟙 (PlainOperator.besideModule.obj (NewLabels.colour.obj Q))) (W.map f) :=
  isHomLift_id_of_comp (hω Z') (ω.naturality f ▸ isHomLift_pull_comp (hω Z)
    ((Functor.uncurry.obj T).map f))

/-- A colour acts on a module with an arrow from the value. -/
def valueAction (C : 𝒬) {M F : 𝒟} (f : (T.obj C).obj M ⟶ F) :
    ActionArrow S c Q (σ.obj C) M F where
  pair := W.obj (C, M)
  toModule := t.app (C, M)
  colour := γ.app (C, M)
  act := ω.app (C, M) ≫ S.pull.map ((f, 𝟙 Q) : ((T.obj C).obj M, Q) ⟶ (F, Q))
  isStronglyCocartesian := ht _
  isHomLift_colour := hγ _
  isHomLift_act := isHomLift_pull_comp (hω (C, M)) f

/-- Maps of colours and modules are maps of the actions. -/
theorem isMap_valueAction {C C' : 𝒬} {M M' F F' : 𝒟} (a : C ⟶ C') (g : M ⟶ M') (h : F ⟶ F')
    {f : (T.obj C).obj M ⟶ F} {f' : (T.obj C').obj M' ⟶ F'}
    (hf : (T.map a).app M ≫ (T.obj C').map g ≫ f' = f ≫ h) :
    (valueAction ht hγ hω C f).IsMap (valueAction ht hγ hω C' f') (𝟙 Q) (σ.map a) g h := by
  refine ⟨W.map ((a, g) : (C, M) ⟶ (C', M')), ?_, t.naturality _, γ.hom.naturality _,
    map_comp_value a g h hf⟩
  rw [NewLabels.colour.map_id, PlainOperator.besideModule.map_id]
  exact isHomLift_id_map hω _

/-- Arrows to a pair over the identity are arrows of the colours and of the modules. -/
theorem IsColouring.existsUnique_id (hc : IsColouring P P' c) {X : PlainOperator.{w}} {a v z : 𝒴}
    {m : a ⟶ v} (hm : P'.IsStronglyCocartesian X.toModule m) {γ : c.obj z ⟶ c.obj a}
    (hγ : P.IsHomLift (𝟙 X.points) γ) {b : z ⟶ v} (hb : P'.IsHomLift X.toModule b) :
    ∃! g : z ⟶ a, P'.IsHomLift (𝟙 X) g ∧ c.map g = γ ∧ g ≫ m = b :=
  hc.existsUnique hm (𝟙 X) (PlainOperator.colours.map_id X ▸ hγ)
    ((Category.id_comp X.toModule).symm ▸ hb)

/-- A pair is determined by its colour and its module. -/
theorem IsColouring.exists_iso (hc : IsColouring P P' c) {X : PlainOperator.{w}} {a a' v : 𝒴}
    {m : a ⟶ v} {m' : a' ⟶ v} (hm : P'.IsStronglyCocartesian X.toModule m)
    (hm' : P'.IsStronglyCocartesian X.toModule m') (γ : c.obj a ≅ c.obj a')
    (hγ : P.IsHomLift (𝟙 X.points) γ.hom) :
    ∃ e : a ≅ a', P'.IsHomLift (𝟙 X) e.hom ∧ c.map e.hom = γ.hom ∧ e.hom ≫ m' = m := by
  obtain ⟨e, ⟨he, hce, hem⟩, -⟩ := hc.existsUnique_id hm' hγ hm.toIsHomLift
  obtain ⟨i, ⟨hi, hci, him⟩, -⟩ := hc.existsUnique_id hm (IsHomLift.lift_id_inv P _ γ)
    hm'.toIsHomLift
  have key {a : 𝒴} {m : a ⟶ v} (hm : P'.IsStronglyCocartesian X.toModule m) {j : a ⟶ a}
      (hj : P'.IsHomLift (𝟙 X) j) (hcj : c.map j = 𝟙 _) (hjm : j ≫ m = m) : j = 𝟙 a := by
    have ha := IsHomLift.domain_eq P' (𝟙 X) j
    have h₁ : P'.IsHomLift (𝟙 X) (𝟙 a) := IsHomLift.id ha
    have h₂ : P.IsHomLift (𝟙 X.points) (𝟙 (c.obj a)) := c.map_id a ▸
      PlainOperator.colours.map_id X ▸ hc.isHomLift h₁
    exact (hc.existsUnique_id hm h₂ hm.toIsHomLift).unique ⟨hj, hcj, hjm⟩
      ⟨h₁, c.map_id a, Category.id_comp m⟩
  refine ⟨⟨e, i, key hm inferInstance ?_ ?_, key hm' inferInstance ?_ ?_⟩, he, hce, hem⟩
  · rw [c.map_comp, hce, hci, γ.hom_inv_id]
  · rw [Category.assoc, him, hem]
  · rw [c.map_comp, hce, hci, γ.inv_hom_id]
  · rw [Category.assoc, hem, him]

variable (hc : IsColouring P P' c)
  (hu : ∀ Z F (ψ : W.obj Z ⟶ S.pull.obj (F, Q)), P'.IsHomLift (actOnModule Q) ψ →
    ∃! f : (Functor.uncurry.obj T).obj Z ⟶ F,
      ω.app Z ≫ S.pull.map ((f, 𝟙 Q) : (_, Q) ⟶ (F, Q)) = ψ)

include hc hu in
/-- The action with an arrow from the value is universal if the arrow is. -/
theorem isUniversal_valueAction {C : 𝒬} {G F : 𝒟} {f : (T.obj C).obj G ⟶ F}
    (hf : ∀ {M : 𝒟} (h : (T.obj C).obj M ⟶ F), ∃! g : M ⟶ G, (T.obj C).map g ≫ f = h) :
    (valueAction ht hγ hω C f).IsUniversal := by
  intro M A'
  have h₀ : P.IsHomLift (𝟙 (NewLabels.colour.obj Q)) (γ.app (C, M)).hom := hγ (C, M)
  have h₁ := A'.isHomLift_colour
  obtain ⟨e, he, hce, hem⟩ := hc.exists_iso A'.isStronglyCocartesian (ht (C, M))
    (A'.colour ≪≫ (γ.app (C, M)).symm)
    (IsHomLift.comp_of_lift_id P (NewLabels.colour.obj Q) A'.colour.hom (γ.app (C, M)).inv)
  have h₂ := A'.isHomLift_act
  obtain ⟨h, hh, hhu⟩ := hu (C, M) F (e.inv ≫ A'.act)
    (IsHomLift.comp_lift_id_left P' _ A'.act e.inv)
  obtain ⟨g, hg, hgu⟩ := hf h
  have hid : S.pull.map ((𝟙 F, 𝟙 Q) : (F, Q) ⟶ (F, Q)) = 𝟙 _ := S.pull.map_id (F, Q)
  have key (g : M ⟶ G) : ∃ w : W.obj (C, M) ⟶ W.obj (C, G),
      P'.IsHomLift (𝟙 (PlainOperator.besideModule.obj (NewLabels.colour.obj Q))) (e.hom ≫ w) ∧
      (e.hom ≫ w) ≫ t.app (C, G) = A'.toModule ≫ D.map g ∧
      c.map (e.hom ≫ w) ≫ γ.hom.app (C, G) = A'.colour.hom ∧
      w ≫ ω.app (C, G) ≫ S.pull.map ((f, 𝟙 Q) : (_, Q) ⟶ (F, Q)) =
        ω.app (C, M) ≫ S.pull.map (((T.obj C).map g ≫ f, 𝟙 Q) : (_, Q) ⟶ (F, Q)) := by
    have h₃ := isHomLift_id_map hω ((𝟙 C, g) : (C, M) ⟶ (C, G))
    refine ⟨W.map ((𝟙 C, g) : (C, M) ⟶ (C, G)), inferInstance, ?_, ?_, ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (t.naturality _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.map g) hem)))
    · have h₄ : c.map (W.map ((𝟙 C, g) : (C, M) ⟶ (C, G))) ≫ γ.hom.app (C, G) =
          γ.hom.app (C, M) := (γ.hom.naturality ((𝟙 C, g) : (C, M) ⟶ (C, G))).trans
        ((congrArg (γ.hom.app (C, M) ≫ ·) (σ.map_id C)).trans (Category.comp_id _))
      rw [c.map_comp, Category.assoc, h₄, hce]
      exact (Category.assoc _ _ _).trans ((congrArg (A'.colour.hom ≫ ·)
        (γ.inv_hom_id_app (C, M))).trans (Category.comp_id _))
    · exact (map_comp_value (f := (T.obj C).map g ≫ f) (𝟙 C) g (𝟙 F) (by simp)).trans
        (by rw [hid, Category.comp_id])
  refine ⟨g, ?_, fun g' hg' => hgu g' (hhu _ ?_)⟩
  · obtain ⟨w, hw₁, hw₂, hw₃, hw₄⟩ := key g
    refine ⟨e.hom ≫ w, ?_, hw₂, hw₃.trans (Category.comp_id _).symm, ?_⟩
    · rw [NewLabels.colour.map_id, PlainOperator.besideModule.map_id]
      exact hw₁
    · rw [hg, hh] at hw₄
      exact (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) hw₄).trans
        ((e.hom_inv_id_assoc _).trans ((congrArg (_ ≫ ·) hid).trans (Category.comp_id _)).symm))
  · obtain ⟨w, hw₁, hw₂, hw₃, hw₄⟩ := key g'
    obtain ⟨e', he₁, he₂, he₃, he₄⟩ := hg'
    rw [NewLabels.colour.map_id, PlainOperator.besideModule.map_id] at he₁
    have h₄ : P.IsHomLift (𝟙 (NewLabels.colour.obj Q)) (c.map (e.hom ≫ w)) :=
      PlainOperator.colours.map_id (PlainOperator.besideModule.obj (NewLabels.colour.obj Q)) ▸
        hc.isHomLift hw₁
    have h₅ := (ht (C, G)).toIsHomLift
    obtain rfl : e' = e.hom ≫ w := (hc.existsUnique_id (ht (C, G)) h₄ (b := A'.toModule ≫ D.map g')
      (hw₂ ▸ IsHomLift.comp_lift_id_left P' _ (t.app (C, G)) (e.hom ≫ w))).unique
        ⟨he₁, (cancel_mono (γ.app (C, G)).hom).1
          (he₃.trans ((Category.comp_id _).trans hw₃.symm)), he₂⟩ ⟨hw₁, rfl, hw₂⟩
    refine hw₄.symm.trans (e.eq_inv_comp.2 ?_)
    exact (Category.assoc _ _ _).symm.trans (he₄.trans ((congrArg (_ ≫ ·) hid).trans
      (Category.comp_id _)))

variable {R : 𝒬 → 𝒟 ⥤ 𝒟} (adj : ∀ C, T.obj C ⊣ R C)

include ht hγ hω hu in
/-- **Universal actions** of colours on the values of right adjoints. -/
theorem exists_actionArrows (hc : IsColouring P P' c) :
    ∃ A : ∀ C F, ActionArrow S c Q (σ.obj C) ((R C).obj F) F,
      (∀ C F, (A C F).IsUniversal) ∧
      (∀ C {F F'} (h : F ⟶ F'), (A C F).IsMap (A C F') (𝟙 Q) (𝟙 _) ((R C).map h) h) ∧
      ∀ {C C'} (f : C ⟶ C') F, ∃ A₀ : ActionArrow S c Q (σ.obj C) ((R C').obj F) F,
        A₀.IsMap (A C' F) (𝟙 Q) (σ.map f) (𝟙 _) (𝟙 F) ∧ A₀.IsMap (A C F) (𝟙 Q) (𝟙 _)
          ((conjugateEquiv (adj C') (adj C) (T.map f)).app F) (𝟙 F) := by
  refine ⟨fun C F => valueAction ht hγ hω C ((adj C).counit.app F), fun C F =>
    isUniversal_valueAction ht hγ hω hc hu fun {M} h => ?_, fun C F F' h => ?_, fun {C C'} f F =>
      ⟨valueAction ht hγ hω C ((T.map f).app _ ≫ (adj C').counit.app F), ?_, ?_⟩⟩
  · simpa only [Adjunction.homEquiv_counit] using
      ((adj C).homEquiv M F).symm.bijective.existsUnique h
  · rw [← σ.map_id]
    exact isMap_valueAction ht hγ hω (𝟙 C) ((R C).map h) h (by simp)
  · exact isMap_valueAction ht hγ hω f (𝟙 _) (𝟙 F) (by simp)
  · rw [← σ.map_id]
    exact isMap_valueAction ht hγ hω (𝟙 C) _ (𝟙 F) (by simp)

end SatakeTheory

end
