import Canon.Lemmas.CategoryTheory.FiberedCategory.ExplicitLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation

/-!
# Actions of colours on modules as arrows of sheaves

Modules without labels have sheaves of colours, with all sets of labels.  The action of a further
colour `C` on a module `G`, with an arrow to a module `F`, is then an arrow from the product of the
sheaf of `G` with `C` to the sheaf of `F`: the sheaf of `F` is universal, and the value of the
product on `F` is that of `C` on the value of the sheaf of `G`.

## Main results

* `SatakeTheory.exists_sheafArrows`: these arrows are natural, and couniversal if the actions are.
-/

universe w

open CategoryTheory Functor LanglandsStatement

noncomputable section

namespace SatakeTheory

open NewLabels

variable {𝒟 𝒳 𝒴 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {B : 𝒳 ⥤ 𝒴} {D : 𝒟 ⥤ 𝒴}
  {S : SheafEvaluation P P' B D} {c : 𝒴 ⥤ 𝒳} {Q : NewLabels.{w} 0} {C : 𝒳} {G F : 𝒟}

/-- The actions of a colour on the pullbacks of a module to further labels exist. -/
theorem nonempty_pulledAction (hc : IsColouring P P' c) (A : ActionArrow S c Q C G F)
    (J : NewLabels.{w} 0) : Nonempty (PulledAction A J) := by
  obtain ⟨b, φ, hφ⟩ := hc.exists_lift (LabelledOperator.toRelabel.app (besideColour.obj (J, Q)))
    (a := A.pair) (@IsHomLift.domain_eq _ _ _ _ P' _ _ _ _ _ _ A.isHomLift_act)
  obtain ⟨a, ⟨ha, ha'⟩, -⟩ := (S.isStronglyCocartesian_toPull (F, Q)).existsUnique_comp
    (toRelabel_comp_addLabels J Q)
    (S.isStronglyCocartesian_toPull (F, union.obj (J, Q))).toIsHomLift
  obtain ⟨act, ⟨h, h'⟩, -⟩ := hφ.existsUnique_comp (toRelabel_comp_actBeside J Q)
    (A.isHomLift_act.comp_of_eq ha rfl)
  exact ⟨⟨b, φ, act, hφ, h, a, ha, ha', h'⟩⟩

/-- The action of a colour on the pullback of a module to further labels, with this module. -/
structure LabelledAction (A : ActionArrow S c Q C G F) (J : NewLabels.{w} 0) extends
    PulledAction A J where
  /-- The module with labels. -/
  toModule : pair ⟶ S.pull.obj (G, J)
  isStronglyCocartesian_toModule : P'.IsStronglyCocartesian
    (LabelledOperator.relabel.obj (besideColour.obj (J, Q))).toModule toModule
  toPair_comp_toModule : toPair ≫ toModule = A.toModule ≫ S.toPull.app (G, J)

/-- The action of a colour on a module with further labels exists. -/
theorem nonempty_labelledAction (hc : IsColouring P P' c) (A : ActionArrow S c Q C G F)
    (J : NewLabels.{w} 0) : Nonempty (LabelledAction A J) := by
  obtain ⟨A'⟩ := nonempty_pulledAction hc A J
  have h₁ := S.isStronglyCocartesian_toPull (G, J)
  have h₂ := A.isStronglyCocartesian
  have h₃ := A'.isStronglyCocartesian
  have h := toRelabel_comp_toModule J Q
  obtain ⟨m, ⟨hm, hm'⟩, -⟩ := h₃.existsUnique_comp h
    (h₂.toIsHomLift.comp_of_eq h₁.toIsHomLift rfl)
  exact ⟨⟨A', m, h₃.of_comp_of_eq h hm
    (@IsStronglyCocartesian.comp _ _ _ _ P' _ _ _ _ _ _ _ _ _ _ h₂ h₁) hm', hm'⟩⟩

/-- The arrow `u` from the value of `K` is given by the arrows `p₁` and `p₂`. -/
structure IsValueArrow (β : B ⋙ c ≅ 𝟭 𝒳) {A : ActionArrow S c Q C G F} {J : NewLabels.{w} 0}
    (M : LabelledAction A J) {K : 𝒳} (p₁ : K ⟶ S.sheaf.obj (G, J)) (p₂ : K ⟶ C)
    (u : B.obj K ⟶ M.pair) : Prop where
  isHomLift : P'.IsHomLift (LabelledOperator.act.app (besideColour.obj (J, Q))) u
  map_eq : c.map u = β.hom.app K ≫ p₂ ≫ A.colour.inv ≫ c.map M.toPair
  comp_toModule : u ≫ M.toModule = B.map p₁ ≫ S.eval.app (G, J)

variable (hc : IsColouring P P' c) (hB : KeepsLifts P P' PlainOperator.besideModule B)
  {β : B ⋙ c ≅ 𝟭 𝒳} (hβ : ∀ K, P.IsHomLift (𝟙 (P.obj K)) (β.hom.app K))

include hc hB hβ

/-- There is one arrow from the value. -/
theorem existsUnique_isValueArrow {A : ActionArrow S c Q C G F} {J : NewLabels.{w} 0}
    (M : LabelledAction A J) {K : 𝒳} {p₁ : K ⟶ S.sheaf.obj (G, J)} {p₂ : K ⟶ C}
    (h₁ : P.IsHomLift (keepLabels.app (J, Q)) p₁) (h₂ : P.IsHomLift (keepFurther.app (J, Q)) p₂) :
    ∃! u, IsValueArrow β M p₁ p₂ u := by
  have h₃ := A.isHomLift_colour
  have h₄ : P.IsHomLift (𝟙 _) (c.map M.toPair) := colours_map_toRelabel (besideColour.obj (J, Q)) ▸
    hc.isHomLift M.isStronglyCocartesian.toIsHomLift
  have h₅ : P.IsHomLift (PlainOperator.colours.map
      (LabelledOperator.act.app (besideColour.obj (J, Q))))
      (β.hom.app K ≫ (p₂ ≫ A.colour.inv) ≫ c.map M.toPair) :=
    (colours_map_act J Q).symm ▸ IsHomLift.comp_left_id (IsHomLift.comp_right_id
      (h₂.comp_right_id (IsHomLift.lift_id_inv P (NewLabels.colour.obj Q) A.colour)) h₄) (hβ K)
  obtain ⟨u, ⟨hu, hu', hu''⟩, h⟩ := hc.existsUnique M.isStronglyCocartesian_toModule _ h₅
    ((act_comp_toModule J Q).symm ▸ (hB.isHomLift h₁).comp_of_eq (S.isHomLift_eval (G, J)) rfl)
  exact ⟨u, ⟨hu, by simpa using hu', hu''⟩, fun v hv => h v ⟨hv.1, by simpa using hv.2, hv.3⟩⟩

omit hc hB hβ in
/-- The value gives one arrow of sheaves. -/
theorem existsUnique_sheaf_arrow {A : ActionArrow S c Q C G F} {J : NewLabels.{w} 0}
    {M : LabelledAction A J} {K : 𝒳} {p₁ : K ⟶ S.sheaf.obj (G, J)} {p₂ : K ⟶ C}
    {u : B.obj K ⟶ M.pair} (hu : IsValueArrow β M p₁ p₂ u) :
    ∃! θ : K ⟶ S.sheaf.obj (F, union.obj (J, Q)), P.IsHomLift (convolve.app (J, Q)) θ ∧
      B.map θ ≫ S.eval.app (F, union.obj (J, Q)) = u ≫ M.act :=
  S.existsUnique (F, union.obj (J, Q)) _
    (hu.isHomLift.comp_of_eq M.isHomLift_act (convolve_comp_actOnModule J Q).symm)

omit hc hB hβ in
/-- Arrows of actions extend to all labels. -/
theorem exists_pair_arrow {Q' : NewLabels.{w} 0} {C' : 𝒳} {G' F' : 𝒟} {A : ActionArrow S c Q C G F}
    {A' : ActionArrow S c Q' C' G' F'} {s : Q' ⟶ Q} {g : G' ⟶ G} {h : F' ⟶ F} {e : A'.pair ⟶ A.pair}
    (he : P'.IsHomLift (PlainOperator.besideModule.map (NewLabels.colour.map s)) e)
    (hg : e ≫ A.toModule = A'.toModule ≫ D.map g)
    (ha : e ≫ A.act = A'.act ≫ S.pull.map ((h, s) : (F', Q') ⟶ (F, Q))) {J J' : NewLabels.{w} 0}
    (t : J' ⟶ J) (M : LabelledAction A J) (M' : LabelledAction A' J') :
    ∃ E : M'.pair ⟶ M.pair, P'.IsHomLift (LabelledOperator.relabel.map
        (besideColour.map ((t, s) : (J', Q') ⟶ (J, Q)))) E ∧ M'.toPair ≫ E = e ≫ M.toPair ∧
      E ≫ M.toModule = M'.toModule ≫ S.pull.map ((g, t) : (G', J') ⟶ (G, J)) ∧
      E ≫ M.act = M'.act ≫ S.pull.map ((h, union.map ((t, s) : (J', Q') ⟶ (J, Q))) :
        (F', union.obj (J', Q')) ⟶ (F, union.obj (J, Q))) := by
  let r : (J', Q') ⟶ (J, Q) := (t, s)
  obtain ⟨E, ⟨hE, hE'⟩, -⟩ := M'.isStronglyCocartesian.existsUnique_comp
    (LabelledOperator.toRelabel.naturality (besideColour.map r)).symm
    (he.comp_of_eq M.isStronglyCocartesian.toIsHomLift rfl)
  let r₁ : (G', J') ⟶ (G, J) := (g, t)
  let r₂ : (F', Q') ⟶ (F, Q) := (h, s)
  let r₃ : (F', union.obj (J', Q')) ⟶ (F, union.obj (J, Q)) := (h, union.map r)
  have n₁ : D.map g ≫ S.toPull.app (G, J) = S.toPull.app (G', J') ≫ S.pull.map r₁ :=
    S.toPull.naturality r₁
  have n₂ : D.map h ≫ S.toPull.app (F, Q) = S.toPull.app (F', Q') ≫ S.pull.map r₂ :=
    S.toPull.naturality r₂
  have n₃ : D.map h ≫ S.toPull.app (F, union.obj (J, Q)) =
      S.toPull.app (F', union.obj (J', Q')) ≫ S.pull.map r₃ := S.toPull.naturality r₃
  refine ⟨E, hE, hE', ?_, ?_⟩
  · refine M'.isStronglyCocartesian.hom_ext (hE.comp_of_eq
      M.isStronglyCocartesian_toModule.toIsHomLift (toModule_naturality t s)) (IsHomLift.comp_of_eq
        M'.isStronglyCocartesian_toModule.toIsHomLift (S.isHomLift_pull r₁) rfl) ?_
    rw [reassoc_of% hE', M.toPair_comp_toModule, reassoc_of% hg, n₁,
      ← reassoc_of% M'.toPair_comp_toModule]
  · obtain ⟨a, ha₁, ha₂, ha₃⟩ := M.exists_comp
    obtain ⟨a', ha₁', ha₂', ha₃'⟩ := M'.exists_comp
    refine M'.isStronglyCocartesian.hom_ext (hE.comp_of_eq M.isHomLift_act
      (actBeside.naturality r)) (M'.isHomLift_act.comp_of_eq (S.isHomLift_pull r₃) rfl) ?_
    have key : S.pull.map r₂ ≫ a = a' ≫ S.pull.map r₃ :=
      (S.isStronglyCocartesian_toPull (F', Q')).hom_ext (IsHomLift.comp_of_eq
        (S.isHomLift_pull r₂) ha₁ (addLabels_naturality t s)) (ha₁'.comp_of_eq
          (S.isHomLift_pull r₃) rfl) (by
        rw [← reassoc_of% n₂, ha₂, n₃, reassoc_of% ha₂'])
    rw [reassoc_of% hE', ha₃, reassoc_of% ha, key, reassoc_of% ha₃']

omit hβ in
/-- **The arrows of sheaves are natural** in the colours, the modules and all labels. -/
theorem sheaf_arrow_naturality {Q' : NewLabels.{w} 0} {C' : 𝒳} {G' F' : 𝒟}
    {A : ActionArrow S c Q C G F} {A' : ActionArrow S c Q' C' G' F'} {s : Q' ⟶ Q} {f : C' ⟶ C}
    {g : G' ⟶ G} {h : F' ⟶ F} {e : A'.pair ⟶ A.pair}
    (he : P'.IsHomLift (PlainOperator.besideModule.map (NewLabels.colour.map s)) e)
    (hg : e ≫ A.toModule = A'.toModule ≫ D.map g)
    (hf : c.map e ≫ A.colour.hom = A'.colour.hom ≫ f)
    (ha : e ≫ A.act = A'.act ≫ S.pull.map ((h, s) : (F', Q') ⟶ (F, Q))) {J J' : NewLabels.{w} 0}
    {t : J' ⟶ J} {M : LabelledAction A J} {M' : LabelledAction A' J'} {K K' : 𝒳}
    {p₁ : K ⟶ S.sheaf.obj (G, J)} {p₂ : K ⟶ C} {p₁' : K' ⟶ S.sheaf.obj (G', J')} {p₂' : K' ⟶ C'}
    {k : K' ⟶ K} (hk : P.IsHomLift ((besideColour ⋙ LabelledOperator.colours).map
      ((t, s) : (J', Q') ⟶ (J, Q))) k)
    (h₁ : p₁' ≫ S.sheaf.map ((g, t) : (G', J') ⟶ (G, J)) = k ≫ p₁) (h₂ : p₂' ≫ f = k ≫ p₂)
    {u : B.obj K ⟶ M.pair} (hu : IsValueArrow β M p₁ p₂ u) {u' : B.obj K' ⟶ M'.pair}
    (hu' : IsValueArrow β M' p₁' p₂' u') {θ : K ⟶ S.sheaf.obj (F, union.obj (J, Q))}
    (hθ : P.IsHomLift (convolve.app (J, Q)) θ)
    (hθu : B.map θ ≫ S.eval.app (F, union.obj (J, Q)) = u ≫ M.act)
    {θ' : K' ⟶ S.sheaf.obj (F', union.obj (J', Q'))}
    (hθ' : P.IsHomLift (convolve.app (J', Q')) θ')
    (hθu' : B.map θ' ≫ S.eval.app (F', union.obj (J', Q')) = u' ≫ M'.act) :
    θ' ≫ S.sheaf.map ((h, union.map ((t, s) : (J', Q') ⟶ (J, Q))) :
      (F', union.obj (J', Q')) ⟶ (F, union.obj (J, Q))) = k ≫ θ := by
  let r : (J', Q') ⟶ (J, Q) := (t, s)
  let r₁ : (G', J') ⟶ (G, J) := (g, t)
  let r₃ : (F', union.obj (J', Q')) ⟶ (F, union.obj (J, Q)) := (h, union.map r)
  obtain ⟨E, hE, hE₁, hE₂, hE₃⟩ := exists_pair_arrow he hg ha t M M'
  have hBk : P'.IsHomLift (LabelledOperator.free.map (besideColour.map r)) (B.map k) :=
    hB.isHomLift hk
  have hku := hBk.comp_of_eq hu.isHomLift rfl
  have n₁ : B.map (S.sheaf.map r₁) ≫ S.eval.app (G, J) = S.eval.app (G', J') ≫ S.pull.map r₁ :=
    S.eval.naturality r₁
  have n₃ : B.map (S.sheaf.map r₃) ≫ S.eval.app (F, union.obj (J, Q)) =
    S.eval.app (F', union.obj (J', Q')) ≫ S.pull.map r₃ := S.eval.naturality r₃
  have key : u' ≫ E = B.map k ≫ u := by
    refine (hc.existsUnique M.isStronglyCocartesian_toModule _ (hc.isHomLift hku)
      (hku.comp_of_eq M.isStronglyCocartesian_toModule.toIsHomLift rfl)).unique
        ⟨hu'.isHomLift.comp_of_eq hE (LabelledOperator.act.naturality _).symm, ?_, ?_⟩
          ⟨hku, rfl, rfl⟩
    · have hb := β.hom.naturality k
      have hf' : A'.colour.inv ≫ c.map e = f ≫ A.colour.inv := by
        rw [Iso.inv_comp_eq, ← reassoc_of% hf, Iso.hom_inv_id, Category.comp_id]
      dsimp only [Functor.comp_map, Functor.id_map] at hb
      rw [c.map_comp, hu'.map_eq, c.map_comp, hu.map_eq, reassoc_of% hb, ← reassoc_of% h₂,
        ← reassoc_of% hf', ← c.map_comp, ← hE₁]
      simp
    · rw [Category.assoc, hE₂, reassoc_of% hu'.comp_toModule, ← n₁, Category.assoc,
        hu.comp_toModule, ← B.map_comp_assoc, h₁, B.map_comp_assoc]
  have hkθ := hk.comp_of_eq hθ rfl
  refine (S.existsUnique (F, union.obj (J, Q)) _ ((hB.isHomLift hkθ).comp_of_eq
    (S.isHomLift_eval (F, union.obj (J, Q))) rfl)).unique
      ⟨hθ'.comp_of_eq (S.isHomLift_sheaf r₃) (convolve.naturality r).symm, ?_⟩ ⟨hkθ, rfl⟩
  rw [B.map_comp_assoc, n₃, reassoc_of% hθu', ← hE₃, reassoc_of% key, B.map_comp_assoc, hθu]

/-- **The arrow of sheaves is couniversal** if the action is. -/
theorem existsUnique_comp_isValueArrow {A : ActionArrow S c Q C G F} (hA : A.IsCouniversal)
    {J : NewLabels.{w} 0} (M : LabelledAction A J) {K Z : 𝒳} {p₁ : K ⟶ Z} {p₂ : K ⟶ C}
    (h₁ : P.IsStronglyCocartesian (keepLabels.app (J, Q)) p₁)
    (h₂ : P.IsStronglyCocartesian (keepFurther.app (J, Q)) p₂)
    {φ : K ⟶ S.sheaf.obj (F, union.obj (J, Q))} (hφ : P.IsHomLift (convolve.app (J, Q)) φ) :
    ∃! g : Z ⟶ S.sheaf.obj (G, J), P.IsHomLift (𝟙 (NewLabels.colour.obj J)) g ∧
      ∃ u, IsValueArrow β M (p₁ ≫ g) p₂ u ∧
        B.map φ ≫ S.eval.app (F, union.obj (J, Q)) = u ≫ M.act := by
  have hBp := hB.isStronglyCocartesian h₁
  obtain ⟨v, χ, hχ⟩ := hc.exists_lift (LabelledOperator.act.app (besideColour.obj (J, Q)))
    (a := B.obj K) (@IsHomLift.domain_eq _ _ _ _ P' _ _ _ _ _ _ hBp.toIsHomLift)
  obtain ⟨ψ, ⟨hψ, hψ'⟩, -⟩ := hχ.existsUnique_comp (convolve_comp_actOnModule J Q).symm
    ((hB.isHomLift hφ).comp_of_eq (S.isHomLift_eval (F, union.obj (J, Q))) rfl)
  -- the colours of the value
  have hχ' : P.IsStronglyCocartesian (keepFurther.app (J, Q)) (c.map χ) :=
    colours_map_act J Q ▸ hc.isStronglyCocartesian hχ
  have h₃ : P.IsStronglyCocartesian (𝟙 _) (c.map M.toPair) :=
    colours_map_toRelabel (besideColour.obj (J, Q)) ▸
      hc.isStronglyCocartesian M.isStronglyCocartesian
  have h₄ : P.IsStronglyCocartesian (𝟙 (NewLabels.colour.obj Q)) A.colour.inv := by
    have := A.isHomLift_colour
    infer_instance
  have h₅ : P.IsStronglyCocartesian (𝟙 (P.obj K)) (β.hom.app K) := by
    have := hβ K
    infer_instance
  have h₆ : P.IsStronglyCocartesian (keepFurther.app (J, Q))
      (β.hom.app K ≫ (p₂ ≫ A.colour.inv) ≫ c.map M.toPair) :=
    IsStronglyCocartesian.comp_left_id (IsStronglyCocartesian.comp_right_id
      (h₂.comp_right_id h₄) h₃) h₅
  obtain ⟨γ, ⟨hγ, hγ'⟩, -⟩ := hχ'.existsUnique_comp (Category.comp_id _) h₆.toIsHomLift
  have : IsIso γ := by
    have : P.IsStronglyCocartesian (𝟙 (NewLabels.colour.obj Q)) γ :=
      hχ'.of_comp_of_eq (Category.comp_id _) hγ h₆ hγ'
    exact IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 (NewLabels.colour.obj Q)) γ
  obtain ⟨g₀, ⟨hg₀, hg₀', hg₀''⟩, huniq⟩ := hA J M.toPulledAction hγ hψ
  -- arrows to the sheaf are arrows to the module
  have hχg := hχ.toIsHomLift.comp_right_id hg₀
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := hBp.existsUnique_comp (act_comp_toModule J Q).symm
    (hχg.comp_of_eq M.isStronglyCocartesian_toModule.toIsHomLift rfl)
  have hS := S.existsUnique (G, J) (K := Z) (𝟙 (NewLabels.colour.obj J)) (ψ := b)
    (((congrArg (· ≫ actOnModule J) (PlainOperator.besideModule.map_id _)).trans
      (Category.id_comp _)).symm ▸ hb)
  obtain ⟨g, hg, hg'⟩ := hS.exists
  refine ⟨g, ⟨hg, χ ≫ g₀, ⟨hχg, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [c.map_comp, hg₀', hγ']
    simp
  · rw [← hb', B.map_comp_assoc, hg']
  · rw [← hψ', Category.assoc, hg₀'']
  rintro g' ⟨hg₁, u, hu, hu'⟩
  obtain ⟨g₁, ⟨hg₂, rfl⟩, -⟩ := hχ.existsUnique_comp (Category.comp_id _) hu.isHomLift
  obtain rfl : g₁ = g₀ := by
    refine huniq g₁ ⟨hg₂, ?_, ?_⟩
    · have h₇ := hc.isHomLift hg₂
      rw [PlainOperator.colours.map_id] at h₇
      refine hχ'.hom_ext h₇ hγ ?_
      rw [← c.map_comp, hu.map_eq, hγ']
      simp
    · refine hχ.hom_ext (M.isHomLift_act.comp_left_id hg₂) hψ ?_
      rw [hψ', hu', Category.assoc]
  have h₈ : P'.IsHomLift (𝟙 (PlainOperator.besideModule.obj (NewLabels.colour.obj J))) (B.map g') :=
    PlainOperator.besideModule.map_id _ ▸ hB.isHomLift hg₁
  refine hS.unique ⟨hg₁, hBp.hom_ext (IsHomLift.comp_left_id (S.isHomLift_eval (G, J)) h₈) hb ?_⟩
    ⟨hg, hg'⟩
  rw [hb', hu.comp_toModule, B.map_comp_assoc]

/-- The arrow of sheaves given by two arrows. -/
theorem existsUnique_isValueArrow_map_eq {A : ActionArrow S c Q C G F} {J : NewLabels.{w} 0}
    (M : LabelledAction A J) {K : 𝒳} {p₁ : K ⟶ S.sheaf.obj (G, J)} {p₂ : K ⟶ C}
    (h₁ : P.IsHomLift (keepLabels.app (J, Q)) p₁) (h₂ : P.IsHomLift (keepFurther.app (J, Q)) p₂) :
    ∃! θ : K ⟶ S.sheaf.obj (F, union.obj (J, Q)), P.IsHomLift (convolve.app (J, Q)) θ ∧
      ∃ u, IsValueArrow β M p₁ p₂ u ∧ B.map θ ≫ S.eval.app (F, union.obj (J, Q)) = u ≫ M.act := by
  obtain ⟨u, hu, hu'⟩ := existsUnique_isValueArrow hc hB hβ M h₁ h₂
  obtain ⟨θ, hθ, hθ'⟩ := existsUnique_sheaf_arrow hu
  exact ⟨θ, ⟨hθ.1, u, hu, hθ.2⟩, fun φ ⟨hφ, v, hv, hv'⟩ => hθ' φ ⟨hφ, hu' v hv ▸ hv'⟩⟩

omit hβ in
/-- **Actions of colours on modules as arrows of sheaves**, naturally in the colours, the modules
and all labels.  They are couniversal if the actions are. -/
theorem exists_sheafArrows (β : B ⋙ c ≅ 𝟭 𝒳)
    (hβ : ∀ K, P.IsHomLift (𝟙 (P.obj K)) (β.hom.app K)) :
    ∃ θ : ∀ {Q : NewLabels.{w} 0} {C : 𝒳} {G F : 𝒟} (_ : ActionArrow S c Q C G F)
        (J : NewLabels.{w} 0) {K : 𝒳} (p₁ : K ⟶ S.sheaf.obj (G, J)) (p₂ : K ⟶ C)
        (_ : P.IsHomLift (keepLabels.app (J, Q)) p₁) (_ : P.IsHomLift (keepFurther.app (J, Q)) p₂),
        K ⟶ S.sheaf.obj (F, union.obj (J, Q)),
      (∀ {Q C G F} (A : ActionArrow S c Q C G F) (J) {K : 𝒳} (p₁ : K ⟶ S.sheaf.obj (G, J))
        (p₂ : K ⟶ C) (h₁) (h₂), P.IsHomLift (convolve.app (J, Q)) (θ A J p₁ p₂ h₁ h₂)) ∧
      -- naturality
      (∀ {Q Q' C C' G G' F F'} (A : ActionArrow S c Q C G F) (A' : ActionArrow S c Q' C' G' F')
        (s : Q' ⟶ Q) (f : C' ⟶ C) (g : G' ⟶ G) (h : F' ⟶ F) (e : A'.pair ⟶ A.pair)
        (_ : P'.IsHomLift (PlainOperator.besideModule.map (NewLabels.colour.map s)) e)
        (_ : e ≫ A.toModule = A'.toModule ≫ D.map g)
        (_ : c.map e ≫ A.colour.hom = A'.colour.hom ≫ f)
        (_ : e ≫ A.act = A'.act ≫ S.pull.map ((h, s) : (F', Q') ⟶ (F, Q)))
        {J J'} (t : J' ⟶ J) {K K' : 𝒳} (p₁ : K ⟶ S.sheaf.obj (G, J)) (p₂ : K ⟶ C) (h₁) (h₂)
        (p₁' : K' ⟶ S.sheaf.obj (G', J')) (p₂' : K' ⟶ C') (h₁') (h₂') (k : K' ⟶ K)
        (_ : P.IsHomLift ((besideColour ⋙ LabelledOperator.colours).map
          ((t, s) : (J', Q') ⟶ (J, Q))) k)
        (_ : p₁' ≫ S.sheaf.map ((g, t) : (G', J') ⟶ (G, J)) = k ≫ p₁) (_ : p₂' ≫ f = k ≫ p₂),
        θ A' J' p₁' p₂' h₁' h₂' ≫ S.sheaf.map ((h, union.map ((t, s) : (J', Q') ⟶ (J, Q))) :
          (F', union.obj (J', Q')) ⟶ (F, union.obj (J, Q))) = k ≫ θ A J p₁ p₂ h₁ h₂) ∧
      -- couniversality
      ∀ {Q C G F} (A : ActionArrow S c Q C G F) (_ : A.IsCouniversal) (J) {K Z : 𝒳} (p₁ : K ⟶ Z)
        (p₂ : K ⟶ C) (_ : P.IsStronglyCocartesian (keepLabels.app (J, Q)) p₁)
        (h₂ : P.IsStronglyCocartesian (keepFurther.app (J, Q)) p₂)
        (φ : K ⟶ S.sheaf.obj (F, union.obj (J, Q))) (_ : P.IsHomLift (convolve.app (J, Q)) φ),
        ∃! g : Z ⟶ S.sheaf.obj (G, J), P.IsHomLift (𝟙 (NewLabels.colour.obj J)) g ∧
          ∃ h₁ : P.IsHomLift (keepLabels.app (J, Q)) (p₁ ≫ g),
            θ A J (p₁ ≫ g) p₂ h₁ h₂.toIsHomLift = φ := by
  let M {Q C G F} (A : ActionArrow S c Q C G F) (J : NewLabels.{w} 0) : LabelledAction A J :=
    (nonempty_labelledAction hc A J).some
  have key {Q C G F} (A : ActionArrow S c Q C G F) (J : NewLabels.{w} 0) {K : 𝒳}
      {p₁ : K ⟶ S.sheaf.obj (G, J)} {p₂ : K ⟶ C} (h₁ : P.IsHomLift (keepLabels.app (J, Q)) p₁)
      (h₂ : P.IsHomLift (keepFurther.app (J, Q)) p₂) :=
    existsUnique_isValueArrow_map_eq hc hB hβ (M A J) h₁ h₂
  refine ⟨fun A J _ _ _ h₁ h₂ => (key A J h₁ h₂).choose, fun A J _ _ _ h₁ h₂ =>
    (key A J h₁ h₂).choose_spec.1.1, ?_, ?_⟩
  · intro Q Q' C C' G G' F F' A A' s f g h e he hg hf ha J J' t K K' p₁ p₂ h₁ h₂ p₁' p₂' h₁' h₂' k
      hk hk₁ hk₂
    obtain ⟨hθ, u, hu, hu'⟩ := (key A J h₁ h₂).choose_spec.1
    obtain ⟨hθ', v, hv, hv'⟩ := (key A' J' h₁' h₂').choose_spec.1
    exact sheaf_arrow_naturality hc hB he hg hf ha hk hk₁ hk₂ hu hv hθ hu' hθ' hv'
  · intro Q C G F A hA J K Z p₁ p₂ h₁ h₂ φ hφ
    refine (existsUnique_congr fun g => and_congr_right fun hg => ?_).1
      (existsUnique_comp_isValueArrow hc hB hβ hA (M A J) h₁ h₂ hφ)
    have h₃ := h₁.toIsHomLift.comp_right_id hg
    have h₄ := key A J h₃ h₂.toIsHomLift
    exact ⟨fun h => ⟨h₃, h₄.unique h₄.choose_spec.1 ⟨hφ, h⟩⟩,
      fun ⟨_, h⟩ => h ▸ h₄.choose_spec.1.2⟩

end SatakeTheory

end
