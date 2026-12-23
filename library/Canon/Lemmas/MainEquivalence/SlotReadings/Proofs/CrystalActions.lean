import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalFunctors

/-!
# Actions of crystals on modules

Let a functor take modules with colours to sheaves on spaces with points, and keep the colours of
crystals on tuples of points of the curve.  If the actions of crystals on a module are given by maps
to a crystal, then also their values on the sheaves of the module are.

## Main results

* `SatakeTheory.MainEquivalence.CrystalFunctor.whiskerLeft_comp_value_eq`: actions that permutations
  of the labels keep.
* `SatakeTheory.MainEquivalence.CrystalFunctor.existsUnique_mapCrystal_comp`: actions that are given
  by maps to a crystal.
* `SatakeTheory.MainEquivalence.CrystalFunctor.existsUnique_value`: maps of sheaves are actions.
* `SatakeTheory.MainEquivalence.CrystalFunctor.bijective_whiskerRight_comp_value`: maps to a crystal
  are maps of sheaves.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry InfinityCat LanglandsStatement
  AlgebraicGeometry InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (pullbackColourMap)
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.Faithful] {a o m l : C} {e : o ⟶ m} {v w : a ⊗ m ⟶ l}
  {a' o' m' l' : D} {s : F.obj l ⟶ l'} [Mono s] {α : F.obj a ⟶ a'} {β : F.obj m ⟶ m'}
  {q : F.obj o ⟶ o'} {e' : o' ⟶ m'} {v' : a' ⊗ m' ⟶ l'}

/-- Maps from tensor products with the same image. -/
theorem whiskerLeft_comp_eq_of_map (he : F.map e ≫ β = q ≫ e')
    (hv : μ F _ _ ≫ F.map v ≫ s = (α ⊗ₘ β) ≫ v')
    (hw : μ F _ _ ≫ F.map (a ◁ e ≫ w) ≫ s = (α ⊗ₘ q) ≫ a' ◁ e' ≫ v') :
    a ◁ e ≫ v = a ◁ e ≫ w := by
  refine F.map_injective ((cancel_mono s).1 ((cancel_epi (μ F a o)).1 ?_))
  rw [hw, F.map_comp, Category.assoc, ← μ_natural_right_assoc, hv]
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, he]
  simp

end Monoidal

namespace CrystalFunctor

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {𝒴 : Type*} [Category* 𝒴] {P₀ : 𝒴 ⥤ PlainOperator.{u + 1}} {E₀ : SSet.{u + 1}}
  {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀}
  {hg₀ : g₀ ≫ p₀ = tupleFamily.proj X} {c₀ : 𝒴 ⥤ hoFunctor.obj E₀}
  {𝒴₁ : Type*} [Category* 𝒴₁] {P : 𝒴₁ ⥤ HeckeActionOperad.{u + 1}} {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  {hg : g ≫ p = tupleFamily.proj X} {c : 𝒴₁ ⥤ hoFunctor.obj E} {F : 𝒴 ⥤ 𝒴₁}
  {G : PointedSpaces X} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)}
  {T : BundleRead G P Z I} {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc) (Φ : CrystalFunctor P₀ hg₀ c₀ P hg c F hm) {m n s t : ℕ}
  {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {v : 𝒴} (x : CrystalPair P₀ hg₀ c₀ A s v)
  {M : ℳ s} {i : F.obj v ≅ (T.module s).obj M}
  (hi : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) i.hom) {l : Fin s → Fin (n + 1)}
  {N : 𝒴} {h : x.object ⟶ N} (hh : P₀.IsHomLift (actingCrystal n l) h) {L : ℳ (n + 1)}
  {j : F.obj N ≅ (T.module (n + 1)).obj L}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)

/-- **Actions over maps of labels**: after a map `e` to the sheaf of the module, an action is `w` if
its image over the map of labels is that of `w`. -/
theorem whiskerLeft_comp_value_eq (φ : Fin (n + 1) → Fin (m + 1)) [(G.pullSheaves φ).Faithful]
    {B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))}
    {x' : CrystalPair P₀ hg₀ c₀ B s v} {l' : Fin s → Fin (m + 1)} (hl : ∀ i, φ (l i) = l' i)
    {r : x.object ⟶ x'.object} (hr : P₀.IsHomLift (relabelBeside φ s) r)
    {ψ : (relabelObjects φ).obj ((crystalPoint X n hm).obj A) ⟶ (crystalPoint X m hm).obj B}
    {f : (crystalRelabel X hm φ).obj A ⟶ B}
    (hψ : (crystalOp hm B).comp ((crystalRead X m hm).map ψ) =
      (CrystalOp.relabel φ (crystalOp hm A)).map f)
    (hα : c₀.map r ≫ x'.colour = x.colour ≫ (mapHo g₀).map ψ.total)
    (hw : r ≫ x'.module = x.module) {N' : 𝒴} {h' : x'.object ⟶ N'}
    (hh' : P₀.IsHomLift (actingCrystal m l') h') {L' : ℳ (m + 1)}
    {j' : F.obj N' ≅ (T.module (m + 1)).obj L'}
    (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (m + 1))) j'.hom) {b : N ⟶ N'}
    (hb : h ≫ b = r ≫ h') {κ : (T.module (n + 1)).obj L ⟶ (T.module (m + 1)).obj L'}
    (hκ : P.IsStronglyCocartesian (CommonSlots.changeLabels φ).1 κ)
    (hκb : j.hom ≫ κ = F.map b ≫ j'.hom) {O : sheafColours (G.space (n + 1))}
    {e : O ⟶ (G.pullSheaves l).obj ((I s).obj M)} {O' : sheafColours (G.space (m + 1))}
    {e' : O' ⟶ (G.pullSheaves l').obj ((I s).obj M)} {q : (G.pullSheaves φ).obj O ⟶ O'}
    (he : (G.pullSheaves φ).map e ≫ eqToHom (G.pullSheaves_comp hl ((I s).obj M)).symm = q ≫ e')
    {w : (pullbackColourMap hm (G.tuple (n + 1))).obj A ⊗ (G.pullSheaves l).obj ((I s).obj M) ⟶
      (I (n + 1)).obj L}
    (h₁ : μ (G.pullSheaves φ) _ _ ≫ (G.pullSheaves φ).map (_ ◁ e ≫ w) ≫
        BundleRead.sheafHom hκ.toIsHomLift =
      ((eqToHom (G.relabel_pullCrystals φ A) ≫ (pullbackColourMap hm (G.tuple (m + 1))).map f) ⊗ₘ
        q) ≫ _ ◁ e' ≫ Φ.value K x' hi hh' hj') :
    _ ◁ e ≫ Φ.value K x hi hh hj = _ ◁ e ≫ w := by
  have := BundleRead.isIso_sheafHom hκ
  exact whiskerLeft_comp_eq_of_map (G.pullSheaves φ) he
    (Φ.value_relabel K x hi hh hj φ hl hr hψ hα hw hh' hj' hb hκ.toIsHomLift hκb) h₁

section Maps

variable (hI : IsColouring (indexFunctor p₀) P₀ c₀)
  {A' : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {x' : CrystalPair P₀ hg₀ c₀ A' s v}

/-- Values after a map of crystals. -/
theorem value_mapCrystal {φ : A' ⟶ A} {r : x'.object ⟶ x.object}
    (hr : P₀.IsHomLift (𝟙 (⟨baseColour.{u + 1} n, s⟩ : PlainOperator)) r)
    (hr₁ : c₀.map r ≫ x.colour = x'.colour ≫ (mapHo g₀).map ((tupleCrystal X n hm).map φ).1)
    (hr₂ : r ≫ x.module = x'.module) {h' : x'.object ⟶ N}
    (hh' : P₀.IsHomLift (actingCrystal n l) h') (hrh : r ≫ h = h') :
    Φ.value K x' hi hh' hj =
      (pullbackColourMap hm (G.tuple (n + 1))).map φ ▷ _ ≫ Φ.value K x hi hh hj := by
  have h₁ := Φ.value_map K x' hi hh' hj (x' := x) hi hr (α := φ) hr₁ (w := 𝟙 v)
    (hr₂.trans (Category.comp_id _).symm) (β := 𝟙 M)
    ((congrArg (i.hom ≫ ·) ((T.module s).map_id M)).trans ((Category.comp_id _).trans
      ((congrArg (· ≫ i.hom) (F.map_id v)).trans (Category.id_comp _)).symm)) hh hj (b := 𝟙 N)
    ((Category.comp_id _).trans hrh.symm) (κ := 𝟙 L)
    ((congrArg (j.hom ≫ ·) ((T.module (n + 1)).map_id L)).trans ((Category.comp_id _).trans
      ((congrArg (· ≫ j.hom) (F.map_id N)).trans (Category.id_comp _)).symm))
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id, tensorHom_id] at h₁
  exact h₁

include hI in
/-- **Actions of crystals are maps to a crystal**, if this is so on sheaves after a map `e` to the
sheaf of the module that detects actions. -/
theorem existsUnique_mapCrystal_comp {O : sheafColours (G.space (n + 1))}
    {e : O ⟶ (G.pullSheaves l).obj ((I s).obj M)}
    (hU : ∀ {h₁ h₂ : x'.object ⟶ N} (hh₁ : P₀.IsHomLift (actingCrystal n l) h₁)
      (hh₂ : P₀.IsHomLift (actingCrystal n l) h₂),
        _ ◁ e ≫ Φ.value K x' hi hh₁ hj = _ ◁ e ≫ Φ.value K x' hi hh₂ hj → h₁ = h₂)
    (hα : Function.Bijective fun φ : A' ⟶ A =>
      (pullbackColourMap hm (G.tuple (n + 1))).map φ ▷ O ≫ _ ◁ e ≫ Φ.value K x hi hh hj)
    {h' : x'.object ⟶ N} (hh' : P₀.IsHomLift (actingCrystal n l) h') :
    ∃! φ : A' ⟶ A, ∀ r : x'.object ⟶ x.object,
      P₀.IsHomLift (𝟙 (⟨baseColour.{u + 1} n, s⟩ : PlainOperator)) r →
      c₀.map r ≫ x.colour = x'.colour ≫ (mapHo g₀).map ((tupleCrystal X n hm).map φ).1 →
        r ≫ x.module = x'.module → r ≫ h = h' := by
  have key (φ : A' ⟶ A) {r : x'.object ⟶ x.object}
      (hr : P₀.IsHomLift (𝟙 (⟨baseColour.{u + 1} n, s⟩ : PlainOperator)) r)
      (hr₁ : c₀.map r ≫ x.colour = x'.colour ≫ (mapHo g₀).map ((tupleCrystal X n hm).map φ).1)
      (hr₂ : r ≫ x.module = x'.module) :
      _ ◁ e ≫ Φ.value K x' hi (hh.comp_left_id hr) hj =
        (pullbackColourMap hm (G.tuple (n + 1))).map φ ▷ O ≫ _ ◁ e ≫ Φ.value K x hi hh hj := by
    rw [Φ.value_mapCrystal K x hi hh hj hr hr₁ hr₂ _ rfl, whisker_exchange_assoc]
  obtain ⟨φ, hφ⟩ := hα.2 (_ ◁ e ≫ Φ.value K x' hi hh' hj)
  refine ⟨φ, fun r hr hr₁ hr₂ => hU _ hh' ((key φ hr hr₁ hr₂).trans hφ), fun φ' hφ' => hα.1 ?_⟩
  obtain ⟨r, ⟨hr, hr₁, hr₂⟩, -⟩ := x.existsUnique_mapCrystal hI x' φ'
  obtain rfl := hφ' r hr hr₁ hr₂
  exact (key φ' hr hr₁ hr₂).symm.trans hφ.symm

end Maps

/-- Values followed by maps of modules. -/
theorem value_comp {N' : 𝒴} {L' : ℳ (n + 1)} {j' : F.obj N' ≅ (T.module (n + 1)).obj L'}
    (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j'.hom) {b : N ⟶ N'}
    {κ : L ⟶ L'} (hκ : j.hom ≫ (T.module (n + 1)).map κ = F.map b ≫ j'.hom) {h' : x.object ⟶ N'}
    (hh' : P₀.IsHomLift (actingCrystal n l) h') (hb : h ≫ b = h') :
    Φ.value K x hi hh' hj' = Φ.value K x hi hh hj ≫ (I (n + 1)).map κ := by
  have hx := @IsHomLift.domain_eq _ _ _ _ P₀ _ _ _ _ _ _
    x.isStronglyCocartesian_module.toIsHomLift
  have h₁ := Φ.value_map K x hi hh hj (x' := x) hi (r := 𝟙 _) (IsHomLift.id hx) (α := 𝟙 A)
    (by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans ((congrArg (x.colour ≫ ·) ((mapHo g₀).map_id _)).trans
        (Category.comp_id _)).symm)
    (w := 𝟙 v) ((Category.id_comp _).trans (Category.comp_id _).symm) (β := 𝟙 M)
    ((congrArg (i.hom ≫ ·) ((T.module s).map_id M)).trans ((Category.comp_id _).trans
      ((congrArg (· ≫ i.hom) (F.map_id v)).trans (Category.id_comp _)).symm)) hh' hj' (b := b)
    (hb.trans (Category.id_comp _).symm) hκ
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    id_tensorHom_id, Category.id_comp] at h₁
  exact h₁.symm

/-- The action of a crystal on a module is the tensor product. -/
theorem isIso_value (hh : P₀.IsStronglyCocartesian (actingCrystal n l) h) :
    IsIso (Φ.value K x hi hh.toIsHomLift hj) :=
  (Φ.pair K x hi l).isIso_value (a := F.map h ≫ j.hom)
    ((Φ.keepsLifts.isStronglyCocartesian hh).comp_right_id
      (U := HeckeActionOperad.moduleObject (n + 1)) (.of_iso _ _ j))

/-- **Each map of sheaves is the action of a crystal**, if the functor is an equivalence on modules
without colours. -/
theorem existsUnique_value (hI : IsColouring (indexFunctor p₀) P₀ c₀)
    (hF : ∀ {a b : 𝒴}, P₀.obj a = PlainOperator.moduleObject (n + 1) →
      P₀.obj b = PlainOperator.moduleObject (n + 1) → ∀ {f : F.obj a ⟶ F.obj b},
        P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) f →
          ∃! g : a ⟶ b, P₀.IsHomLift (𝟙 (PlainOperator.moduleObject (n + 1))) g ∧ F.map g = f)
    (hN : P₀.obj N = PlainOperator.moduleObject (n + 1))
    (w : (pullbackColourMap hm (G.tuple (n + 1))).obj A ⊗ (G.pullSheaves l).obj ((I s).obj M) ⟶
      (I (n + 1)).obj L) :
    ∃! h : x.object ⟶ N, ∃ hh : P₀.IsHomLift (actingCrystal n l) h,
      Φ.value K x hi hh hj = w := by
  have hx := @IsHomLift.domain_eq _ _ _ _ P₀ _ _ _ _ _ _
    x.isStronglyCocartesian_module.toIsHomLift
  obtain ⟨N₀, z, hz⟩ := hI.exists_lift (actingCrystal n l) hx
  have hN₀ := @IsHomLift.codomain_eq _ _ _ _ P₀ _ _ _ _ _ _ hz.toIsHomLift
  have hz' := Φ.keepsLifts.isStronglyCocartesian hz
  have hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.inv :=
    IsHomLift.lift_id_inv P (HeckeActionOperad.moduleObject.{u + 1} (n + 1)) j
  obtain ⟨a, ⟨ha, hav⟩, hau⟩ := (Φ.pair K x hi l).existsUnique_action w
  obtain ⟨a', ⟨ha', e'⟩, -⟩ := hz'.existsUnique_comp (Category.comp_id _) ha
  obtain ⟨b, ⟨hb, hb'⟩, hbu⟩ := hF hN₀ hN (ha'.comp_right_id hj')
  have hh : P₀.IsHomLift (actingCrystal n l) (z ≫ b) := hz.toIsHomLift.comp_right_id hb
  have e : F.map (z ≫ b) ≫ j.hom = a := by
    rw [F.map_comp, hb', ← e']
    simp
  refine ⟨z ≫ b, ⟨hh, ?_⟩, ?_⟩
  · subst e
    exact hav
  · rintro h' ⟨hh', hv⟩
    obtain ⟨b', ⟨hb₁, rfl⟩, -⟩ := hz.existsUnique_comp (Category.comp_id _) hh'
    have e₁ := hau _ ⟨Φ.isHomLift_action x hh' hj, hv⟩
    refine congrArg (z ≫ ·) (hbu b' ⟨hb₁, ?_⟩)
    have e₂ : F.map z ≫ F.map b' ≫ j.hom = F.map z ≫ a' := by
      rw [e', ← e₁, F.map_comp_assoc]
    exact (Iso.eq_comp_inv j).2 (hz'.hom_ext ((Φ.keepsLifts.isHomLift hb₁).comp_right_id hj) ha' e₂)

/-- **Maps to a crystal are maps of sheaves** from its action, if they are the actions. -/
theorem bijective_whiskerRight_comp_value (hI : IsColouring (indexFunctor p₀) P₀ c₀)
    (hF : ∀ {a b : 𝒴}, P₀.obj a = PlainOperator.moduleObject (n + 1) →
      P₀.obj b = PlainOperator.moduleObject (n + 1) → ∀ {f : F.obj a ⟶ F.obj b},
        P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) f →
          ∃! g : a ⟶ b, P₀.IsHomLift (𝟙 (PlainOperator.moduleObject (n + 1))) g ∧ F.map g = f)
    {A' : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} (x' : CrystalPair P₀ hg₀ c₀ A' s v)
    (hx : ∀ {h' : x'.object ⟶ N}, P₀.IsHomLift (actingCrystal n l) h' →
      ∃! φ : A' ⟶ A, ∀ r : x'.object ⟶ x.object,
        P₀.IsHomLift (𝟙 (⟨baseColour.{u + 1} n, s⟩ : PlainOperator)) r →
        c₀.map r ≫ x.colour = x'.colour ≫ (mapHo g₀).map ((tupleCrystal X n hm).map φ).1 →
          r ≫ x.module = x'.module → r ≫ h = h') :
    Function.Bijective fun φ : A' ⟶ A =>
      (pullbackColourMap hm (G.tuple (n + 1))).map φ ▷ _ ≫ Φ.value K x hi hh hj := by
  have hN := @IsHomLift.codomain_eq _ _ _ _ P₀ _ _ _ _ _ _ hh
  refine ⟨fun φ φ' e => ?_, fun w => ?_⟩
  · obtain ⟨r, ⟨hr, hr₁, hr₂⟩, hu⟩ := x.existsUnique_mapCrystal hI x' φ
    obtain ⟨r', ⟨hr', hr₁', hr₂'⟩, hu'⟩ := x.existsUnique_mapCrystal hI x' φ'
    have h₁ := Φ.value_mapCrystal K x hi hh hj hr hr₁ hr₂ (hh.comp_left_id hr) rfl
    have h₂ := Φ.value_mapCrystal K x hi hh hj hr' hr₁' hr₂' (hh.comp_left_id hr') rfl
    have e' : r ≫ h = r' ≫ h := (Φ.existsUnique_value K x' hi hj hI hF hN _).unique ⟨_, h₁⟩
      ⟨_, h₂.trans e.symm⟩
    refine (hx (hh.comp_left_id hr)).unique (fun q hq hq₁ hq₂ => ?_) fun q hq hq₁ hq₂ => ?_
    · exact congrArg (· ≫ h) (hu q ⟨hq, hq₁, hq₂⟩)
    · exact (congrArg (· ≫ h) (hu' q ⟨hq, hq₁, hq₂⟩)).trans e'.symm
  · obtain ⟨h', ⟨hh', rfl⟩, -⟩ := Φ.existsUnique_value K x' hi hj hI hF hN w
    obtain ⟨φ, hφ, -⟩ := hx hh'
    obtain ⟨r, ⟨hr, hr₁, hr₂⟩, -⟩ := x.existsUnique_mapCrystal hI x' φ
    exact ⟨φ, (Φ.value_mapCrystal K x hi hh hj hr hr₁ hr₂ hh' (hφ r hr hr₁ hr₂)).symm⟩

end CrystalFunctor

end SatakeTheory.MainEquivalence
