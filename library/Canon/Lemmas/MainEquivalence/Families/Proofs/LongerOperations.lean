import Canon.Lemmas.MainEquivalence.Families.Proofs.CommutingPositions

/-!
# Commuting comparisons in longer operations

Comparisons of objects commute with two arrows at a position of their target, in an operation, if
they do so in a first part of the operation.

## Main result

* `SatakeTheory.MainEquivalence.Comparison.map_comp_app_of_longer`
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence.Comparison

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ y₁ : 𝒴₁} {x₂ y₂ : 𝒴₂}

/-- **Equations between readings at a position hold in longer operations.** -/
theorem map_comp_app_of_longer {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂}
    {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} {ρ σ : Operation π} (hρ : Z ρ) (hσ : Z σ) {t : O}
    {r : Fin (π.obj t).card} (v : σ ⟶ Operation.identity t r) (ha₁ : P₁.IsHomLift v.pre a₁)
    (ha₂ : P₂.IsHomLift v.pre a₂) {h₁ : P₁.obj y₁ = t} {h₂ : P₂.obj y₂ = t}
    (h : ∀ {Y : RootTuple σ} (f : Y ⟶ RootTuple.single v) (k₁ k₂)
      (e₁ : P₁.IsHomLift ((RootTuple.operator σ).map f) a₁)
      (e₂ : P₂.IsHomLift ((RootTuple.operator σ).map f) a₂),
      (R₁.read σ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, k₁⟩ : BaseChange _ P₁) ⟶ ⟨.single v, y₁, h₁⟩) ≫
          d.app hσ (RootTuple.single v) h₁ h₂ =
        c.app hσ Y k₁ k₂ ≫ (R₂.read σ).map
          (⟨f, a₂, e₂⟩ : (⟨Y, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨.single v, y₂, h₂⟩))
    (u : ρ ⟶ Operation.identity t r) {w : σ.tgt ⟶ ρ.tgt} (hw : v.post ≫ w = u.post)
    (hr : positionMap π w σ.root = some ρ.root) {Y : RootTuple ρ} (f : Y ⟶ RootTuple.single u)
    (k₁ k₂) (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂) :
    (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, k₁⟩ : BaseChange _ P₁) ⟶ ⟨.single u, y₁, h₁⟩) ≫
        d.app hρ (RootTuple.single u) h₁ h₂ =
      c.app hρ Y k₁ k₂ ≫ (R₂.read ρ).map
        (⟨f, a₂, e₂⟩ : (⟨Y, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨.single u, y₂, h₂⟩) := by
  obtain ⟨A, B, g, s⟩ := σ
  obtain rfl : A = Y.tuple.whole := (IsHomLift.domain_eq P₁ v.pre a₁).symm.trans k₁
  have hf : (RootTuple.operator ρ).map f = v.pre :=
    (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ _ a₁ e₁).trans
      (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ v.pre a₁ ha₁).symm
  have hg : v.pre ≫ v.post = g := (congrArg (v.pre ≫ ·) (Category.id_comp v.post).symm).trans v.fac
  have hpre : Y.pre ≫ v.pre = u.pre := hf ▸ RootTuple.Hom.pre_map f
  have hY : g ≫ w = Y.post := by
    rw [← hg, Category.assoc, hw, ← hf]
    exact RootTuple.Hom.map_post f
  let m : ρ ⟶ ⟨Y.tuple.whole, B, g, s⟩ := ⟨Y.pre, w, (congrArg (Y.pre ≫ ·) hY).trans Y.fac, hr⟩
  let l : Fin (RootTuple.single u).tuple.part.card :=
    ⟨0, (PartTuple.card_ofSet_singleton r).symm ▸ Nat.one_pos⟩
  have hl : (RootTuple.single u).tuple.position l = r := PartTuple.position_mem_ofSet (s := {r}) l
  -- the positions that go to the given one
  let Y' : RootTuple (⟨Y.tuple.whole, B, g, s⟩ : Operation π) :=
    { tuple := PartTuple.ofSet Y.tuple.whole {i | positionMap π v.pre i = some r}
      pre := 𝟙 _
      post := g
      fac := Category.id_comp _
      positionMap_eq := fun i => by
        have hi : positionMap π v.pre _ = some r := PartTuple.position_mem_ofSet i
        exact (congrArg (positionMap π · _) hg.symm).trans ((positionMap_comp π _ _ _).trans
          ((congrArg (Option.bind · _) hi).trans v.map_root)) }
  let f' : Y' ⟶ RootTuple.single v :=
    { map := PartTuple.homMk v.pre fun _ hi => Option.bind_eq_none_iff.2 fun _ hj =>
        PartTuple.select_ofSet.2 fun h => PartTuple.select_ofSet.1 hi (hj.trans (congrArg some h))
      pre_map := Category.id_comp _
      map_post := hg }
  have key : ∀ {u' : ρ ⟶ Operation.identity t r} (_ : m ≫ v = u') {f : Y ⟶ RootTuple.single u'}
      (_ : (RootTuple.operator ρ).map f = v.pre)
      (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
      (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂),
      (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, k₁⟩ : BaseChange _ P₁) ⟶ ⟨.single u', y₁, h₁⟩) ≫
          d.app hρ (RootTuple.single u') h₁ h₂ =
        c.app hρ Y k₁ k₂ ≫ (R₂.read ρ).map
          (⟨f, a₂, e₂⟩ : (⟨Y, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨.single u', y₂, h₂⟩) := by
    rintro _ rfl f hf e₁ e₂
    let s : Y ⟶ (RootTuple.along m).obj Y' :=
      { map := PartTuple.homMk (𝟙 _) fun i hi =>
          (congrArg (Option.bind · _) (congrFun (positionMap_id π Y.tuple.whole) i)).trans
            (PartTuple.select_ofSet.2 fun h => PartTuple.positionMap_ne (RootTuple.Hom.map f) hi l
              ((congrArg (positionMap π · i) hf).trans (h.trans (congrArg some hl.symm))))
        pre_map := rfl
        map_post := (Category.id_comp _).trans hY }
    exact map_comp_app_of_select hρ (s := s) (g := (RootTuple.along m).map f')
      (RootTuple.hom_ext ((Category.id_comp _).trans hf.symm)) (IsHomLift.id k₁) (IsHomLift.id k₂)
      (read_comp_app_along hρ hσ m f' ha₁ ha₂ (h f' k₁ k₂ ha₁ ha₂)) e₁ e₂
  exact key (Operation.Hom.ext hpre hw) hf e₁ e₂

end SatakeTheory.MainEquivalence.Comparison

end
