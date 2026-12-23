import Canon.Lemmas.MainEquivalence.Families.Proofs.PairedComparisons

/-!
# Equations between readings that move along squares

Comparisons of objects commute with two arrows at a tuple of positions.  Then they do so at other
tuples: after arrows with which the comparisons commute and that are read as isomorphisms, and with
what follows an operation.  An arrow between tuples is read as an isomorphism if it is at the chosen
positions.

## Main definitions and results

* `SatakeTheory.MainEquivalence.toOperationAt`: an operation with what follows it.
* `SatakeTheory.MainEquivalence.Comparison.map_comp_app_of_roof`: equations move along maps of
  operations and squares of arrows.
* `SatakeTheory.MainEquivalence.Comparison.map_comp_app_of_post`: equations at an operation with what
  follows it.
* `SatakeTheory.MainEquivalence.ImagedReadings.isIso_read_of_single`: readings of tuples that are
  isomorphisms.
-/

universe u w

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A square commutes if it does so after another one that begins with an epimorphism. -/
theorem comp_eq_comp_of_epi {C : Type*} [Category* C] {A A' B B' X X' Y Y' : C} {m : A ⟶ X}
    {m' : A' ⟶ X'} {n : B ⟶ Y} {n' : B' ⟶ Y'} {f₀ : A ⟶ B} {f₀' : A' ⟶ B'} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {a : A ⟶ A'} {b : B ⟶ B'} {x : X ⟶ X'} {y : Y ⟶ Y'} [Epi m] (hm : m ≫ x = a ≫ m')
    (hn : n ≫ y = b ≫ n') (h : m ≫ f = f₀ ≫ n) (h' : m' ≫ f' = f₀' ≫ n')
    (h₀ : f₀ ≫ b = a ≫ f₀') : f ≫ y = x ≫ f' := by
  rw [← cancel_epi m, reassoc_of% h, hn, reassoc_of% h₀, reassoc_of% hm, h']

/-- Bijections are isomorphisms of pointed sets. -/
theorem isIso_of_bijective {a b : FinPtd.{w}} {f : a ⟶ b} {g : Fin a.card → Fin b.card}
    (hg : Function.Bijective g) (h : ∀ i, f i = some (g i)) : IsIso f := by
  let e := Equiv.ofBijective g hg
  let f' : b ⟶ a := fun j => some (e.symm j)
  refine ⟨f', funext fun i => ?_, funext fun j => ?_⟩
  · exact (congrArg (Option.bind · f') (h i)).trans (congrArg some (e.symm_apply_apply i))
  · exact (h (e.symm j)).trans (congrArg some (e.apply_symm_apply j))

/-- Chosen positions correspond if the positions do. -/
theorem RootTuple.isIso_part_map {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    {ρ : Operation π} {Y Y' : RootTuple ρ} {f : Y ⟶ Y'}
    (hi : ∀ {a b c}, InfinityCat.positionMap π ((operator ρ).map f) a = some c →
      InfinityCat.positionMap π ((operator ρ).map f) b = some c → a = b)
    (hs : ∀ j, ∃ i,
      InfinityCat.positionMap π ((operator ρ).map f) i = some (Y'.tuple.position j))
    (hf : ∀ i, ∃ j, InfinityCat.positionMap π ((operator ρ).map f) (Y.tuple.position i) =
      some (Y'.tuple.position j)) : IsIso ((part ρ).map f) := by
  have key := (PartTuple.positions π).map_eq_some (Hom.map f)
  choose g hg using hf
  have hg' (i) : (part ρ).map f i = some (g i) := by
    obtain ⟨a, ha, h⟩ := (key (Y.tuple.position i) (g i)).1 (hg i)
    exact Y.tuple.strictMono.injective ha ▸ h
  refine isIso_of_bijective ⟨fun i i' e => ?_, fun j => ?_⟩ hg'
  · exact Y.tuple.strictMono.injective (hi (hg i)
      ((hg i').trans (congrArg (fun j => some (Y'.tuple.position j)) e.symm)))
  · obtain ⟨i, h⟩ := hs j
    obtain ⟨a, -, h⟩ := (key i j).1 h
    exact ⟨a, Option.some_injective _ ((hg' a).symm.trans h)⟩

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {s₁ t₁ x₁ y₁ : 𝒴₁} {s₂ t₂ x₂ y₂ : 𝒴₂}

/-- An operation with what follows it. -/
def toOperationAt {X Y : O} {r : Fin (π.obj Y).card} {ρ : Operation π}
    (u : ρ ⟶ Operation.identity Y r) (g : X ⟶ Y) :
    (⟨X, ρ.tgt, g ≫ u.post, ρ.root⟩ : Operation π) ⟶ operationAt g r where
  pre := 𝟙 X
  post := u.post
  fac := Category.id_comp _
  map_root := u.map_root

namespace Comparison

/-- **Equations between readings move along squares** of arrows with which the comparisons
commute. -/
theorem map_comp_app_of_square {c₀ : Comparison R₁ R₂ Z s₁ s₂} {c : Comparison R₁ R₂ Z x₁ x₂}
    {d₀ : Comparison R₁ R₂ Z t₁ t₂} {d : Comparison R₁ R₂ Z y₁ y₂} {φ₁ : s₁ ⟶ x₁} {φ₂ : s₂ ⟶ x₂}
    (hφ : c₀.Commutes c φ₁ φ₂) {ψ₁ : t₁ ⟶ y₁} {ψ₂ : t₂ ⟶ y₂} (hψ : d₀.Commutes d ψ₁ ψ₂)
    {b₁ : s₁ ⟶ t₁} {b₂ : s₂ ⟶ t₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} (w₁ : φ₁ ≫ a₁ = b₁ ≫ ψ₁)
    (w₂ : φ₂ ≫ a₂ = b₂ ≫ ψ₂) {ρ : Operation π} (hρ : Z ρ) {V V' W W' : RootTuple ρ} {m : V ⟶ W}
    {f : W ⟶ W'} {f₀ : V ⟶ V'} {m' : V' ⟶ W'} (w : m ≫ f = f₀ ≫ m') {h₁ h₂ h₁' h₂' k₁ k₂ k₁' k₂'}
    (i₁ : P₁.IsHomLift ((RootTuple.operator ρ).map m) φ₁)
    (i₂ : P₂.IsHomLift ((RootTuple.operator ρ).map m) φ₂)
    (i₁' : P₁.IsHomLift ((RootTuple.operator ρ).map m') ψ₁)
    (i₂' : P₂.IsHomLift ((RootTuple.operator ρ).map m') ψ₂)
    (j₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f₀) b₁)
    (j₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f₀) b₂)
    (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂)
    (hm : IsIso ((R₁.read ρ).map (⟨m, φ₁, i₁⟩ : (⟨V, s₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨W, x₁, k₁⟩)))
    (h₀ : (R₁.read ρ).map (⟨f₀, b₁, j₁⟩ : (⟨V, s₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨V', t₁, h₁'⟩) ≫
        d₀.app hρ V' h₁' h₂' = c₀.app hρ V h₁ h₂ ≫ (R₂.read ρ).map
          (⟨f₀, b₂, j₂⟩ : (⟨V, s₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨V', t₂, h₂'⟩)) :
    (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨W, x₁, k₁⟩ : BaseChange _ P₁) ⟶ ⟨W', y₁, k₁'⟩) ≫
        d.app hρ W' k₁' k₂' = c.app hρ W k₁ k₂ ≫ (R₂.read ρ).map
          (⟨f, a₂, e₂⟩ : (⟨W, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨W', y₂, k₂'⟩) := by
  have l₁ : P₁.IsHomLift ((RootTuple.operator ρ).map (m ≫ f)) (φ₁ ≫ a₁) :=
    inferInstanceAs (P₁.IsHomLift ((RootTuple.operator ρ).map m ≫ (RootTuple.operator ρ).map f) _)
  have l₂ : P₂.IsHomLift ((RootTuple.operator ρ).map (m ≫ f)) (φ₂ ≫ a₂) :=
    inferInstanceAs (P₂.IsHomLift ((RootTuple.operator ρ).map m ≫ (RootTuple.operator ρ).map f) _)
  exact comp_eq_comp_of_epi (hφ.map_comp_app hρ m h₁ h₂ k₁ k₂ i₁ i₂)
    (hψ.map_comp_app hρ m' h₁' h₂' k₁' k₂' i₁' i₂')
    ((R₁.map_comp_map i₁ e₁ rfl rfl l₁).trans (R₁.map_comp_map j₁ i₁' w.symm w₁.symm l₁).symm)
    ((R₂.map_comp_map i₂ e₂ rfl rfl l₂).trans (R₂.map_comp_map j₂ i₂' w.symm w₂.symm l₂).symm) h₀

/-- **Equations between readings move along maps of operations** and squares of arrows with which
the comparisons commute. -/
theorem map_comp_app_of_roof {c₀ : Comparison R₁ R₂ Z s₁ s₂} {c : Comparison R₁ R₂ Z x₁ x₂}
    {d₀ : Comparison R₁ R₂ Z t₁ t₂} {d : Comparison R₁ R₂ Z y₁ y₂} {φ₁ : s₁ ⟶ x₁} {φ₂ : s₂ ⟶ x₂}
    (hφ : c₀.Commutes c φ₁ φ₂) {ψ₁ : t₁ ⟶ y₁} {ψ₂ : t₂ ⟶ y₂} (hψ : d₀.Commutes d ψ₁ ψ₂)
    {b₁ : s₁ ⟶ t₁} {b₂ : s₂ ⟶ t₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} (w₁ : φ₁ ≫ a₁ = b₁ ≫ ψ₁)
    (w₂ : φ₂ ≫ a₂ = b₂ ≫ ψ₂) {ρ σ τ : Operation π} (hρ : Z ρ) (hσ : Z σ) (hτ : Z τ) (v : ρ ⟶ σ)
    (u : ρ ⟶ τ) (hu : (pullImaged (hlift := hlift) (hfac := hfac) u).Faithful)
    {V V' : RootTuple σ} {W W' : RootTuple τ} {f₀ : V ⟶ V'} {f : W ⟶ W'}
    {m : (RootTuple.along v).obj V ⟶ (RootTuple.along u).obj W}
    {m' : (RootTuple.along v).obj V' ⟶ (RootTuple.along u).obj W'}
    (w : m ≫ (RootTuple.along u).map f = (RootTuple.along v).map f₀ ≫ m')
    {h₁ h₂ h₁' h₂' k₁ k₂ k₁' k₂'}
    (i₁ : P₁.IsHomLift ((RootTuple.operator ρ).map m) φ₁)
    (i₂ : P₂.IsHomLift ((RootTuple.operator ρ).map m) φ₂)
    (i₁' : P₁.IsHomLift ((RootTuple.operator ρ).map m') ψ₁)
    (i₂' : P₂.IsHomLift ((RootTuple.operator ρ).map m') ψ₂)
    (j₁ : P₁.IsHomLift ((RootTuple.operator σ).map f₀) b₁)
    (j₂ : P₂.IsHomLift ((RootTuple.operator σ).map f₀) b₂)
    (e₁ : P₁.IsHomLift ((RootTuple.operator τ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator τ).map f) a₂)
    (hm : IsIso ((R₁.read ρ).map
      (⟨m, φ₁, i₁⟩ : (⟨(RootTuple.along v).obj V, s₁, h₁⟩ : BaseChange _ P₁) ⟶
        ⟨(RootTuple.along u).obj W, x₁, k₁⟩)))
    (h₀ : (R₁.read σ).map (⟨f₀, b₁, j₁⟩ : (⟨V, s₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨V', t₁, h₁'⟩) ≫
        d₀.app hσ V' h₁' h₂' = c₀.app hσ V h₁ h₂ ≫ (R₂.read σ).map
          (⟨f₀, b₂, j₂⟩ : (⟨V, s₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨V', t₂, h₂'⟩)) :
    (R₁.read τ).map (⟨f, a₁, e₁⟩ : (⟨W, x₁, k₁⟩ : BaseChange _ P₁) ⟶ ⟨W', y₁, k₁'⟩) ≫
        d.app hτ W' k₁' k₂' = c.app hτ W k₁ k₂ ≫ (R₂.read τ).map
          (⟨f, a₂, e₂⟩ : (⟨W, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨W', y₂, k₂'⟩) :=
  read_comp_app_of_along hρ hτ u hu f e₁ e₂ (map_comp_app_of_square hφ hψ w₁ w₂ hρ w i₁ i₂ i₁' i₂'
    j₁ j₂ e₁ e₂ hm (read_comp_app_along hρ hσ v f₀ j₁ j₂ h₀))

/-- Equations between readings at an operation give those at parts of it, between selections. -/
theorem map_comp_app_of_selections {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂}
    {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} {ρ τ : Operation π} (hρ : Z ρ) (hτ : Z τ) (w : ρ ⟶ τ)
    {V V' : RootTuple τ} {f₀ : V ⟶ V'} {Y Y' : RootTuple ρ} {s : Y ⟶ (RootTuple.along w).obj V}
    {t : (RootTuple.along w).obj V' ⟶ Y'} {f : Y ⟶ Y'} (hf : s ≫ (RootTuple.along w).map f₀ ≫ t = f)
    {h₁ h₂ h₁' h₂' k₁ k₂ k₁' k₂'} (hs₁ : P₁.IsHomLift ((RootTuple.operator ρ).map s) (𝟙 x₁))
    (hs₂ : P₂.IsHomLift ((RootTuple.operator ρ).map s) (𝟙 x₂))
    (ht₁ : P₁.IsHomLift ((RootTuple.operator ρ).map t) (𝟙 y₁))
    (ht₂ : P₂.IsHomLift ((RootTuple.operator ρ).map t) (𝟙 y₂))
    (i₁ : P₁.IsHomLift ((RootTuple.operator τ).map f₀) a₁)
    (i₂ : P₂.IsHomLift ((RootTuple.operator τ).map f₀) a₂)
    (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂)
    (h : (R₁.read τ).map (⟨f₀, a₁, i₁⟩ : (⟨V, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨V', y₁, h₁'⟩) ≫
        d.app hτ V' h₁' h₂' = c.app hτ V h₁ h₂ ≫ (R₂.read τ).map
          (⟨f₀, a₂, i₂⟩ : (⟨V, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨V', y₂, h₂'⟩)) :
    (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, k₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, k₁'⟩) ≫
        d.app hρ Y' k₁' k₂' = c.app hρ Y k₁ k₂ ≫ (R₂.read ρ).map
          (⟨f, a₂, e₂⟩ : (⟨Y, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨Y', y₂, k₂'⟩) := by
  refine comp_eq_comp_of_three ?_ ?_ (c.naturality hρ s k₁ k₂ h₁ h₂ hs₁ hs₂)
    (read_comp_app_along hρ hτ w f₀ i₁ i₂ h) (d.naturality hρ t h₁' h₂' k₁' k₂' ht₁ ht₂)
  · exact (congrArg (_ ≫ ·) ((R₁.read ρ).map_comp _ _).symm).trans
      (((R₁.read ρ).map_comp _ _).symm.trans (congrArg (R₁.read ρ).map (BaseChange.Hom.ext hf
        ((Category.id_comp _).trans (Category.comp_id _)))))
  · exact (congrArg (_ ≫ ·) ((R₂.read ρ).map_comp _ _).symm).trans
      (((R₂.read ρ).map_comp _ _).symm.trans (congrArg (R₂.read ρ).map (BaseChange.Hom.ext hf
        ((Category.id_comp _).trans (Category.comp_id _)))))

/-- **Equations at an operation with what follows it** give those at its output, wherever it is
read. -/
theorem map_comp_app_of_post {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂}
    {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} {X Y : O} {r : Fin (π.obj Y).card} {g : X ⟶ Y} {ρ : Operation π}
    (hρ : Z ρ) (u : ρ ⟶ Operation.identity Y r) (hτ : Z ⟨X, ρ.tgt, g ≫ u.post, ρ.root⟩)
    (i₁ : P₁.IsHomLift g a₁) (i₂ : P₂.IsHomLift g a₂) {h₁ h₂ h₁' h₂'}
    (h : (R₁.read _).map
        (⟨(RootTuple.along (toOperationAt u g)).map (RootTuple.operation _), a₁, i₁⟩ :
          (⟨(RootTuple.along (toOperationAt u g)).obj (RootTuple.inputs _), x₁, h₁⟩ :
            BaseChange _ P₁) ⟶
          ⟨(RootTuple.along (toOperationAt u g)).obj (RootTuple.output _), y₁, h₁'⟩) ≫
        d.app hτ _ h₁' h₂' = c.app hτ _ h₁ h₂ ≫ (R₂.read _).map
        (⟨(RootTuple.along (toOperationAt u g)).map (RootTuple.operation _), a₂, i₂⟩ :
          (⟨(RootTuple.along (toOperationAt u g)).obj (RootTuple.inputs _), x₂, h₂⟩ :
            BaseChange _ P₂) ⟶
          ⟨(RootTuple.along (toOperationAt u g)).obj (RootTuple.output _), y₂, h₂'⟩))
    {V : RootTuple ρ} (f : V ⟶ RootTuple.single u) {k₁ k₂}
    (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂) :
    (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨V, x₁, k₁⟩ : BaseChange _ P₁) ⟶ ⟨.single u, y₁, h₁'⟩) ≫
        d.app hρ (RootTuple.single u) h₁' h₂' =
      c.app hρ V k₁ k₂ ≫ (R₂.read ρ).map
        (⟨f, a₂, e₂⟩ : (⟨V, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨.single u, y₂, h₂'⟩) := by
  obtain rfl : X = V.tuple.whole := h₁.symm.trans k₁
  have hf : (RootTuple.operator ρ).map f = g :=
    (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ _ a₁ e₁).trans
      (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ g a₁ i₁).symm
  have hpost : g ≫ u.post = V.post := hf ▸ RootTuple.Hom.map_post f
  have hpre : V.pre ≫ g = u.pre := hf ▸ RootTuple.Hom.pre_map f
  let w : ρ ⟶ ⟨V.tuple.whole, ρ.tgt, g ≫ u.post, ρ.root⟩ :=
    ⟨V.pre, 𝟙 _, (congrArg (V.pre ≫ ·) ((Category.comp_id _).trans hpost)).trans V.fac,
      congrFun (positionMap_id π _) _⟩
  let l : Fin (RootTuple.single u).tuple.part.card :=
    ⟨0, (PartTuple.card_ofSet_singleton r).symm ▸ Nat.one_pos⟩
  have hl : (RootTuple.single u).tuple.position l = r := PartTuple.position_mem_ofSet (s := {r}) l
  let s : V ⟶ (RootTuple.along w).obj ((RootTuple.along (toOperationAt u g)).obj
      (RootTuple.inputs _)) :=
    { map := PartTuple.homMk (𝟙 _) fun i hi =>
        (congrArg (Option.bind · _) (congrFun (positionMap_id π V.tuple.whole) i)).trans
          (PartTuple.select_ofSet.2 fun h => PartTuple.positionMap_ne (RootTuple.Hom.map f) hi l
            ((congrArg (InfinityCat.positionMap π · i) hf).trans (h.trans (congrArg some hl.symm))))
      pre_map := congrArg (V.pre ≫ ·) (Category.comp_id (𝟙 V.tuple.whole)).symm
      map_post := (Category.id_comp _).trans ((Category.comp_id _).trans hpost) }
  let t : (RootTuple.along w).obj ((RootTuple.along (toOperationAt u g)).obj
      (RootTuple.output _)) ⟶ RootTuple.single u :=
    { map := 𝟙 _
      pre_map := (Category.comp_id _).trans ((congrArg (V.pre ≫ ·) (Category.id_comp g)).trans hpre)
      map_post := (Category.id_comp _).trans
        ((Category.id_comp u.post).symm.trans (Category.comp_id _).symm) }
  exact map_comp_app_of_selections hρ hτ w (s := s) (t := t)
    (f₀ := (RootTuple.along (toOperationAt u g)).map (RootTuple.operation _))
    (RootTuple.hom_ext ((Category.id_comp _).trans ((Category.comp_id _).trans hf.symm)))
    (IsHomLift.id k₁) (IsHomLift.id k₂) (IsHomLift.id h₁') (IsHomLift.id h₂') i₁ i₂ e₁ e₂ h

end Comparison

/-- **Readings of tuples are isomorphisms** if those at the chosen positions are. -/
theorem ImagedReadings.isIso_read_of_single [CharZero k] (hR : R₁.KeepsSelections)
    {ρ : Operation π} {Y Y' : RootTuple ρ} {f : Y ⟶ Y'} (hf : IsIso ((RootTuple.part ρ).map f))
    {a : x₁ ⟶ y₁} {h h'} (e : P₁.IsHomLift ((RootTuple.operator ρ).map f) a)
    (H : ∀ {i j} (g : RootTuple.single (Y.toPosition i) ⟶ RootTuple.single (Y'.toPosition j))
      (_ : (RootTuple.operator ρ).map g = (RootTuple.operator ρ).map f)
      (_ : InfinityCat.positionMap π ((RootTuple.operator ρ).map f) (Y.tuple.position i) =
        some (Y'.tuple.position j)) (e' : P₁.IsHomLift ((RootTuple.operator ρ).map g) a),
      IsIso ((R₁.read ρ).map
        (⟨g, a, e'⟩ : (⟨RootTuple.single (Y.toPosition i), x₁, h⟩ : BaseChange _ P₁) ⟶
          ⟨RootTuple.single (Y'.toPosition j), y₁, h'⟩))) :
    IsIso ((R₁.read ρ).map (⟨f, a, e⟩ : (⟨Y, x₁, h⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h'⟩)) := by
  have hO : Operators.IsOperatorCategory (imagedIndex hlift hfac ρ) :=
    Operators.isOperatorCategory_homotopyIndex
      (valueTensor (imagedPrestack q hlift hfac ρ).deRham)
  have hu := (isOperatorTuple_select hR Y' h').isUniversalArrow_of_components hO
    (Functor.congr_obj (R₁.read_index ρ) ⟨Y', y₁, h'⟩)
    ((R₁.read ρ).map (⟨f, a, e⟩ : (⟨Y, x₁, h⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h'⟩)) fun j => ?_
  · have : IsIso ((imagedIndex hlift hfac ρ).map
        ((R₁.read ρ).map (⟨f, a, e⟩ : (⟨Y, x₁, h⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h'⟩))) := by
      have r := Functor.congr_hom (R₁.read_index ρ)
        (⟨f, a, e⟩ : (⟨Y, x₁, h⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h'⟩)
      exact (congrArg IsIso r).mpr (IsIso.comp_isIso' inferInstance
        (IsIso.comp_isIso' hf inferInstance))
    exact hu.isIso
  · -- the chosen position that goes to the given one
    let t := inv ((RootTuple.part ρ).map f)
    obtain ⟨i, ht, hi⟩ : ∃ i, t j = some i ∧ (RootTuple.part ρ).map f i = some j :=
      Option.bind_eq_some_iff.1 (congrFun (IsIso.inv_hom_id ((RootTuple.part ρ).map f)) j)
    have hp {i'} : InfinityCat.positionMap π ((RootTuple.operator ρ).map f) i' =
        some (Y'.tuple.position j) ↔ i' = Y.tuple.position i := by
      refine ((PartTuple.positions π).map_eq_some (RootTuple.Hom.map f) i' j).trans
        ⟨fun ⟨b, hb, hj⟩ => ?_, fun h => ⟨i, h.symm, hi⟩⟩
      have hb' : t j = some b := (congrArg (Option.bind · t) hj).symm.trans
        (congrFun (IsIso.hom_inv_id ((RootTuple.part ρ).map f)) b)
      exact hb.symm.trans (congrArg Y.tuple.position (Option.some_injective _ (hb'.symm.trans ht)))
    let g : RootTuple.single (Y.toPosition i) ⟶ RootTuple.single (Y'.toPosition j) :=
      RootTuple.singleMap ((RootTuple.operator ρ).map f) (fun _ => hp.1) (RootTuple.Hom.pre_map f)
        (RootTuple.Hom.map_post f)
    have hg := H g rfl (hp.2 rfl) e
    have hs := (isOperatorTuple_select hR Y h).isUniversalArrow i
    have e' : P₁.IsHomLift ((RootTuple.operator ρ).map (f ≫ Y'.select j)) a :=
      inferInstanceAs (P₁.IsHomLift ((RootTuple.operator ρ).map f ≫ 𝟙 _) a)
    have r := R₁.map_comp_map (h := h) (h' := h') (h'' := h') e (IsHomLift.id h')
      (g := Y'.select j) rfl (Category.comp_id a) e'
    have r' := R₁.map_comp_map (h := h) (h' := h) (h'' := h') (IsHomLift.id h) e (f := Y.select i)
      (g := g) (RootTuple.hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm))
      (Category.id_comp a) e'
    exact (r.trans r'.symm) ▸ hs.comp (Operators.isUniversalArrow_of_isIso _)

end SatakeTheory.MainEquivalence

end
