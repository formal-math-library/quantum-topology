import Canon.Lemmas.StringNet.ExtendedFunctorial

/-!
# String nets on an extended surface are additive in the boundary values

The string-net space of an extended surface is a contravariant functor of the boundary values
of the embedded discs (`StringNet.extendedClosedPrecomp`), and the map of a family of morphisms
is additive in the morphism of each disc. Hence, when the boundary value `y` of one disc is a
direct sum of `y₁` and `y₂` in the Drinfeld centre, the inclusions and projections of the
summands identify the string-net space for `y` with the product of the string-net spaces for
`y₁` and for `y₂`.

## Main results

* `StringNet.extendedClosedPrecomp_eq_zero`, `StringNet.extendedClosedPrecomp_add`: the map of
  a family of morphisms of boundary values is zero when one of the morphisms is zero, and
  additive in each of them.
* `StringNet.nonempty_extendedClosed_equiv_prod`: the decomposition for families of morphisms
  of boundary values that are inclusions and projections of a direct sum at one 2-cell and
  mutually inverse at the others.
* `StringNet.nonempty_extendedClosed_equiv_prod_update`: the decomposition when the boundary
  value of one disc is a direct sum in the Drinfeld centre.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Additive

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D} {Y Y' : F → Option (Center C)}

/-- The class of a coloured graph one of whose vertices is zero is zero. -/
theorem extendedMk_eq_zero {X : E → C}
    {ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f} (f : F)
    (hf : ψ f = 0) : extendedMk k M o base Y X ψ = 0 := by
  have := extendedMk_smul (k := k) (ψ := ψ) (ψ₁ := ψ) f 0 (fun _ _ => rfl)
    (by rw [hf, zero_smul])
  rw [zero_smul] at this
  exact this

variable [PivotalCategoryB C]

/-- The map of a family of morphisms of boundary values one of which is zero is zero. -/
theorem extendedClosedPrecomp_eq_zero {g : ∀ f : F, discSource (Y' f) ⟶ discSource (Y f)}
    (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f)) (f : F) (hf : g f = 0) :
    extendedClosedPrecomp (k := k) (M := M) (o := o) (base := base) g hg = 0 := by
  refine Submodule.linearMap_qext _ (extendedHom_ext fun X ψ => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, extendedClosedPrecomp_mk,
    LinearMap.zero_apply, extendedMk_eq_zero f (by rw [hf, Limits.zero_comp]),
    Submodule.Quotient.mk_zero]

/-- The map of a family of morphisms of boundary values is additive in the morphism of each
2-cell. -/
theorem extendedClosedPrecomp_add {g g₁ g₂ : ∀ f : F, discSource (Y' f) ⟶ discSource (Y f)}
    (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f)) (hg₁ : ∀ f, IsDiscHom (Y' f) (Y f) (g₁ f))
    (hg₂ : ∀ f, IsDiscHom (Y' f) (Y f) (g₂ f)) (f : F)
    (h : ∀ f', f' ≠ f → g₁ f' = g f' ∧ g₂ f' = g f') (hf : g f = g₁ f + g₂ f) :
    extendedClosedPrecomp (k := k) (M := M) (o := o) (base := base) g hg =
      extendedClosedPrecomp g₁ hg₁ + extendedClosedPrecomp g₂ hg₂ := by
  refine Submodule.linearMap_qext _ (extendedHom_ext fun X ψ => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.add_apply,
    extendedClosedPrecomp_mk, extendedClosedPrecomp_mk, extendedClosedPrecomp_mk,
    ← Submodule.Quotient.mk_add]
  exact congrArg _ (extendedMk_add f
    (fun f' hf' => ⟨by rw [(h f' hf').1], by rw [(h f' hf').2]⟩)
    (by rw [hf, Preadditive.add_comp]))

/-- The string-net space of an extended surface is additive in the boundary values. Let
`i₁ f`, `i₂ f`, `p₁ f`, `p₂ f` be morphisms of boundary values between the 2-cells of three
assignments `Y₁`, `Y₂` and `Y` with `i₁ f ≫ p₁ f = 𝟙` and `i₂ f ≫ p₂ f = 𝟙` which, at one
2-cell `f₀`, are the inclusions and projections of a direct sum,
`p₁ f₀ ≫ i₁ f₀ + p₂ f₀ ≫ i₂ f₀ = 𝟙`, and are mutually inverse at every other 2-cell. Then
the string-net space for `Y` is linearly equivalent to the product of the string-net spaces
for `Y₁` and for `Y₂`. -/
theorem nonempty_extendedClosed_equiv_prod {Y Y₁ Y₂ : F → Option (Center C)} (f₀ : F)
    {i₁ : ∀ f, discSource (Y₁ f) ⟶ discSource (Y f)}
    {i₂ : ∀ f, discSource (Y₂ f) ⟶ discSource (Y f)}
    {p₁ : ∀ f, discSource (Y f) ⟶ discSource (Y₁ f)}
    {p₂ : ∀ f, discSource (Y f) ⟶ discSource (Y₂ f)}
    (hi₁ : ∀ f, IsDiscHom (Y₁ f) (Y f) (i₁ f)) (hi₂ : ∀ f, IsDiscHom (Y₂ f) (Y f) (i₂ f))
    (hp₁ : ∀ f, IsDiscHom (Y f) (Y₁ f) (p₁ f)) (hp₂ : ∀ f, IsDiscHom (Y f) (Y₂ f) (p₂ f))
    (h₁ : ∀ f, i₁ f ≫ p₁ f = 𝟙 _) (h₂ : ∀ f, i₂ f ≫ p₂ f = 𝟙 _)
    (hne : ∀ f, f ≠ f₀ → p₁ f ≫ i₁ f = 𝟙 _ ∧ p₂ f ≫ i₂ f = 𝟙 _)
    (hsum : p₁ f₀ ≫ i₁ f₀ + p₂ f₀ ≫ i₂ f₀ = 𝟙 _) :
    Nonempty ((extendedSpace k C M o base Y ⧸ extendedCrossRelations k C M o base Y) ≃ₗ[k]
      (extendedSpace k C M o base Y₁ ⧸ extendedCrossRelations k C M o base Y₁) ×
        (extendedSpace k C M o base Y₂ ⧸ extendedCrossRelations k C M o base Y₂)) := by
  -- the two summands are orthogonal
  have h₁₂ : i₁ f₀ ≫ p₂ f₀ = 0 := by
    have e : i₁ f₀ ≫ p₂ f₀ ≫ i₂ f₀ = 0 := by
      have := congrArg (i₁ f₀ ≫ ·) hsum
      simp only [Preadditive.comp_add, reassoc_of% h₁ f₀, Category.comp_id] at this
      exact left_eq_add.1 this.symm
    calc i₁ f₀ ≫ p₂ f₀ = i₁ f₀ ≫ p₂ f₀ ≫ i₂ f₀ ≫ p₂ f₀ := by rw [h₂ f₀, Category.comp_id]
      _ = 0 := by rw [reassoc_of% e, Limits.zero_comp]
  have h₂₁ : i₂ f₀ ≫ p₁ f₀ = 0 := by
    have e : i₂ f₀ ≫ p₁ f₀ ≫ i₁ f₀ = 0 := by
      have := congrArg (i₂ f₀ ≫ ·) hsum
      simp only [Preadditive.comp_add, reassoc_of% h₂ f₀, Category.comp_id] at this
      exact right_eq_add.1 this.symm
    calc i₂ f₀ ≫ p₁ f₀ = i₂ f₀ ≫ p₁ f₀ ≫ i₁ f₀ ≫ p₁ f₀ := by rw [h₁ f₀, Category.comp_id]
      _ = 0 := by rw [reassoc_of% e, Limits.zero_comp]
  have e₁₁ : (extendedClosedPrecomp (k := k) (M := M) (o := o) (base := base) i₁ hi₁).comp
      (extendedClosedPrecomp p₁ hp₁) = LinearMap.id := by
    rw [extendedClosedPrecomp_comp]
    simp only [h₁]
    exact extendedClosedPrecomp_id
  have e₂₂ : (extendedClosedPrecomp (k := k) (M := M) (o := o) (base := base) i₂ hi₂).comp
      (extendedClosedPrecomp p₂ hp₂) = LinearMap.id := by
    rw [extendedClosedPrecomp_comp]
    simp only [h₂]
    exact extendedClosedPrecomp_id
  have e₁₂ : (extendedClosedPrecomp (k := k) (M := M) (o := o) (base := base) i₁ hi₁).comp
      (extendedClosedPrecomp p₂ hp₂) = 0 := by
    rw [extendedClosedPrecomp_comp]
    exact extendedClosedPrecomp_eq_zero _ f₀ h₁₂
  have e₂₁ : (extendedClosedPrecomp (k := k) (M := M) (o := o) (base := base) i₂ hi₂).comp
      (extendedClosedPrecomp p₁ hp₁) = 0 := by
    rw [extendedClosedPrecomp_comp]
    exact extendedClosedPrecomp_eq_zero _ f₀ h₂₁
  have es : (extendedClosedPrecomp (k := k) (M := M) (o := o) (base := base) p₁ hp₁).comp
        (extendedClosedPrecomp i₁ hi₁) +
      (extendedClosedPrecomp p₂ hp₂).comp (extendedClosedPrecomp i₂ hi₂) = LinearMap.id := by
    rw [extendedClosedPrecomp_comp, extendedClosedPrecomp_comp, ← extendedClosedPrecomp_id]
    exact (extendedClosedPrecomp_add _ _ _ f₀
      (fun f hf => ⟨(hne f hf).1, (hne f hf).2⟩) hsum.symm).symm
  refine ⟨LinearEquiv.ofLinearMap
    ((extendedClosedPrecomp i₁ hi₁).prod (extendedClosedPrecomp i₂ hi₂))
    ((extendedClosedPrecomp p₁ hp₁).coprod (extendedClosedPrecomp p₂ hp₂)) ?_ ?_⟩
  · refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · have a : extendedClosedPrecomp i₁ hi₁ (extendedClosedPrecomp p₁ hp₁ x.1) = x.1 :=
        LinearMap.congr_fun e₁₁ x.1
      have b : extendedClosedPrecomp i₁ hi₁ (extendedClosedPrecomp p₂ hp₂ x.2) = 0 :=
        LinearMap.congr_fun e₁₂ x.2
      change extendedClosedPrecomp i₁ hi₁
        (extendedClosedPrecomp p₁ hp₁ x.1 + extendedClosedPrecomp p₂ hp₂ x.2) = x.1
      rw [map_add, a, b, add_zero]
    · have a : extendedClosedPrecomp i₂ hi₂ (extendedClosedPrecomp p₁ hp₁ x.1) = 0 :=
        LinearMap.congr_fun e₂₁ x.1
      have b : extendedClosedPrecomp i₂ hi₂ (extendedClosedPrecomp p₂ hp₂ x.2) = x.2 :=
        LinearMap.congr_fun e₂₂ x.2
      change extendedClosedPrecomp i₂ hi₂
        (extendedClosedPrecomp p₁ hp₁ x.1 + extendedClosedPrecomp p₂ hp₂ x.2) = x.2
      rw [map_add, a, b, zero_add]
  · exact LinearMap.ext fun x => LinearMap.congr_fun es x

/-- The string-net space of an extended surface is additive in the boundary value of a disc.
When `y` is a direct sum of `y₁` and `y₂` in the Drinfeld centre, with inclusions `i₁`, `i₂`
and projections `p₁`, `p₂`, morphisms of the centre that satisfy the equations of a direct sum
on the underlying objects, the string-net space in which the 2-cell `f₀` is an embedded disc
with the boundary value `y` is linearly equivalent to the product of the string-net spaces in
which its boundary value is `y₁` and `y₂`. -/
theorem nonempty_extendedClosed_equiv_prod_update [DecidableEq F] (Y : F → Option (Center C))
    (f₀ : F) {y y₁ y₂ : Center C} (i₁ : y₁ ⟶ y) (i₂ : y₂ ⟶ y) (p₁ : y ⟶ y₁) (p₂ : y ⟶ y₂)
    (h₁ : i₁.f ≫ p₁.f = 𝟙 y₁.1) (h₂ : i₂.f ≫ p₂.f = 𝟙 y₂.1)
    (hsum : p₁.f ≫ i₁.f + p₂.f ≫ i₂.f = 𝟙 y.1) :
    Nonempty
      ((extendedSpace k C M o base (Function.update Y f₀ (some y)) ⧸
          extendedCrossRelations k C M o base (Function.update Y f₀ (some y))) ≃ₗ[k]
        (extendedSpace k C M o base (Function.update Y f₀ (some y₁)) ⧸
            extendedCrossRelations k C M o base (Function.update Y f₀ (some y₁))) ×
          (extendedSpace k C M o base (Function.update Y f₀ (some y₂)) ⧸
            extendedCrossRelations k C M o base (Function.update Y f₀ (some y₂)))) := by
  have key : ∀ f : F,
      ∃ (j₁ : discSource (Function.update Y f₀ (some y₁) f) ⟶
            discSource (Function.update Y f₀ (some y) f))
        (j₂ : discSource (Function.update Y f₀ (some y₂) f) ⟶
            discSource (Function.update Y f₀ (some y) f))
        (q₁ : discSource (Function.update Y f₀ (some y) f) ⟶
            discSource (Function.update Y f₀ (some y₁) f))
        (q₂ : discSource (Function.update Y f₀ (some y) f) ⟶
            discSource (Function.update Y f₀ (some y₂) f)),
        IsDiscHom _ _ j₁ ∧ IsDiscHom _ _ j₂ ∧ IsDiscHom _ _ q₁ ∧ IsDiscHom _ _ q₂ ∧
          j₁ ≫ q₁ = 𝟙 _ ∧ j₂ ≫ q₂ = 𝟙 _ ∧ (f ≠ f₀ → q₁ ≫ j₁ = 𝟙 _ ∧ q₂ ≫ j₂ = 𝟙 _) ∧
          (f = f₀ → q₁ ≫ j₁ + q₂ ≫ j₂ = 𝟙 _) := by
    intro f
    by_cases hf : f = f₀
    · subst hf
      rw [Function.update_self, Function.update_self, Function.update_self]
      exact ⟨i₁.f, i₂.f, p₁.f, p₂.f, isDiscHom_some i₁, isDiscHom_some i₂, isDiscHom_some p₁,
        isDiscHom_some p₂, h₁, h₂, fun h => absurd rfl h, fun _ => hsum⟩
    · rw [Function.update_of_ne hf, Function.update_of_ne hf, Function.update_of_ne hf]
      exact ⟨𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _, isDiscHom_id _, isDiscHom_id _, isDiscHom_id _, isDiscHom_id _,
        Category.id_comp _, Category.id_comp _, fun _ => ⟨Category.id_comp _, Category.id_comp _⟩,
        fun h => absurd h hf⟩
  choose j₁ j₂ q₁ q₂ hj₁ hj₂ hq₁ hq₂ e₁ e₂ hne hs using key
  exact nonempty_extendedClosed_equiv_prod f₀ hj₁ hj₂ hq₁ hq₂ e₁ e₂ hne (hs f₀ rfl)

end Additive

end StringNet
