import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.Gerbe
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.LineSum

/-!
# Maps of sums of line bundles

A map of quotient stacks gives a map of the sums of the line bundles of a family of characters and
of its inverse image. Some of the coordinates give a map to a smaller sum, whose fibres are affine
spaces.

## Main definitions

* `WebsterWilliamson.QuotientStack.lineSum.map`: the map of sums that a map defines.
* `WebsterWilliamson.QuotientStack.gerbe.twist`: a character of the trivial gerbe that restricts to
  a given one.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.isAffineBundle_restrict_of_injective`: the smaller sums.
* `WebsterWilliamson.QuotientStack.lineSum.isPuncture_map_splitting`: a sum of line bundles as a
  line bundle without its zero section.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [CommRing k] {S T : QuotientStack k} {ι κ : Type}

namespace lineSum

variable (χ : ι → Character S)

open scoped Classical in
/-- The fibres of the map that forgets coordinates are affine spaces. -/
theorem isAffineBundle_restrict_of_injective {e : κ → ι} (he : Function.Injective e) :
    (restrict χ e).IsAffineBundle {i // i ∉ Set.range e} := by
  intro A _ _ y
  let y' : S.Points A × (κ → A) := y
  let w {C : Type} (v : κ → C) (u : {i // i ∉ Set.range e} → C) (i : ι) : C :=
    if h : i ∈ Set.range e then v h.choose else u ⟨i, h⟩
  have hw {C : Type} (v : κ → C) (u : {i // i ∉ Set.range e} → C) (j : κ) : w v u (e j) = v j :=
    (dif_pos ⟨j, rfl⟩).trans (congrArg v (he (Set.mem_range_self j).choose_spec))
  refine ⟨_, _, Map.IsUniversal.of_bijective (φ := restrict χ e) (y := y)
    (x := fun f u ↦ point χ (mapPoint f y'.1) (w (f ∘ y'.2) u))
    (fun _ _ _ ↦ Function.bijective_id) ?_ ?_ ?_⟩
  · exact fun g f u ↦ Prod.ext (mapPoint_comp g f y'.1).symm (funext fun i ↦ apply_dite g _ _ _)
  · exact fun f u ↦ Prod.ext rfl (funext fun j ↦ hw _ u j)
  intro C _ _ f x hx
  let x' : S.Points C × (ι → C) := x
  have h₁ : x'.1 = mapPoint f y'.1 := congrArg Prod.fst hx
  have h₂ (j : κ) : x'.2 (e j) = f (y'.2 j) := congrFun (congrArg Prod.snd hx) j
  refine ⟨fun i ↦ x'.2 i, Prod.ext h₁.symm (funext fun i ↦ ?_), fun u hu ↦ funext fun i ↦ ?_⟩
  · by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact (hw (f ∘ y'.2) (fun i ↦ x'.2 i) j).trans (h₂ j).symm
    · exact dif_neg hi
  · exact (dif_neg i.2).symm.trans (congrFun (congrArg Prod.snd hu) i)

section Map

variable {χ} {χ' : ι → Character T} (φ : Map S T) (h : ∀ i, (χ' i).pullback φ = χ i)

include h in
theorem value_onGroup (i : ι) (A : Type) [CommRing A] [Algebra k A] (g : S.Group A) :
    (χ' i).value A (φ.onGroup A g) = (χ i).value A g :=
  congrArg (fun χ : Character S ↦ χ.value A g) (h i)

/-- The map of the sums of line bundles that a map of quotient stacks defines. -/
def map : Map (lineSum χ) (lineSum χ') where
  onGroup A _ _ := φ.onGroup A
  onPoints {A} _ _ x := let y : S.Points A × (ι → A) := x; point χ' (φ.onPoints y.1) y.2
  onGroup_mapGroup := φ.onGroup_mapGroup
  onPoints_mapPoint {A _} _ _ _ _ f x :=
    Prod.ext (φ.onPoints_mapPoint f (x : S.Points A × (ι → A)).1) rfl
  onPoints_smul {A} _ _ g x := Prod.ext (φ.onPoints_smul g (x : S.Points A × (ι → A)).1)
    (funext fun i ↦ congrArg (fun u : Aˣ ↦ u * (x : S.Points A × (ι → A)).2 i)
      (value_onGroup φ h i A g).symm)

/-- The map of sums is smooth if the map of quotient stacks is. -/
theorem isSmooth_map (hφ : φ.IsSmooth) : (map φ h).IsSmooth := by
  intro A _ _ x hx B _ _ I hI y f g hg
  let x₀ : S.Points A × (ι → A) := x
  let y₀ : T.Points B × (ι → B) := y
  let g₀ : T.Group (B ⧸ I) := g
  let π := Ideal.Quotient.mkₐ k I
  obtain ⟨f₁, g₁, h₁, h₂, h₃⟩ := hφ ((isAffineBundle_projection χ).isSmooth hx) B I hI y₀.1 f g₀
    (congrArg Prod.fst hg)
  have hv (i : ι) : ((χ' i).value (B ⧸ I) g₀ : B ⧸ I) * f (x₀.2 i) = π (y₀.2 i) :=
    congrFun (congrArg Prod.snd hg) i
  have hu (i : ι) : π (((χ' i).value B g₁)⁻¹ : Bˣ) = (((χ' i).value (B ⧸ I) g₀)⁻¹ : (B ⧸ I)ˣ) := by
    rw [← h₂, ← map_inv, ← map_inv, ← map_inv, ← (χ' i).map_value]
    rfl
  obtain ⟨f₂, u, h₄, h₅, h₆⟩ := hx B I hI
    (point χ (mapPoint f₁ x₀.1) fun i ↦ (((χ' i).value B g₁)⁻¹ : Bˣ) * y₀.2 i) f 1 (by
      rw [one_smul]
      refine Prod.ext ?_ (funext fun i ↦ ?_)
      · exact (congrArg (mapPoint · x₀.1) h₁.symm).trans (mapPoint_comp _ _ _)
      · refine Eq.trans ?_ (map_mul π _ _).symm
        rw [hu, ← hv, Units.inv_mul_cancel_left]
        rfl)
  let u₀ : S.Group B := u
  have h₇ : u₀ • mapPoint f₂ x₀.1 = mapPoint f₁ x₀.1 := congrArg Prod.fst h₆
  have h₈ : (g₁ * φ.onGroup B u₀) • mapPoint f₂ (φ.onPoints x₀.1) = y₀.1 := by
    rw [mul_smul, ← φ.onPoints_mapPoint, ← φ.onPoints_smul, h₇, φ.onPoints_mapPoint]
    exact h₃
  refine ⟨f₂, (g₁ * φ.onGroup B u₀ : T.Group B), h₄, ?_, Prod.ext h₈ (funext fun i ↦ ?_)⟩
  · have h₇ : mapGroup π (φ.onGroup B u₀) = 1 :=
      (φ.onGroup_mapGroup π u₀).symm.trans ((congrArg (φ.onGroup _) h₅).trans (map_one _))
    exact (map_mul (mapGroup π) _ _).trans ((congrArg₂ (· * ·) h₂ h₇).trans (mul_one g₀))
  · have h₇ : ((χ i).value B u₀ : B) * f₂ (x₀.2 i) = (((χ' i).value B g₁)⁻¹ : Bˣ) * y₀.2 i :=
      congrFun (congrArg Prod.snd h₆) i
    change ((χ' i).value B (g₁ * φ.onGroup B u₀) : B) * f₂ (x₀.2 i) = y₀.2 i
    rw [map_mul, value_onGroup φ h, Units.val_mul, mul_assoc, h₇, Units.mul_inv_cancel_left]

end Map

end lineSum

namespace gerbe

/-- The product of a character with the new character of the trivial gerbe. -/
def twist (χ : Character S) : Character S.gerbe :=
  character S / χ⁻¹.pullback (projection S)

theorem twist_pullback_splitting (χ : Character S) :
    (twist χ).pullback (splitting (1 : Character S)) = χ :=
  Character.ext fun A _ _ g ↦
    (congrArg (1 * ·) (inv_inv (χ.value A g))).trans (one_mul (χ.value A g))

theorem twist_pullback_map (φ : Map S T) (χ : Character T) :
    (twist χ).pullback (map φ) = twist (χ.pullback φ) :=
  rfl

end gerbe

open gerbe in
/-- A sum of line bundles is a line bundle without its zero section over the sum for the trivial
gerbe. -/
theorem lineSum.isPuncture_map_splitting (χ : ι → Character S) :
    (lineSum.map (splitting (1 : Character S)) fun i ↦ twist_pullback_splitting (χ i)).IsPuncture
      ((character S).pullback (projection fun i ↦ twist (χ i))) := by
  refine .of_section (fun A _ _ ↦ Function.bijective_id) (fun A _ _ g ↦ ?_)
    (fun {A} _ _ u ↦ ((1, u) : S.Group A × Aˣ))
    (fun f u ↦ Prod.ext (map_one (mapGroup f)) rfl) fun {A} _ _ u ↦ rfl
  obtain ⟨g, u⟩ : S.Group A × Aˣ := g
  refine ⟨fun h ↦ ⟨g, Prod.ext rfl h.symm, fun _ h ↦ congrArg Prod.fst h⟩, ?_⟩
  rintro ⟨g', h, -⟩
  exact (congrArg Prod.snd h).symm

end WebsterWilliamson.QuotientStack
