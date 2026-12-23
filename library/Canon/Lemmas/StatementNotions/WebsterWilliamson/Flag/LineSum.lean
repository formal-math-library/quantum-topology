import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AffineBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Frames

/-!
# Sums of line bundles on a quotient stack

## Main definitions

* `WebsterWilliamson.QuotientStack.lineSum χ`: the sum of the line bundles of the characters `χ`.
* `WebsterWilliamson.QuotientStack.lineSum.unitPart`: the part where the last coordinate is
  invertible.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.isAffineBundle_projection`: the sum is an affine bundle.
* `WebsterWilliamson.QuotientStack.lineSum.isAffineBundle_restrict`: it is an affine bundle over the
  sum of the line bundles but the last.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [CommRing k] {S : QuotientStack k}

/-- The inclusion of an open part is smooth. -/
theorem Map.IsSmooth.of_injective {T : QuotientStack k} {φ : Map S T}
    (h₁ : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A))
    (h₂ : ∀ (A : Type) [CommRing A] [Algebra k A],
      Function.Injective (φ.onPoints : S.Points A → T.Points A))
    (h₃ : ∀ {A : Type} [CommRing A] [Algebra k A] {I : Ideal A} (_ : I ^ 2 = ⊥) (y : T.Points A),
      mapPoint (Ideal.Quotient.mkₐ k I) y ∈ Set.range φ.onPoints → y ∈ Set.range φ.onPoints) :
    φ.IsSmooth := by
  intro A _ _ x hx B _ _ I hI y f g hg
  obtain ⟨g, rfl⟩ := (h₁ _).2 g
  have hg : φ.onPoints (g • mapPoint f x) = mapPoint (Ideal.Quotient.mkₐ k I) y := by
    rw [← hg, φ.onPoints_smul, φ.onPoints_mapPoint]
  obtain ⟨y, rfl⟩ := h₃ hI y ⟨_, hg⟩
  obtain ⟨f', g', e₁, e₂, e₃⟩ := hx B I hI y f g (h₂ _ (hg.trans (φ.onPoints_mapPoint _ _).symm))
  exact ⟨f', φ.onGroup _ g', e₁, by rw [← φ.onGroup_mapGroup, e₂],
    by rw [← e₃, φ.onPoints_smul, φ.onPoints_mapPoint]⟩

/-- The total space of the sum of the line bundles of a family of characters. -/
def lineSum {ι : Type} (χ : ι → Character S) : QuotientStack k :=
  QuotientStack.mk S.group
    { obj A := S.space.obj A × (ι → A)
      map f := ↾Prod.map (S.space.map f) (f.hom ∘ ·) }
    (fun A ↦
      letI := S.2.2.2.1 A
      { smul g x := (g • x.1, fun i ↦ (χ i).value A g * x.2 i)
        one_smul x := Prod.ext (one_smul _ _) (funext fun i ↦
          (congrArg (fun u : Aˣ ↦ (u : A) * x.2 i) (map_one ((χ i).value A))).trans (one_mul _))
        mul_smul g h x := Prod.ext (mul_smul _ _ _) (funext fun i ↦
          (congrArg (fun u : Aˣ ↦ (u : A) * x.2 i) (map_mul ((χ i).value A) g h)).trans
            (mul_assoc _ _ _)) })
    (fun f g x ↦ Prod.ext (S.space_map_smul f g x.1) (funext fun i ↦ (map_mul f.hom _ _).trans
      (congr(($((χ i).map_value f.hom g)).1 * _))))

namespace lineSum

section

variable {ι κ : Type} (χ : ι → Character S)

/-- The points are a point of the quotient stack and a vector. -/
def point {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) (v : ι → A) :
    (lineSum χ).Points A :=
  (x, v)

/-- The projection to the quotient stack. -/
def projection : Map (lineSum χ) S where
  onGroup _ _ _ := .id _
  onPoints x := x.1
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

/-- The map that forgets coordinates. -/
def restrict (e : κ → ι) : Map (lineSum χ) (lineSum (χ ∘ e)) where
  onGroup _ _ _ := .id _
  onPoints {A} _ _ x := (x.1, (x.2 : ι → A) ∘ e)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

theorem isAffineBundle_projection : (projection χ).IsAffineBundle ι := by
  intro A _ _ y
  refine ⟨_, _, Map.IsUniversal.of_bijective (φ := projection χ) (y := y)
    (x := fun f v ↦ point χ (mapPoint f y) v) (fun _ _ _ ↦ Function.bijective_id) ?_ ?_ ?_⟩
  · exact fun g f v ↦ Prod.ext (mapPoint_comp g f y).symm rfl
  · exact fun f v ↦ rfl
  · intro C _ _ f x hx
    exact ⟨x.2, Prod.ext hx.symm rfl, fun v hv ↦ congr($hv.2)⟩

end

section Last

variable {n : ℕ} (χ : Fin (n + 1) → Character S)

/-- The fibres of the map that forgets the last coordinate are affine lines. -/
theorem isAffineBundle_restrict : (restrict χ Fin.castSucc).IsAffineBundle Unit := by
  intro A _ _ y
  obtain ⟨y, v⟩ : S.Points A × (Fin n → A) := y
  refine ⟨_, _, Map.IsUniversal.of_bijective (φ := restrict χ Fin.castSucc)
    (y := point (χ ∘ Fin.castSucc) y v)
    (x := fun f a ↦ point χ (mapPoint f y) (Fin.snoc (f ∘ v) (a ()) : Fin (n + 1) → _))
    (fun _ _ _ ↦ Function.bijective_id) ?_ ?_ ?_⟩
  · exact fun g f a ↦ Prod.ext (mapPoint_comp g f y).symm (Fin.comp_snoc ..)
  · exact fun {C} _ _ f a ↦ Prod.ext rfl (funext fun i ↦
      Fin.snoc_castSucc (α := fun _ ↦ C) (a ()) (f ∘ v) i)
  · intro C _ _ f x hx
    obtain ⟨x, w⟩ : S.Points C × (Fin (n + 1) → C) := x
    have h₁ : x = mapPoint f y := congr($hx.1)
    have h₂ : w ∘ Fin.castSucc = f ∘ v := congr($hx.2)
    refine ⟨fun _ ↦ w (Fin.last n), Prod.ext h₁.symm ?_, fun a ha ↦ ?_⟩
    · change Fin.snoc (f ∘ v) _ = w
      rw [← h₂]
      exact Fin.snoc_init_self w
    · have h : (Fin.snoc (f ∘ v) (a ()) : Fin (n + 1) → C) = w := congr($ha.2)
      exact funext fun _ ↦ (Fin.snoc_last ..).symm.trans (congrFun h (Fin.last n))

/-- The line bundle of the last character, over the sum of the others. -/
def lastCharacter : Character (lineSum (χ ∘ Fin.castSucc)) :=
  (χ (Fin.last n)).pullback (projection _)

/-- The inclusion of the part where the last coordinate is invertible. -/
def unitPart : Map (lastCharacter χ).puncture (lineSum χ) where
  onGroup _ _ _ := .id _
  onPoints {A} _ _ x := (x.1.1, Fin.snoc (x.1.2 : Fin n → A) (x.2 : Aˣ).1)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint {A B} _ _ _ _ f x :=
    Prod.ext rfl (Fin.comp_snoc f (x.1.2 : Fin n → A) (x.2 : Aˣ).1).symm
  onPoints_smul {A} _ _ g x := Prod.ext rfl (funext fun i ↦ by
    let v : Fin n → A := x.1.2
    let u : Aˣ := x.2
    let g : S.Group A := g
    let c (i : Fin (n + 1)) : A := (χ i).value A g
    change (Fin.snoc (fun i ↦ c (Fin.castSucc i) * v i) (c (Fin.last n) * u) : Fin (n + 1) → A) i =
      c i * (Fin.snoc v u.1 : Fin (n + 1) → A) i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp)

theorem injective_onPoints_unitPart (A : Type) [CommRing A] [Algebra k A] :
    Function.Injective ((unitPart χ).onPoints (A := A)) := by
  intro x y h
  have h₂ : (Fin.snoc (x.1.2 : Fin n → A) (x.2 : Aˣ).1 : Fin (n + 1) → A) =
    Fin.snoc (y.1.2 : Fin n → A) (y.2 : Aˣ).1 := congr($h.2)
  obtain ⟨h₃, h₄⟩ := Fin.snoc_injective2 h₂
  exact Prod.ext (Prod.ext congr($h.1) h₃) (Units.ext h₄)

variable {χ} in
/-- The points of the part where the last coordinate is invertible. -/
theorem mem_range_unitPart_iff {A : Type} [CommRing A] [Algebra k A] {x : (lineSum χ).Points A} :
    x ∈ Set.range (unitPart χ).onPoints ↔ IsUnit ((x.2 : Fin (n + 1) → A) (Fin.last n)) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x.2 : Aˣ), (Fin.snoc_last (α := fun _ ↦ A) _ (x.1.2 : Fin n → A)).symm⟩
  · exact ⟨((x.1, (x.2 : Fin (n + 1) → A) ∘ Fin.castSucc), h.unit),
      Prod.ext rfl (Fin.snoc_init_self (x.2 : Fin (n + 1) → A))⟩

theorem isSmooth_unitPart : (unitPart χ).IsSmooth :=
  Map.IsSmooth.of_injective (fun _ _ _ ↦ Function.bijective_id) (injective_onPoints_unitPart χ)
    fun hI _ h ↦ mem_range_unitPart_iff.2
      ((IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1 (mem_range_unitPart_iff.1 h))

/-- The part where the last coordinate is invertible maps to the sum of the other line bundles as
the line bundle of the last character without the zero section. -/
theorem restrict_comp_unitPart :
    (restrict χ Fin.castSucc).comp (unitPart χ) = (lastCharacter χ).projection := by
  have h : @((restrict χ Fin.castSucc).comp (unitPart χ)).onPoints =
      @(lastCharacter χ).projection.onPoints :=
    funext fun A ↦ funext fun _ ↦ funext fun _ ↦ funext fun x ↦
      Prod.ext rfl (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ A) _ (x.1.2 : Fin n → A) i)
  exact (Map.mk.injEq ..).mpr ⟨rfl, h⟩

end Last

end lineSum

end WebsterWilliamson.QuotientStack
