import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormPairing

/-!
# Covectors on pullbacks and their values at vectors

Let symmetric monoidal categories with pullback functors be given.  A covector is a map from a
pullback of an object to the unit.  Covectors restrict along maps, like vectors, which are maps from
the unit.  Values of covectors at vectors are scalars, compatible with restriction.

## Main definitions and results

* `MainEquivalence.restrictCovector`: restrictions of covectors.
* `MainEquivalence.restrictVector_comp_restrictCovector`: values of restrictions.
* `MainEquivalence.pullScalar_restrict`: values of a covector that comes from another one.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {T T' Z B : 𝒮} {O : 𝒜 B}

/-- The restriction of a map from a pullback to the unit. -/
def restrictCovector {h : T ⟶ Z} {m : Z ⟶ B} {m₁ : T ⟶ B} (w : h ≫ m = m₁)
    (d : (F.map m).obj O ⟶ 𝟙_ (𝒜 Z)) : (F.map m₁).obj O ⟶ 𝟙_ (𝒜 T) :=
  (F.comp w).inv.app O ≫ (F.map h).map d ≫ η (F.map h)

/-- Restrictions compose. -/
theorem restrictCovector_restrictCovector {h : T ⟶ Z} {m : Z ⟶ B} {m₁ : T ⟶ B} (w : h ≫ m = m₁)
    {q : T' ⟶ T} {m₂ : T' ⟶ B} (e : q ≫ m₁ = m₂) {h' : T' ⟶ Z} (hq : q ≫ h = h')
    (w₂ : h' ≫ m = m₂) (d : (F.map m).obj O ⟶ 𝟙_ (𝒜 Z)) :
    restrictCovector F e (restrictCovector F w d) = restrictCovector F w₂ d := by
  have h₁ := F.comp_assoc hq w e w₂ O
  have h₂ := app_map_form (F.comp hq).hom d
  have h₃ : η (F.map h ⋙ F.map q) = (F.map q).map (η (F.map h)) ≫ η (F.map q) := rfl
  have h₄ : (F.comp e).inv.app O ≫ (F.map q).map ((F.comp w).inv.app O) =
      (F.comp w₂).inv.app O ≫ (F.comp hq).inv.app ((F.map m).obj O) := by
    rw [← cancel_epi ((F.map q).map ((F.comp w).hom.app O) ≫ (F.comp e).hom.app O)]
    conv_rhs => rw [h₁]
    simp [← Functor.map_comp]
  rw [restrictCovector, restrictCovector, restrictCovector, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h₄, ← h₃]
  refine congrArg ((F.comp w₂).inv.app O ≫ ·) ?_
  rw [← cancel_epi ((F.comp hq).hom.app ((F.map m).obj O)), h₂, Iso.hom_inv_id_app_assoc]
  rfl

/-- The value of a restricted covector at a restricted vector. -/
theorem restrictVector_comp_restrictCovector {m₁ : T ⟶ B} {q : T' ⟶ T} {m₂ : T' ⟶ B}
    (e : q ≫ m₁ = m₂) (u : 𝟙_ (𝒜 T) ⟶ (F.map m₁).obj O) (d : (F.map m₁).obj O ⟶ 𝟙_ (𝒜 T)) :
    restrictVector F e u ≫ restrictCovector F e d = pullScalar F q (u ≫ d) := by
  rw [restrictVector, restrictCovector, pullScalar]
  simp

/-- The value of a restricted covector at a restricted vector, from an arrow between pullbacks. -/
theorem restrictVector_comp_restrictCovector_of_eq {S Y : 𝒮} {p : T ⟶ S} {s : S ⟶ B} {y : T ⟶ Y}
    {π : Y ⟶ B} {l : T ⟶ B} (h₁ : p ≫ s = l) (h₂ : y ≫ π = l) {b : 𝟙_ (𝒜 S) ⟶ (F.map s).obj O}
    {δ : (F.map π).obj O ⟶ 𝟙_ (𝒜 Y)}
    {x : (F.map p).obj ((F.map s).obj O) ⟶ (F.map y).obj ((F.map π).obj O)}
    (hx : (F.comp h₁).hom.app O ≫ (F.comp h₂).inv.app O = x) {g : End (𝟙_ (𝒜 T))}
    (hg : (F.map p).map b ≫ x ≫ (F.map y).map δ = η (F.map p) ≫ g ≫ ε (F.map y)) :
    restrictVector F h₁ b ≫ restrictCovector F h₂ δ = g := by
  rw [restrictVector, restrictCovector, Category.assoc, Category.assoc, reassoc_of% hx,
    reassoc_of% hg]
  simp

/-- Equations between restrictions of covectors, from arrows between pullbacks. -/
theorem map_comp_restrictCovector_of_eq {L Y M : 𝒮} {p : B ⟶ L} {π : Y ⟶ L} {g : M ⟶ B} {p' : M ⟶ Y}
    {m : M ⟶ L} (w₁ : g ≫ p = m) (w₂ : p' ≫ π = m) {r : Z ⟶ B} {c : M ⟶ Z} (hc : c ≫ r = g)
    {N : 𝒜 L} {f : O ⟶ (F.map p).obj N} {ε₀ : (F.map r).obj O ⟶ 𝟙_ (𝒜 Z)}
    {δ : (F.map π).obj N ⟶ 𝟙_ (𝒜 Y)}
    {x : (F.map g).obj ((F.map p).obj N) ⟶ (F.map p').obj ((F.map π).obj N)}
    (hx : (F.comp w₁).hom.app N ≫ (F.comp w₂).inv.app N = x)
    {x' : (F.map g).obj O ⟶ (F.map c).obj ((F.map r).obj O)} (hx' : (F.comp hc).inv.app O = x')
    (H : (F.map g).map f ≫ (x ≫ (F.map p').map δ) ≫ η (F.map p') =
      (x' ≫ (F.map c).map ε₀) ≫ η (F.map c)) :
    (F.map g).map f ≫ (F.comp w₁).hom.app N ≫ restrictCovector F w₂ δ =
      restrictCovector F hc ε₀ := by
  rw [restrictCovector, restrictCovector, reassoc_of% hx, hx']
  simpa only [Category.assoc] using H

section Change

variable {P : 𝒮} {p : B ⟶ P} {N : 𝒜 P} (f : O ⟶ (F.map p).obj N) {m : T ⟶ B} {q : T' ⟶ T}
  {m' : T' ⟶ B} (e : q ≫ m = m') {l : T ⟶ P} {l' : T' ⟶ P} (w : m ≫ p = l) (w' : m' ≫ p = l')
  (e' : q ≫ l = l')

/-- Restrictions of vectors are compatible with maps to pullbacks. -/
theorem restrictVector_comp_map (u : 𝟙_ (𝒜 T) ⟶ (F.map m).obj O) :
    restrictVector F e u ≫ (F.map m').map f ≫ (F.comp w').hom.app N =
      restrictVector F e' (u ≫ (F.map m).map f ≫ (F.comp w).hom.app N) := by
  have h₁ := F.comp_assoc e w e' w' N
  have h₂ := (F.comp e).hom.naturality f
  dsimp only [Functor.comp_map] at h₂
  simp only [restrictVector, Functor.map_comp, Category.assoc]
  rw [h₁, reassoc_of% h₂]

/-- Restrictions of covectors are compatible with maps to pullbacks. -/
theorem restrictCovector_map_comp (d : (F.map l).obj N ⟶ 𝟙_ (𝒜 T)) :
    restrictCovector F e ((F.map m).map f ≫ (F.comp w).hom.app N ≫ d) =
      (F.map m').map f ≫ (F.comp w').hom.app N ≫ restrictCovector F e' d := by
  have h₁ := F.comp_assoc e w e' w' N
  have h₂ := (F.comp e).hom.naturality f
  dsimp only [Functor.comp_map] at h₂
  rw [← cancel_epi ((F.comp e).hom.app O)]
  simp only [restrictCovector, Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← reassoc_of% h₂, ← reassoc_of% h₁, Iso.hom_inv_id_app_assoc]

end Change

/-- Lifts of vectors after a change of the base are lifts of vectors. -/
theorem comp_map_comp_of_baseChange {L S M : 𝒮} {p : B ⟶ L} {N : 𝒜 L} {f : O ⟶ (F.map p).obj N}
    {g : M ⟶ B} {r : M ⟶ S} {s : S ⟶ L} {m : M ⟶ L} (w₁ : g ≫ p = m) (w₂ : r ≫ s = m)
    {q : S ⟶ M} {σ : S ⟶ B} (hq : q ≫ g = σ) (hσ : σ ≫ p = s) (w₃ : q ≫ m = s)
    {a : 𝟙_ (𝒜 S) ⟶ (F.map q).obj ((F.map g).obj O)} {b : 𝟙_ (𝒜 S) ⟶ (F.map s).obj N}
    (h : a ≫ (F.map q).map ((F.map g).map f ≫ (F.comp w₁).hom.app N ≫ (F.comp w₂).inv.app N) =
      b ≫ (F.comp w₃).inv.app N ≫ (F.map q).map ((F.comp w₂).inv.app N)) :
    (a ≫ (F.comp hq).hom.app O) ≫ (F.map σ).map f ≫ (F.comp hσ).hom.app N = b := by
  have h₁ := F.comp_assoc hq w₁ w₃ hσ N
  have h₂ := (F.comp hq).hom.naturality f
  dsimp only [Functor.comp_map] at h₂
  rw [Category.assoc, ← reassoc_of% h₂, ← h₁, ← cancel_mono ((F.comp w₃).inv.app N),
    ← cancel_mono ((F.map q).map ((F.comp w₂).inv.app N))]
  simpa using h

/-- **Scalars on a restriction**: let `ε₀` be a covector on `Z` that is, on `M`, the composite of
the map `η₀` with a covector `δ` on `Y`.  Then the value of `δ` at the image of a vector `a` under
`η₀` is the pullback of the value of `ε₀` at `a`. -/
theorem pullScalar_restrict {L Y M : 𝒮} {p : B ⟶ L} {π : Y ⟶ L} {π' : M ⟶ B} {pY : M ⟶ Y}
    {m₀ : M ⟶ L} (w₁ : π' ≫ p = m₀) (w₂ : pY ≫ π = m₀) {r : Z ⟶ B} {c : M ⟶ Z} (hc : c ≫ r = π')
    {N : 𝒜 L} {η₀ : O ⟶ (F.map p).obj N} {ε₀ : (F.map r).obj O ⟶ 𝟙_ (𝒜 Z)}
    {δ : (F.map π).obj N ⟶ 𝟙_ (𝒜 Y)}
    (H : (F.map π').map η₀ ≫ (F.comp w₁).hom.app N ≫ restrictCovector F w₂ δ =
      restrictCovector F hc ε₀)
    {S E : 𝒮} {s : S ⟶ L} {σ : S ⟶ B} (hσ : σ ≫ p = s) {e : E ⟶ S} {κ : E ⟶ Z} {t : E ⟶ B}
    (h₁ : e ≫ σ = t) (h₂ : κ ≫ r = t) {v : T ⟶ E} {y : T ⟶ Y} {τ : T ⟶ M} (hτ : τ ≫ pY = y)
    (hv : v ≫ κ = τ ≫ c) {p' : T ⟶ S} (hp : v ≫ e = p') {l : T ⟶ L} (hl : p' ≫ s = l)
    (hl' : y ≫ π = l) (a : 𝟙_ (𝒜 S) ⟶ (F.map σ).obj O) :
    pullScalar F v (restrictVector F h₁ a ≫ restrictCovector F h₂ ε₀) =
      restrictVector F hl (a ≫ (F.map σ).map η₀ ≫ (F.comp hσ).hom.app N) ≫
        restrictCovector F hl' δ := by
  have h₃ : τ ≫ π' = v ≫ t := by rw [← h₂, ← hc, ← Category.assoc, ← hv, Category.assoc]
  have h₄ : p' ≫ σ = v ≫ t := by rw [← h₁, ← hp, Category.assoc]
  have h₅ : (v ≫ t) ≫ p = l := by rw [← h₄, Category.assoc, hσ, hl]
  have h₆ : τ ≫ m₀ = l := by rw [← w₂, ← Category.assoc, hτ, hl']
  rw [← restrictVector_comp_restrictCovector F rfl, restrictVector_restrictVector F hp h₁ rfl h₄,
    restrictCovector_restrictCovector F h₂ rfl hv (by rw [Category.assoc, hc, h₃]),
    ← restrictCovector_restrictCovector F hc h₃ rfl, ← H,
    restrictCovector_map_comp F η₀ h₃ w₁ h₅ h₆,
    restrictCovector_restrictCovector F w₂ h₆ hτ hl', ← restrictVector_comp_map F η₀ h₄ hσ h₅ hl]
  simp only [Category.assoc]

end MainEquivalence
