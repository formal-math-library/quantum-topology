/-
Trifunctors from a 3-fold Segal space to an ordered monoid.
-/
import Canon.Lemmas.StatementNotions.Tricategory.SimplicialCocycle
import Canon.Lemmas.StatementNotions.Trifunctor.NerveValues

/-!
# Trifunctors from a 3-fold Segal space to an ordered monoid

In the tricategory of a preordered monoid `M` the 1-morphisms are the elements of `M`. A function to
`M` on the 1-morphisms of a 3-fold Segal space gives a trifunctor to this tricategory if it is
monotone along 2-morphisms and takes composites to products, up to inequalities in both directions.

## Main definitions

* `StatementNotions.ArrowValues.IsMultiplicative`: the conditions on the function.
* `StatementNotions.ArrowValues.trifunctor`: the trifunctor of a function.
-/

noncomputable section

open CategoryTheory Bicategory Opposite HigherCat CobordismLurie

namespace StatementNotions.ArrowValues

open Cocycle Ordered NerveValues Trifunctor

variable {V : NUpleSimplicialSpace.{0} 3} (hV : IsNFoldSegal V)

/-- The 1-morphisms of `V` from the object `v 0` to the object `v 1`. -/
abbrev Arrow (v : Fin 2 → V.Obj) := (homotopyTricategory hV).obj (op ⟨1, v⟩)

variable {hV} {s : LabelledSimplex V.Obj} (τ : (homotopyTricategory hV).obj (op s))

/-- The 1-morphism of a string from one of its vertices to a later one. -/
def arrow {i j : Fin (s.len + 1)} (ij : i ≤ j) : Arrow hV (s.vert ∘ two ij) :=
  (restrict _ s (two ij)).obj τ

variable {M : Type} (φ : ∀ v, Arrow hV v → M)

/-- The 1-morphisms of a part of a string are 1-morphisms of the string. -/
theorem apply_arrow_restrict {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j : Fin (m + 1)}
    (ij : i ≤ j) : φ _ (arrow (s := ⟨m, s.vert ∘ θ⟩) ((restrict _ s θ).obj τ) ij) =
      φ _ (arrow τ (θ.monotone ij)) := by
  have h : θ.comp (two ij) = two (θ.monotone ij) :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  have h' := restrict_comp_restrict (homotopyTricategory hV) s θ (two ij)
  exact (congrArg (fun F : (homotopyTricategory hV).obj (op s) ⥤ᵖ Arrow hV (s.vert ∘ θ ∘ two ij) =>
    φ _ (F.obj τ)) h').trans (congrArg (fun ψ => φ _ ((restrict _ s ψ).obj τ)) h)

/-- The 1-morphism of a string with one 1-morphism. -/
theorem apply_arrow_self {v : Fin 2 → V.Obj} (f : Arrow hV v) :
    φ _ (arrow f (Fin.zero_le (1 : Fin 2))) = φ v f := by
  have h : two (Fin.zero_le (1 : Fin 2)) = OrderHom.id :=
    OrderHom.ext _ _ (funext fun t => by fin_cases t <;> rfl)
  exact (congrArg (fun ψ => φ _ ((restrict _ _ ψ).obj f)) h).trans
    (congrArg (fun F : Arrow hV v ⥤ᵖ Arrow hV v => φ v (F.obj f))
      ((homotopyTricategory hV).map_id (op ⟨1, v⟩)))

variable [Monoid M] [Preorder M]

/-- A function on 1-morphisms that is monotone along 2-morphisms and takes composites to products
and identities to the unit, up to inequalities in both directions. -/
structure IsMultiplicative : Prop where
  mono (v : Fin 2 → V.Obj) {f g : Arrow hV v} : (f ⟶ g) → φ v f ≤ φ v g
  map_comp (v : Fin 3 → V.Obj) (τ : (homotopyTricategory hV).obj (op ⟨2, v⟩)) :
    AntisymmRel (· ≤ ·) (φ _ (arrow τ (Fin.zero_le (1 : Fin 3))) *
      φ _ (arrow τ (show (1 : Fin 3) ≤ 2 by decide))) (φ _ (arrow τ (Fin.zero_le (2 : Fin 3))))
  map_id (v : Fin 1 → V.Obj) (τ : (homotopyTricategory hV).obj (op ⟨0, v⟩)) :
    AntisymmRel (· ≤ ·) 1 (φ _ (arrow τ (le_refl (0 : Fin 1))))

/-- If all elements bound each other, there are no conditions. -/
theorem IsMultiplicative.of_forall_le (h : ∀ x y : M, x ≤ y) : IsMultiplicative φ :=
  ⟨fun _ _ _ _ => h _ _, fun _ _ => ⟨h _ _, h _ _⟩, fun _ _ => ⟨h _ _, h _ _⟩⟩

variable {φ} [MulLeftMono M] [MulRightMono M]

/-- The trifunctor of a function. -/
def trifunctor (hφ : IsMultiplicative φ) :
    Trifunctor (homotopyTricategory hV) (Ordered.dicategory M).tricategory :=
  .ofThinEquivalent (isSegal_homotopyTricategory hV) (fun _ => (⟨⟨⟩⟩ : Discrete PUnit))
    (fun _ _ _ ij τ => ofElement _ _ (φ _ (arrow τ ij)))
    (fun s _ _ ij _ _ g => homOfLE (hφ.mono _ ((restrict _ s (two ij)).map g)))
    (fun _ _ θ _ _ ij τ => congrArg (ofElement _ _) (apply_arrow_restrict τ φ θ ij))
    (fun s _ _ _ ij jk τ => equivalent_of_rel <| by
      have h := hφ.map_comp _ ((restrict _ s (three ij jk)).obj τ)
      have e {i j : Fin 3} (ij' : i ≤ j) := apply_arrow_restrict τ φ (three ij jk) ij'
      rwa [e, e, e] at h)
    fun s i τ => equivalent_of_rel <| by
      have h := hφ.map_id _ ((restrict _ s (one i)).obj τ)
      rwa [apply_arrow_restrict τ φ (one i)] at h

end StatementNotions.ArrowValues
