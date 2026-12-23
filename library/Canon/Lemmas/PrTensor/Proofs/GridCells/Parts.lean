import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.AlgebraPaths
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Chains

/-!
# Parts of products of ordinals

Two maps to a product of ordinals either have disjoint images, or they meet in a common part.  The
same holds for the grids that they include.

## Main definitions and results

* `PrTensor.AreDisjoint`, `PrTensor.IsOverlap`: disjoint maps and the common part of two maps.
* `PrTensor.AreDisjoint.shapeMap_ne`, `PrTensor.IsOverlap.exists_shapeMap_eq`: the grids.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite
open PrTensor.AlgebraPoints (shapeMap)

namespace PrTensor

variable {n : ℕ} {I I₁ I₂ J : Fin n → SimplexCategory}

/-- The inclusion along a composite. -/
theorem shapeMap_comp (f : I₂ ⟶ I₁) (g : I₁ ⟶ I) :
    shapeMap.{u} f ≫ shapeMap g = shapeMap (f ≫ g) :=
  ((NDelta.overFunctor n).map_comp f g).symm

/-- The image of a grid. -/
theorem shapeMap_gridVertex (f : I₁ ⟶ I) {q : Fin n → ℕ}
    (x : ∀ i, Fin (q i + 1) →o Fin ((I₁ i).len + 1)) :
    (shapeMap.{u} f).app _ (gridVertex x) =
      gridVertex fun i => (f i).toOrderHom.comp (x i) :=
  rfl

/-- Two maps to a family of ordinals have *disjoint images*. -/
def AreDisjoint (f : I₁ ⟶ I) (f' : I₂ ⟶ I) : Prop :=
  ∃ i, ∀ a a', (f i).toOrderHom a ≠ (f' i).toOrderHom a'

/-- Two maps `r` and `r'` include the *common part* of two maps to a family of ordinals. -/
structure IsOverlap (f : I₁ ⟶ I) (f' : I₂ ⟶ I) (r : J ⟶ I₁) (r' : J ⟶ I₂) : Prop where
  comp_eq : r ≫ f = r' ≫ f'
  exists_eq (i : Fin n) {a a'} : (f i).toOrderHom a = (f' i).toOrderHom a' →
    ∃ c, (r i).toOrderHom c = a ∧ (r' i).toOrderHom c = a'
  le_of_le (i : Fin n) {c d} : (r i).toOrderHom c ≤ (r i).toOrderHom d → c ≤ d

variable {f : I₁ ⟶ I} {f' : I₂ ⟶ I}

/-- Two grids with the same image have chains with the same images. -/
theorem exists_gridVertex_of_eq {s : (NDelta.over.{u} I₁) _⦋0⦌} {s' : (NDelta.over.{u} I₂) _⦋0⦌}
    (h : (shapeMap f).app _ s = (shapeMap f').app _ s') :
    ∃ (q : Fin n → ℕ) (x : ∀ i, Fin (q i + 1) →o Fin ((I₁ i).len + 1))
      (x' : ∀ i, Fin (q i + 1) →o Fin ((I₂ i).len + 1)), gridVertex x = s ∧ gridVertex x' = s' ∧
        ∀ i a, (f i).toOrderHom (x i a) = (f' i).toOrderHom (x' i a) := by
  obtain ⟨q, x, rfl⟩ := exists_gridVertex_eq s
  obtain ⟨q', x', rfl⟩ := exists_gridVertex_eq s'
  obtain rfl : q = q' := funext fun i => congrArg (fun t => (gridShape t i).len) h
  have hi (i) : (f i).toOrderHom.comp (x i) = (f' i).toOrderHom.comp (x' i) :=
    eq_of_heq (congr_arg_heq (fun t => gridChain t i) h)
  exact ⟨q, x, x', rfl, rfl, fun i a => congrArg (fun g => g a) (hi i)⟩

/-- Maps with disjoint images include different grids. -/
theorem AreDisjoint.shapeMap_ne (hf : AreDisjoint f f') (s : (NDelta.over.{u} I₁) _⦋0⦌)
    (s' : (NDelta.over.{u} I₂) _⦋0⦌) : (shapeMap f).app _ s ≠ (shapeMap f').app _ s' := by
  intro h
  obtain ⟨q, x, x', -, -, hx⟩ := exists_gridVertex_of_eq h
  obtain ⟨i, hi⟩ := hf
  exact hi _ _ (hx i 0)

/-- The grids in both of two parts are those in the common part. -/
theorem IsOverlap.exists_shapeMap_eq {r : J ⟶ I₁} {r' : J ⟶ I₂} (hr : IsOverlap f f' r r')
    {s : (NDelta.over.{u} I₁) _⦋0⦌} {s' : (NDelta.over.{u} I₂) _⦋0⦌}
    (h : (shapeMap f).app _ s = (shapeMap f').app _ s') :
    ∃ t : (NDelta.over.{u} J) _⦋0⦌, (shapeMap r).app _ t = s ∧
      (shapeMap r').app _ t = s' := by
  obtain ⟨q, x, x', rfl, rfl, hx⟩ := exists_gridVertex_of_eq h
  choose c hc hc' using fun i a => hr.exists_eq i (hx i a)
  let y (i) : Fin (q i + 1) →o Fin ((J i).len + 1) :=
    ⟨c i, fun a b hab => hr.le_of_le i (by rw [hc, hc]; exact (x i).monotone hab)⟩
  have hy : (fun i => (r i).toOrderHom.comp (y i)) = x :=
    funext fun i => OrderHom.ext _ _ (funext (hc i))
  have hy' : (fun i => (r' i).toOrderHom.comp (y i)) = x' :=
    funext fun i => OrderHom.ext _ _ (funext (hc' i))
  exact ⟨gridVertex y, (shapeMap_gridVertex r y).trans (congrArg gridVertex hy),
    (shapeMap_gridVertex r' y).trans (congrArg gridVertex hy')⟩

/-- The parts of a family of ordinals that some maps include are disjoint or meet in a common
part. -/
def AreParts {τ : Type} {I' : τ → Fin n → SimplexCategory} (f : ∀ t, I' t ⟶ I) : Prop :=
  ∀ t t', AreDisjoint (f t) (f t') ∨
    ∃ (J : Fin n → SimplexCategory) (r : J ⟶ I' t) (r' : J ⟶ I' t'), IsOverlap (f t) (f t') r r'

end PrTensor
