/-
The state sums of an extended Turaev–Viro theory are natural in the colours.
-/
import Canon.TuraevViro.ExtendedTheory

/-!
# Naturality of the state sums in the colours

For a homomorphism which is the extended theory, morphisms of colours commute with the maps that
the triangulated cobordisms give on the images of the cylinder operators.

## Main results

* `ShortProofs.TuraevViroRoots.value_colourMap`: the state sum commutes with the maps of colours.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat

universe w v u

namespace ShortProofs.TuraevViroRoots

open TuraevViro

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}

/-- **The state sum of the theory is natural in the colours.**  On the image of the cylinder
operator the map of a triangulated cobordism commutes with morphisms of the centre at the discs. -/
theorem value_colourMap (h : IsExtendedTheory Z C r D) {n : ℕ}
    {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n} (η : f ⟶ f')
    {W : TwoBordism f f'} (hW : TwoBordism.Class.mk W = η)
    {T : SurfaceTriangulation false f (markedPoint n)}
    {T' : SurfaceTriangulation false f' (markedPoint n)} {m : ℕ}
    {L : AbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
    (K : RelativeTriangulation W T T' L Q) {Y Y' : Fin n → DrinfeldCenter C} (g : ∀ j, Y j ⟶ Y' j)
    {x : T.closure.space k fun j => (Y j : Center C)}
    (hx : x ∈ LinearMap.range
      (T.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩)) :
    K.value k (fun j => (Y' j : Center C)) r D (T.closure.colourMap k (fun j => g j) x) =
      T'.closure.colourMap k (fun j => g j) (K.value k (fun j => (Y j : Center C)) r D x) := by
  obtain ⟨-, e, ha, hl, Φ, hnat, hΦ⟩ := h
  obtain ⟨y, hy⟩ := (Φ n f T Y).surjective ⟨x, hx⟩
  obtain rfl : (Φ n f T Y y).1 = x := congrArg Subtype.val hy
  rw [← hnat n f T Y Y' g y, hΦ n f f' η W hW T T' m L Q K Y' _,
    hΦ n f f' η W hW T T' m L Q K Y y, ← hnat n f' T' Y Y' g, Category.assoc]

end ShortProofs.TuraevViroRoots
