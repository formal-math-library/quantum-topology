/-
State spaces and state sums do not see how the set of positive orderings is written.
-/
import Canon.TuraevViro.Extended.RelativeComplex

/-!
# Copies of closed surfaces and relative complexes

A closure by discs of a triangulated surface, read with an equal set of positive orderings, has
the same state space, operator of the cylinder and colour maps, and a relative complex between
such copies has the same state sum.

## Main definitions

* `ShortProofs.TuraevViroExtended.copyClosure`, `copyEquiv`: the copy and the identification of
  the state spaces.
* `ShortProofs.TuraevViroExtended.copyRelative`: the relative complex between copies.

## Main results

* `ShortProofs.TuraevViroExtended.copyEquiv_projector`, `copyEquiv_colourMap`: the
  identification commutes with the operator of the cylinder and with the maps of colours.
* `ShortProofs.TuraevViroExtended.map_copyRelative`: the state sum of the copy.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat TuraevViro

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P P₁ : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' P₁' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q Q₁ : Set (Fin 4 → Fin m)}

/-- A closure by discs, read with an equal set of positive orderings. -/
def copyClosure (h : P = P₁) (S : DiscClosure K P v) : DiscClosure K P₁ v :=
  h ▸ S

/-- A relative complex, read with equal sets of positive orderings of its two ends and of
itself. -/
def copyRelative (hP : P = P₁) (hP' : P' = P₁') (hQ : Q = Q₁) {S : DiscClosure K P v}
    {S' : DiscClosure K' P' v'} (W : RelativeComplex S S' L Q) :
    RelativeComplex (copyClosure hP S) (copyClosure hP' S') L Q₁ := by
  subst hP hP' hQ
  exact W

/-- The copy has the vertices of the source in the same places. -/
theorem source_copyRelative (hP : P = P₁) (hP' : P' = P₁') (hQ : Q = Q₁) {S : DiscClosure K P v}
    {S' : DiscClosure K' P' v'} (W : RelativeComplex S S' L Q) :
    (copyRelative hP hP' hQ W).source = W.source := by
  subst hP hP' hQ
  rfl

/-- The copy has the vertices of the target in the same places. -/
theorem target_copyRelative (hP : P = P₁) (hP' : P' = P₁') (hQ : Q = Q₁) {S : DiscClosure K P v}
    {S' : DiscClosure K' P' v'} (W : RelativeComplex S S' L Q) :
    (copyRelative hP hP' hQ W).target = W.target := by
  subst hP hP' hQ
  rfl

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The state space of a closure by discs is that of its copy. -/
def copyEquiv (h : P = P₁) (S : DiscClosure K P v) (Y : ι → Center C) :
    S.space k Y ≃ₗ[k] (copyClosure h S).space k Y := by
  subst h
  exact LinearEquiv.refl k _

/-- The identification with the copy commutes with the operator of the cylinder. -/
theorem copyEquiv_projector (h : P = P₁) (S : DiscClosure K P v) (Y : ι → Center C)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (x : S.space k Y) :
    copyEquiv k h S Y (S.projector k Y r x) =
      (copyClosure h S).projector k Y r (copyEquiv k h S Y x) := by
  subst h
  rfl

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- The identification with the copy commutes with the maps of colours. -/
theorem copyEquiv_colourMap (h : P = P₁) (S : DiscClosure K P v) {Y Y' : ι → Center C}
    (g : ∀ j, Y j ⟶ Y' j) (x : S.space k Y) :
    copyEquiv k h S Y' (S.colourMap k g x) =
      (copyClosure h S).colourMap k g (copyEquiv k h S Y x) := by
  subst h
  rfl

/-- The state sum of the copy is that of the relative complex. -/
theorem map_copyRelative (hP : P = P₁) (hP' : P' = P₁') (hQ : Q = Q₁) {S : DiscClosure K P v}
    {S' : DiscClosure K' P' v'} (W : RelativeComplex S S' L Q) (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (x : S.space k Y) :
    (copyRelative hP hP' hQ W).map k Y r D (copyEquiv k hP S Y x) =
      copyEquiv k hP' S' Y (W.map k Y r D x) := by
  subst hP hP' hQ
  rfl

end ShortProofs.TuraevViroExtended
