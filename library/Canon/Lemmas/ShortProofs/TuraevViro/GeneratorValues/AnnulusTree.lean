/-
The states of a triangulated annulus as morphisms of the centre.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GluedAnnulus
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RangeTreeEquiv

/-!
# The space of an annulus

With the tree of the loop at one disc and one branch to the other, the space of a triangulated
sphere with two discs is that of the morphisms of the centre from the unit to the product of their
colours.  Where one colour is the dual of the other, simple one, its nonzero states have nonzero
multiples of the coevaluation as values, as pants glued to an annulus along a leg ask.

## Main definitions

* `annulusLegsIso`: isomorphisms at the two leaves of the tree of the annulus.

## Main results

* `IsBandIn.exists_annulusEquiv`: **the space of the annulus.**
* `IsBandIn.exists_annulusValue`: **its nonzero states are multiples of the coevaluation.**
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open _root_.TuraevViro _root_.TuraevViro.Excision Set

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- Isomorphisms at the two leaves of the tree of the annulus, the factors of the ends of its
branch left out. -/
def annulusLegsIso {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' B B' : C}
    (a : A ≅ A') (b : B ≅ B') : A ⊗ ((B ⊗ 𝟙_ C) ⊗ 𝟙_ C) ≅ A' ⊗ B' :=
  a ⊗ᵢ (ρ_ (B ⊗ 𝟙_ C) ≪≫ ρ_ B ≪≫ b)

/-- Isomorphisms after those at the leaves of the tree of the annulus. -/
theorem annulusLegsIso_trans {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A A' A'' B B' B'' : C} (a : A ≅ A') (b : B ≅ B') (a' : A' ≅ A'') (b' : B' ≅ B'') :
    (annulusLegsIso (a ≪≫ a') (b ≪≫ b')).hom =
      (annulusLegsIso a b).hom ≫ (a'.hom ⊗ₘ b'.hom) := by
  simp [annulusLegsIso]

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} {U : DiscClosure K P v} {Y : ι → Center C}
  {Rm κ : Type} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm}
  {sgn : Rm → Bool} {l : List Rm} {σ p : Rm → Rm} {d : Rm → κ}
  {Γ : Set K.OrdEdge} {j : Rm → K.Dart} {disc : κ → K.OrdTriangle ⊕ ι}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
  (h : IsBandIn S U.toMap U.orientation U.base (U.colours Y) Γ j disc)
  (hs : h.cutRim.IsCutSphere k C U.orientation U.base)
  (hf : IsFullSpine U.toMap {f | U.colours Y f = none} Γ)
  (hconn : ∀ d d', U.toMap.component d = U.toMap.component d')
  (hχ : ∀ d, U.toMap.componentEulerChar (U.toMap.component d) = 2)
  (hjoin : ∀ v w, OnSpine U.toMap Γ v → OnSpine U.toMap Γ w → Relation.ReflTransGen
    (fun a b => ∃ d, U.toMap.edge d ∈ Γ ∧ U.toMap.vert d = a ∧
      U.toMap.vert (U.toMap.flip d) = b) v w)
  (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
  (hv : U.toMap.vert (j b₀) ≠ U.toMap.vert (U.toMap.flip (j b₀)))
  (hpair : ∀ b, pair b ≠ b → U.toMap.flip (j b) = j (pair b))
  (hpair' : ∀ b, pair b = b → U.colours Y (U.toMap.face (U.toMap.flip (j b))) ≠ none)
  (hw : w ≠ 0) (hsgn : ∀ b, pair b ≠ b → sgn (pair b) = !sgn b)
  (hS : IsTreePathShape { S with sign := sgn } pair l b₀
    (.leaf (.spike (.leaf .nil) .nil)) σ p d)

include hdim hf hconn hχ hjoin hroot hv hpair hpair' hw hsgn hS

open Classical in
/-- **The space of the annulus**: the morphisms of the centre into the product of the two
colours, by the tree values followed by the identifications of the colours of the leaves. -/
theorem IsBandIn.exists_annulusEquiv :
    let T : TreeShape := .leaf (.spike (.leaf .nil) .nil)
    let B : DrinfeldCenter C := T.block σ
      (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) b₀
    let Z : Rm → DrinfeldCenter C := fun b => S.colour (d b)
    ∃ e : LinearMap.range (U.projector k Y r) ≃ₗ[k]
        (𝟙_ (DrinfeldCenter C) ⟶ Z b₀ ⊗ Z (σ (σ b₀))),
      ∀ x, ∃ f : 𝟙_ (DrinfeldCenter C) ⟶ B,
        IsBandTreeValue k r w S pair b₀ sgn l T
          (fun g θ => h.bandFunctional hs g θ r.1 w x.1) B
          ((DrinfeldCenter.forget C).map f) ∧
        e x = f ≫ (annulusLegsIso (leafColourIso (Z b₀)) (leafColourIso (Z (σ (σ b₀))))).hom := by
  intro T B Z
  obtain ⟨e, he⟩ := h.exists_rangeTreeEquiv r w hdim hs hf hconn hχ hjoin hroot hv hpair hpair' hw
    hsgn hS (B := B) rfl
  let q : B ≅ Z b₀ ⊗ Z (σ (σ b₀)) :=
    annulusLegsIso (leafColourIso (Z b₀)) (leafColourIso (Z (σ (σ b₀))))
  exact ⟨e.trans (Linear.homCongr k (Iso.refl (𝟙_ (DrinfeldCenter C))) q),
    fun x => ⟨e x, he x, congrArg (· ≫ q.hom) (Category.id_comp (e x))⟩⟩

open Classical in
/-- **Nonzero states of the annulus are nonzero multiples of the coevaluation**, where the first
colour is `x₀` and the second its dual, which has only scalars as endomorphisms. -/
theorem IsBandIn.exists_annulusValue (x₀ : DrinfeldCenter C)
    (a : (S.colour (d b₀) : DrinfeldCenter C) ≅ x₀)
    (q : (S.colour (d (σ (σ b₀))) : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C))
    (hx : ∀ g : (x₀ᘁ : DrinfeldCenter C) ⟶ (x₀ᘁ : DrinfeldCenter C), ∃ c : k, g = c • 𝟙 _)
    (x : LinearMap.range (U.projector k Y r)) (hx₀ : x ≠ 0) :
    let T : TreeShape := .leaf (.spike (.leaf .nil) .nil)
    let B : DrinfeldCenter C := T.block σ
      (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) b₀
    let Z : Rm → DrinfeldCenter C := fun b => S.colour (d b)
    ∃ (f : 𝟙_ (DrinfeldCenter C) ⟶ B) (c₀ : k),
      IsBandTreeValue k r w S pair b₀ sgn l T
        (fun g θ => h.bandFunctional hs g θ r.1 w x.1) B ((DrinfeldCenter.forget C).map f) ∧
      c₀ ≠ 0 ∧
      f ≫ (annulusLegsIso ((leafColourIso (Z b₀)).trans a)
          ((leafColourIso (Z (σ (σ b₀)))).trans q)).hom =
        c₀ • η_ x₀ (x₀ᘁ : DrinfeldCenter C) := by
  intro T B Z
  obtain ⟨e, he⟩ := h.exists_annulusEquiv r w hdim hs hf hconn hχ hjoin hroot hv hpair hpair' hw
    hsgn hS
  obtain ⟨f, hf', hfe⟩ := he x
  obtain ⟨c₀, hc, hc'⟩ := exists_eq_smul_coevaluation (k := k) hx (e x ≫ (a.hom ⊗ₘ q.hom))
  refine ⟨f, c₀, hf', hc' fun h0 => hx₀ (e.injective ?_), ?_⟩
  · rw [map_zero]
    exact (cancel_mono (a ⊗ᵢ q).hom).1 (h0.trans Limits.zero_comp.symm)
  · exact ((congrArg (f ≫ ·) (annulusLegsIso_trans _ _ a q)).trans
      ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (a.hom ⊗ₘ q.hom)) hfe.symm))).trans hc

end ShortProofs.TuraevViroExtended

end
