/-
The states of a triangulated surface with a band as morphisms of the centre.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.LeafColour
import Canon.TuraevViro.Extended.Projector

/-!
# The space of a surface with a band

The image of the projector of a triangulated sphere with discs is the space of fixed graphs of the
left dual colours.  With a band whose erasures leave a tree sphere this is the space of morphisms
of the centre into the block of the tree, by tree values of the functionals of the band; for the
tree of the pants the block is the product of the colours of the three discs.

## Main definitions

* `pantsLegsIso`: isomorphisms at the three leaves of the tree of the pants.

## Main results

* `IsBandIn.exists_rangeTreeEquiv`: the space through tree values.
* `IsBandIn.exists_pantsEquiv`: **the space of the pants**, the values `Φ`.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open _root_.TuraevViro _root_.TuraevViro.Excision Set

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- Isomorphisms at the three leaves of the tree of the pants, the factors of the ends of its
branches left out. -/
def pantsLegsIso {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' B B' D D' : C}
    (a : A ≅ A') (b : B ≅ B') (d : D ≅ D') :
    A ⊗ ((B ⊗ 𝟙_ C) ⊗ ((D ⊗ 𝟙_ C) ⊗ 𝟙_ C)) ≅ A' ⊗ (B' ⊗ D') :=
  a ⊗ᵢ ((ρ_ B ≪≫ b) ⊗ᵢ (ρ_ (D ⊗ 𝟙_ C) ≪≫ ρ_ D ≪≫ d))

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} {U : DiscClosure K P v} {Y : ι → Center C}
  {Rm κ : Type} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm}
  {sgn : Rm → Bool} {l : List Rm} {T : TreeShape} {σ p : Rm → Rm} {d : Rm → κ}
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

include hdim hf hconn hχ hjoin hroot hv hpair hpair' hw hsgn

open Classical in
/-- **The space of a triangulated sphere with a band**: the morphisms of the centre into the
block of the tree left by the erasures, by tree values of the functionals of the band. -/
theorem IsBandIn.exists_rangeTreeEquiv
    (hS : IsTreePathShape { S with sign := sgn } pair l b₀ T σ p d) {B : DrinfeldCenter C}
    (hB : (T.block σ (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b)))
      b₀ : DrinfeldCenter C) = B) :
    ∃ e : LinearMap.range (U.projector k Y r) ≃ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ B),
      ∀ x, IsBandTreeValue k r w S pair b₀ sgn l T
        (fun g θ => h.bandFunctional hs g θ r.1 w x.1) B
        ((DrinfeldCenter.forget C).map (e x)) := by
  obtain ⟨e, he⟩ := h.exists_bandTreeEquiv r w hdim hs hf hconn hχ hjoin hroot hv hpair hpair' hw
    hsgn (B := B) fun h' => by
      obtain ⟨D₁, V₁, E₁, F₁, _, M₁, o₁, base₁, Z₁, κ₁, L, f₀, hT, hP, hblock⟩ := hS.exists_tree h'
      exact ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, o₁, base₁, Z₁, κ₁, L, f₀, hT, hP, hblock.trans hB⟩
  let e₀ := ((stateNetEquiv k U.toMap U.orientation U.base (U.colours Y) r).submoduleMap _).trans
    (LinearEquiv.ofEq _ _
      (map_range_cylinder_stateNetEquiv k U.toMap U.orientation U.base (U.colours Y) r hdim))
  refine ⟨e₀.trans e, fun x => ?_⟩
  have := he (e₀ x)
  have hx : ∀ g θ, h.bandNet hs g θ r w (e₀ x).1 = h.bandFunctional hs g θ r.1 w x.1 :=
    fun g θ => congrArg (h.bandFunctional hs g θ r.1 w)
      ((stateNetEquiv k U.toMap U.orientation U.base (U.colours Y) r).symm_apply_apply x.1)
  simp only [hx] at this
  exact this

open Classical in
/-- **The space of the pants**: with the tree of the loop at the outer disc and two branches to
the others, the morphisms of the centre into the product of the three colours, by the tree values
followed by the identifications of the colours of the leaves. -/
theorem IsBandIn.exists_pantsEquiv
    (hS : IsTreePathShape { S with sign := sgn } pair l b₀
      (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) σ p d) :
    let T : TreeShape := .leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))
    let B : DrinfeldCenter C := T.block σ
      (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) b₀
    let Z : Rm → DrinfeldCenter C := fun b => S.colour (d b)
    ∃ e : LinearMap.range (U.projector k Y r) ≃ₗ[k]
        (𝟙_ (DrinfeldCenter C) ⟶ Z b₀ ⊗ (Z (σ (σ b₀)) ⊗ Z (σ (σ (σ (σ (σ b₀))))))),
      ∀ x, ∃ f : 𝟙_ (DrinfeldCenter C) ⟶ B,
        IsBandTreeValue k r w S pair b₀ sgn l T
          (fun g θ => h.bandFunctional hs g θ r.1 w x.1) B
          ((DrinfeldCenter.forget C).map f) ∧
        e x = f ≫ pantsLegs (leafColourIso (Z b₀)).hom (leafColourIso (Z (σ (σ b₀)))).hom
          (leafColourIso (Z (σ (σ (σ (σ (σ b₀))))))).hom := by
  intro T B Z
  obtain ⟨e, he⟩ := h.exists_rangeTreeEquiv r w hdim hs hf hconn hχ hjoin hroot hv hpair hpair' hw
    hsgn hS (B := B) rfl
  let q : B ≅ Z b₀ ⊗ (Z (σ (σ b₀)) ⊗ Z (σ (σ (σ (σ (σ b₀)))))) :=
    pantsLegsIso (leafColourIso (Z b₀)) (leafColourIso (Z (σ (σ b₀))))
      (leafColourIso (Z (σ (σ (σ (σ (σ b₀)))))))
  exact ⟨e.trans (Linear.homCongr k (Iso.refl (𝟙_ (DrinfeldCenter C))) q),
    fun x => ⟨e x, he x, congrArg (· ≫ q.hom) (Category.id_comp (e x))⟩⟩

end ShortProofs.TuraevViroExtended

end
