/-
The values of pants with a band around two arcs from the outer mark.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreeTurn
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsTurnValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RangeTreeEquiv

/-!
# The values of pants

On a triangulated sphere with three discs and a band around two arcs from the outer marked point,
a state is sent to its tree value read from the first side of the outer circle, carried to given
colours of the discs.  This is a linear equivalence with the morphisms of the centre from the unit
to the product of the colours: the values of pieces of pants.

## Main results

* `IsPantsValue`: a map sends states to their values of pants along five given paths.
* `IsBandIn.exists_pantsValue`: **the values.**
* `IsBandIn.exists_isPantsValue`: a band with the rim of pants has them.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open _root_.TuraevViro _root_.TuraevViro.Excision Set

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

section Band

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} {U : DiscClosure K P v} {Y : ι → Center C}
  {Rm κ : Type} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm}
  {A₁ A₂ CL CR CU : List Rm} {cL cR cU : κ}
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
  (hv : ∀ b, U.toMap.vert (j b) ≠ U.toMap.vert (U.toMap.flip (j b)))
  (hpair : ∀ b, pair b ≠ b → U.toMap.flip (j b) = j (pair b))
  (hpair' : ∀ b, pair b = b → U.colours Y (U.toMap.face (U.toMap.flip (j b))) ≠ none)
  (hw : w ≠ 0) (hP : IsPantsRim S pair b₀ A₁ A₂ CL CR CU cL cR cU)
  {y L R : DrinfeldCenter C} (a : (S.colour cU : DrinfeldCenter C) ≅ y)
  (b : (S.colour cL : DrinfeldCenter C) ≅ L) (c : (S.colour cR : DrinfeldCenter C) ≅ R)

include hdim hf hconn hχ hjoin hv hpair hpair' hw hP a b c

open Classical in
/-- **The values of the pants**: the tree value read from the outer circle, carried to the colours
of the discs. -/
theorem IsBandIn.exists_pantsValue :
    let z : κ → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (S.colour i)) i)
    let B : DrinfeldCenter C :=
      z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ _) ⊗ 𝟙_ _))
    ∃ (b₁ : Rm) (e : LinearMap.range (U.projector k Y r) ≃ₗ[k]
        (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ (L ⊗ R))),
      CU.head? = some b₁ ∧ ∀ x, ∃ f : 𝟙_ (DrinfeldCenter C) ⟶ B,
        IsBandTreeValue k r w S pair b₁ (rimSign pair [A₁, A₂]) (rimSides S [A₁, A₂] [cL, cR, cU])
          (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)))
          (fun g θ => h.bandFunctional hs g θ r.1 w x.1) B
          ((DrinfeldCenter.forget C).map f) ∧
        e x = f ≫ pantsLegs ((leafColourIso (S.colour cU : DrinfeldCenter C)).hom ≫ a.hom)
          ((leafColourIso (S.colour cL : DrinfeldCenter C)).hom ≫ b.hom)
          ((leafColourIso (S.colour cR : DrinfeldCenter C)).hom ≫ c.hom) := by
  intro z B
  obtain ⟨b₁, σ, p, d, hS, hdU, hdL, hdR⟩ := hP.exists_outerTreePathShape
  let T : TreeShape := .leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))
  have hB : (T.block σ (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b)))
      b₁ : DrinfeldCenter C) = B := by
    simp only [T, B, z, TreeShape.block, TreeShape.last, hdU, hdL, hdR]
    rfl
  obtain ⟨e, he⟩ := h.exists_rangeTreeEquiv r w hdim hs hf hconn hχ hjoin hP.subdivided.root_cycle
    (hv b₁) hpair hpair' hw (fun _ => hP.subdivided.rimSign_pair) hS (B := B) hB
  let q : B ≅ y ⊗ (L ⊗ R) := pantsLegsIso ((leafColourIso (S.colour cU : DrinfeldCenter C)).trans a)
    ((leafColourIso (S.colour cL : DrinfeldCenter C)).trans b)
    ((leafColourIso (S.colour cR : DrinfeldCenter C)).trans c)
  exact ⟨b₁, e.trans (Linear.homCongr k (Iso.refl (𝟙_ (DrinfeldCenter C))) q),
    hP.head?_eq_of_leaf hS List.mem_cons_self hdU, fun x =>
      ⟨e x, he x, congrArg (· ≫ q.hom) (Category.id_comp (e x))⟩⟩

end Band

section Values

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} [Fintype ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {N : ℕ} {y L R : DrinfeldCenter C}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
  (U : DiscClosure K P v) (Y : ι → Center C) (Γ : Set K.OrdEdge)
  (Q : Fin 5 → Fin (N + 1) → K.Dart) (cU cL cR : ι)
  (a : (Y cU : DrinfeldCenter C) ≅ y) (b : (Y cL : DrinfeldCenter C) ≅ L)
  (c : (Y cR : DrinfeldCenter C) ≅ R)

open Classical in
/-- **A map with the values of pants**: along some band on the spine `Γ` with the rim of pants
along the paths `Q`, a state goes to its tree value read from the first side of the outer circle,
carried to `y ⊗ (L ⊗ R)` by the given isomorphisms of the colours of the three discs. -/
def IsPantsValue (Φ : LinearMap.range (U.projector k Y r) →ₗ[k]
    (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ (L ⊗ R))) : Prop :=
  ∃ (Rm : Type) (_ : Finite Rm) (S : BandShape C Rm ι) (j : Rm → K.Dart)
    (h : IsBandIn S U.toMap U.orientation U.base (U.colours Y) Γ j fun i => Sum.inr i)
    (hs : h.cutRim.IsCutSphere k C U.orientation U.base)
    (pair : Rm → Rm) (b₀ b₁ : Rm) (A₁ A₂ CL CR CU : List Rm)
    (hy : S.colour cU = Y cU) (hL : S.colour cL = Y cL) (hR : S.colour cR = Y cR),
    IsPantsRim S pair b₀ A₁ A₂ CL CR CU cL cR cU ∧
    [A₁, A₂, CL, CR, CU].map (List.map j) = (List.ofFn Q).map List.ofFn ∧
    (∀ b, pair b ≠ b → U.toMap.flip (j b) = j (pair b)) ∧
    (∀ b, pair b = b → U.colours Y (U.toMap.face (U.toMap.flip (j b))) ≠ none) ∧
    CU.head? = some b₁ ∧
    ∀ x, ∃ f : 𝟙_ (DrinfeldCenter C) ⟶
        (treeColour (leftDualColours (fun i => some (S.colour i)) cU) ⊗
          ((treeColour (leftDualColours (fun i => some (S.colour i)) cL) ⊗ 𝟙_ _) ⊗
            ((treeColour (leftDualColours (fun i => some (S.colour i)) cR) ⊗ 𝟙_ _) ⊗ 𝟙_ _)) :
          DrinfeldCenter C),
      IsBandTreeValue k r w S pair b₁ (rimSign pair [A₁, A₂]) (rimSides S [A₁, A₂] [cL, cR, cU])
        (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)))
        (fun g θ => h.bandFunctional hs g θ r.1 w x.1)
        (treeColour (leftDualColours (fun i => some (S.colour i)) cU) ⊗
          ((treeColour (leftDualColours (fun i => some (S.colour i)) cL) ⊗ 𝟙_ _) ⊗
            ((treeColour (leftDualColours (fun i => some (S.colour i)) cR) ⊗ 𝟙_ _) ⊗ 𝟙_ _)) :
          DrinfeldCenter C)
        ((DrinfeldCenter.forget C).map f) ∧
      Φ x = f ≫ pantsLegs
        ((leafColourIso (S.colour cU : DrinfeldCenter C)).hom ≫ (eqToIso hy ≪≫ a).hom)
        ((leafColourIso (S.colour cL : DrinfeldCenter C)).hom ≫ (eqToIso hL ≪≫ b).hom)
        ((leafColourIso (S.colour cR : DrinfeldCenter C)).hom ≫ (eqToIso hR ≪≫ c).hom)

variable {r w U Y Γ Q cU cL cR a b c} {Rm : Type} [Finite Rm] {S : BandShape C Rm ι}
  {j : Rm → K.Dart} {pair : Rm → Rm} {b₀ : Rm} {A₁ A₂ CL CR CU : List Rm}

open Classical in
/-- **A band with the rim of pants gives values of pants**, which are a linear equivalence. -/
theorem IsBandIn.exists_isPantsValue
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsBandIn S U.toMap U.orientation U.base (U.colours Y) Γ j fun i => Sum.inr i)
    (hs : h.cutRim.IsCutSphere k C U.orientation U.base)
    (hf : IsFullSpine U.toMap {f | U.colours Y f = none} Γ)
    (hconn : ∀ d d', U.toMap.component d = U.toMap.component d')
    (hχ : ∀ d, U.toMap.componentEulerChar (U.toMap.component d) = 2)
    (hjoin : ∀ v w, OnSpine U.toMap Γ v → OnSpine U.toMap Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, U.toMap.edge d ∈ Γ ∧ U.toMap.vert d = a ∧
        U.toMap.vert (U.toMap.flip d) = b) v w)
    (hv : ∀ b, U.toMap.vert (j b) ≠ U.toMap.vert (U.toMap.flip (j b)))
    (hpair : ∀ b, pair b ≠ b → U.toMap.flip (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → U.colours Y (U.toMap.face (U.toMap.flip (j b))) ≠ none)
    (hw : w ≠ 0) (hP : IsPantsRim S pair b₀ A₁ A₂ CL CR CU cL cR cU)
    (hQ : [A₁, A₂, CL, CR, CU].map (List.map j) = (List.ofFn Q).map List.ofFn) :
    ∃ Φ : LinearMap.range (U.projector k Y r) ≃ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ (L ⊗ R)),
      IsPantsValue r w U Y Γ Q cU cL cR a b c Φ.toLinearMap := by
  have hcol : ∀ i, S.colour i = Y i := fun i =>
    (Option.some_injective _ (h.colour_eq i)).symm
  obtain ⟨b₁, e, hb₁, he⟩ := h.exists_pantsValue r w hdim hs hf hconn hχ hjoin hv hpair hpair' hw
    hP (eqToIso (hcol cU) ≪≫ a) (eqToIso (hcol cL) ≪≫ b) (eqToIso (hcol cR) ≪≫ c)
  exact ⟨e, Rm, inferInstance, S, j, h, hs, pair, b₀, b₁, A₁, A₂, CL, CR, CU, hcol cU, hcol cL,
    hcol cR, hP, hQ, hpair, hpair', hb₁, he⟩

end Values

end ShortProofs.TuraevViroExtended

end
