/-
The values of annuli with a band around one arc from the outer mark.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AnnulusTree
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SubdividedRim

/-!
# The values of annuli with a given rim

On a triangulated sphere with two discs and a band around one arc from the outer marked point, a
state whose colours are a simple object and its dual is read from the first side of the outer
circle as a multiple of the coevaluation, as gluing with an identity piece asks.

## Main definitions

* `IsAnnulusValue`: a state has the given multiple of the coevaluation as value.

## Main results

* `IsBandIn.exists_isAnnulusValue`: **nonzero states have nonzero multiples.**
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open _root_.TuraevViro _root_.TuraevViro.Excision Set

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} [Fintype ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
  (U : DiscClosure K P v) (Y : ι → Center C) (Γ : Set K.OrdEdge) (cU cL : ι)
  {x₀ : DrinfeldCenter C} (a : (Y cU : DrinfeldCenter C) ≅ x₀)
  (q : (Y cL : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C))

open Classical in
/-- **A state with a value on the annulus**: along some band on the spine `Γ` whose rim, read from
the first side of the outer circle, is that circle, the arc `Q 0` inwards, the inner circle and
the arc back, its tree value is `c₀` times the coevaluation. -/
def IsAnnulusValue (Q : Fin 3 → List K.Dart)
    (x : LinearMap.range (U.projector k Y r)) (c₀ : k) : Prop :=
  ∃ (Rm : Type) (_ : Finite Rm) (S : BandShape C Rm ι) (j : Rm → K.Dart)
    (h : IsBandIn S U.toMap U.orientation U.base (U.colours Y) Γ j fun i => Sum.inr i)
    (hs : h.cutRim.IsCutSphere k C U.orientation U.base)
    (pair : Rm → Rm) (b₀ : Rm) (A C₀ C₁ : List Rm) (hy : S.colour cU = Y cU)
    (hL : S.colour cL = Y cL),
    IsSubdividedRim S pair b₀ (.leaf (.spike (.leaf .nil) .nil)) [A] [cU, cL]
      [C₀, A, C₁, (A.map pair).reverse] ∧
    [A.map j, C₀.map j, C₁.map j] = List.ofFn Q ∧
    (∀ b, pair b ≠ b → U.toMap.flip (j b) = j (pair b)) ∧
    (∀ b, pair b = b → U.colours Y (U.toMap.face (U.toMap.flip (j b))) ≠ none) ∧
    ∃ f : 𝟙_ (DrinfeldCenter C) ⟶
        (treeColour (leftDualColours (fun i => some (S.colour i)) cU) ⊗
          ((treeColour (leftDualColours (fun i => some (S.colour i)) cL) ⊗ 𝟙_ _) ⊗ 𝟙_ _) :
          DrinfeldCenter C),
      IsBandTreeValue k r w S pair b₀ (rimSign pair [A]) (rimSides S [A] [cU, cL])
        (.leaf (.spike (.leaf .nil) .nil))
        (fun g θ => h.bandFunctional hs g θ r.1 w x.1)
        (treeColour (leftDualColours (fun i => some (S.colour i)) cU) ⊗
          ((treeColour (leftDualColours (fun i => some (S.colour i)) cL) ⊗ 𝟙_ _) ⊗ 𝟙_ _) :
          DrinfeldCenter C)
        ((DrinfeldCenter.forget C).map f) ∧
      f ≫ (annulusLegsIso
          ((leafColourIso (S.colour cU : DrinfeldCenter C)).trans (eqToIso hy ≪≫ a))
          ((leafColourIso (S.colour cL : DrinfeldCenter C)).trans (eqToIso hL ≪≫ q))).hom =
        c₀ • η_ x₀ (x₀ᘁ : DrinfeldCenter C)

variable {r w U Y Γ cU cL a q}

open Classical in
/-- **Nonzero states have nonzero values.** -/
theorem IsBandIn.exists_isAnnulusValue {Rm : Type} [Finite Rm] {S : BandShape C Rm ι}
    {j : Rm → K.Dart} {pair : Rm → Rm} {b₀ : Rm} {A C₀ C₁ : List Rm}
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsBandIn S U.toMap U.orientation U.base (U.colours Y) Γ j fun i => Sum.inr i)
    (hs : h.cutRim.IsCutSphere k C U.orientation U.base)
    (hf : IsFullSpine U.toMap {f | U.colours Y f = none} Γ)
    (hconn : ∀ d d', U.toMap.component d = U.toMap.component d')
    (hχ : ∀ d, U.toMap.componentEulerChar (U.toMap.component d) = 2)
    (hjoin : ∀ v w, OnSpine U.toMap Γ v → OnSpine U.toMap Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, U.toMap.edge d ∈ Γ ∧ U.toMap.vert d = a ∧
        U.toMap.vert (U.toMap.flip d) = b) v w)
    (hpair : ∀ b, pair b ≠ b → U.toMap.flip (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → U.colours Y (U.toMap.face (U.toMap.flip (j b))) ≠ none)
    (hw : w ≠ 0)
    (hR : IsSubdividedRim S pair b₀ (.leaf (.spike (.leaf .nil) .nil)) [A] [cU, cL]
      [C₀, A, C₁, (A.map pair).reverse])
    (hx : ∀ g : (x₀ᘁ : DrinfeldCenter C) ⟶ (x₀ᘁ : DrinfeldCenter C), ∃ c : k, g = c • 𝟙 _)
    (x : LinearMap.range (U.projector k Y r)) (hx₀ : x ≠ 0) :
    ∃ c₀ : k, c₀ ≠ 0 ∧
      IsAnnulusValue r w U Y Γ cU cL a q ![A.map j, C₀.map j, C₁.map j] x c₀ := by
  have hcol : ∀ i, S.colour i = Y i := fun i =>
    (Option.some_injective _ (h.colour_eq i)).symm
  have : Nonempty ι := ⟨cU⟩
  obtain ⟨σ, p, d, hS, hd⟩ := hR.exists_treePathShape
  simp only [TreeShape.leaves, List.map_cons, List.map_nil, List.append_nil, List.cons.injEq,
    and_true] at hd
  obtain ⟨rfl, rfl⟩ := hd
  obtain ⟨f, c₀, hf', hc, hc'⟩ := h.exists_annulusValue r w hdim hs hf hconn hχ hjoin
    hR.root_cycle (fun e => (j b₀).2.1 e) hpair hpair' hw (fun _ => hR.rimSign_pair) hS x₀
    (eqToIso (hcol _) ≪≫ a) (eqToIso (hcol _) ≪≫ q) hx x hx₀
  exact ⟨c₀, hc, Rm, inferInstance, S, j, h, hs, pair, b₀, A, C₀, C₁, hcol _, hcol _, hR,
    by simp [List.ofFn_succ], hpair, hpair', f, hf', hc'⟩

end ShortProofs.TuraevViroExtended

end
