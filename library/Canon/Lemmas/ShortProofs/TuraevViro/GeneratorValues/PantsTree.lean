/-
One cell around a band along three circles and two arcs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SubdividedRim

/-!
# Pairs of pants as subdivided trees

Three circles through marked points, joined by two arcs from the outer marked point, cut the pair
of pants to one cell.  Its rim, read backwards from the first side of the arc to the left circle,
runs out along this arc, around the left circle and back, out along the second arc, around the
right circle and back, and around the outer circle.  Erasing the inner vertices of the five paths,
read for the signs that run along them, leaves the tree sphere with the leaves left, right, outer.

## Main definitions

* `IsPantsRim`: the rim of such a band.

## Main results

* `IsPantsRim.subdivided`: the rim is made of the five paths and the two arcs back.
* `IsPantsRim.exists_treePathShape`: the rim is the word of the subdivided tree.
* `IsPantsRim.exists_tree`: the erasures leave the tree sphere, with its block.
* `IsPantsRim.exists_bandTreeEquiv`: **the fixed graphs as morphisms of the centre.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet TreeShape
open TuraevViro.Excision (leftDualColours)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}

/-- The rim of a band along three circles and two arcs, read backwards from `b₀`: out along the
arc `A₁`, around the circle `CL` and back, out along the arc `A₂`, around the circle `CR` and back,
and around the circle `CU`.  The other sides of the edges of the arcs are their partners, and
across each circle is the disc read backwards from its marked point. -/
structure IsPantsRim (S : BandShape C Rm κ) (pair : Rm → Rm) (b₀ : Rm)
    (A₁ A₂ CL CR CU : List Rm) (cL cR cU : κ) : Prop where
  head : A₁.head? = some b₀
  ne_nil : A₂ ≠ [] ∧ CL ≠ [] ∧ CR ≠ [] ∧ CU ≠ []
  word : List.iterate (⇑S.next⁻¹) b₀ (Function.minimalPeriod (⇑S.next⁻¹) b₀) =
    A₁ ++ CL ++ (A₁.map pair).reverse ++ A₂ ++ CR ++ (A₂.map pair).reverse ++ CU
  cover : ∀ b, b ∈ A₁ ++ A₂ ++ CL ++ CR ++ CU ++ (A₁ ++ A₂).map pair
  pair_arc : ∀ b ∈ A₁ ++ A₂, pair (pair b) = b
  pair_circle : ∀ b ∈ CL ++ CR ++ CU, pair b = b
  side : S.side cL = CL.reverse ∧ S.side cR = CR.reverse ∧ S.side cU = CU.reverse
  covered : ∀ i, i = cL ∨ i = cR ∨ i = cU

variable {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {A₁ A₂ CL CR CU : List Rm}
  {cL cR cU : κ} (h : IsPantsRim S pair b₀ A₁ A₂ CL CR CU cL cR cU)

include h

namespace IsPantsRim

/-- **The rim is made of the five paths and the two arcs back**, in the order of a tree with the
leaves left, right and outer. -/
theorem subdivided : IsSubdividedRim S pair b₀
    (spike (leaf nil) (spike (leaf nil) (leaf nil))) [A₁, A₂] [cL, cR, cU]
    [A₁, CL, (A₁.map pair).reverse, A₂, CR, (A₂.map pair).reverse, CU] := by
  obtain ⟨sL, sR, sU⟩ := h.side
  obtain ⟨hA₂, hL, hR, hU⟩ := h.ne_nil
  have hA₁ : A₁ ≠ [] := fun e => by simpa [e] using h.head
  refine ⟨?_, ?_, ?_, fun b => ?_, fun b hb => h.pair_arc b (by simpa using hb), fun c b hb => ?_,
    fun c => by simpa using h.covered c⟩
  · simp only [List.map_cons, List.map_nil, sL, sR, sU, List.reverse_reverse]
    exact .spike (.leaf .nil) (.spike (.leaf .nil) (.leaf .nil))
  · simp [hA₁, hA₂, hL, hR, hU]
  · simpa [List.append_assoc] using h.word
  · have := h.cover b
    simp at this ⊢
    rcases this with e | e | e | e | e | e | e <;> simp [e]
  · refine h.pair_circle b ?_
    rcases h.covered c with rfl | rfl | rfl <;> simp_all

/-- **The rim is the word of the subdivided tree**, with the leaves left, right and outer. -/
theorem exists_treePathShape :
    ∃ (σ p : Rm → Rm) (d : Rm → κ),
      IsTreePathShape { S with sign := rimSign pair [A₁, A₂] } pair
        (rimSides S [A₁, A₂] [cL, cR, cU]) b₀
        (spike (leaf nil) (spike (leaf nil) (leaf nil))) σ p d ∧
      ((spike (leaf nil) (spike (leaf nil) (leaf nil))).leaves σ b₀).map d = [cL, cR, cU] ∧
      ∀ z : κ → Center C,
        TreeShape.block σ (fun b => z (d b)) (spike (leaf nil) (spike (leaf nil) (leaf nil))) b₀ =
          (z cL ⊗ 𝟙_ (Center C)) ⊗ ((z cR ⊗ 𝟙_ (Center C)) ⊗ (z cU ⊗ 𝟙_ (Center C))) := by
  have : Nonempty κ := ⟨cL⟩
  obtain ⟨σ, p, d, hS, hd⟩ := h.subdivided.exists_treePathShape
  refine ⟨σ, p, d, hS, hd, fun z => ?_⟩
  simp only [TreeShape.leaves, TreeShape.last, List.map_cons, List.cons_append, List.nil_append,
    List.map_nil, List.cons.injEq, and_true] at hd
  simp [TreeShape.block, TreeShape.last, hd.1, hd.2.1, hd.2.2]

variable [Finite Rm] {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]

/-- **The erasures leave the tree sphere** with the colours left, right, outer. -/
theorem exists_tree {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {p : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {Y : F → Option (Center C)} {Γ : Set E} {j : Rm → D} {disc : κ → F}
    (hb : IsOneCellBand k { S with sign := rimSign pair [A₁, A₂] } pair b₀ M p base Y Γ j disc) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (o₁ : Orientation M₁) (base₁ : F₁ → D₁) (Z₁ : F₁ → Option (Center C)) (ι : D₁ → D)
      (L : extendedSpace k C M p base.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C M₁ o₁ base₁ Z₁) (f₀ : F₁)
      (_ : IsTreeSphere M₁ base₁ Z₁ f₀ (spike (leaf nil) (spike (leaf nil) (leaf nil)))),
      VertexChain k M p base.1 (leftDualColours Y) M₁ o₁ base₁ Z₁ ι
          ((rimSides S [A₁, A₂] [cL, cR, cU]).map j) L ∧
        (treeObject M₁ base₁ Z₁ f₀ (spike (leaf nil) (spike (leaf nil) (leaf nil))) :
            DrinfeldCenter C) =
          let z : κ → Center C := fun i =>
            treeColour (leftDualColours (fun i => some (S.colour i)) i)
          (z cL ⊗ 𝟙_ (Center C)) ⊗ ((z cR ⊗ 𝟙_ (Center C)) ⊗ (z cU ⊗ 𝟙_ (Center C))) := by
  obtain ⟨σ, q, d, hS, -, hblock⟩ := h.exists_treePathShape
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, o₁, base₁, Z₁, ι, L, f₀, hT, P, hB⟩ := hS.exists_tree hb
  exact ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, o₁, base₁, Z₁, ι, L, f₀, hT, P, hB.trans
    (hblock fun c => treeColour (leftDualColours (fun i => some (S.colour i)) c))⟩

/-- **The fixed graphs of a pair of pants as morphisms of the centre**, through their tree values:
a sphere with a band of this shape whose first arc does not close up. -/
theorem exists_bandTreeEquiv [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [Fintype κ]
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) (hw : w ≠ 0)
    {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
    {j : Rm → D} {disc : κ → F} (hb : IsBandIn S M o base Y Γ j disc)
    (hs : hb.cutRim.IsCutSphere k C o base) (hf : IsFullSpine M {f | Y f = none} Γ)
    (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hv : M.vert (j b₀) ≠ M.vert (M.flip (j b₀)))
    (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none) :
    let z : κ → Center C := fun i => treeColour (leftDualColours (fun i => some (S.colour i)) i)
    let B : DrinfeldCenter C :=
      (z cL ⊗ 𝟙_ (Center C)) ⊗ ((z cR ⊗ 𝟙_ (Center C)) ⊗ (z cU ⊗ 𝟙_ (Center C)))
    ∃ e : fixedNets k M o base.1 (leftDualColours Y) ≃ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ B),
      ∀ x, IsBandTreeValue k r w S pair b₀ (rimSign pair [A₁, A₂]) (rimSides S [A₁, A₂] [cL, cR, cU])
        (spike (leaf nil) (spike (leaf nil) (leaf nil))) (fun g θ => hb.bandNet hs g θ r w x.1) B
        ((DrinfeldCenter.forget C).map (e x)) :=
  hb.exists_bandTreeEquiv r w hdim hs hf hconn hχ hjoin h.subdivided.root_cycle hv hpair
    hpair' hw (fun _ => h.subdivided.rimSign_pair) fun hb' => h.exists_tree hb'

end IsPantsRim

end ShortProofs.TuraevViroExtended
