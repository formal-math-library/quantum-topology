import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PlainNetVertex
import Canon.Lemmas.StringNet.LabelNatural
import Canon.Lemmas.StringNet.SphereLoop
import Canon.Lemmas.StringNet.VertexMoveClosed

/-!
# The evaluation on the sphere and the erasure of a vertex

When a vertex of valency two is erased from a cell decomposition of the sphere, two parallel
strands of a coloured graph become one strand, coloured by the tensor product of their colours.
This carries the empty graph to the empty graph, so it keeps the evaluation on the sphere.

## Main results

* `StringNet.eraseVertexNetOfCompatible_emptyNet`: erasing a vertex keeps the empty graph.
* `StringNet.sphereEvaluation_eraseVertexNet`: erasing a vertex keeps the evaluation.
* `StringNet.graphEvaluation_eraseVertex`: the same for one coloured graph.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open ShortProofs.TuraevViroExtended (unitWordIso_comp_legIso unitWordIso_comp_blockMap)

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C] in
/-- Erasing a vertex keeps the empty graph. -/
theorem eraseVertexNetOfCompatible_emptyNet (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    eraseVertexNetOfCompatible k h ho hb base'.2 (emptyNet k (C := C) M o base.1) =
      emptyNet k M' o' base'.1 := by
  rw [emptyNet, eraseVertexNetOfCompatible_mk, emptyNet,
    ← mk_wordMap M' o' k base'.1 (X := fun _ => 𝟙_ C)
      (Y := eraseVertexColour M ι d o' fun _ => 𝟙_ C)
      (fun e => (ShortProofs.TuraevViroExtended.mergeUnitIso
        (isMerged M ι d (posDart M' o' e))).symm)]
  refine congrArg _ (funext fun f => ?_)
  rw [wordIso, Iso.trans_hom, blockIso_hom]
  have key := unitWordIso_comp_blockMap o.1 o'.1 (C := C) _ _ _
    (fun x => unitWordIso_comp_legIso h ho x) (walk M' (base'.1 f))
  have hc : ∀ {T S : List D} (e : T = S),
      (unitWordIso (C := C) o.1 T).inv ≫ (castIso (leg M o fun _ => 𝟙_ C) e).hom =
        (unitWordIso (C := C) o.1 S).inv := by
    rintro T _ rfl
    exact Category.comp_id _
  rw [← Category.assoc]
  exact (congrArg (· ≫ _) (hc _)).trans key

/-- **The evaluation on the sphere keeps under the erasure of a vertex of valency two**: two
parallel strands taken as one do not change the number of a coloured graph. -/
theorem sphereEvaluation_eraseVertexNet (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) (x : space k C M o base.1) :
    sphereEvaluation k M' hM' o' base'
        (toClosed k C M' o' base'.1 (eraseVertexNetOfCompatible k h ho hb base'.2 x)) =
      sphereEvaluation k M hM o base (toClosed k C M o base.1 x) := by
  have hj : ∀ p : V, p = M.vert d ∨ ∃ p', h.vertMap p' = p := fun p => by
    by_cases hp : p = M.vert d
    · exact Or.inl hp
    · have hmem : p ∈ Set.range h.vertMap := by
        rw [h.range_vertMap]
        exact hp
      exact Or.inr hmem
  obtain ⟨T, hT⟩ := exists_linearEquiv_of_comp_loops_of_ker_le k
    (eraseVertexNetOfCompatible k (C := C) h ho hb base'.2) base.2 base'.2 h.vertMap (M.vert d) hj
    (eraseVertexNetOfCompatible_comp_loops_loopAt_vertMap (C := C) k h ho hb base'.2)
    (eraseVertexNetOfCompatible_comp_loops_loopAt_vert (C := C) k h ho hb base'.2
      IsFusion.unit_end)
    (ker_eraseVertexNetOfCompatible_le_ker_plaquette (C := C) k h ho hb base'.2)
    (eraseVertexNetOfCompatible_surjective k h ho hb base'.2)
  have h1 := (existsUnique_sphereFunctional k hM
    (isTrivialNet_emptyNet k (C := C) M o base.1)).unique
      (y₁ := sphereEvaluation k M' hM' o' base' ∘ₗ T.toLinearMap)
      (y₂ := sphereEvaluation k M hM o base)
      (by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hT, eraseVertexNetOfCompatible_emptyNet]
        exact graphEvaluation_empty k M' hM' o' base')
      (graphEvaluation_empty k M hM o base)
  rw [← h1, LinearMap.comp_apply, LinearEquiv.coe_coe, hT]

/-- **The evaluation of a coloured graph on the sphere and the erasure of a vertex**: the strand
across the edge made of the two edges at the erased vertex is coloured by the tensor product of
their colours, and the two legs at each of its ends are one leg. -/
theorem graphEvaluation_eraseVertex (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) (X : E → C)
    (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    graphEvaluation k M' hM' o' base' (eraseVertexColour M ι d o' X)
        (fun f => φ (M.face (ι (base'.1 f))) ≫ (wordIso h ho hb X f).hom) =
      graphEvaluation k M hM o base X φ := by
  have key := sphereEvaluation_eraseVertexNet k hM hM' h ho hb (mk k M o base.1 X φ)
  rw [eraseVertexNetOfCompatible_mk] at key
  exact key

end StringNet
