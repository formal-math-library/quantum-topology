/-
Sphere values of graphs on two decompositions with one common erasure.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereValue
import Canon.Lemmas.StringNet.ExtendedLoopAdditive

/-!
# Sphere values under a change of one edge

Two decompositions of the sphere from which one edge each can be erased to the same decomposition
give a graph and a combination of graphs the same value when their merged vertices are equal.

## Main results

* `sphereValue_mk_eraseEdge`: a graph and the graph with the edge erased.
* `sphereValue_eq_sum_of_eraseEdge`: the change of the edge.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {ι : D'' → D} {ι' : D'' → D'} {d : D} {d' : D'}
  {o : Orientation M} {o' : Orientation M'} {o'' : Orientation M''}
  {base : F → D} {base' : F' → D'} {base'' : F'' → D''}

/-- The vertices with the edge of `d` erased, on a surface without discs. -/
noncomputable abbrev mergedVertex (hc : EraseCompatible M M'' ι d o o'' base base'') (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    ∀ f, 𝟙_ C ⟶ boundaryWord M'' o'' base'' (fun e => X (hc.1.edgeMap e)) f :=
  extendedEraseVertex hc (Y' := fun _ => none) rfl (fun b e => signed b (X e))
    (legPairing o X d) ψ

/-- The value of a graph is that of the graph with an edge erased. -/
theorem sphereValue_mk_eraseEdge (hc : EraseCompatible M M'' ι d o o'' base base'')
    (h : HasSphereValue k C M o base) (h'' : HasSphereValue k C M'' o'' base'') (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    sphereValue h (extendedMk k M o base (fun _ => none) X ψ) =
      sphereValue h'' (extendedMk k M'' o'' base'' (fun _ => none)
        (fun e => X (hc.1.edgeMap e)) (mergedVertex hc X ψ)) :=
  (LinearMap.congr_fun (sphereValue_comp_extendedEraseEdgeNet hc h h'') _).symm.trans
    (congrArg (sphereValue h'') (extendedEraseEdgeNet_mk k (Y' := fun _ => none) hc rfl X ψ))

/-- **The change of one edge**: a graph whose merged vertex is a combination of the merged
vertices of graphs on another decomposition has the combination of their values. -/
theorem sphereValue_eq_sum_of_eraseEdge (hc : EraseCompatible M M'' ι d o o'' base base'')
    (hc' : EraseCompatible M' M'' ι' d' o' o'' base' base'') (h : HasSphereValue k C M o base)
    (h' : HasSphereValue k C M' o' base') (h'' : HasSphereValue k C M'' o'' base'')
    (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) {T : Type*} (s : Finset T)
    (c : T → k) (X' : T → E' → C) (ψ' : ∀ i, ∀ f, 𝟙_ C ⟶ boundaryWord M' o' base' (X' i) f)
    (hX : ∀ i, (fun e => X' i (hc'.1.edgeMap e)) = fun e => X (hc.1.edgeMap e)) (f₀ : F'')
    (hoff : ∀ i ∈ s, ∀ f, f ≠ f₀ → mergedVertex hc' (X' i) (ψ' i) f ≫
      eqToHom (congrArg (boundaryWord M'' o'' base'' · f) (hX i)) = mergedVertex hc X ψ f)
    (hat : mergedVertex hc X ψ f₀ = ∑ i ∈ s, c i • (mergedVertex hc' (X' i) (ψ' i) f₀ ≫
      eqToHom (congrArg (boundaryWord M'' o'' base'' · f₀) (hX i)))) :
    sphereValue h (extendedMk k M o base (fun _ => none) X ψ) =
      ∑ i ∈ s, c i * sphereValue h' (extendedMk k M' o' base' (fun _ => none) (X' i) (ψ' i)) := by
  classical
  let ω := fun i f => mergedVertex hc' (X' i) (ψ' i) f ≫
    eqToHom (congrArg (boundaryWord M'' o'' base'' · f) (hX i))
  let χ := fun i => Function.update (mergedVertex hc X ψ) f₀ (c i • ω i f₀)
  rw [sphereValue_mk_eraseEdge hc h h'' X ψ, extendedMk_sum o'' base'' (fun _ => none) s f₀
    (ψ' := χ) (fun i _ f hf => Function.update_of_ne hf _ _)
    (hat.trans (Finset.sum_congr rfl fun i _ => by simp only [χ, ω, Function.update_self])), map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hs : extendedMk k M'' o'' base'' (fun _ => none) (fun e => X (hc.1.edgeMap e)) (χ i) =
      c i • extendedMk k M'' o'' base'' (fun _ => none) (fun e => X (hc.1.edgeMap e)) (ω i) :=
    extendedMk_smul (Y := fun _ => none) f₀ (c i)
      (fun f hf => (hoff i hi f hf).trans (Function.update_of_ne hf _ _).symm)
      (Function.update_self f₀ _ _)
  have he : extendedMk k M'' o'' base'' (fun _ => none) (fun e => X' i (hc'.1.edgeMap e))
      (mergedVertex hc' (X' i) (ψ' i)) =
        extendedMk k M'' o'' base'' (fun _ => none) (fun e => X (hc.1.edgeMap e)) (ω i) :=
    extendedMk_eq_extendedMk_of_eqToHom k (fun _ => none) (hX i) _ _ fun f e => rfl
  refine (congrArg (sphereValue h'') hs).trans ((map_smul _ _ _).trans ?_)
  exact congrArg (c i * ·) ((congrArg (sphereValue h'') he.symm).trans
    (sphereValue_mk_eraseEdge hc' h' h'' (X' i) (ψ' i)).symm)

end ShortProofs.TuraevViroExtended
