/-
A strand passes through the erased vertex: the operator of the erased vertex kills the kernel
of the map that fills the vertex in.
-/
import Canon.Lemmas.StringNet.LoopPassing
import Canon.Lemmas.StringNet.VertexPassingLoop
import Canon.Lemmas.StringNet.VertexPassingUnbundle

/-!
# A strand passes through the erased vertex

Let `M'` be the map `M` with a vertex of valency two erased. Two coloured graphs dual to `M`
with the same graph dual to `M'` differ by strands that run on the other side of the erased
vertex. The operator `B_p` of the erased vertex `p` adds a loop around `p` coloured by the sum
of the simple objects weighted by their dimensions, and a strand passes through such a loop.
So `B_p` takes the same value on a coloured graph and on the unbundled graph of its erasure,
and it kills the kernel of the map `StringNet.eraseVertexNetOfCompatible` that fills in the vertex
(`StringNet.ker_eraseVertexNetOfCompatible_le_ker_plaquette`).
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- **A strand passes through the erased vertex.** For a spherical fusion category, the
operator `B_p` of the erased vertex `p` kills the kernel of the map that fills in the vertex:
with the loop of `B_p` around `p`, a coloured graph dual to the old map and the unbundled graph
of its erasure have the same class, since the loop between the two strands across the merged
edge passes to the other side of the second strand. -/
theorem ker_eraseVertexNetOfCompatible_le_ker_plaquette (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    LinearMap.ker (eraseVertexNetOfCompatible (C := C) k h ho hbase hbase') ≤
      LinearMap.ker (plaquette k M o base (M.vert d)) := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine ker_eraseVertexNetOfCompatible_le_ker k h ho hbase hbase' _ fun X ψ => ?_
  have key := sum_scalarDim_smul_splitLeg_eq_sum_splitLeg_unit_right k ‹IsFusion k C›
    (unitDual C) (X (firstHalf h o')) (X (secondHalf h o')) (𝟙_ C)
    (halvesMk k h ho hbase hbase' X
      (fun f => ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom))
    (fun g₁ g₂ ex co => halvesMk_comp_tensorHom k h ho hbase hbase' X _ g₁ g₂ ex co)
  simp only [plaquette, LinearMap.smul_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  congr 1
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (key.trans (Finset.sum_congr rfl fun j _ => ?_))
  · rw [loops_loopAt_mk_eq_halvesMk k h ho hbase hbase' i.out X ψ]
  · rw [loops_loopAt_unbundleNet_eq_halvesMk k h ho hbase hbase' j.out X ψ]

end StringNet
