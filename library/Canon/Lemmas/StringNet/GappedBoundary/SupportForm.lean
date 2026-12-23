/-
Operators supported near a plaquette, as tensor products with an identity.
-/
import Canon.Lemmas.LinearAlgebra.TensorFactors
import Canon.Lemmas.PiTensorProduct.SplitSet
import Canon.Lemmas.StringNet.GappedBoundary.Support

/-!
# Operators supported near a plaquette, as tensor products with an identity

The sites of a lattice are its edges and vertices.  The space of the model is the tensor product of
the space of the sites near a plaquette `p`, the vertices on `p` and the edges with an end there,
and of the space of all other sites.

* `StringNet.SurfaceLattice.PartSpace`: the tensor product of the spaces of some of the sites.
* `StringNet.SurfaceLattice.splitSpace`: the space of the model, split at a plaquette.
* `StringNet.SurfaceLattice.isSupportedNear_iff`: an operator is supported near `p` exactly when it
  is an operator on the sites near `p`, tensored with the identity on the other sites.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory TensorCat PiTensorProduct
open scoped TensorProduct

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {V W E : Type*} (L : SurfaceLattice V W E)

/-- The tensor product of the spaces of the edges and vertices with given properties. -/
abbrev PartSpace (sE : E → Prop) (sW : W → Prop) (sV : V → Prop) (sB : W → Prop) : Type _ :=
  ((⨂[k] _ : {e // sE e}, (SimpleClass C → k)) ⊗[k]
      (⨂[k] _ : {w // sW w}, (SimpleClass M → k))) ⊗[k]
    ((⨂[k] v : {v // sV v}, L.BulkSite k C v) ⊗[k] (⨂[k] w : {w // sB w}, L.BoundarySite k C M w))

/-- An operator made of an operator on every edge and every vertex with given properties. -/
def partMap (sE : E → Prop) (sW : W → Prop) (sV : V → Prop) (sB : W → Prop)
    (fE : E → Module.End k (SimpleClass C → k)) (fW : W → Module.End k (SimpleClass M → k))
    (fV : ∀ v, Module.End k (L.BulkSite k C v))
    (fB : ∀ w, Module.End k (L.BoundarySite k C M w)) :
    Module.End k (L.PartSpace k C M sE sW sV sB) :=
  TensorProduct.map
    (TensorProduct.map (map fun e : {e // sE e} => fE e) (map fun w : {w // sW w} => fW w))
    (TensorProduct.map (map fun v : {v // sV v} => fV v) (map fun w : {w // sB w} => fB w))

/-- The space of the sites near a plaquette: the vertices on it and the edges with an end there. -/
abbrev NearSpace (p : L.Plaquette) : Type _ :=
  L.PartSpace k C M (L.EdgeNear p) (L.BoundaryEdgeNear p) (L.OnPlaquette p)
    (L.BoundaryOnPlaquette p)

/-- The space of the other sites. -/
abbrev FarSpace (p : L.Plaquette) : Type _ :=
  L.PartSpace k C M (fun e => ¬ L.EdgeNear p e) (fun w => ¬ L.BoundaryEdgeNear p w)
    (fun v => ¬ L.OnPlaquette p v) fun w => ¬ L.BoundaryOnPlaquette p w

open Classical in
/-- The space of the model is the tensor product of the space of the sites near a plaquette and of
that of the other sites. -/
def splitSpace (p : L.Plaquette) :
    L.Space k C M ≃ₗ[k] L.NearSpace k C M p ⊗[k] L.FarSpace k C M p :=
  TensorProduct.sortFactors (splitSet k _ (L.EdgeNear p)) (splitSet k _ (L.BoundaryEdgeNear p))
    (splitSet k _ (L.OnPlaquette p)) (splitSet k _ (L.BoundaryOnPlaquette p))

variable {k C M L}

/-- A product of vectors of all sites is that of the sites near a plaquette, times that of the other
sites. -/
theorem splitSpace_tprod (p : L.Plaquette) (a : E → SimpleClass C → k) (b : W → SimpleClass M → k)
    (c : ∀ v, L.BulkSite k C v) (d : ∀ w, L.BoundarySite k C M w) :
    L.splitSpace k C M p (tprod k a ⊗ₜ tprod k b ⊗ₜ (tprod k c ⊗ₜ tprod k d)) =
      ((tprod k fun e : {e // L.EdgeNear p e} => a e) ⊗ₜ
          (tprod k fun w : {w // L.BoundaryEdgeNear p w} => b w) ⊗ₜ
          ((tprod k fun v : {v // L.OnPlaquette p v} => c v) ⊗ₜ
            (tprod k fun w : {w // L.BoundaryOnPlaquette p w} => d w))) ⊗ₜ
        ((tprod k fun e : {e // ¬ L.EdgeNear p e} => a e) ⊗ₜ
          (tprod k fun w : {w // ¬ L.BoundaryEdgeNear p w} => b w) ⊗ₜ
          ((tprod k fun v : {v // ¬ L.OnPlaquette p v} => c v) ⊗ₜ
            (tprod k fun w : {w // ¬ L.BoundaryOnPlaquette p w} => d w))) := by
  classical
  exact TensorProduct.sortFactors_tmul _ _ _ _ (splitSet_tprod k _ _ a) (splitSet_tprod k _ _ b)
    (splitSet_tprod k _ _ c) (splitSet_tprod k _ _ d)

/-- An operator made of one on every site splits into that on the sites near a plaquette and that on
the other sites. -/
theorem splitSpace_siteMap (p : L.Plaquette) (fE : E → Module.End k (SimpleClass C → k))
    (fW : W → Module.End k (SimpleClass M → k)) (fV : ∀ v, Module.End k (L.BulkSite k C v))
    (fB : ∀ w, Module.End k (L.BoundarySite k C M w)) (x : L.Space k C M) :
    L.splitSpace k C M p (L.siteMap k C M fE fW fV fB x) =
      TensorProduct.map (L.partMap k C M _ _ _ _ fE fW fV fB) (L.partMap k C M _ _ _ _ fE fW fV fB)
        (L.splitSpace k C M p x) := by
  classical
  exact TensorProduct.sortFactors_map _ _ _ _ (splitSet_map k _ _ fE) (splitSet_map k _ _ fW)
    (splitSet_map k _ _ fV) (splitSet_map k _ _ fB) x

/-- An operator made of identities is the identity. -/
theorem partMap_eq_id {sE : E → Prop} {sW : W → Prop} {sV : V → Prop} {sB : W → Prop}
    {fE : E → Module.End k (SimpleClass C → k)} {fW : W → Module.End k (SimpleClass M → k)}
    {fV : ∀ v, Module.End k (L.BulkSite k C v)} {fB : ∀ w, Module.End k (L.BoundarySite k C M w)}
    (hE : ∀ e, sE e → fE e = 1) (hW : ∀ w, sW w → fW w = 1) (hV : ∀ v, sV v → fV v = 1)
    (hB : ∀ w, sB w → fB w = 1) : L.partMap k C M sE sW sV sB fE fW fV fB = LinearMap.id := by
  rw [partMap, funext fun e : {e // sE e} => hE e e.2, funext fun w : {w // sW w} => hW w w.2,
    funext fun v : {v // sV v} => hV v v.2, funext fun w : {w // sB w} => hB w w.2]
  simp only [Module.End.one_eq_id, map_id, TensorProduct.map_id]

section Split

variable {p : L.Plaquette} {fE : E → Module.End k (SimpleClass C → k)}
  {fW : W → Module.End k (SimpleClass M → k)} {fV : ∀ v, Module.End k (L.BulkSite k C v)}
  {fB : ∀ w, Module.End k (L.BoundarySite k C M w)}

/-- An operator that is the identity on the sites away from a plaquette. -/
theorem splitSpace_siteMap_near (hE : ∀ e, ¬ L.EdgeNear p e → fE e = 1)
    (hW : ∀ w, ¬ L.BoundaryEdgeNear p w → fW w = 1) (hV : ∀ v, ¬ L.OnPlaquette p v → fV v = 1)
    (hB : ∀ w, ¬ L.BoundaryOnPlaquette p w → fB w = 1) (x : L.Space k C M) :
    L.splitSpace k C M p (L.siteMap k C M fE fW fV fB x) =
      TensorProduct.map (L.partMap k C M _ _ _ _ fE fW fV fB) LinearMap.id
        (L.splitSpace k C M p x) := by
  rw [splitSpace_siteMap]
  exact congrArg (fun f => TensorProduct.map _ f _) (partMap_eq_id hE hW hV hB)

/-- An operator that is the identity on the sites near a plaquette. -/
theorem splitSpace_siteMap_far (hE : ∀ e, L.EdgeNear p e → fE e = 1)
    (hW : ∀ w, L.BoundaryEdgeNear p w → fW w = 1) (hV : ∀ v, L.OnPlaquette p v → fV v = 1)
    (hB : ∀ w, L.BoundaryOnPlaquette p w → fB w = 1) (x : L.Space k C M) :
    L.splitSpace k C M p (L.siteMap k C M fE fW fV fB x) =
      TensorProduct.map LinearMap.id (L.partMap k C M _ _ _ _ fE fW fV fB)
        (L.splitSpace k C M p x) := by
  rw [splitSpace_siteMap]
  exact congrArg (fun f => TensorProduct.map f _ _) (partMap_eq_id hE hW hV hB)

end Split

variable {p : L.Plaquette} {T : Module.End k (L.Space k C M)}

/-- **An operator is supported near a plaquette** exactly when it is an operator on the sites near
the plaquette, tensored with the identity on the other sites. -/
theorem isSupportedNear_iff [IsFusion k C] [IsModuleCategory k C M] [Finite (SimpleClass M)] :
    L.IsSupportedNear k C M p T ↔ ∃ S : Module.End k (L.NearSpace k C M p), ∀ x,
      L.splitSpace k C M p (T x) =
        TensorProduct.map S LinearMap.id (L.splitSpace k C M p x) := by
  classical
  have := L.finite_vertex
  have := L.finite_boundaryVertex
  have := L.finite_edge
  have := SimpleClass.finite_of_isFiniteAbelian k C
  constructor
  · intro h
    refine TensorProduct.exists_map_id_of_mem_span ?_ h.mem_span_local
    rintro - ⟨fE, fW, fV, fB, hE, hW, hV, hB, rfl⟩
    exact ⟨_, splitSpace_siteMap_near hE hW hV hB⟩
  · rintro ⟨S, hS⟩
    refine ⟨fun e he he' A => ?_, fun w hw hw' A => ?_, fun v hv A => ?_, fun w hw A => ?_⟩ <;>
      refine TensorProduct.commute_of_split hS (splitSpace_siteMap_far ?_ ?_ ?_ ?_) <;>
      try exact fun _ _ => rfl
    · refine fun e' h => Function.update_of_ne ?_ _ _
      rintro rfl
      obtain ⟨v, i, hv, hv'⟩ | ⟨w, hw, hw'⟩ := h
      exacts [he v i hv hv', he' w hw hw']
    · exact fun w' h => Function.update_of_ne (by rintro rfl; exact h.elim hw hw') _ _
    · exact fun v' h => Function.update_of_ne (by rintro rfl; exact hv h) _ _
    · exact fun w' h => Function.update_of_ne (by rintro rfl; exact hw h) _ _

end StringNet.SurfaceLattice

end
