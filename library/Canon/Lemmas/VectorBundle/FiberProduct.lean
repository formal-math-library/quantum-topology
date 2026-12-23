import Mathlib.Topology.FiberBundle.Constructions

/-!
# Continuity on the fibre product of a bundle with itself

The total space of the fibrewise product of two bundles over the same base carries the topology
induced from the product of the two total spaces. This file collects the resulting continuity
statements for the fibrewise product of a bundle with itself: the two projections are
continuous, a map into the fibre product is continuous as soon as its two components are, and
for a trivial bundle the pair of fibre coordinates is continuous.
-/

open Bundle

namespace Bundle

variable {B : Type*} (F : Type*) (E : B → Type*) [TopologicalSpace (TotalSpace F E)]

/-- The first projection of the fibre product `E ×_B E` to `E` is continuous. -/
theorem continuous_fiberProd_fst :
    Continuous fun p : TotalSpace (F × F) (fun x => E x × E x) =>
      (⟨p.proj, p.snd.1⟩ : TotalSpace F E) :=
  (FiberBundle.Prod.isInducing_diag F E F E).continuous.fst

/-- The second projection of the fibre product `E ×_B E` to `E` is continuous. -/
theorem continuous_fiberProd_snd :
    Continuous fun p : TotalSpace (F × F) (fun x => E x × E x) =>
      (⟨p.proj, p.snd.2⟩ : TotalSpace F E) :=
  (FiberBundle.Prod.isInducing_diag F E F E).continuous.snd

variable {F E}

/-- A map into the fibre product `E ×_B E` is continuous if its two components are. -/
theorem continuous_fiberProd_mk {M : Type*} [TopologicalSpace M] {b : M → B}
    {v w : ∀ m, E (b m)} (hv : Continuous fun m => (⟨b m, v m⟩ : TotalSpace F E))
    (hw : Continuous fun m => (⟨b m, w m⟩ : TotalSpace F E)) :
    Continuous fun m => (⟨b m, (v m, w m)⟩ : TotalSpace (F × F) (fun x => E x × E x)) :=
  (FiberBundle.Prod.isInducing_diag F E F E).continuous_iff.2 (hv.prodMk hw)

namespace Trivial

variable (B) (F) [TopologicalSpace B] [TopologicalSpace F]

/-- A map into the total space of a trivial bundle is continuous if its base point and its
fibre coordinate are. -/
theorem continuous_totalSpace_mk {M : Type*} [TopologicalSpace M] {b : M → B} {v : M → F}
    (hb : Continuous b) (hv : Continuous v) :
    Continuous fun m => (⟨b m, v m⟩ : TotalSpace F (Trivial B F)) :=
  (isInducing_toProd B F).continuous_iff.2 (hb.prodMk hv)

/-- On the fibre product of a trivial bundle with itself, the pair of fibre coordinates is
continuous. -/
theorem continuous_fiberProd_coord :
    Continuous fun p : TotalSpace (F × F) (fun x : B => Trivial B F x × Trivial B F x) =>
      ((p.snd.1 : F), (p.snd.2 : F)) :=
  (((isInducing_toProd B F).continuous.comp (continuous_fiberProd_fst F (Trivial B F))).snd).prodMk
    (((isInducing_toProd B F).continuous.comp (continuous_fiberProd_snd F (Trivial B F))).snd)

end Trivial

end Bundle
