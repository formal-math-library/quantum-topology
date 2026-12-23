/-
The states of a banded graph in an open subset of a surface.
-/
import Canon.Lemmas.Skein.StripGraph.RestrictOpens
import Canon.Lemmas.Skein.StripGraph.Cells
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# States in open subsets

A banded graph of a surface which lies in an open subset has the same states in the subset.

## Main results

* `Skein.StripGraph.isTangleState_restrictOpens_iff`.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

namespace Skein.StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} (G : StripGraph F nV nE) (U : Opens F) (hU : G.support ⊆ U)

theorem image_disc_restrictOpens (v : Fin nV) :
    Subtype.val '' (G.restrictOpens U hU).disc v = G.disc v :=
  image_preimage_eq_of_subset (by
    rw [Subtype.range_coe]
    exact (G.disc_subset_support v).trans hU)

theorem image_strip_restrictOpens (e : Fin nE) {R : Set (ℝ × ℝ)}
    (hR : R ⊆ Icc 0 1 ×ˢ Icc (-1) 1) :
    Subtype.val '' ((G.restrictOpens U hU).strip e '' R) = G.strip e '' R := by
  rw [image_image]
  exact image_congr fun q hq => G.coe_restrictStrip U hU e (hR hq)

theorem image_end_restrictOpens (e : Fin nE) (b : Bool) :
    Subtype.val '' ((fun s => (G.restrictOpens U hU).strip e (if b then 1 else 0, s)) ''
      Icc (-1) 1) = (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 := by
  rw [image_image]
  exact image_congr fun s hs => G.coe_restrictStrip U hU e ⟨by cases b <;> simp, hs⟩

theorem coe_endPoint_restrictOpens (colour : Fin nE → ℕ) (e : Fin nE) (b : Bool)
    (k : Fin (colour e)) :
    ((G.restrictOpens U hU).endPoint colour e b k : F) = G.endPoint colour e b k :=
  G.coe_restrictStrip U hU e ⟨by cases b <;> simp, Ioo_subset_Icc_self (cableCentre_mem_Ioo k)⟩

theorem coe_diagramPoint_restrictOpens (colour : Fin nE → ℕ) (e : Fin nE)
    (a : Fin (colour e) ⊕ Fin (colour e)) :
    ((G.restrictOpens U hU).diagramPoint colour e a : F) = G.diagramPoint colour e a := by
  cases a <;> exact G.coe_endPoint_restrictOpens U hU colour e _ _

theorem image_vertexPoints_restrictOpens (colour : Fin nE → ℕ) (v : Fin nV) :
    Subtype.val '' (G.restrictOpens U hU).vertexPoints colour v = G.vertexPoints colour v := by
  ext x
  constructor
  · rintro ⟨_, ⟨h, hh, k, rfl⟩, rfl⟩
    exact ⟨h, hh, k, (G.coe_endPoint_restrictOpens U hU colour h.1 h.2 k).symm⟩
  · rintro ⟨h, hh, k, rfl⟩
    exact ⟨_, ⟨h, hh, k, rfl⟩, G.coe_endPoint_restrictOpens U hU colour h.1 h.2 k⟩

theorem image_pointSurface_restrictOpens :
    Subtype.val '' (G.restrictOpens U hU).pointSurface = G.pointSurface := by
  simp only [pointSurface, image_union, image_iUnion]
  refine congrArg₂ _ (iUnion_congr fun v => iUnion_congr fun _ =>
    G.image_disc_restrictOpens U hU v) (iUnion_congr fun e =>
      G.image_strip_restrictOpens U hU e Subset.rfl)

/-- **The states in an open subset are those in the surface.** -/
theorem isTangleState_restrictOpens_iff {colour : Fin nE → ℕ}
    {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set U} :
    (G.restrictOpens U hU).IsTangleState colour D C ↔
      G.IsTangleState colour D (Subtype.val '' C) := by
  have hv := Subtype.val_injective (p := fun x : F => x ∈ U)
  have hcomp : ∀ {S B : Set U} {S' B' : Set F} (x : U), Subtype.val '' S = S' →
      Subtype.val '' B = B' →
      Subtype.val '' (connectedComponentIn (C ∩ S) x ∩ B) =
        connectedComponentIn (Subtype.val '' C ∩ S') x ∩ B' := by
    rintro S B _ _ x rfl rfl
    rw [image_inter hv, Topology.IsEmbedding.subtypeVal.image_connectedComponentIn_eq,
      image_inter hv]
  have hpair : ∀ {Q : Set U} {x y : U}, Q = {x, y} ↔ Subtype.val '' Q = {(x : F), (y : F)} := by
    intro Q x y
    rw [← image_pair, hv.image_injective.eq_iff]
  have hall : ∀ {S : Set U} {S' : Set F} {q : F → Prop}, Subtype.val '' S = S' →
      ((∀ x ∈ C ∩ S, q x) ↔ ∀ x ∈ Subtype.val '' C ∩ S', q x) := by
    rintro S _ q rfl
    rw [← image_inter hv, forall_mem_image]
  refine and_congr ?_ (and_congr (forall₂_congr fun e b => ?_) (and_congr
    (forall_congr' fun e => ?_) (forall₂_congr fun v hv1 => ?_)))
  · rw [← G.image_pointSurface_restrictOpens U hU, image_subset_image_iff hv]
  · rw [← G.image_end_restrictOpens U hU, ← image_inter hv,
      show range (G.endPoint colour e b) =
        Subtype.val '' range ((G.restrictOpens U hU).endPoint colour e b) by
        rw [← range_comp]
        exact congrArg range (funext fun k =>
          (G.coe_endPoint_restrictOpens U hU colour e b k).symm), hv.image_injective.eq_iff]
  · have hd : Subtype.val '' range ((G.restrictOpens U hU).diagramPoint colour e) =
        range (G.diagramPoint colour e) := by
      rw [← range_comp]
      exact congrArg range (funext fun a => G.coe_diagramPoint_restrictOpens U hU colour e a)
    have hs := G.image_strip_restrictOpens U hU e Subset.rfl
    rw [← hall hs]
    refine forall₂_congr fun x hx => exists_congr fun a => ?_
    rw [← hcomp x hs hd, ← G.coe_diagramPoint_restrictOpens U hU,
      ← G.coe_diagramPoint_restrictOpens U hU]
    exact hpair
  · have hd := G.image_vertexPoints_restrictOpens U hU colour v
    have hs := G.image_disc_restrictOpens U hU v
    rw [← hall hs]
    refine forall₂_congr fun x hx => exists_congr fun h => and_congr_right fun _ =>
      exists_congr fun h' => and_congr_right fun _ => and_congr_right fun _ =>
        exists₂_congr fun k k' => ?_
    rw [← hcomp x hs hd, ← G.coe_endPoint_restrictOpens U hU,
      ← G.coe_endPoint_restrictOpens U hU]
    exact hpair

end Skein.StripGraph
