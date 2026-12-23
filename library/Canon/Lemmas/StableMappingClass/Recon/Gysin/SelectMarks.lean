/-
Keeping some of the marks of smooth curves and of framed curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Components
import Canon.Lemmas.StableMappingClass.Recon.Framed.Basic
import Mathlib.Logic.Small.Set

/-!
# Keeping some of the marks

An injection of marks makes a smooth curve with fewer marks, on the same surface, out of a smooth
curve, as long as enough marks stay for stability.  It does so for families and for framed
curves, keeping the vectors at the marks that stay, so it gives a continuous map of the spaces of
framed curves, equivariant for the tori of scalars.  The moduli spaces form small types.

## Main definitions

* `StableMappingClass.Recon.selectMarks`, `StableMappingClass.Recon.FramedModuli.select`.

## Main results

* `StableMappingClass.Recon.FramedModuli.select_smul`, `StableMappingClass.Recon.small_moduli`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n k d : ℕ}

/-- A smooth curve with some of its marks, on the same surface. -/
def selectMarks (C : StableNodalCurve g n) (hC : C.nodes = 0) {ι : Fin k → Fin n}
    (hι : Injective ι) (hk : 2 < 2 * g + k) : StableNodalCurve g k where
  carrier := C.carrier
  topologicalSpace := C.topologicalSpace
  chartedSpace := C.chartedSpace
  riemannSurface := C.riemannSurface
  compactSpace := C.compactSpace
  nodes := C.nodes
  node := C.node
  mark := C.mark ∘ ι
  injective_branch := C.injective_branch
  injective_mark := C.injective_mark.comp hι
  mark_ne_branch := fun i => C.mark_ne_branch (ι i)
  connected := C.connected
  genus_eq := C.genus_eq
  stable := fun x _ => by
    obtain ⟨hu, hg⟩ := genus_connectedComponent_eq hC x
    have he : Nat.card {i // (C.mark ∘ ι) i ∈ connectedComponent x} = k := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i => hu ▸ mem_univ _), Nat.card_fin]
    rw [hg, he]
    omega

/-- A family with some of its marks. -/
def BallFamilyData.selectMarks (B : BallFamilyData g n d) {ι : Fin k → Fin n} (hι : Injective ι)
    (hk : 2 < 2 * g + k) : BallFamilyData g k d where
  curve b := Recon.selectMarks (B.curve b) (B.nodes_eq b) hι hk
  nodes_eq := B.nodes_eq
  total := B.total
  proj := B.proj
  sect j := B.sect (ι j)
  incl := B.incl
  range_proj := B.range_proj
  mdifferentiable_proj := B.mdifferentiable_proj
  surjective_mfderiv := B.surjective_mfderiv
  isCompact_preimage := B.isCompact_preimage
  isSection_sect j := B.isSection_sect (ι j)
  isFibre_incl b :=
    let ⟨h₁, h₂, h₃, h₄, h₅⟩ := B.isFibre_incl b
    ⟨h₁, h₂, h₃, h₄, fun j => h₅ (ι j)⟩

/-- The vectors of a framed family at some of the marks. -/
def Framing.selectMarks {B : BallFamilyData g n d} (v : Framing B) {ι : Fin k → Fin n}
    (hι : Injective ι) (hk : 2 < 2 * g + k) : Framing (B.selectMarks hι hk) where
  vector b j := v.vector b (ι j)
  vector_ne b j := v.vector_ne b (ι j)
  continuous_vector j := v.continuous_vector (ι j)

/-- A framed curve with some of its marks and their vectors. -/
def FramedCurve.select (X : FramedCurve g n) {ι : Fin k → Fin n} (hι : Injective ι)
    (hk : 2 < 2 * g + k) : FramedCurve g k :=
  ⟨selectMarks X.curve X.nodes_eq hι hk, X.nodes_eq, X.vector ∘ ι, fun j => X.vector_ne (ι j)⟩

namespace FramedModuli

/-- Keeping some of the marks and their vectors. -/
def select {ι : Fin k → Fin n} (hι : Injective ι) (hk : 2 < 2 * g + k) :
    C(FramedModuli g n, FramedModuli g k) where
  toFun x := Quotient.liftOn x (fun X => mk (X.select hι hk)) fun _ _ ⟨e, he⟩ =>
    mk_eq_mk_iff.2 ⟨e, ⟨he.1.1, fun j => he.1.2 (ι j)⟩, fun j => he.2 (ι j)⟩
  continuous_toFun := continuous_iff.2 fun _ _ v => continuous_classMap (v.selectMarks hι hk)

/-- Keeping marks is equivariant. -/
theorem select_smul {ι : Fin k → Fin n} (hι : Injective ι) (hk : 2 < 2 * g + k)
    (t : Fin n → ℂˣ) (x : FramedModuli g n) :
    select hι hk (t • x) = (t ∘ ι) • select hι hk x :=
  Quotient.inductionOn x fun _ => rfl

end FramedModuli

/-- **The classes of stable curves of a stable type form a small type.** -/
theorem small_moduli (hg : 2 < 2 * g + n) : Small.{0} (StableNodalCurve.Moduli g n) := by
  have := compactSpace_moduli g n
  choose c hc using exists_chart_centred (g := g) (n := n) hg
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x => (c x).toFun '' (c x).source)
    fun x => by
      have h := image_mem_map (m := (c x).toFun) ((c x).isOpen_source.mem_nhds (c x).zero_mem)
      rwa [← (c x).nhds_eq_map (c x).zero_mem, hc x] at h
  refine small_of_surjective
    (f := fun a : Σ x : (s : Set (StableNodalCurve.Moduli g n)), (c x.1).source =>
      (c a.1.1).toFun a.2.1) fun y => ?_
  obtain ⟨x, hx, w, hw, rfl⟩ := mem_iUnion₂.1 (hs.ge (mem_univ y))
  exact ⟨⟨⟨x, hx⟩, ⟨w, hw⟩⟩, rfl⟩

end StableMappingClass.Recon
