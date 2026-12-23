/-
Partial families of conically smooth isomorphisms.
-/
import Canon.Lemmas.Topology.Conical.DisjointUnionFamily

/-!
# Partial families of conically smooth isomorphisms

A partial family over a normed space `E` is an open partial homeomorphism of `E × Y` over `E`
which is a conically smooth family both ways.  Partial families compose fibrewise, have
inverses, pull back along smooth maps of the parameters and restrict to open sets.

## Main definitions

* `Topology.PartialFamily E Y`, with `fn`, `refl`, `symm`, `trans`, `pullback`, `restr`.
-/

open Set Filter

noncomputable section

namespace Topology

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Y : ConicallySmoothStratifiedSpace)

/-- A partial homeomorphism of `E × Y` over `E` which is a conically smooth family, and whose
inverse is one. -/
structure PartialFamily extends OpenPartialHomeomorph (E × Y.carrier) (E × Y.carrier) where
  /-- The parameter is kept. -/
  fst_apply' : ∀ z ∈ source, (toFun z).1 = z.1
  /-- The map is a smooth family. -/
  smooth' : IsConicallySmoothFamilyOn E source fun z => (toFun z).2
  /-- The inverse is a smooth family. -/
  smooth_symm' : IsConicallySmoothFamilyOn E target fun z => (invFun z).2

variable {E Y}
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']

namespace PartialFamily

/-- The component in `Y`. -/
def fn (H : PartialFamily E Y) (z : E × Y.carrier) : Y.carrier :=
  (H.toOpenPartialHomeomorph z).2

theorem apply_eq (H : PartialFamily E Y) {z : E × Y.carrier} (hz : z ∈ H.source) :
    H.toOpenPartialHomeomorph z = (z.1, H.fn z) :=
  Prod.ext (H.fst_apply' z hz) rfl

theorem mk_fn_mem_target (H : PartialFamily E Y) {z : E × Y.carrier} (hz : z ∈ H.source) :
    (z.1, H.fn z) ∈ H.target :=
  H.apply_eq hz ▸ H.toOpenPartialHomeomorph.map_source hz

theorem continuousOn_fn (H : PartialFamily E Y) : ContinuousOn H.fn H.source :=
  continuous_snd.comp_continuousOn H.toOpenPartialHomeomorph.continuousOn

theorem smooth (H : PartialFamily E Y) : IsConicallySmoothFamilyOn E H.source H.fn :=
  H.smooth'

/-- The inverse family. -/
protected def symm (H : PartialFamily E Y) : PartialFamily E Y where
  toOpenPartialHomeomorph := H.toOpenPartialHomeomorph.symm
  fst_apply' z hz := by
    have h := H.fst_apply' _ (H.toOpenPartialHomeomorph.map_target hz)
    rw [show H.toFun (H.toOpenPartialHomeomorph.symm z) = z from
      H.toOpenPartialHomeomorph.right_inv hz] at h
    exact h.symm
  smooth' := H.smooth_symm'
  smooth_symm' := H.smooth'

@[simp] theorem symm_source (H : PartialFamily E Y) : H.symm.source = H.target := rfl

@[simp] theorem symm_target (H : PartialFamily E Y) : H.symm.target = H.source := rfl

@[simp] theorem symm_symm (H : PartialFamily E Y) : H.symm.symm = H := rfl

theorem symm_fn_fn (H : PartialFamily E Y) {z : E × Y.carrier} (hz : z ∈ H.source) :
    H.symm.fn (z.1, H.fn z) = z.2 := by
  rw [← H.apply_eq hz]
  exact congrArg Prod.snd (H.toOpenPartialHomeomorph.left_inv hz)

theorem fn_symm_fn (H : PartialFamily E Y) {z : E × Y.carrier} (hz : z ∈ H.target) :
    H.fn (z.1, H.symm.fn z) = z.2 :=
  H.symm.symm_fn_fn hz

theorem mk_symm_fn_mem_source (H : PartialFamily E Y) {z : E × Y.carrier} (hz : z ∈ H.target) :
    (z.1, H.symm.fn z) ∈ H.source :=
  H.symm.mk_fn_mem_target hz

/-- Two points of a fibre with the same image are equal. -/
theorem eq_of_fn_eq (H : PartialFamily E Y) {e : E} {y y' : Y.carrier} (hy : (e, y) ∈ H.source)
    (hy' : (e, y') ∈ H.source) (h : H.fn (e, y) = H.fn (e, y')) : y = y' := by
  have h1 := H.symm_fn_fn hy
  have h2 := H.symm_fn_fn hy'
  simp only [h] at h1
  exact h1.symm.trans h2

/-- Composition: first `G`, then `H`. -/
protected def trans (G H : PartialFamily E Y) : PartialFamily E Y where
  toOpenPartialHomeomorph := G.toOpenPartialHomeomorph.trans H.toOpenPartialHomeomorph
  fst_apply' z hz := (H.fst_apply' _ hz.2).trans (G.fst_apply' z hz.1)
  smooth' := (H.smooth.comp (G.smooth.mono inter_subset_left)
    (G.continuousOn_fn.mono inter_subset_left) fun _ hz => G.apply_eq hz.1 ▸ hz.2).congr
      fun _ hz => congrArg H.fn (G.apply_eq hz.1)
  smooth_symm' := (G.symm.smooth.comp (H.symm.smooth.mono inter_subset_left)
    (H.symm.continuousOn_fn.mono inter_subset_left) fun z hz =>
      H.symm.apply_eq (z := z) hz.1 ▸ hz.2).congr
      fun _ hz => congrArg G.symm.fn (H.symm.apply_eq hz.1)

theorem mem_trans_source {G H : PartialFamily E Y} {z : E × Y.carrier} :
    z ∈ (G.trans H).source ↔ z ∈ G.source ∧ (z.1, G.fn z) ∈ H.source :=
  and_congr_right fun hz => by
    show G.toOpenPartialHomeomorph z ∈ H.source ↔ _
    rw [G.apply_eq hz]

theorem fn_trans {G H : PartialFamily E Y} {z : E × Y.carrier} (hz : z ∈ G.source) :
    (G.trans H).fn z = H.fn (z.1, G.fn z) :=
  congrArg H.fn (G.apply_eq hz)

theorem symm_trans (G H : PartialFamily E Y) : (G.trans H).symm = H.symm.trans G.symm := rfl

variable (E Y) in
/-- The identity family. -/
protected def refl : PartialFamily E Y where
  toOpenPartialHomeomorph := OpenPartialHomeomorph.refl _
  fst_apply' _ _ := rfl
  smooth' := isConicallySmoothFamilyOn_snd _
  smooth_symm' := isConicallySmoothFamilyOn_snd _

@[simp] theorem refl_fn (z : E × Y.carrier) : (PartialFamily.refl E Y).fn z = z.2 := rfl

@[simp] theorem refl_source : (PartialFamily.refl E Y).source = univ := rfl

/-- Restriction to an open set. -/
protected def restr (H : PartialFamily E Y) {U : Set (E × Y.carrier)} (hU : IsOpen U) :
    PartialFamily E Y where
  toOpenPartialHomeomorph := H.toOpenPartialHomeomorph.restrOpen U hU
  fst_apply' z hz := H.fst_apply' z hz.1
  smooth' := H.smooth.mono inter_subset_left
  smooth_symm' := H.symm.smooth.mono inter_subset_left

@[simp] theorem restr_fn (H : PartialFamily E Y) {U : Set (E × Y.carrier)} (hU : IsOpen U)
    (z : E × Y.carrier) : (H.restr hU).fn z = H.fn z := rfl

@[simp] theorem restr_source (H : PartialFamily E Y) {U : Set (E × Y.carrier)} (hU : IsOpen U) :
    (H.restr hU).source = H.source ∩ U := rfl

/-- Pullback along a smooth map of the parameters. -/
def pullback (H : PartialFamily E Y) (A : E' → E) (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    PartialFamily E' Y where
  toFun z := (z.1, H.fn (A z.1, z.2))
  invFun z := (z.1, H.symm.fn (A z.1, z.2))
  source := (fun z : E' × Y.carrier => (A z.1, z.2)) ⁻¹' H.source
  target := (fun z : E' × Y.carrier => (A z.1, z.2)) ⁻¹' H.target
  map_source' _ hz := H.mk_fn_mem_target hz
  map_target' _ hz := H.mk_symm_fn_mem_source hz
  left_inv' _ hz := Prod.ext rfl (H.symm_fn_fn hz)
  right_inv' _ hz := Prod.ext rfl (H.fn_symm_fn hz)
  open_source :=
    H.open_source.preimage ((hA.continuous.comp continuous_fst).prodMk continuous_snd)
  open_target :=
    H.open_target.preimage ((hA.continuous.comp continuous_fst).prodMk continuous_snd)
  continuousOn_toFun := continuousOn_fst.prodMk (H.continuousOn_fn.comp
    ((hA.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn fun _ hz => hz)
  continuousOn_invFun := continuousOn_fst.prodMk (H.symm.continuousOn_fn.comp
    ((hA.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn fun _ hz => hz)
  fst_apply' _ _ := rfl
  smooth' := H.smooth.pullback hA
  smooth_symm' := H.symm.smooth.pullback hA

@[simp] theorem pullback_fn (H : PartialFamily E Y) {A : E' → E} (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (z : E' × Y.carrier) : (H.pullback A hA).fn z = H.fn (A z.1, z.2) := rfl

theorem mem_pullback_source (H : PartialFamily E Y) {A : E' → E} (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    {z : E' × Y.carrier} : z ∈ (H.pullback A hA).source ↔ (A z.1, z.2) ∈ H.source := Iff.rfl

theorem symm_pullback (H : PartialFamily E Y) {A : E' → E} (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    (H.pullback A hA).symm = H.symm.pullback A hA := rfl

end PartialFamily

end Topology
