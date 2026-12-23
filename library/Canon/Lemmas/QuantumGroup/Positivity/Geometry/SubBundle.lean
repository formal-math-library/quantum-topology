/-
Sub bundles of a trivial bundle over the atlas of the flags.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.NodeLine
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Levi

/-!
# Sub bundles given by echelon frames

A sub bundle of the trivial bundle with fibre the functions on the coordinates is given by
holomorphic echelon frames in the charts that have one space at every point.  The nodes, the
whole blocks and the zero space are such sub bundles.  The class of a sub bundle is the form
`dd^c log` of the norm of its minors.

* `HodgeRiemann.Configuration.EchelonBundle`, its `curvature`
* `HodgeRiemann.Configuration.IsValid.nodeBundle`, `HodgeRiemann.Configuration.IsValid.blockBundle`
* `HodgeRiemann.Configuration.IsValid.zeroBundle`
-/

open Finset
open scoped ContDiff

noncomputable section

namespace HodgeRiemann

/-- A constant has Levi form zero. -/
theorem ddForm_const {d : ℕ} (a : ℝ) (z : Fin d → ℂ) : ddForm (fun _ => a) z = 0 := by
  have hd : dcForm (fun _ : Fin d → ℂ => a) = fun _ => (0 : Form d) := funext fun y => by
    rw [dcForm, fderiv_fun_const]
    exact map_zero _
  change Form.extD (dcForm fun _ => a) z = 0
  rw [hd]
  exact Form.extD_const 0

namespace Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}

/-- A sub bundle given by holomorphic echelon frames over the atlas of the flags. -/
structure EchelonBundle (h : c.IsValid) (hn : c.IsNested) where
  /-- The rank. -/
  rank : ℕ
  /-- The coordinates of the echelon frame in a chart. -/
  coords : c.PickIndex → Finset X
  /-- A numbering of the coordinates. -/
  numbering : ∀ σ, Fin rank ≃ coords σ
  /-- The frame in a chart. -/
  frame : c.PickIndex → (Fin c.nodeDim → ℂ) → X → X → ℂ
  contDiff_frame : ∀ σ a x, ContDiff ℂ ∞ fun u => frame σ u a x
  isEchelon : ∀ σ u, IsEchelon (coords σ) (frame σ u)
  compatible : ∀ σ τ, ∀ u ∈ (h.nodeAtlas hn).dom σ τ,
    echelonSpace (coords τ) (frame τ ((h.nodeAtlas hn).trans σ τ u)) =
      echelonSpace (coords σ) (frame σ u)

namespace EchelonBundle

variable {h : c.IsValid} {hn : c.IsNested} (B : EchelonBundle h hn)

/-- The space of the sub bundle at a point of a chart. -/
def space (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) : Submodule ℂ (X → ℂ) :=
  echelonSpace (B.coords σ) (B.frame σ u)

/-- The frame vectors by their numbers. -/
def vectors (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) : Fin B.rank → X → ℂ :=
  fun i => B.frame σ u (B.numbering σ i)

theorem span_vectors (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    Submodule.span ℂ (Set.range (B.vectors σ u)) = B.space σ u := by
  refine le_antisymm (Submodule.span_le.2 ?_) (echelonSpace_le fun a ha =>
    Submodule.subset_span ⟨(B.numbering σ).symm ⟨a, ha⟩, by simp [vectors]⟩)
  rintro _ ⟨i, rfl⟩
  exact (B.isEchelon σ u).mem (B.numbering σ i).2

theorem space_trans {σ τ : c.PickIndex} {u : Fin c.nodeDim → ℂ}
    (hu : u ∈ (h.nodeAtlas hn).dom σ τ) :
    B.space τ ((h.nodeAtlas hn).trans σ τ u) = B.space σ u :=
  B.compatible σ τ u hu

/-- The vector of minors of the sub bundle. -/
def minors (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) : (Fin B.rank → X) → ℂ :=
  tupleMinor (B.vectors σ u)

theorem vectors_apply_numbering (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) (i j : Fin B.rank) :
    B.vectors σ u i (B.numbering σ j) = (1 : Matrix (Fin B.rank) (Fin B.rank) ℂ) i j := by
  rw [vectors, B.isEchelon σ u _ (B.numbering σ i).2 _ (B.numbering σ j).2, Pi.single_apply,
    Matrix.one_apply]
  exact if_congr (Subtype.coe_inj.trans ((B.numbering σ).injective.eq_iff.trans eq_comm)) rfl rfl

theorem minors_numbering (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    B.minors σ u (fun i => (B.numbering σ i : X)) = 1 := by
  rw [minors, tupleMinor, show (Matrix.of fun i j => B.vectors σ u i (B.numbering σ j : X)) = 1
    from Matrix.ext fun i j => B.vectors_apply_numbering σ u i j, Matrix.det_one]

theorem minors_ne_zero (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) : B.minors σ u ≠ 0 := fun h0 =>
  one_ne_zero (B.minors_numbering σ u ▸ congrFun h0 _)

theorem contDiff_minors (σ : c.PickIndex) : ContDiff ℂ ∞ (B.minors σ) := by
  refine contDiff_pi.2 fun f => ?_
  simp only [minors, tupleMinor, Matrix.det_apply']
  exact ContDiff.sum fun π _ => contDiff_const.mul
    (contDiff_prod fun i _ => B.contDiff_frame σ _ _)

/-- The class of the sub bundle. -/
def curvature (σ : c.PickIndex) : (Fin c.nodeDim → ℂ) → Form c.nodeDim :=
  fsForm (B.minors σ)

/-- A sub bundle with constant minors has class zero. -/
theorem curvature_eq_zero_of_const (hB : ∀ σ u, B.minors σ u = B.minors σ 0) :
    B.curvature = 0 := by
  funext σ z
  rw [curvature, show B.minors σ = fun _ => B.minors σ 0 from funext (hB σ)]
  exact ddForm_const _ z

end EchelonBundle

/-- The sub bundle of a node. -/
def IsValid.nodeBundle (h : c.IsValid) (hn : c.IsNested) (r : Fin c.numNodes) :
    EchelonBundle h hn where
  rank := c.kernelCard r
  coords σ := c.kernel σ.1 r
  numbering σ := h.kernelNumbering σ r
  frame σ u := h.chartFrame σ u r
  contDiff_frame σ a x := h.contDiff_chartFrame σ r a x
  isEchelon σ _ := isEchelon_frame σ.2 r
  compatible _ _ _ hu := congrFun (h.nodeSpace_trans hn hu) r

/-- The trivial sub bundle of a block. -/
def IsValid.blockBundle (h : c.IsValid) (hn : c.IsNested) (v : V) : EchelonBundle h hn where
  rank := (c.blockSet v).card
  coords _ := c.blockSet v
  numbering _ := (c.blockSet v).equivFin.symm
  frame _ _ a := Pi.single a 1
  contDiff_frame _ _ _ := contDiff_const
  isEchelon _ _ := isEchelon_single _
  compatible _ _ _ _ := rfl

theorem IsValid.curvature_blockBundle (h : c.IsValid) (hn : c.IsNested) (v : V) :
    (h.blockBundle hn v).curvature = 0 :=
  EchelonBundle.curvature_eq_zero_of_const _ fun _ _ => rfl

/-- The zero sub bundle. -/
def IsValid.zeroBundle (h : c.IsValid) (hn : c.IsNested) : EchelonBundle h hn where
  rank := 0
  coords _ := ∅
  numbering _ := (Finset.equivFinOfCardEq (Finset.card_empty (α := X))).symm
  frame _ _ _ := 0
  contDiff_frame _ _ _ := contDiff_const
  isEchelon _ _ a ha := absurd ha (Finset.notMem_empty a)
  compatible _ _ _ _ := rfl

end Configuration

end HodgeRiemann
