import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ExteriorChart
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.HandleTubes

/-!
# The pieces of the model link of a Seifert decomposition

Inside a solid torus a chain is the core, a meridian circle of it, a meridian circle of that, and
so on, each with a tube. Solid tori about meridian circles of the unit circle, over small discs
of the disc, carry the chains and the handles.

## Main definitions

* `Canon.chainTube`, `Canon.closedChainTube`: the tubes of a chain in the solid torus;
* `Canon.blockTube`: the solid torus of a block in space;
* `Canon.SeifertPiece`, `Canon.pieceFraming`, `Canon.pieceCore`: the components of the model;
* `Canon.IsBlockPlacing`: the conditions on the discs of the blocks.
-/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate

namespace Canon

/-- The tube of a meridian circle of the core of the solid torus. -/
def meridianTube (q : Circle × ℂ) : Circle × ℂ := exchangeCircles (q.1, 1 / 2 + conj q.2 / 8)

/-- A thin tube about the core of the solid torus. -/
def coreTube (q : Circle × ℂ) : Circle × ℂ := (q.1, q.2 / 8)

/-- The tube of the `k`-th member of a chain in the solid torus, from zero. -/
def chainTube (k : ℕ) : Circle × ℂ → Circle × ℂ := meridianTube^[k] ∘ coreTube

theorem norm_meridianTube_snd_le {q : Circle × ℂ} {r : ℝ} (hq : ‖q.2‖ ≤ r) :
    ‖(meridianTube q).2‖ ≤ 1 / 2 + r / 8 := by
  have h : ‖(meridianTube q).2‖ = ‖1 / 2 + conj q.2 / 8‖ := by
    simp [meridianTube, exchangeCircles, Circle.norm_coe]
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_one, Complex.norm_ofNat, norm_conj, Complex.norm_ofNat]
  linarith

theorem norm_meridianTube_iterate_snd_lt (k : ℕ) {q : Circle × ℂ} (hq : ‖q.2‖ < 1) :
    ‖(meridianTube^[k] q).2‖ < 1 := by
  induction k with
  | zero => exact hq
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    linarith [norm_meridianTube_snd_le ih.le]

theorem norm_chainTube_snd_lt (k : ℕ) {q : Circle × ℂ} (hq : ‖q.2‖ ≤ 2) :
    ‖(chainTube k q).2‖ < 1 :=
  norm_meridianTube_iterate_snd_lt k (by
    simp only [coreTube, norm_div, Complex.norm_ofNat]
    linarith)

/-- The closed tube of a member of a chain. -/
def closedChainTube (k : ℕ) (p : SolidTorus) : SolidTorus :=
  ((chainTube k (p.1, p.2)).1, ⟨(chainTube k (p.1, p.2)).2, mem_closedBall_zero_iff.2
    (norm_chainTube_snd_lt k ((mem_closedBall_zero_iff.1 p.2.2).trans one_le_two)).le⟩)

theorem closedChainTube_mem_openPart (k : ℕ) (p : SolidTorus) :
    closedChainTube k p ∈ SolidTorus.openPart :=
  norm_chainTube_snd_lt k ((mem_closedBall_zero_iff.1 p.2.2).trans one_le_two)

/-- The turn of the discs of the solid torus `c` times along the circle. -/
def solidTwist (c : ℤ) (p : SolidTorus) : SolidTorus :=
  (p.1, ⟨((p.1 ^ c : Circle) : ℂ) * p.2, mem_closedBall_zero_iff.2 (by simpa [Circle.norm_coe] using mem_closedBall_zero_iff.1 p.2.2)⟩)

/-- The solid torus of meridian circles of the unit circle over the disc about `y`. -/
def blockTube (y : ℂ) (ρ : ℝ) (q : Circle × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  exteriorChart (q.1, y + ρ * q.2)

/-- The components of the model: the centre, the members of the chains, two for each handle. -/
abbrev SeifertPiece (cs : List (List ℤ)) (h : ℕ) : Type :=
  Unit ⊕ ((Σ i : Fin cs.length, Fin (cs.get i).length) ⊕ Fin h × Fin 2)

variable {cs : List (List ℤ)} {h : ℕ}

/-- The framings of the components of the model. -/
def pieceFraming : SeifertPiece cs h → ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun x => (cs.get x.1)[x.2]) fun _ => 0)

/-- The components of the model in space over discs about the points `y`, of which there are one
for each chain, one to spare and one for each handle. -/
def pieceCore (y : Fin (cs.length + 1 + h) → ℂ) (ρ : ℝ) :
    SeifertPiece cs h → Set (EuclideanSpace ℝ (Fin 3)) :=
  Sum.elim (fun _ => range fun z : Circle => !₂[(z : ℂ).re, (z : ℂ).im, 0])
    (Sum.elim
      (fun x => range fun z : Circle =>
        blockTube (y (Fin.castAdd h x.1.castSucc)) ρ (chainTube x.2 (z, 0)))
      fun x => range fun z : Circle =>
        blockTube (y (Fin.natAdd (cs.length + 1) x.1)) ρ
          (SeifertHandle.placing (SeifertHandle.curve x.2 z)))

/-- The discs of radius twice `ρ` about the points are disjoint and inside the punctured disc. -/
structure IsBlockPlacing {ι : Type*} (y : ι → ℂ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  disjoint : Pairwise fun i j => Disjoint (closedBall (y i) (2 * ρ)) (closedBall (y j) (2 * ρ))
  ne_zero : ∀ i, (0 : ℂ) ∉ closedBall (y i) (2 * ρ)
  subset_ball : ∀ i, closedBall (y i) (2 * ρ) ⊆ ball 0 1

theorem IsBlockPlacing.mem_chartDomain {ι : Type*} {y : ι → ℂ} {ρ : ℝ} (hy : IsBlockPlacing y ρ)
    (i : ι) (z : Circle) {x : ℂ} (hx : ‖x‖ ≤ 2) : (z, y i + ρ * x) ∈ chartDomain := by
  have hm : y i + ρ * x ∈ closedBall (y i) (2 * ρ) := by
    rw [mem_closedBall_iff_norm]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy.pos]
    nlinarith [hy.pos]
  exact ⟨fun e => hy.ne_zero i (e ▸ hm), mem_ball_zero_iff.1 (hy.subset_ball i hm)⟩

end Canon

end
