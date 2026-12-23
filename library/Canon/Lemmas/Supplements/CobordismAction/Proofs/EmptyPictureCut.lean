import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Base
import Canon.Lemmas.CobordismSingularities.NaturalHomotopy
import Canon.Lemmas.Supplements.CobordismAction.PictureBase
import Canon.Lemmas.Supplements.CobordismAction.Proofs.FilledModel
import Canon.Lemmas.Supplements.CobordismAction.Proofs.MotionEnds

/-!
# Nothing is cut out of the bordisms with empty pictures

When the strands and beads are cut out of the framed bordisms with the empty pictures, nothing
happens but that the positions are spread.

## Main definitions

* `Supplements.familyBordism d`: the framed bordisms under their families over a simplex.
* `Supplements.cutSpread len`: the motion that spreads the positions.

## Main results

* `Supplements.emptyPicture_cut`: nothing is cut out of the bordisms with empty pictures.
-/

open scoped Simplicial Topology
open CategoryTheory Bundle CobordismSingularities CobordismSingularities.Collar
  CobordismSingularities.Constancy HigherBord HigherFusion HigherCat

noncomputable section

namespace Supplements

variable {l m : ℕ} {len k : Fin 3 → ℕ}

/-- Outside of the core the collapse does nothing. -/
theorem regionCollapse_of_notMem {q : Fin 3 → ℝ} (h : q ∉ cutCore) : regionCollapse 1 q = q :=
  regionCollapse_of_le (by
    have : 3 / 4 < gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 := not_le.1 h
    linarith) 1

/-- Outside of the core the positions of the vectors of the region are zero. -/
theorem regionVector_of_notMem {q : Fin 3 → ℝ} (h : q ∉ cutCore) (ξ : Fin 3 → ℝ) :
    regionVector q ξ = (0, ξ) := by
  have hO : cutCoreᶜ ∈ 𝓝 q := isClosed_cutCore.isOpen_compl.mem_nhds h
  have h₁ : fderiv ℝ cutPosition q = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => ![1, 1, 1, 0, 0, 0, 0])
      (Filter.eventually_of_mem hO fun q' hq' => cutPosition_of_notMem hq'), fderiv_fun_const]
    rfl
  have h₂ : fderiv ℝ (regionCollapse 1) q = .id ℝ _ := by
    rw [Filter.EventuallyEq.fderiv_eq (f₁ := regionCollapse 1) (f := id)
      (Filter.eventually_of_mem hO fun _ => regionCollapse_of_notMem), fderiv_id]
  rw [regionVector, h₁, h₂]
  rfl

/-- The places of the positions after the cut, compared with those of the inclusion. -/
theorem frontShift_push (a : ℝ) (v : ℕ → ℝ) :
    frontShift 3 a (push (fun p => 8 * p + 7) v) =
      push (fun p => 8 * p + 10) v + fun i => if i < 3 then a else 0 := by
  have h₁ : Function.Injective fun p : ℕ => 8 * p + 10 := fun p q h => by
    have h : 8 * p + 10 = 8 * q + 10 := h
    omega
  have h₂ : Function.Injective fun p : ℕ => 8 * p + 7 := fun p q h => by
    have h : 8 * p + 7 = 8 * q + 7 := h
    omega
  funext i
  by_cases hp : i ∈ Set.range fun p => 8 * p + 10
  · obtain ⟨p, rfl⟩ := hp
    have h : ¬ 8 * p + 10 < 3 := by omega
    rw [Pi.add_apply, push_apply h₁, frontShift, if_neg h, if_neg h, add_zero]
    exact push_apply h₂ v p
  · rw [Pi.add_apply, push_apply_of_notMem hp, zero_add, frontShift]
    split_ifs with h
    · rfl
    · exact push_apply_of_notMem (fun ⟨p, hq⟩ => hp ⟨p, by
        have hq : 8 * p + 7 = i - 3 := hq
        change 8 * p + 10 = i
        omega⟩) v

/-- The points of the regular part of the cut region that lie outside of the core. -/
theorem mem_cutGraphs_zero_iff_of_notMem {z : (gapDatum len).toShape.Graph 0 l}
    (h : z.1.1.2.1 ∉ cutCore) : z ∈ cutGraphs len l 0 ↔
      z.1.1.1 = (fun i => if i < 3 then 1 else 0) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨WithTopology.toTopology ⊥ PUnit.unit, WithLp.toLp 2 z.1.2.2⟩ := by
  have e₁ : extendZero 7 ![1, 1, 1, 0, 0, 0, 0] = fun i => if i < 3 then 1 else 0 := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | i + 7 => simp [extendZero]
  have e₂ : extendZero 7 (0 : Fin 7 → ℝ) = 0 := funext fun i => by simp [extendZero]
  refine mem_cutGraphs_zero_iff.trans ⟨?_, ?_⟩
  · rintro ⟨q, ξ, -, -, f₁, f₂, f₃⟩
    obtain ⟨f₁, f₄⟩ := Prod.mk.inj f₁
    have hq : q ∉ cutCore := fun hq =>
      h (f₄ ▸ (regionCollapse_mem_cutCore_iff zero_le_one le_rfl).2 hq)
    obtain ⟨g₁, g₂⟩ := Prod.mk.inj (regionVector_of_notMem hq ξ)
    rw [g₁, g₂, cutFrame_of_notMem (f₄ ▸ h)] at f₃
    rw [g₁, g₂] at f₂
    rw [← f₁, ← f₂, ← f₃, cutPosition_of_notMem hq]
    exact ⟨e₁, e₂, rfl⟩
  · rintro ⟨f₁, f₂, f₃⟩
    obtain ⟨g₁, g₂⟩ := Prod.mk.inj (regionVector_of_notMem h z.1.2.2)
    refine ⟨z.1.1.2.1, z.1.2.2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cutPosition_of_notMem h]
      exact zero_le_one
    · rw [cutPosition_of_notMem h]
      exact zero_le_one
    · rw [cutPosition_of_notMem h, regionCollapse_of_notMem h, f₁, e₁]
    · rw [g₁, g₂, e₂, ← f₂]
    · rw [g₁, g₂, regionCollapse_of_notMem h, cutFrame_of_notMem h, f₃]
      rfl

/-- The regular part of a bordism without a picture, after the cut. -/
theorem baseChange_cutGraphs_zero_empty (G : Set (FramedGraph l)) :
    baseChange (fun p => 8 * p + 10) cutCore (cutGraphs len l 0) G ∅ =
      radialGraph 3 (fun _ => 1) '' (labelMap (gapDatum len).toShape PUnit.unit ''
        (spreadFrames (fun p => 8 * p + 7) (OrderHom.const _ 1) '' G)) := by
  have key : ∀ w : FramedGraph l, radialGraph 3 (fun _ => 1) (labelMap (gapDatum len).toShape
      PUnit.unit (spreadFrames (fun p => 8 * p + 7) (OrderHom.const _ 1) w)) =
      (((push (fun p => 8 * p + 10) w.1.1.1 + fun i => if i < 3 then 1 else 0, w.1.1.2),
        (push (fun p => 8 * p + 10) w.1.2.1, w.1.2.2)),
          ⟨WithTopology.toTopology ⊥ PUnit.unit, w.2.snd⟩) := fun w => by
    have h (v : ℕ → ℝ) : placePath (fun p => 8 * p + 7) (motionTime (OrderHom.const _ 1) w.1.1.2.2)
        v = push (fun p => 8 * p + 7) v := by
      rw [motionTime_one, placePath_one]
    rw [radialGraph_one]
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
    · exact (congrArg (frontShift 3 1) (h w.1.1.1)).trans (frontShift_push 1 _)
    · refine ((congrArg (frontShift 3 0) (h w.1.2.1)).trans (frontShift_push 0 _)).trans ?_
      simp only [ite_self]
      exact add_zero _
  rw [Set.image_image, Set.image_image]
  ext z
  constructor
  · rintro ⟨zM, hM, zU, hU, hI, e₁, e₂, e₃, e₄, e₅⟩
    have hI : zU.1.1.2.1 ∉ cutCore := hI.elim (fun ⟨_, h⟩ => h.elim) And.right
    obtain ⟨f₁, f₂, f₃⟩ := (mem_cutGraphs_zero_iff_of_notMem hI).1 hU
    refine ⟨zM, hM, (key zM).trans (Prod.ext (Prod.ext ?_ ?_) ?_).symm⟩
    · rw [e₃, f₁]
    · rw [e₄, f₂, add_zero]
    · rw [e₅, f₃, e₂]
      rfl
  · rintro ⟨zM, hM, h⟩
    have hq : ![1, 0, 0] ∉ cutCore := by
      have h : gapOffset 1 = 1 := by
        rw [gapOffset, round_eq_zero_iff.2 ⟨by norm_num, by norm_num⟩]
        norm_num
      change ¬ gapOffset 1 ^ 2 + gapOffset 0 ^ 2 ≤ 3 / 4
      nlinarith [sq_nonneg (gapOffset 0)]
    obtain rfl := (key zM).symm.trans h
    refine ⟨zM, hM, (((fun i => if i < 3 then 1 else 0, (![1, 0, 0], zM.1.1.2.2)),
      (0, frameValue zM)), ⟨WithTopology.toTopology ⊥ PUnit.unit, zM.2.snd⟩),
      (mem_cutGraphs_zero_iff_of_notMem hq).2 ⟨rfl, rfl, rfl⟩, Or.inr ⟨fun _ h => h.elim, hq⟩, rfl,
      rfl, rfl, ?_, rfl⟩
    rw [add_zero]

/-- The strands and beads lie over the core. -/
theorem mem_cutCore_of_mem_cutGraphs_succ {j : Fin 3}
    {z : (gapDatum len).toShape.Graph j.succ l} (hz : z ∈ cutGraphs len l j.succ) :
    z.1.1.2.1 ∈ cutCore := by
  match j with
  | 0 => exact hz.elim
  | 1 =>
    obtain ⟨v, t, -, -, -, e, -⟩ := mem_cutGraphs_two_iff.1 hz
    exact (Prod.mk.inj e).2 ▸ strandCurve_mem_cutCore v t
  | 2 =>
    obtain ⟨e, h, -⟩ := mem_cutGraphs_three_iff.1 hz
    exact (Prod.mk.inj h).2 ▸ beadPoint_mem_cutCore e

/-- The framings need not follow the empty pictures. -/
theorem follow_empty (θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1))
    (p : FramedTuple m k l) :
    (cutModel len).follow (.empty _ θ p) = .empty _ θ p :=
  PictureTuple.turned_eq_self _ (fun β => (cutModel len).motion.isFrameChange _
    ((PictureTuple.empty _ θ p).2 β)) (fun _ _ h => h.elim) fun _ _ h => h.elim

/-- The parts of a bordism without a picture, after the cut. -/
theorem cutTuple_empty (θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1))
    (p : FramedTuple m k l) : ((cutModel len).cutTuple (.empty _ θ p)).1 =
      (p.1.1, Fin.cases (motive := fun j => Fin m → Set ((gapDatum len).toShape.Graph j l))
        (fun β => radialGraph 3 (fun _ => 1) '' (labelMap (gapDatum len).toShape PUnit.unit ''
          (spreadFrames (fun p => 8 * p + 7) (OrderHom.const _ 1) '' p.1.2 β)))
        fun _ _ => ∅) := by
  refine Prod.ext rfl (funext fun j => funext fun β => ?_)
  change (cutModel len).cutGraph (.empty _ θ p) j β = _
  rw [RegionModel.cutGraph, follow_empty]
  induction j using Fin.cases with
  | zero =>
    have h : GraphInf.map θ ⁻¹' (cutModel len).graph 0 = cutGraphs len l 0 :=
      preimage_cutGraphs_zero _
    exact (congrArg (baseChange _ _ · _ _) h).trans (baseChange_cutGraphs_zero_empty (p.1.2 β))
  | succ j =>
    refine Set.eq_empty_of_forall_notMem ?_
    rintro z ⟨zM, -, zU, hU, hI, -⟩
    exact (hI.elim (fun ⟨_, h⟩ => h.elim) And.right : zU.1.1.2.1 ∉ cutCore)
      (mem_cutCore_of_mem_cutGraphs_succ (z := GraphInf.map θ zU) hU)

/-- The framed bordisms under their families over a simplex. -/
def familyBordism (d : ℕ) : familyGamma d ⟶ PBordFrGamma 3 3 where
  app m := { app := fun _ => CartesianMonoidalCategory.fst _ _ }

/-- The motion that spreads the positions as the map that cuts out the strands and beads does. -/
def cutSpread (len : Fin 3 → ℕ) : PictureMotion (Cell.standard len) :=
  spreadMotion _ (ι := fun p => 8 * p + 7) (fun p q h => by
    have h : 8 * p + 7 = 8 * q + 7 := h
    omega) fun p => by omega

/-- **Nothing is cut out of the bordisms with empty pictures**: their positions are spread. -/
theorem emptyPicture_cut :
    emptyPicture.app (PictureCell.mk (Cell.standard len)) ≫ (cutModel len).cut =
      emptyPicture.app (PictureCell.mk (Cell.standard len)) ≫ (cutSpread len).atVertex 1 ≫
        forgetPicture.app (PictureCell.mk (Cell.standard len)) ≫ familyBordism _ ≫
          (gapDatum len).baseInclusion PUnit.unit := by
  ext m P L q : 8
  exact Subtype.ext ((cutTuple_empty (baseOperator q.2) q.1).trans
    (baseInclusion_app (gapDatum len) PUnit.unit ((cutSpread len).move (OrderHom.const _ 1)
      (.empty _ (baseOperator q.2) q.1)).1.2.1).symm)

/-- The composites of the ends of a motion with other maps are homotopic. -/
theorem PictureMotion.areNaturallyHomotopic_comp {J : Cell} (M : PictureMotion J)
    {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (f : A ⟶ pictureGamma J)
    (g : pictureGamma J ⟶ B) :
    AreNaturallyHomotopic (Functor.uncurry.map (f ≫ M.atVertex 0 ≫ g))
      (Functor.uncurry.map (f ≫ M.atVertex 1 ≫ g)) := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact (M.areNaturallyHomotopic.postcomp _).precomp _

end Supplements
