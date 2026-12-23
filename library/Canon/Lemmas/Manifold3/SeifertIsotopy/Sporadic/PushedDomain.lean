/-
The pushed projection of lifts near a level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ArcChain
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushedPath
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Pushed projections of lifts

The points of the cover whose pushes stay between two heights form a domain on which the pushed
projection to a level off the knot is continuous, so it takes homotopic paths to homotopic ones.
Pushing less and less joins the projection of a lift to its pushed projection.

## Main definitions

* `Manifold3.SeifertIsotopy.pushDomain`
* `Manifold3.SeifertIsotopy.IsPushed.push`

## Main results

* `Manifold3.SeifertIsotopy.isHomotopicOff_of_square`
* `Manifold3.SeifertIsotopy.IsPushed.isHomotopicOff_lift`
-/

open Set Function Filter Topology Port
open scoped Manifold unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- **A square whose points, two corners apart, are off `P`**: one side is homotopic off `P` to
the other three. -/
theorem isHomotopicOff_of_square {Y : Type*} [TopologicalSpace Y] {P : Set Y} (G : C(I × I, Y))
    {a b a' b' : Y} (p : Path a b) (q : Path a' b') (l : Path a a') (m : Path b b')
    (hp : ∀ u, p u = G (0, u)) (hq : ∀ u, q u = G (1, u)) (hl : ∀ s, l s = G (s, 0))
    (hm : ∀ s, m s = G (s, 1))
    (hG : ∀ s u : I, (0 < s ∨ (0 < u ∧ u < 1)) → G (s, u) ∉ P) :
    IsHomotopicOff P ((l.trans q).trans m.symm) p := by
  let L : Path ((0, 0) : I × I) (1, 0) :=
    ⟨⟨fun s => (s, 0), by fun_prop⟩, rfl, rfl⟩
  let Q : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun u => (1, u), by fun_prop⟩, rfl, rfl⟩
  let R : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun s => (s, 1), by fun_prop⟩, rfl, rfl⟩
  set γ := (L.trans Q).trans R.symm with hγ
  have hγG : ∀ v, ((l.trans q).trans m.symm) v = G (γ v) := fun v => by
    simp only [hγ, Path.trans_apply, Path.symm_apply]
    split_ifs
    exacts [hl _, hq _, hm _]
  have hγ' : ∀ v : I, 0 < v → v < 1 →
      0 < (γ v).1 ∨ (0 < (γ v).2 ∧ (γ v).2 < 1) := fun v h0 h1 => by
    have h0' : (0 : ℝ) < v := h0
    have h1' : (v : ℝ) < 1 := h1
    simp only [hγ, Path.trans_apply, Path.symm_apply]
    split_ifs with e1 e2
    · exact Or.inl (show (0 : ℝ) < 2 * (2 * (v : ℝ)) by linarith)
    · exact Or.inl zero_lt_one
    · exact Or.inl (show (0 : ℝ) < 1 - (2 * (v : ℝ) - 1) by linarith)
  have hmem : ∀ (r : I) (x y : I), (1 - (r : ℝ)) * x + r * y ∈ Icc (0 : ℝ) 1 := fun r x y =>
    (convex_Icc (0 : ℝ) 1) x.2 y.2 (by linarith [r.2.2]) r.2.1 (by ring)
  let F : I × I → I × I := fun z =>
    (⟨_, hmem z.1 (γ z.2).1 0⟩, ⟨_, hmem z.1 (γ z.2).2 z.2⟩)
  have hF : Continuous F := by fun_prop
  refine ⟨{ toFun := fun z => G (F z)
            continuous_toFun := G.continuous.comp hF
            map_zero_left := fun v => ?_
            map_one_left := fun v => ?_
            prop' := fun r v hv => ?_ }, fun r v h0 h1 => hG _ _ ?_⟩
  · rw [show F (0, v) = γ v from Prod.ext (Subtype.ext (by simp [F])) (Subtype.ext (by simp [F]))]
    exact (hγG v).symm
  · rw [show F (1, v) = (0, v) from
      Prod.ext (Subtype.ext (by simp [F])) (Subtype.ext (by simp [F]))]
    exact (hp v).symm
  · have hF' : F (r, v) = γ v := by
      rcases hv with rfl | rfl
      all_goals
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
          simp [F]
    show G (F (r, v)) = _
    rw [hF']
    exact (hγG v).symm
  · have hr0 : (0 : ℝ) ≤ r := r.2.1
    by_cases hr : r = 0
    · subst hr
      have he : F (0, v) = γ v :=
        Prod.ext (Subtype.ext (by simp [F])) (Subtype.ext (by simp [F]))
      have := hγ' v h0 h1
      rw [← he] at this
      exact this
    have hr' : (0 : ℝ) < r := lt_of_le_of_ne hr0 fun he => hr (Subtype.ext he.symm)
    have h0' : (0 : ℝ) < v := h0
    have h1' : (v : ℝ) < 1 := h1
    refine Or.inr ⟨show (0 : ℝ) < (1 - (r : ℝ)) * (γ v).2 + r * v from ?_,
      show (1 - (r : ℝ)) * (γ v).2 + r * v < (1 : ℝ) from ?_⟩
    · nlinarith [(γ v).2.2.1, r.2.2, mul_pos hr' h0']
    · nlinarith [(γ v).2.2.2, r.2.2, mul_pos hr' (sub_pos.2 h1')]

theorem dist_coverLerp_le (r : I) (x y : Cover) : dist (coverLerp r x y) x ≤ dist y x := by
  simp only [coverLerp, Prod.dist_eq, Subtype.dist_eq, dist_eq_norm]
  refine max_le_max ?_ ?_
  · rw [show (1 - (r : ℝ)) * x.1 + r * y.1 - x.1 = r * (y.1 - x.1) by ring, norm_mul,
      Real.norm_of_nonneg r.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) r.2.2
  · rw [show (1 - (r : ℝ)) • (x.2 : ℂ) + (r : ℝ) • (y.2 : ℂ) - (x.2 : ℂ) =
      (r : ℝ) • ((y.2 : ℂ) - x.2) by module, norm_smul, Real.norm_of_nonneg r.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) r.2.2

variable {M : Type} [TopologicalSpace M]

/-- The points whose pushes by parts of the radius up to `η` have heights in `[c, d]`. -/
def pushDomain (h : M → ℝ) (Φ : C(SolidTorus, M)) (c d : ℝ) (η : I) : Set Cover :=
  {x | ∀ η' ≤ η, h (pushPoint Φ η' x) ∈ Icc c d}

theorem shift_mem_pushDomain_iff {h : M → ℝ} {Φ : C(SolidTorus, M)} {c d : ℝ} {η : I} {k : ℤ}
    {x : Cover} : shift k x ∈ pushDomain h Φ c d η ↔ x ∈ pushDomain h Φ c d η := by
  simp only [pushDomain, mem_ofPred_eq, pushPoint_shift]

theorem pushPoint_notMem {γ : ℝ → M} {Φ : C(SolidTorus, M)}
    (hoff : ∀ x ∈ openSolidTorus, Φ x ∉ range γ) {η' : I} (hη' : 0 < η') (x : Cover) :
    pushPoint Φ η' x ∉ range γ :=
  hoff _ (coverMap_shrinkCover_mem hη' x)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M}
  {c d t : ℝ} {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh t' : ℤ} {η : I}

namespace IsPushed

variable (hp : IsPushed h γ Θ c d t Φ b sh t' η) (hoff : ∀ x ∈ openSolidTorus, Φ x ∉ range γ)
include hp hoff

/-- The pushed projection of the domain to the level off the knot. -/
def push : C(↥(pushDomain h Φ c d η), LevelOff h γ t) where
  toFun x := ⟨⟨pushProj h Θ t Φ η x, hp.flow.height_levelProj hp.level (x.2 η le_rfl)⟩,
    fun hm => pushPoint_notMem hoff hp.pos x
      ((hp.flow.levelProj_mem_range_iff hp.level (x.2 η le_rfl)).1 hm)⟩
  continuous_toFun :=
    (((hp.flow.continuous_levelProj hp.continuous).comp
      ((pushPoint Φ η).continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

omit hoff in
theorem mem_pushDomain (k l : ℤ) (s : I) : shift k (b l s) ∈ pushDomain h Φ c d η :=
  shift_mem_pushDomain_iff.2 fun η' hη' => hp.height η' hη' l s

theorem push_shift {x : Cover} (k : ℤ) (hx : x ∈ pushDomain h Φ c d η) :
    hp.push hoff ⟨shift k x, shift_mem_pushDomain_iff.2 hx⟩ = hp.push hoff ⟨x, hx⟩ :=
  Subtype.ext (Subtype.ext (congrArg (levelProj h Θ t) (pushPoint_shift Φ η k x)))

theorem push_base (k l : ℤ) :
    hp.push hoff ⟨shift k (b l 0), hp.mem_pushDomain k l 0⟩ = hp.base l :=
  Subtype.ext (Subtype.ext (congrArg (levelProj h Θ t) (pushPoint_shift Φ η k (b l 0))))

/-- **Pushing less and less.** If the inner points of a lift from one beginning of an arc to
another are off the knot, then its projection is homotopic off the knot to the pushed one
continued by the germs. -/
theorem isHomotopicOff_lift {l l' k : ℤ} (Y : Path (b l 0) (shift k (b l' 0)))
    (hY : ∀ s, Y s ∈ pushDomain h Φ c d η)
    (hYoff : ∀ s : I, 0 < s → s < 1 → Φ (coverMap (Y s)) ∉ range γ)
    (g : Path (hp.base l) (hp.base l')) (hg : ∀ s, g s = hp.push hoff ⟨Y s, hY s⟩)
    (p : Path (hp.corner l) (hp.corner l'))
    (hpY : ∀ s, (p s : M) = levelProj h Θ t (Φ (coverMap (Y s)))) :
    IsHomotopicOff {y : {y : M // h y = t} | (y : M) ∈ range γ}
      (((hp.germ l).trans (g.map continuous_subtype_val)).trans (hp.germ l').symm) p := by
  have hle : ∀ s : I, s * η ≤ η := fun s => mul_le_of_le_one_left η.2.1 s.2.2
  have hsh : Continuous fun z : I × Cover => shrinkCover (z.1 * η) z.2 := by
    show Continuous fun z : I × Cover => ((z.2.1, _) : Cover)
    refine continuous_snd.fst.prodMk (Continuous.subtype_mk ?_ _)
    fun_prop
  let G : C(I × I, {y : M // h y = t}) :=
    ⟨fun z => ⟨pushProj h Θ t Φ (z.1 * η) (Y z.2),
      hp.flow.height_levelProj hp.level (hY z.2 _ (hle z.1))⟩,
      (((hp.flow.continuous_levelProj hp.continuous).comp ((Φ.continuous.comp
        coverMap.continuous).comp (hsh.comp (f := fun z : I × I => (z.1, Y z.2))
          (continuous_fst.prodMk (Y.continuous.comp continuous_snd)))))).subtype_mk _⟩
  refine isHomotopicOff_of_square G p (g.map continuous_subtype_val) (hp.germ l) (hp.germ l')
    (fun u => Subtype.ext ?_) (fun u => Subtype.ext ?_) (fun s => Subtype.ext ?_)
    (fun s => Subtype.ext ?_) fun s u hsu hm => ?_
  · show (p u : M) = pushProj h Θ t Φ (0 * η) (Y u)
    rw [hpY, zero_mul, pushProj, pushPoint]
    simp [shrinkCover_zero]
  · show ((g u : {y : M // h y = t}) : M) = pushProj h Θ t Φ (1 * η) (Y u)
    rw [hg, one_mul]
    rfl
  · show pushProj h Θ t Φ (s * η) (b l 0) = pushProj h Θ t Φ (s * η) (Y 0)
    rw [Y.source]
  · show pushProj h Θ t Φ (s * η) (b l' 0) = pushProj h Θ t Φ (s * η) (Y 1)
    rw [Y.target, pushProj, pushProj, pushPoint_shift]
  · have hm' := (hp.flow.levelProj_mem_range_iff hp.level (hY u _ (hle s))).1 hm
    by_cases hs : 0 < s
    · exact pushPoint_notMem hoff
        (mul_pos (show (0 : ℝ) < s from hs) (show (0 : ℝ) < η from hp.pos)) (Y u) hm'
    · obtain rfl : s = 0 := le_antisymm (not_lt.1 hs) s.2.1
      obtain ⟨h0, h1⟩ := hsu.resolve_left hs
      rw [zero_mul, pushPoint] at hm'
      simp only [ContinuousMap.comp_apply, shrinkCover_zero] at hm'
      exact hYoff u h0 h1 hm'

end IsPushed

end Manifold3.SeifertIsotopy

end
