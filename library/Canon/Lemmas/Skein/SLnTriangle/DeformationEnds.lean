/-
The ends of a family of webs.
-/
import Canon.Lemmas.Skein.SLnTriangle.EndDirection
import Canon.Lemmas.Skein.SLnWeb.EndPoints
import Canon.Skein.SLn.Stated

/-!
# The ends of a family of webs

In a continuous family of drawings of `n`-webs with `n ≥ 2` an end stays on the walls or in the
interior, and on a connected wall the order of the heights of two ends is constant.

## Main results

* `Skein.SLnTriangle.mem_boundary_iff_of_family`: ends stay on the walls.
* `Skein.SLnTriangle.height_lt_of_family`: the order of heights is constant.
* `Skein.SLnTriangle.exists_webStates_eq`: states on given parameters.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SLnTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n nC nE : ℕ}
  {c : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- The ends of a continuous family move continuously. -/
theorem continuous_endFrame_family
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1))
    (x : Fin nE × Bool) : Continuous fun u => (endFrame (e u) x).proj := by
  have h := (he x.1).continuousOn.comp (f := fun u : ℝ => (u, endTime x.2))
    ((continuous_id.prodMk continuous_const).continuousOn (s := univ))
    fun u _ => ⟨trivial, endTime_mem_Icc x.2⟩
  exact continuousOn_univ.1 h

/-- **An end stays on the walls or in the interior.** -/
theorem mem_boundary_iff_of_family (hn : 2 ≤ n)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u))
    (hx : ∀ x, Continuous fun u => (endFrame (e u) x).proj) (x : Fin nE × Bool) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (endFrame (e u) x).proj.1 ∈ (𝓡∂ 2).boundary S ↔
      (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary S :=
  ⟨fun h => boundary_of_family hn hp hx hu h (left_mem_Icc.2 zero_le_one),
    fun h => boundary_of_family hn hp hx (left_mem_Icc.2 zero_le_one) h hu⟩

/-- A continuous function without zeros on the unit interval keeps its sign. -/
theorem neg_iff_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, f u ≠ 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : f u < 0 ↔ f 0 < 0 := by
  have h0 := h 0 (left_mem_Icc.2 zero_le_one)
  have hu0 := h u hu
  constructor <;> intro hlt <;> by_contra hge
  · obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' hu.1 hf.continuousOn
      ⟨hlt.le, le_of_not_gt hge⟩
    exact h t ⟨ht.1, ht.2.trans hu.2⟩ ht'
  · obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hu.1 hf.continuousOn
      ⟨hlt.le, le_of_not_gt hge⟩
    exact h t ⟨ht.1, ht.2.trans hu.2⟩ ht'

/-- **The order of the heights of two ends on a connected wall is constant.** -/
theorem height_lt_of_family (hn : 2 ≤ n) (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u))
    (hx : ∀ x, Continuous fun u => (endFrame (e u) x).proj)
    (hS : IsPreconnected ((𝓡∂ 2).boundary S)) {x y : Fin nE × Bool}
    (hbx : (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary S)
    (hby : (endFrame (e 0) y).proj.1 ∈ (𝓡∂ 2).boundary S) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (endFrame (e u) x).proj.2 < (endFrame (e u) y).proj.2 ↔
      (endFrame (e 0) x).proj.2 < (endFrame (e 0) y).proj.2 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hbx' := boundary_of_family hn hp hx h0 hbx hu
  have hby' := boundary_of_family hn hp hx h0 hby hu
  exact ⟨fun h => Skein.height_lt_of_family hn hp hx hu hbx' hby'
      (connectedComponentIn_eq (hS.subset_connectedComponentIn hbx' subset_rfl hby')) h h0,
    fun h => Skein.height_lt_of_family hn hp hx h0 hbx hby
      (connectedComponentIn_eq (hS.subset_connectedComponentIn hbx subset_rfl hby)) h hu⟩

/-- A web with the same oriented framed points has its states on the same parameters. -/
theorem exists_webStates_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n nC nE : ℕ}
    {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hp : IsWebParam n c e)
    (s : Fin nE → Bool → Fin n) {W : FramedWeb I S n} (hW : W.frames = webFrames c e) :
    ∃ t : Fin nE → Bool → Fin n, W.states = webStates e t := by
  obtain ⟨nC', nE', c', e', s', hp', hf', -, hs'⟩ := W.exists_param
  have heq : webFrames c e = webFrames c' e' := hW.symm.trans hf'
  classical
  refine ⟨fun j b => if hb : (endFrame e (j, b)).proj.1 ∈ I.boundary S then
    s' (exists_endFrame_eq hp hp' heq hb).choose.1 (exists_endFrame_eq hp hp' heq hb).choose.2
    else s j b, ?_⟩
  rw [hs']
  funext k
  ext p
  constructor
  · rintro ⟨hb, x', rfl, hk⟩
    obtain ⟨x, hx, -⟩ := exists_endFrame_eq hp' hp heq.symm hb
    have hbx : (endFrame e x).proj.1 ∈ I.boundary S := hx ▸ hb
    refine ⟨hb, x, hx, ?_⟩
    simp only [dif_pos hbx]
    obtain ⟨h1, -⟩ := (exists_endFrame_eq hp hp' heq hbx).choose_spec
    have h2 := h1.trans hx
    have he' : (exists_endFrame_eq hp hp' heq hbx).choose = x' :=
      hp'.2.2.2.2.2.2.1 _ x' (by rw [h2]; exact hb) hb (by rw [h2]) (by rw [h2])
    rw [he']
    exact hk
  · rintro ⟨hb, x, rfl, hk⟩
    simp only [dif_pos hb] at hk
    obtain ⟨h1, -⟩ := (exists_endFrame_eq hp hp' heq hb).choose_spec
    exact ⟨hb, _, h1, hk⟩

end Skein.SLnTriangle
