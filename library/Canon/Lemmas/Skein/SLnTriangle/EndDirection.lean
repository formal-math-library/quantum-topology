/-
The ends of a web on the walls and their directions are determined by its oriented framed points.
-/
import Canon.Lemmas.Skein.SLnCut.EndDirection

/-!
# The ends on the walls

Two systems of circles and edges with the same oriented framed points have the same ends on the
walls, each of them a tail in both or a head in both.

## Main results

* `Skein.SLnTriangle.exists_endFrame_eq`: the ends on the walls and their directions agree.
* `Skein.SLnTriangle.exists_endFrame_eq_of_agree`: the same outside a closed set, from the framed
  points there.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.SLnTriangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [T2Space S] {n nC nE nC' nE' : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {c' : Fin nC' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e' : Fin nE' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **Circles and edges with the same oriented framed points outside a closed set have the same
ends on the walls outside it, with the same directions.** -/
theorem exists_endFrame_eq_of_agree (h : IsWebParam n c e) (h' : IsWebParam n c' e')
    {B : Set (S × ℝ)} (hB : IsClosed B)
    (heq : webFrames c e \ pairsOver B = webFrames c' e' \ pairsOver B) {x : Fin nE × Bool}
    (hb : (endFrame e x).proj.1 ∈ I.boundary S) (hx : (endFrame e x).proj ∉ B) :
    ∃ x' : Fin nE' × Bool, (endFrame e' x').proj = (endFrame e x).proj ∧ x'.2 = x.2 := by
  obtain ⟨j, b⟩ := x
  have hm : (⟨(endFrame e (j, b)).proj, _, _⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈
      webFrames c e \ pairsOver B :=
    ⟨Or.inr (mem_iUnion.2 ⟨j, endTime b, endTime_mem_Icc b, 1, 1, 0, one_pos, one_pos, rfl⟩), hx⟩
  rw [heq] at hm
  rcases hm.1 with hm | hm <;> obtain ⟨l, t, ht, a, r, d, -, -, he⟩ := mem_iUnion.1 hm
  · have hpt : (endFrame e (j, b)).proj = (c' l t).proj := congrArg Sigma.fst he
    exact (disjoint_left.1 I.disjoint_interior_boundary ((h'.1 l).2.2 t) (hpt ▸ hb)).elim
  obtain ⟨b', rfl⟩ : ∃ b', t = endTime b' := by
    by_contra hne
    push Not at hne
    have hpt : (endFrame e (j, b)).proj = (e' l t).proj := congrArg Sigma.fst he
    exact disjoint_left.1 I.disjoint_interior_boundary
      ((h'.2.1 l).2 t ⟨lt_of_le_of_ne ht.1 (hne false).symm, lt_of_le_of_ne ht.2 (hne true)⟩)
      (hpt ▸ hb)
  have hp : (endFrame e' (l, b')).proj = (endFrame e (j, b)).proj := (congrArg Sigma.fst he).symm
  refine ⟨(l, b'), hp, (h'.snd_eq_of_eventually_tangentPairMap h (J := id) ?_ mdifferentiableAt_id
    hp.symm (by rw [hp]; exact hb)).symm⟩
  filter_upwards [hB.isOpen_compl.mem_nhds hx] with p hpB w hw hwp
  have : tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) (id : S × ℝ → S × ℝ) w = w := by
    obtain ⟨q, u, v⟩ := w
    simp only [tangentPairMap, mfderiv_id]
    rfl
  rw [this]
  have hwB : w ∈ webFrames c e \ pairsOver B := ⟨hw, fun hB' => hpB (hwp ▸ hB')⟩
  rw [heq] at hwB
  exact hwB.1

/-- **Circles and edges with the same oriented framed points have the same ends on the walls,
with the same directions.** -/
theorem exists_endFrame_eq (h : IsWebParam n c e) (h' : IsWebParam n c' e')
    (heq : webFrames c e = webFrames c' e') {x : Fin nE × Bool}
    (hb : (endFrame e x).proj.1 ∈ I.boundary S) :
    ∃ x' : Fin nE' × Bool, (endFrame e' x').proj = (endFrame e x).proj ∧ x'.2 = x.2 :=
  exists_endFrame_eq_of_agree h h' isClosed_empty (by rw [heq]) hb (notMem_empty _)

end Skein.SLnTriangle
