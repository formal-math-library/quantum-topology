/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.BandGraph.LoopElementCases
import Canon.Lemmas.MarkedSurface.BandGraph.LoopValue
import Canon.Lemmas.MarkedSurface.SnakeGraph.RealisationChart

/-!
# The element of a closed loop does not depend on the choices

All closed paths followed by the loops homotopic to one closed loop, which may cross itself, or to
its reverse, give one element of the field, for every seed. So a loop has at most one element, the same as its reverse
and as the loops homotopic to it, and a loop that follows some closed path has one.

## Main results

* `MarkedSurface.CrossingPath.FollowsLoop.exists_forall_sum_goodMatchings_eq`: one element solves
  the equations of all closed paths.
* `MarkedSurface.IsLoopElement.unique`: a loop has at most one element.
* `MarkedSurface.CrossingPath.FollowsLoop.existsUnique_isLoopElement`: a loop that follows a
  closed path has exactly one.
-/

open Set Cluster ClusterAlgebra
open scoped Manifold Classical

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {R : Realisation o T} {S₀ : SemifieldSeed P F ι}

/-- **One element solves the equations of all closed paths** that a closed loop or its reverse
or a loop homotopic to either follows. -/
theorem CrossingPath.FollowsLoop.exists_forall_sum_goodMatchings_eq {d₀ : ℕ}
    {c₀ : CrossingPath R.triangulation.side d₀} {ζ η₀ : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (hc₀ : c₀.FollowsLoop η₀) (hη₀ : ζ.Homotopic η₀) (S₀ : SemifieldSeed P F ι) :
    ∃ z : F, ∀ (ζ' : C(Circle, {x : S // x ∉ (↑M : Set S)})), (ζ' = ζ ∨ ∀ u, ζ' u = ζ u⁻¹) →
      ∀ (d : ℕ) (c : CrossingPath R.triangulation.side d)
        (η : C(Circle, {x : S // x ∉ (↑M : Set S)})) (_ : ζ'.Homotopic η) (hc : c.FollowsLoop η)
        (Pmin : Finset c.SnakeEdge) (J : Finset c.SnakeEdge → Finset (Fin d)),
        c.IsMinimalMatching Pmin → (∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) →
        ∃ s : P,
          (s : WithZero P) =
            ∑ Q ∈ c.goodMatchings, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P) ∧
          SemifieldSeed.coeff s * (∏ j, S₀.x (c.label j)) ≠ 0 ∧
          SemifieldSeed.coeff s * (∏ j, S₀.x (c.label j)) * z =
            ∑ Q ∈ c.goodMatchings,
              SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.goodWeight hc.1 S₀.x Q := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  have := L.isFareyAction
  let T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin R.faceCount)
      (ι ⊕ Fin R.segmentCount) := R.triangulation
  have : ConnectedSpace {x : S // x ∉ (↑M : Set S)} := connectedSpace_notMem M
  have : Finite (ι ⊕ Fin R.segmentCount) := T₀.finite_edges
  have : Finite ι := Finite.sum_left (β := Fin R.segmentCount)
  let _ : Fintype ι := Fintype.ofFinite ι
  have hs : Surface.SideLeTwo T₀.side := T₀.side_le_two
  let edge : ι ⊕ Fin R.segmentCount → Option ι := Sum.elim some fun _ => none
  obtain ⟨Mod⟩ := Farey.exists_cuspModel hs edge
    (FareySet.IdealTriangulation.reflTransGen_faceLinked_of_connectedSpace T₀)
    (⟨L.label_smul, L.exists_smul_eq, L.label_eq_none_of_isDiag, L.not_crosses, L.finite_crosses,
      L.exists_crosses, L.exists_three⟩ : FareySet.IdealTriangulation.IsLabelling G L.label) hπ
  let Ev : (Farey.sideChart hs edge).Evaluation P F := Farey.Chart.Evaluation.ofCluster
    FareySet.Development.next (Farey.partner T₀.side) FareySet.Development.next_next_next
    (Farey.partner_partner hs) (fun a => edge (T₀.side a.1 a.2))
    (fun a => congrArg edge (Farey.side_partner a)) S₀.y S₀.algebraicIndependent
  have hxv : ∀ e, Ev.toF ((Farey.sideChart hs edge).x e) =
      Sum.elim S₀.x (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    have hn : Ev.normalized ((Farey.sideChart hs edge).x e) =
        Sum.elim S₀.x (fun _ => 1) (T₀.side e.1 e.2) := by
      rcases h : T₀.side e.1 e.2 with i | i
      · exact Farey.Chart.Evaluation.normalized_x_ofCluster _ _ _ _ _ _ _ _
          (show edge (T₀.side e.1 e.2) = some i by rw [h]; rfl)
      · exact Farey.Chart.Evaluation.normalized_x_ofCluster_of_none _ _ _ _ _ _ _ _
          (show edge (T₀.side e.1 e.2) = none by rw [h]; rfl)
    simpa only [Farey.Chart.Evaluation.normalized, Ev.toP_x, map_one, div_one] using hn
  have hyv : ∀ e, Ev.toP ((Farey.sideChart hs edge).y e) =
      Sum.elim S₀.y (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    refine (Farey.Chart.Evaluation.toP_y_ofCluster _ _ _ _ _ _ _ _ _).trans ?_
    show (edge (T₀.side e.1 e.2)).elim 1 S₀.y = Sum.elim S₀.y (fun _ => 1) (T₀.side e.1 e.2)
    rcases T₀.side e.1 e.2 with i | i <;> rfl
  have hglue : ∀ {d : ℕ} (c : CrossingPath R.triangulation.side d) j,
      (Farey.sideChart hs edge).glue (c.exitDart j) = c.entryDart j := fun c j =>
    Farey.partner_eq_of_glued hs
      ⟨(c.side_exit j).trans (c.side_entry j).symm, c.exit_ne_entry j⟩
  refine ⟨c₀.loopVar Ev hc₀.1.1, fun ζ' hζ' d c η hη hc Pmin J hmin hJ => ?_⟩
  obtain ⟨s, hs', hsum⟩ :=
    c.exists_sum_eq_mul_loopVar Ev hc.1 hc.1.1 rfl (hglue c) hxv hyv hmin J hJ
  rw [hc₀.loopVar_eq Ev hη₀ hc hη hζ' hc₀.1.1 hc.1.1 rfl (hglue c₀) (hglue c) hπ hL Mod] at hsum
  refine ⟨s, hs', mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun j _ =>
    S₀.algebraicIndependent.ne_zero _), hsum⟩
  exact ((Group.isUnit s).map SemifieldSeed.coeff).ne_zero

/-- **A closed loop has at most one element**, which its reverse shares: neither the crossing
sequence, nor the starting point, nor the direction, nor the matchings' choices change it. -/
theorem IsLoopElement.unique_of_reverse {ζ ζ' : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (hζ : ζ' = ζ ∨ ∀ u, ζ' u = ζ u⁻¹) {k : ℕ} {z z' : F} (h : IsLoopElement R S₀ ζ k z)
    (h' : IsLoopElement R S₀ ζ' k z') : z' = z := by
  obtain ⟨hbd, h⟩ := h
  obtain ⟨-, h'⟩ := h'
  have hnull : ζ.Nullhomotopic ↔ ζ'.Nullhomotopic := by
    rcases hζ with rfl | hrev
    · rfl
    · have e : ζ' = ζ.comp ⟨Inv.inv, continuous_inv⟩ := ContinuousMap.ext hrev
      have e' : ζ = ζ'.comp ⟨Inv.inv, continuous_inv⟩ := ContinuousMap.ext fun u => by simp [hrev]
      exact ⟨fun hn => e ▸ hn.comp_left _, fun hn => e' ▸ hn.comp_left _⟩
  rcases h with ⟨hn, rfl⟩ | ⟨d, c, Pmin, J, s, hc, hP, hJ, hs, he⟩
  · exact (isLoopElement_iff_of_nullhomotopic hbd (hnull.1 hn) k z').1 ⟨hbd, h'⟩
  rcases h' with ⟨hn, -⟩ | ⟨d', c', Pmin', J', s', hc', hP', hJ', hs', he'⟩
  · obtain ⟨η, hη, hf⟩ := hc.1
    obtain ⟨x, hx⟩ := hnull.2 hn
    exact absurd ⟨x, hη.symm.trans hx⟩ hf.not_nullhomotopic
  obtain ⟨η, hη, hf⟩ := hc.1
  obtain ⟨η', hη', hf'⟩ := hc'.1
  obtain ⟨v, hv⟩ := hf.exists_forall_sum_goodMatchings_eq hη S₀
  obtain ⟨t, ht, hne, hsum⟩ := hv ζ (Or.inl rfl) d c η hη hf Pmin J hP hJ
  obtain ⟨t', ht', hne', hsum'⟩ := hv ζ' hζ d' c' η' hη' hf' Pmin' J' hP' hJ'
  obtain rfl : s = t := WithZero.coe_inj.1 (hs.trans ht.symm)
  obtain rfl : s' = t' := WithZero.coe_inj.1 (hs'.trans ht'.symm)
  rw [← hsum] at he
  rw [← hsum'] at he'
  rw [mul_left_cancel₀ hne (he.trans (mul_left_comm _ _ _)),
    mul_left_cancel₀ hne' (he'.trans (mul_left_comm _ _ _))]

/-- **A closed loop has at most one element.** -/
theorem IsLoopElement.unique {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} {k : ℕ} {z z' : F}
    (h : IsLoopElement R S₀ ζ k z) (h' : IsLoopElement R S₀ ζ k z') : z = z' :=
  (h.unique_of_reverse (Or.inl rfl) h').symm

/-- Homotopic closed loops have the same elements. -/
theorem IsLoopElement.of_homotopic {ζ ζ' : C(Circle, {x : S // x ∉ (↑M : Set S)})} {k : ℕ} {z : F}
    (h : IsLoopElement R S₀ ζ k z) (hζ : ζ.Homotopic ζ') : IsLoopElement R S₀ ζ' k z := by
  obtain ⟨hbd, ⟨⟨x, hx⟩, e⟩ | ⟨d, c, Pmin, J, s, hc, h⟩⟩ := h
  · exact ⟨hbd, Or.inl ⟨⟨x, hζ.symm.trans hx⟩, e⟩⟩
  have mv : ∀ {ξ ξ' : C(Circle, {x : S // x ∉ (↑M : Set S)})}, ξ.Homotopic ξ' → ∀ {n : ℕ}
      {q : CrossingPath R.triangulation.side n},
      (∃ η, ξ.Homotopic η ∧ q.FollowsLoop η) → ∃ η, ξ'.Homotopic η ∧ q.FollowsLoop η :=
    fun hh => fun ⟨η, hom, hq⟩ => ⟨η, hh.symm.trans hom, hq⟩
  exact ⟨hbd, Or.inr ⟨d, c, Pmin, J, s,
    ⟨mv hζ hc.1, fun d' c' h' => hc.2 d' c' (mv hζ.symm h')⟩, h⟩⟩

/-- **A loop that follows a closed path has exactly one element**, and any closed path that it
follows gives it, of least length or not. -/
theorem CrossingPath.FollowsLoop.existsUnique_isLoopElement {d₀ : ℕ}
    {c₀ : CrossingPath R.triangulation.side d₀} {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hc₀ : c₀.FollowsLoop ζ) (k : ℕ) :
    ∃! z : F, IsLoopElement R S₀ ζ k z := by
  obtain ⟨Pmin, hP, -⟩ := c₀.existsUnique_isMinimalMatching hc₀.1.1
  choose! J hJ using fun Q (hQ : Q ∈ c₀.goodMatchings) =>
    (c₀.existsUnique_isHeightSet hP (show c₀.IsPerfectMatching Q by
      simpa [CrossingPath.perfectMatchings] using (Finset.mem_filter.1 hQ).1)).exists
  obtain ⟨v, hv⟩ := hc₀.exists_forall_sum_goodMatchings_eq
    (ContinuousMap.Homotopic.refl ζ) S₀
  obtain ⟨s, hs, -, hsum⟩ := hv ζ (Or.inl rfl) _ c₀ ζ (.refl ζ) hc₀ Pmin J hP hJ
  refine existsUnique_of_exists_of_unique ⟨(-1) ^ k * v, hbd, Or.inr ⟨d₀, c₀, Pmin, J, s,
    ⟨⟨ζ, .refl ζ, hc₀⟩, fun _ _ ⟨_, hη, h⟩ => (hc₀.length_eq h hη).le⟩, hP, hJ, hs, ?_⟩⟩ fun _ _ h h' => h.unique h'
  rw [← hsum]
  ring

end MarkedSurface

end
