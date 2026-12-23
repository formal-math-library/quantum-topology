import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscLoop
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Sets that carry a class lie in no ball

A map to the circle that is one off a chart ball has a lift. So when each point off an open set of
an irreducible manifold lies in a connected set off it that carries a class, spheres bound balls in
the open set.

## Main definitions

* `Canon.Chartwise.CarriesClass`

## Main results

* `Canon.exists_lift_of_eq_one_off_ball`
* `Canon.Chartwise.SpheresBoundBalls.of_carriesClass`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A map to the circle that is one off a chart ball has a continuous lift. -/
theorem exists_lift_of_eq_one_off_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (hE : 1 < Module.rank ℝ E) (Φ : OpenPartialHomeomorph M E)
    (hΦ : Φ.target = univ) (g : C(M, Circle)) (hg : ∀ x ∉ Φ.symm '' ball 0 1, g x = 1) :
    ∃ θ : C(M, ℝ), ∀ x, Circle.exp (θ x) = g x := by
  classical
  have hΦc : Continuous Φ.symm := by
    simpa [hΦ, ← continuousOn_univ] using Φ.continuousOn_symm
  have hΦi : Function.Injective Φ.symm := fun a b h =>
    Φ.symm.injOn (show a ∈ Φ.symm.source by simp [hΦ]) (show b ∈ Φ.symm.source by simp [hΦ]) h
  obtain ⟨b, hb⟩ : ∃ b, Circle.exp b = g (Φ.symm 0) := ⟨_, Circle.exp_arg _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (g.comp ⟨Φ.symm, hΦc⟩) 0 b hb
  -- the lift is constant outside the open ball
  set S : Set E := (ball 0 1)ᶜ
  have hS : IsPreconnected S := by
    have : S = (fun p : ℝ × E => p.1 • p.2) '' (Ici (1 : ℝ) ×ˢ sphere 0 1) := by
      ext w
      refine ⟨fun hw => ?_, ?_⟩
      · have hn : 1 ≤ ‖w‖ := by simpa [S] using hw
        have h0 : ‖w‖ ≠ 0 := (zero_lt_one.trans_le hn).ne'
        refine ⟨(‖w‖, ‖w‖⁻¹ • w), ⟨hn, ?_⟩, ?_⟩
        · simp [norm_smul, h0]
        · simp [smul_smul, h0]
      · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
        have ht' : (1 : ℝ) ≤ t := ht
        simp [S, norm_smul, mem_sphere_zero_iff_norm.1 hu, abs_of_pos (zero_lt_one.trans_le ht'),
          ht']
    rw [this]
    exact (isPreconnected_Ici.prod (isPreconnected_sphere hE 0 1)).image _ (by fun_prop)
  have hone : ∀ w ∈ S, Circle.exp (L w) = 1 := fun w hw => by
    refine (congrFun hL w).trans (hg _ ?_)
    rintro ⟨v, hv, he⟩
    exact hw (hΦi he ▸ hv)
  obtain ⟨e, he⟩ : ∃ e : E, 1 ≤ ‖e‖ := by
    have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
    obtain ⟨e, he⟩ := NormedSpace.exists_lt_norm ℝ E 1
    exact ⟨e, he.le⟩
  have heS : e ∈ S := by simpa [S] using he
  have hconst : ∀ w ∈ S, L w = L e := by
    intro w hw
    refine hS.constant_of_mapsTo (T := Circle.exp ⁻¹' {1}) ⟨(Circle.isCoveringMap_exp 1).1⟩
      L.continuous.continuousOn hone hw heS
  have hclosed : IsClosed (Φ.symm '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hΦc).isClosed
  refine ⟨⟨fun x => if x ∈ Φ.source then L (Φ x) - L e else 0, ?_⟩, fun x => ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ Φ.source
    · refine ((L.continuous.continuousAt.comp (Φ.continuousAt hx)).sub
        (continuousAt_const (y := L e))).congr ?_
      filter_upwards [Φ.open_source.mem_nhds hx] with y hy
      simp [hy]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      have hxc : x ∉ Φ.symm '' closedBall 0 1 := fun ⟨v, _, hv⟩ => hx
        (hv ▸ Φ.map_target (hΦ ▸ mem_univ v))
      filter_upwards [hclosed.isOpen_compl.mem_nhds hxc] with y hy
      split_ifs with hys
      · refine (sub_eq_zero.2 (hconst _ fun hb => hy ⟨Φ y, ball_subset_closedBall hb, ?_⟩)).symm
        exact Φ.left_inv hys
      · rfl
  · show Circle.exp (if x ∈ Φ.source then L (Φ x) - L e else 0) = g x
    split_ifs with hx
    · rw [Circle.exp_sub, hone e heS, div_one]
      refine (congrFun hL _).trans ?_
      show g (Φ.symm (Φ x)) = g x
      rw [Φ.left_inv hx]
    · rw [Circle.exp_zero]
      exact (hg x fun ⟨v, _, hv⟩ => hx (hv ▸ Φ.map_target (hΦ ▸ mem_univ v))).symm

namespace Chartwise

/-- Every open set around the set carries a map to the circle without lift that is one off it. -/
def CarriesClass (C : Set M) : Prop :=
  ∀ U : Set M, IsOpen U → C ⊆ U → ∃ g : C(M, Circle), (∀ x ∉ U, g x = 1) ∧
    ¬ ∃ θ : C(M, ℝ), ∀ x, Circle.exp (θ x) = g x

omit [T2Space M] in
/-- A larger set carries the classes of a smaller one. -/
theorem CarriesClass.mono {C C' : Set M} (h : CarriesClass C) (hC : C ⊆ C') : CarriesClass C' :=
  fun U hU hC' => h U hU (hC.trans hC')

omit [T2Space M] in
/-- Classes off an open set pass to a smaller one when each point between them is joined, off the
smaller one, to the outside of the larger one or to a set that carries a class. -/
theorem carriesClass_component_of_subset {O O' : Set M} (hsub : O' ⊆ O)
    (hO : ∀ y ∉ O, CarriesClass (connectedComponentIn Oᶜ y))
    (hjoin : ∀ y ∈ O, y ∉ O' → (connectedComponentIn O'ᶜ y ∩ Oᶜ).Nonempty ∨
      CarriesClass (connectedComponentIn O'ᶜ y)) :
    ∀ y ∉ O', CarriesClass (connectedComponentIn O'ᶜ y) := by
  have out : ∀ y ∉ O', ∀ z ∈ connectedComponentIn O'ᶜ y ∩ Oᶜ,
      CarriesClass (connectedComponentIn O'ᶜ y) := fun y _ z hz =>
    (hO z hz.2).mono (by
      rw [connectedComponentIn_eq hz.1]
      exact connectedComponentIn_mono z (compl_subset_compl.2 hsub))
  intro y hy
  by_cases hyO : y ∈ O
  · exact (hjoin y hyO hy).elim (fun ⟨z, hz⟩ => out y hy z hz) id
  · exact out y hy y ⟨mem_connectedComponentIn hy, hyO⟩

/-- In a manifold in which spheres bound balls they do so in an open set when each component off
it carries a class. -/
theorem SpheresBoundBalls.of_carriesClass [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P O : Set M} (hb : SpheresBoundBalls P) (hO : O ⊆ P)
    (h : ∀ y ∉ O, CarriesClass (connectedComponentIn Oᶜ y)) : SpheresBoundBalls O :=
  hb.of_not_subset_ball hO fun y _ hyO =>
    ⟨connectedComponentIn Oᶜ y, isPreconnected_connectedComponentIn,
      mem_connectedComponentIn hyO,
      disjoint_left.2 fun z hz => connectedComponentIn_subset Oᶜ y hz,
      fun Φ hΦ _ hin =>
        let ⟨g, hg, hlift⟩ := h y hyO _ (Φ.symm.isOpen_image_of_subset_source isOpen_ball
          (fun z _ => show z ∈ Φ.target from hΦ ▸ mem_univ z)) hin
        hlift (exists_lift_of_eq_one_off_ball
          (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) Φ hΦ g hg)⟩

end Chartwise

end Canon

end
