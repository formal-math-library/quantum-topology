import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.ProductOrientation
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Orientations of products with a translation-invariant factor

Let `N` be a connected manifold whose coordinate changes are identities, with a constant
orientation. Every orientation of a product `F × N` is the product of an orientation of `F` and
that one.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology ContDiff

namespace Canon

/-- A linear identity preserving two orientations makes them equal. -/
theorem eq_of_preservesOrientation_id {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {a b : Orientation ℝ E (Fin (finrank ℝ E))}
    (h : PreservesOrientation LinearMap.id a b) : a = b := by
  rcases b.eq_or_eq_neg a (Fintype.card_fin _) with e | e
  · exact e.symm
  · subst e
    exact absurd h (preservesOrientation_id a).not_neg

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I 1 F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] [PreconnectedSpace N]

/-- An orientation of a product with a connected factor with trivial coordinate changes and
constant orientation splits off that factor. -/
theorem ManifoldOrientation.exists_prod_eq (o' : ManifoldOrientation J N) (t₀ : N)
    (hN : ∀ s t u : N, tangentCoordChange J s t u = ContinuousLinearMap.id ℝ E')
    (hht : ∀ t, o'.orient t = o'.orient t₀)
    (oc : ManifoldOrientation (I.prod J) (F × N)) :
    ∃ o : ManifoldOrientation I F, o.prod o' = oc := by
  set h₀ := o'.orient t₀
  have hsplit : ∀ b : Orientation ℝ (E × E') (Fin (finrank ℝ (E × E'))),
      ∃ a, prodOrientation a h₀ = b := fun b => by
    have a₀ : Orientation ℝ E (Fin (finrank ℝ E)) := (finBasis ℝ E).orientation
    rcases (prodOrientation a₀ h₀).eq_or_eq_neg b (Fintype.card_fin _) with h | h
    · exact ⟨a₀, h⟩
    · exact ⟨-a₀, (prodOrientation_neg_left a₀ h₀).trans ((congrArg Neg.neg h).trans (neg_neg b))⟩
  choose a ha using fun x : F => hsplit (oc.orient (x, t₀))
  let o : ManifoldOrientation I F :=
    { orient := a
      eventually_preserves := fun x => by
        have hc : ContinuousAt (fun y : F => (y, t₀)) x :=
          (continuous_id.prodMk continuous_const).continuousAt
        filter_upwards [hc.eventually (oc.eventually_preserves (x, t₀)),
          (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy hys
        rw [ManifoldOrientation.tangentCoordChange_prod
            ⟨mem_chart_source H y, mem_chart_source H' t₀⟩ ⟨hys, mem_chart_source H' t₀⟩,
          hN] at hy
        rcases preservesOrientation_or_neg (o := a y) (o' := a x)
            (A := (tangentCoordChange I y x y).toLinearMap) ⟨fun v w e => by
              have := congrArg (tangentCoordChange I x y y) e
              erw [tangentCoordChange_symm hys (mem_chart_source H y),
                tangentCoordChange_symm hys (mem_chart_source H y)] at this
              exact this,
            fun v => ⟨tangentCoordChange I x y y v,
              tangentCoordChange_symm (mem_chart_source H y) hys v⟩⟩ with h | h
        · exact h
        · have h2 := h.prodMap (preservesOrientation_id h₀)
          rw [prodOrientation_neg_left, ha, ha] at h2
          exact absurd h2 hy.not_neg }
  refine ⟨o, ManifoldOrientation.ext (funext fun p => ?_)⟩
  show prodOrientation (a p.1) (o'.orient p.2) = oc.orient p
  rw [hht, ha]
  have hloc : IsLocallyConstant fun t : N => oc.orient (p.1, t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    have hc : ContinuousAt (fun s : N => (p.1, s)) t :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hc.eventually (oc.eventually_preserves (p.1, t)),
      (chartAt H' t).open_source.mem_nhds (mem_chart_source H' t)] with s hs hss
    rw [ManifoldOrientation.tangentCoordChange_prod (p := (p.1, s)) (q := (p.1, t)) (r := (p.1, s))
        ⟨mem_chart_source H p.1, mem_chart_source H' s⟩ ⟨mem_chart_source H p.1, hss⟩,
      hN] at hs
    have hid : (tangentCoordChange I p.1 p.1 p.1).prodMap (ContinuousLinearMap.id ℝ E') =
        ContinuousLinearMap.id ℝ (E × E') := ContinuousLinearMap.ext fun v => Prod.ext
      (tangentCoordChange_self (by rw [extChartAt_source]; exact mem_chart_source H p.1)) rfl
    rw [hid] at hs
    exact eq_of_preservesOrientation_id hs
  exact hloc.apply_eq_of_preconnectedSpace t₀ p.2

end Canon
