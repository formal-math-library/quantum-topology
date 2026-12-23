/-
The flat torus has no covering space with finite or infinite cyclic fundamental group that is
compact.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps to the flat torus

* `Published5.not_isLocalHomeomorph_flatTorus`: a compact space whose simply connected covering has
  a cyclic group of covering transformations has no local homeomorphism to a flat torus of dimension
  at least two.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published5

/-- A compact space `X` has no local homeomorphism to a flat torus of dimension at least two if it
is the quotient of a simply connected space by the powers of one map `τ`. -/
theorem not_isLocalHomeomorph_flatTorus {n : ℕ} (hn : 2 ≤ n) {X X' : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace X'] [SimplyConnectedSpace X'] [LocallyPathConnectedSpace X']
    {q : X' → X} (hq : IsLocalHomeomorph q) (hq' : Function.Surjective q) {τ : X' → X'}
    (hτ : Continuous τ) (hqτ : ∀ x, q (τ x) = q x)
    (h : ∀ x y, q x = q y → ∃ k : ℕ, τ^[k] x = y ∨ τ^[k] y = x) (π : X → Manifold.FlatTorus n) :
    ¬ IsLocalHomeomorph π := by
  intro hπ
  let f : EuclideanSpace ℝ (Fin n) →+ Manifold.FlatTorus n :=
    AddMonoidHom.mk' Manifold.FlatTorus.proj Manifold.FlatTorus.proj_add
  have hdisc : IsDiscrete (f.ker : Set (EuclideanSpace ℝ (Fin n))) :=
    (Manifold.FlatTorus.isLocalHomeomorph_proj (d := n)).isLocalHomeomorphOn.mono
      (subset_univ _) |>.isDiscrete_of_image
        ((subsingleton_singleton (a := (0 : Manifold.FlatTorus n))).anti (by
          rintro _ ⟨x, hx, rfl⟩
          exact hx)).isDiscrete
  have cov : IsCoveringMap (Manifold.FlatTorus.proj (d := n)) :=
    ((Manifold.FlatTorus.isQuotientMap_proj
      (d := n)).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
        (f := f) hdisc).isCoveringMap
  obtain ⟨a⟩ : Nonempty X' := inferInstance
  obtain ⟨e, he⟩ := Manifold.FlatTorus.proj_surjective (π (q a))
  obtain ⟨F, ⟨_, hF⟩, _⟩ := cov.existsUnique_continuousMap_lifts
    ⟨π ∘ q, hπ.continuous.comp hq.continuous⟩ a e he
  have hF' : IsLocalHomeomorph F :=
    IsLocalHomeomorph.of_comp (g := Manifold.FlatTorus.proj) (f := F)
      (hgf := by rw [hF]; exact hπ.comp hq) Manifold.FlatTorus.isLocalHomeomorph_proj F.continuous
  have hFx (x : X') : Manifold.FlatTorus.proj (F x) = π (q x) := congrFun hF x
  -- the transformation `τ` becomes a translation
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, F (τ x) = F x + c := by
    have h0 : f (F (τ a) - F a) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (hFx _).trans ((congrArg π (hqτ a)).trans (hFx a).symm)
    refine ⟨F (τ a) - F a, congrFun (cov.eq_of_comp_eq (F.continuous.comp hτ)
      (F.continuous.add continuous_const) (funext fun x => ?_) a (add_sub_cancel _ _).symm)⟩
    change f (F (τ x)) = f (F x + (F (τ a) - F a))
    rw [map_add, h0, add_zero]
    exact (hFx _).trans ((congrArg π (hqτ x)).trans (hFx x).symm)
  -- a linear function that does not change along this translation
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ (ℝ ∙ c)ᗮ, v ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hb => ?_
    have h1 := finrank_span_le_card (R := ℝ) {c}
    rw [Submodule.orthogonal_eq_bot_iff.1 hb, finrank_top, finrank_euclideanSpace_fin] at h1
    exact (hn.trans h1).not_gt (by simp)
  have hg : IsOpenMap fun x => inner ℝ v (F x) := by
    refine ((innerSL ℝ v).isOpenMap fun t => ⟨(t / ‖v‖ ^ 2) • v, ?_⟩).comp hF'.isOpenMap
    have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    simp [this]
  have hgc : Continuous fun x => inner ℝ v (F x) := by fun_prop
  have hgτ (k : ℕ) (x : X') : inner ℝ v (F (τ^[k] x)) = inner ℝ v (F x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', hc, inner_add_right, ih,
        Submodule.mem_orthogonal_singleton_iff_inner_left.1 hv, add_zero]
  -- it is a function on `X`
  obtain ⟨s, hs⟩ := hq'.hasRightInverse
  have hgs (x : X') : inner ℝ v (F (s (q x))) = inner ℝ v (F x) := by
    obtain ⟨k, h | h⟩ := h x (s (q x)) (hs (q x)).symm
    · rw [← h, hgτ]
    · rw [← h, hgτ, h]
  have hsc : Continuous fun p => inner ℝ v (F (s p)) :=
    (hq.isOpenMap.isQuotientMap hq.continuous hq').continuous_iff.2 (by
      simpa only [Function.comp_def, hgs] using hgc)
  have hr : range (fun p => inner ℝ v (F (s p))) = range fun x => inner ℝ v (F x) :=
    Subset.antisymm (range_subset_iff.2 fun p => ⟨s p, rfl⟩) (range_subset_iff.2 fun x =>
      ⟨q x, hgs x⟩)
  have hcomp := isCompact_range hsc
  rw [hr] at hcomp
  have hu := IsClopen.eq_univ ⟨hcomp.isClosed, hg.isOpen_range⟩ ⟨_, a, rfl⟩
  exact noncompact_univ ℝ (hu ▸ hcomp)

/-- The three-sphere has no local homeomorphism to the flat three-torus. -/
theorem not_isLocalHomeomorph_sphere
    (π : Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 → Manifold.FlatTorus 3) :
    ¬ IsLocalHomeomorph π := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  exact not_isLocalHomeomorph_flatTorus (by norm_num) (Homeomorph.refl _).isLocalHomeomorph
    Function.surjective_id continuous_id (fun _ => rfl) (fun x y h => ⟨0, .inl h⟩) π

/-- The product of the two-sphere and the circle has no local homeomorphism to the flat
three-torus. -/
theorem not_isLocalHomeomorph_sphere_prod_circle
    (π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → Manifold.FlatTorus 3) :
    ¬ IsLocalHomeomorph π := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
    SimplyConnectedSpace.prod
  refine not_isLocalHomeomorph_flatTorus (X' := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
    (q := Prod.map id Circle.exp) (τ := Prod.map id (· + 2 * Real.pi)) (by norm_num) ?_ ?_
      ?_ ?_ ?_ π
  · refine IsLocalHomeomorph.mk _ fun p => ?_
    obtain ⟨e, hp, he⟩ := isLocalHomeomorph_circleExp p.2
    exact ⟨(OpenPartialHomeomorph.refl _).prod e, ⟨mem_univ _, hp⟩, fun q _ => by simp [← he]; rfl⟩
  · exact Function.surjective_id.prodMap Circle.exp_surjective
  · fun_prop
  · exact fun x => Prod.ext rfl (Circle.exp_add_two_pi x.2)
  · have hi (k : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
        (Prod.map id (· + 2 * Real.pi))^[k] x = (x.1, x.2 + k * (2 * Real.pi)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_one_mul, ← add_assoc]
        rfl
    intro x y h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    have h1 : x.1 = y.1 := (congrArg Prod.fst h :)
    obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
    · exact ⟨k, .inr (by rw [hi, ← h1, ← Int.cast_natCast, ← hm])⟩
    · refine ⟨k, .inl ?_⟩
      rw [hi, h1, hm]
      simp

end Published5
