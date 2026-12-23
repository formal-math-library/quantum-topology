/-
Families of diffeomorphisms, with finitely many parameters, that move points in every direction.
-/
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.Manifold.InteriorChart

/-!
# Families that move points in every direction

Compactly supported families of diffeomorphisms of a manifold, with parameters in a vector space of
finite dimension and the identity for the parameter zero, can be composed.  Translations in finitely
many charts give such a family that moves every point of a given compact set of interior points in
every direction.

## Main results

* `ComparisonTheorems.Walker.exists_isMotion`: the family for a compact set.
-/

open scoped Manifold ContDiff Topology
open Filter Function Metric Set

noncomputable section

namespace ComparisonTheorems.Walker

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The diffeomorphisms `Θ z` depend smoothly on the parameter `z`, they fix all points outside a
compact set, and `Θ 0` is the identity. -/
structure IsMotion (Θ : P → N ≃ₘ⟮I, I⟯ N) : Prop where
  /-- The family is smooth in the parameter and the point. -/
  contMDiff : ContMDiff (𝓘(ℝ, P).prod I) I ∞ fun p : P × N => Θ p.1 p.2
  /-- At the parameter `0` nothing moves. -/
  zero : ∀ x, Θ 0 x = x
  /-- All diffeomorphisms have their support in one compact set. -/
  support : ∃ S : Set N, IsCompact S ∧ ∀ z, ∀ x ∉ S, Θ z x = x

/-- For small parameters the family `Θ` moves the points near `x` in every direction. -/
def MovesAt (Θ : P → N ≃ₘ⟮I, I⟯ N) (x : N) : Prop :=
  ∀ᶠ p in 𝓝 ((0 : P), x), Surjective (mfderiv 𝓘(ℝ, P) I (fun z => Θ z p.2) p.1)

variable {Θ : P → N ≃ₘ⟮I, I⟯ N} {Θ' : P' → N ≃ₘ⟮I, I⟯ N}

/-- The orbit of a point under a motion is smooth in the parameter. -/
theorem IsMotion.contMDiff_orbit (hΘ : IsMotion Θ) (x : N) :
    ContMDiff 𝓘(ℝ, P) I ∞ fun z => Θ z x :=
  hΘ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- The composite of two motions. -/
theorem IsMotion.comp (hΘ : IsMotion Θ) (hΘ' : IsMotion Θ') :
    IsMotion fun z : P × P' => (Θ' z.2).trans (Θ z.1) where
  contMDiff := by
    have h1 : ContMDiff (𝓘(ℝ, P × P').prod I) 𝓘(ℝ, P) ∞ fun p : (P × P') × N => p.1.1 :=
      contDiff_fst.contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, P × P').prod I) 𝓘(ℝ, P') ∞ fun p : (P × P') × N => p.1.2 :=
      contDiff_snd.contMDiff.comp contMDiff_fst
    exact hΘ.contMDiff.comp (h1.prodMk (hΘ'.contMDiff.comp (h2.prodMk contMDiff_snd)))
  zero x := by simp [hΘ.zero, hΘ'.zero]
  support := by
    obtain ⟨S, hS, h⟩ := hΘ.support
    obtain ⟨S', hS', h'⟩ := hΘ'.support
    refine ⟨S ∪ S', hS.union hS', fun z x hx => ?_⟩
    simp only [Diffeomorph.coe_trans, comp_apply]
    rw [h' _ _ fun hm => hx (Or.inr hm), h _ _ fun hm => hx (Or.inl hm)]

/-- A composite moves the points that its second map moves. -/
theorem MovesAt.comp_left {x : N} (h : MovesAt Θ x) (hΘ : IsMotion Θ) (hΘ' : IsMotion Θ') :
    MovesAt (fun z : P × P' => (Θ' z.2).trans (Θ z.1)) x := by
  have hc : Continuous fun p : (P × P') × N => (p.1.1, Θ' p.1.2 p.2) :=
    (by fun_prop : Continuous fun p : (P × P') × N => p.1.1).prodMk
      (hΘ'.contMDiff.continuous.comp
        (by fun_prop : Continuous fun p : (P × P') × N => (p.1.2, p.2)))
  have ht : Tendsto (fun p : (P × P') × N => (p.1.1, Θ' p.1.2 p.2)) (𝓝 (0, x)) (𝓝 (0, x)) :=
    hc.tendsto' _ _ (by simp [hΘ'.zero])
  filter_upwards [ht.eventually h] with ⟨⟨z, z'⟩, y⟩ hs
  have h1 := ((hΘ.comp hΘ').contMDiff_orbit y).mdifferentiableAt (x := (z, z')) (by simp)
  have h2 := h1.hasMFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z z').hasMFDerivAt
  have h3 : mfderiv 𝓘(ℝ, P) I (fun w => Θ w (Θ' z' y)) z = _ := h2.mfderiv
  intro w
  obtain ⟨v, hv⟩ := hs w
  exact ⟨(v, 0), (DFunLike.congr_fun h3.symm v).trans hv⟩

/-- A composite moves the points that its first map moves. -/
theorem MovesAt.comp_right {x : N} (h : MovesAt Θ' x) (hΘ : IsMotion Θ) (hΘ' : IsMotion Θ') :
    MovesAt (fun z : P × P' => (Θ' z.2).trans (Θ z.1)) x := by
  have ht : Tendsto (fun p : (P × P') × N => (p.1.2, p.2)) (𝓝 (0, x)) (𝓝 (0, x)) :=
    Continuous.tendsto (by fun_prop) _
  filter_upwards [ht.eventually h] with ⟨⟨z, z'⟩, y⟩ hs
  have h1 := ((hΘ.comp hΘ').contMDiff_orbit y).mdifferentiableAt (x := (z, z')) (by simp)
  have h2 := h1.hasMFDerivAt.comp z' (hasFDerivAt_prodMk_right (𝕜 := ℝ) z z').hasMFDerivAt
  have h3 := ((Θ z).mdifferentiable (by simp) (Θ' z' y)).hasMFDerivAt.comp z'
    ((hΘ'.contMDiff_orbit y).mdifferentiableAt (x := z') (by simp)).hasMFDerivAt
  have h4 := h2.mfderiv.symm.trans h3.mfderiv
  intro w
  obtain ⟨v, hv⟩ := ((Θ z).mfderivToContinuousLinearEquiv (by simp) (Θ' z' y)).surjective w
  obtain ⟨v', rfl⟩ := hs v
  exact ⟨(0, v'), (DFunLike.congr_fun h4 v').trans hv⟩

variable [IsManifold I ∞ N] [T2Space N]

/-- Translations in a chart around an interior point move it in every direction. -/
theorem exists_isMotion_movesAt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (L : V ≃L[ℝ] E) {x : N} (hx : I.IsInteriorPoint x) :
    ∃ Θ : V → N ≃ₘ⟮I, I⟯ N, IsMotion Θ ∧ MovesAt Θ x := by
  obtain ⟨e, hxe, hx0, -, he, heo, hei, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint L hx univ_mem
  have hm : ∀ v, v ∈ e.target := fun v => he ▸ mem_univ v
  have hχ : IsLocalDiffeomorph 𝓘(ℝ, V) I ∞ e.symm := fun v =>
    ⟨⟨e.symm.toPartialEquiv, e.open_target, e.open_source, hei.contMDiffOn, heo⟩, hm v,
      fun _ _ => rfl⟩
  obtain ⟨T, hT, hT0, hTq, hS⟩ := Manifold.exists_supported_chartTranslations hχ
    (fun v w h => e.symm.injOn (hm v) (hm w) h) 1
  refine ⟨T, ⟨hT, hT0, hS⟩, ?_⟩
  have hn : ball (0 : V) 1 ×ˢ (e.symm '' ball 0 1) ∈ 𝓝 ((0 : V), x) :=
    prod_mem_nhds (ball_mem_nhds _ one_pos) ((hχ.isOpenMap _ isOpen_ball).mem_nhds
      ⟨0, mem_ball_self one_pos, hx0 ▸ e.left_inv hxe⟩)
  filter_upwards [hn] with ⟨z, y⟩ hzy
  obtain ⟨hz, q, hq, rfl⟩ : z ∈ ball (0 : V) 1 ∧ ∃ q ∈ ball (0 : V) 1, e.symm q = y := hzy
  have he : (fun w => T w (e.symm q)) =ᶠ[𝓝 z] fun w => e.symm (q + w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hTq w (mem_ball_zero_iff.1 hw).le q (mem_ball_zero_iff.1 hq).le
  have h1 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun w => q + w) z (ContinuousLinearMap.id ℝ V) :=
    ((hasFDerivAt_id z).const_add q).hasMFDerivAt
  have h2 := ((hχ (q + z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z h1
  have h3 : mfderiv 𝓘(ℝ, V) I (fun w => T w (e.symm q)) z = _ := he.mfderiv_eq.trans h2.mfderiv
  intro w
  obtain ⟨v, hv⟩ := ((hχ (q + z)).mfderivToContinuousLinearEquiv (by simp)).surjective w
  exact ⟨v, (DFunLike.congr_fun h3 v).trans hv⟩

/-- **A compact set of interior points is moved in every direction** by a compactly supported family
with finitely many parameters. -/
theorem exists_isMotion [FiniteDimensional ℝ E] {K : Set N} (hK : IsCompact K)
    (hKi : K ⊆ I.interior N) :
    ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P)
      (Θ : P → N ≃ₘ⟮I, I⟯ N), IsMotion Θ ∧ ∀ x ∈ K, MovesAt Θ x := by
  refine hK.induction_on ?_ ?_ ?_ fun x hx => ?_
  · exact ⟨ℝ, inferInstance, inferInstance, inferInstance, fun _ => Diffeomorph.refl I N ∞,
      ⟨contMDiff_snd, fun _ => rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩, fun x hx => hx.elim⟩
  · rintro s t hst ⟨P, _, _, _, Θ, hΘ, h⟩
    exact ⟨P, inferInstance, inferInstance, inferInstance, Θ, hΘ, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨P, _, _, _, Θ, hΘ, h⟩ ⟨P', _, _, _, Θ', hΘ', h'⟩
    exact ⟨P × P', inferInstance, inferInstance, inferInstance, _, hΘ.comp hΘ', fun x hx =>
      hx.elim (fun hx => (h x hx).comp_left hΘ hΘ') fun hx => (h' x hx).comp_right hΘ hΘ'⟩
  · obtain ⟨Θ, hΘ, h⟩ := exists_isMotion_movesAt toEuclidean.symm (hKi hx)
    have h' : ∀ᶠ y in 𝓝 x, MovesAt Θ y :=
      (Continuous.tendsto (f := fun y : N => (0, y)) (by fun_prop) x).eventually
        (eventually_eventually_nhds.2 h)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h', _, inferInstance, inferInstance, inferInstance, Θ, hΘ,
      fun y hy => hy⟩

end ComparisonTheorems.Walker

end
