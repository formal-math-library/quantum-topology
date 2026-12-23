/-
The direction of the boundary twist and the intersection form.
-/
import Canon.Casson.Morita.Proofs.Core.ClosedCore
import Canon.Casson.Morita.Proofs.Core.TwistType
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Action
import Canon.Lemmas.StableMappingClass.BoundaryTwist.RightTwist
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.ModEquiv

/-!
# The direction of the boundary twist and the intersection form

A left boundary twist is a positive Dehn twist about a separating curve, the middle of a collar of
the boundary.  So in a marking in which the boundary is the surface word it is the conjugation by
that word to the power which is the intersection number of the two loops of a handle.

## Main results

* `StableMappingClass.exists_not_isPreconnected_collar`: the middle of a collar separates.
* `StableMappingClass.leftTwist_eq_intersection`: the direction of the boundary twist.
-/

open Set Topology Function AlgebraicTopology Surface
open FundamentalGroup (circleLoop circleClass fromPath)
open FiniteTypeFoundations.MoritaCore
open Surface.Johnson (wordStabilizer)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- The middle circle of a collar of the boundary separates the surface. -/
theorem exists_not_isPreconnected_collar {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {a : Circle × Icc (0 : ℝ) 1 → S} (ha : IsEmbedding a)
    (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a)
    (hbd : a '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S) :
    ∃ x ∈ a '' {p | (p.2 : ℝ) = 1 / 2},
      ¬ IsPreconnected (connectedComponent x \ a '' {p | (p.2 : ℝ) = 1 / 2}) := by
  let m : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hc : ∀ p, a p ∈ connectedComponent (a (1, m)) := fun p =>
    (isPreconnected_range ha.continuous).subset_connectedComponent (mem_range_self _)
      (mem_range_self p)
  have hU : IsOpen (a '' {p | (p.2 : ℝ) < 1 / 2}) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    exact image_collar_mem_nhds has hor hbd (hp.trans (by norm_num))
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hp)
  have hV : IsOpen (a '' {p | (p.2 : ℝ) ≤ 1 / 2})ᶜ := isOpen_compl_iff.2
    ((isClosed_le (by fun_prop) continuous_const).isCompact.image ha.continuous).isClosed
  have hn : ∀ {p : Circle × Icc (0 : ℝ) 1} {P : ℝ → Prop}, ¬ P p.2 →
      a p ∉ a '' {p | P (p.2 : ℝ)} := fun hp ⟨q, hq, h⟩ => hp (ha.injective h ▸ hq)
  refine ⟨a (1, m), ⟨_, rfl, rfl⟩, fun h => ?_⟩
  have hsub : connectedComponent (a (1, m)) \ a '' {p | (p.2 : ℝ) = 1 / 2} ⊆
      a '' {p | (p.2 : ℝ) < 1 / 2} ∪ (a '' {p | (p.2 : ℝ) ≤ 1 / 2})ᶜ := fun y hy => by
    by_cases hy' : y ∈ a '' {p | (p.2 : ℝ) ≤ 1 / 2}
    · obtain ⟨p, hp, rfl⟩ := hy'
      exact .inl ⟨p, lt_of_le_of_ne hp fun h => hy.2 ⟨p, h, rfl⟩, rfl⟩
    · exact .inr hy'
  obtain ⟨_, -, ⟨p, hp, rfl⟩, hp'⟩ := h _ _ hU hV hsub
    ⟨a (1, ⊥), ⟨hc _, hn (P := (· = 1 / 2)) (by norm_num)⟩, _, by norm_num, rfl⟩
    ⟨a (1, ⊤), ⟨hc _, hn (P := (· = 1 / 2)) (by norm_num)⟩, hn (P := (· ≤ 1 / 2)) (by norm_num)⟩
  exact hp' ⟨p, (show (p.2 : ℝ) < 1 / 2 from hp).le, rfl⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ}

/-- **The direction of the left boundary twist** in a marking is the sign of the intersection
form. -/
theorem leftTwist_eq_intersection (hS : IsOfType S g 1 0) (hg : 2 ≤ g) {c : C(Circle, S)}
    (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S) (hx : c 1 ∈ (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
    {t : Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) {ε : ℤˣ}
    (hεt : markedAction hx μ t = MulAut.conj (surfaceRelator g ^ (ε : ℤ)))
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) {k₀ : ℤ} (hk₀ : k₀ * k₀ = 1)
    (hQv : ∀ u v, Q (frameVec μ u) (frameVec μ v) = k₀ * omega u v) : (ε : ℤ) = k₀ := by
  obtain ⟨a, f, ha, has, hor, hbd, hfa, hfo, hmk⟩ := isLeftBoundaryTwist_iff_right.1 ht
  have hγ : ∀ t, circleLoop c t ∈ (𝓡∂ 2).boundary S := fun t => hcr.subset (mem_range_self _)
  have hK := hQv (Pi.single (.inl ⟨0, by omega⟩) 1) (Pi.single (.inr ⟨0, by omega⟩) 1)
  rw [omega_single_inr, Pi.single_eq_same, mul_one, ← cl_of, ← cl_of, frameVec_cl, frameVec_cl]
    at hK
  obtain ⟨q, h, hh, u, -, -, -, -, hval⟩ := exists_handleTwist_of_intersection hS (by omega) hx c
    rfl hci hcr μ (circleLoop c) hγ (by simp) hμ hQ hK
    (⟨a, f, ha, has, hor, disjoint_empty _, rfl, hfa, hfo, hmk⟩ : IsPositiveDehnTwist o ∅ _ t)
    (exists_not_isPreconnected_collar ha has hor hbd)
  -- the function of the core tells the power
  obtain ⟨d, hd, hdv⟩ := exists_isCoreFun_blockTwist g
  have hz : ∀ z : ℤ, z * z = 1 → ∀ w, d (w ^ z) = z * d w := fun z hz w => by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hz with rfl | rfl <;> simp [hd.apply_inv]
  have hmark : frameHom o hx μ (circleLoop c) hγ hμ t = relatorConj g ^ (ε : ℤ) := by
    refine Subtype.ext (Eq.trans ?_ (hεt.trans ((map_zpow _ _ _).trans
      (SubgroupClass.coe_zpow (relatorConj g) (ε : ℤ)).symm)))
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective t
    rfl
  have hε : (ε : ℤ) * ε = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hval' := congrArg d (hmark.symm.trans hval)
  have hB := crossed_of_mem_secondTrivial (blockTwist_mem_secondTrivial hh)
  rw [← conj_zpow, hz _ hε, hz _ hk₀, relatorConj_eq_blockTwist,
    hd.apply_conj_of_trivial hB.1 hB.2, hdv, hdv] at hval'
  have hg' : 0 < (g : ℚ) * (g - 1) := by
    have : (2 : ℚ) ≤ g := by exact_mod_cast hg
    exact mul_pos (by linarith) (by linarith)
  have hh' : 0 ≤ (h : ℚ) * (h - 1) := by
    rcases h with _ | h
    · simp
    · rw [Nat.cast_succ, add_sub_cancel_right]
      positivity
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with h | h <;>
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hk₀ with h' | h' <;> rw [h, h'] at hval' ⊢ <;>
    push_cast at hval' <;> exact absurd hval' (by linarith)

end StableMappingClass
