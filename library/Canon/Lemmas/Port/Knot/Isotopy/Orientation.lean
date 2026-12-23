import Canon.Lemmas.Port.Notions.Knot.Sphere.Orientation
import Canon.Lemmas.Port.Manifold.LocalDegree
import Canon.Lemmas.Port.Notions.Manifold.Isotopy
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Homeomorphisms isotopic to the identity preserve orientation

Along an isotopy of the three-sphere the local degree in the stereographic chart is locally
constant in time, and at time zero it is one.

## Main results

* `Port.AreIsotopic.isOrientationPreservingEmbedding`
-/

noncomputable section

open Set Metric Topology Filter
open scoped unitInterval

namespace Port

open SphereThree

/-- Euclidean space, the domain of the stereographic chart. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- A space of dimension three less a set with at most one point is connected. -/
private theorem isPreconnected_compl_subsingleton {s : Set E₃} (hs : s.Subsingleton) :
    IsPreconnected sᶜ := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · simpa using isPreconnected_univ
  · exact (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      a).isConnected.isPreconnected

variable {h : SphereThree ≃ₜ SphereThree}

/-- A homeomorphism isotopic to the identity preserves orientation. -/
theorem AreIsotopic.isOrientationPreservingEmbedding
    (hh : AreIsotopic (Homeomorph.refl SphereThree) h) :
    IsOrientationPreservingEmbedding fun q : (univ : Set SphereThree) => h q := by
  obtain ⟨F, hF, hF0, hF1⟩ := hh
  let S : I → SphereThree → SphereThree := fun t q => (F (t, q)).2
  have hSc : Continuous fun x : I × SphereThree => S x.1 x.2 := continuous_snd.comp F.continuous
  have hSi : ∀ t, Function.Injective (S t) := fun t a b e =>
    (Prod.ext_iff.1 (F.injective (Prod.ext ((hF (t, a)).trans (hF (t, b)).symm) e))).2
  have hc2 : Continuous fun x : I × E₃ => S x.1 (toSphereThree x.2) :=
    hSc.comp (continuous_fst.prodMk (continuous_toSphereThree.comp continuous_snd))
  let g : I → E₃ → E₃ := fun t x => ofSphereThree (S t (toSphereThree x))
  let U : I → Set E₃ := fun t => {x | S t (toSphereThree x) ≠ northPole}
  have hU : ∀ t, IsOpen (U t) := fun t =>
    isOpen_ne_fun (hc2.comp (by fun_prop : Continuous fun x : E₃ => (t, x))) continuous_const
  have hconn : ∀ t, IsPreconnected (U t) := fun t => by
    have e : U t = {x | S t (toSphereThree x) = northPole}ᶜ := rfl
    rw [e]
    exact isPreconnected_compl_subsingleton fun x hx y hy =>
      toSphereThree_injective (hSi t (hx.trans hy.symm))
  have hgc : ∀ t, ContinuousOn (g t) (U t) := fun t => continuousOn_ofSphereThree.comp
    (hc2.comp (by fun_prop : Continuous fun x : E₃ => (t, x))).continuousOn fun x hx => hx
  have hgi : ∀ t, InjOn (g t) (U t) := fun t x hx y hy e => by
    have e' := congrArg toSphereThree e
    simp only [g, toSphereThree_ofSphereThree hx, toSphereThree_ofSphereThree hy] at e'
    exact toSphereThree_injective (hSi t e')
  let P : I → Prop := fun t => ∀ x ∈ U t, HasLocalClass (g t) x (sphereToPunctured 3)
  have htransfer : ∀ t, ∀ x ∈ U t, (P t ↔ HasLocalClass (g t) x (sphereToPunctured 3)) :=
    fun t x hx => ⟨fun h => h x hx, fun h y hy =>
      (hasLocalClass_iff_of_isPreconnected (hU t) (hconn t) (hgc t) (hgi t) hx hy).1 h⟩
  -- the property is locally constant in time
  have hloc : ∀ t₀ : I, ∀ᶠ t in 𝓝 t₀, P t₀ ↔ P t := fun t₀ => by
    obtain ⟨x, hx⟩ : (U t₀).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E₃)
      by_contra hn
      rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hn
      simp only [U, mem_ofPred_eq, not_not] at hn
      exact hv (toSphereThree_injective (hSi t₀ ((hn v).trans (hn 0).symm)))
    have hW : IsOpen {p : I × E₃ | S p.1 (toSphereThree p.2) ≠ northPole} :=
      isOpen_ne_fun hc2 continuous_const
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hW (t₀, x) hx
    set R := δ / 2 with hR
    have hR0 : 0 < R := half_pos hδ
    have hball : ∀ t : I, dist t t₀ ≤ R → closedBall x R ⊆ U t := fun t ht y hy =>
      hsub (show (t, y) ∈ ball (t₀, x) δ from mem_ball.2 ((max_le ht (mem_closedBall.1 hy)).trans_lt (half_lt_self hδ)))
    filter_upwards [closedBall_mem_nhds t₀ hR0] with t ht
    have ht₀ : closedBall x R ⊆ U t₀ := hball t₀ (by simp [hR0.le])
    have ht' := hball t (mem_closedBall.1 ht)
    obtain ⟨A, hA⟩ := exists_sphereMap ((hgc t₀).mono ht₀) ((hgi t₀).mono ht₀) ⟨hR0, le_rfl⟩
    obtain ⟨B, hB⟩ := exists_sphereMap ((hgc t).mono ht') ((hgi t).mono ht') ⟨hR0, le_rfl⟩
    have hA' := hasLocalClass_of_injOn hR0 ((hgc t₀).mono ht₀) ((hgi t₀).mono ht₀) hA
    have hB' := hasLocalClass_of_injOn hR0 ((hgc t).mono ht') ((hgi t).mono ht') hB
    let T : I → I := fun s => ⟨(1 - (s : ℝ)) * t₀ + s * t,
      (convex_Icc (0 : ℝ) 1) t₀.2 t.2 (by linarith [s.2.2]) s.2.1 (sub_add_cancel 1 _)⟩
    have hTd : ∀ s, dist (T s) t₀ ≤ R := fun s => by
      have h1 : dist (T s) t₀ = (s : ℝ) * dist t t₀ := by
        simp only [Subtype.dist_eq, Real.dist_eq, T]
        rw [show (1 - (s : ℝ)) * t₀ + s * t - t₀ = s * ((t : ℝ) - t₀) by ring, abs_mul,
          abs_of_nonneg s.2.1]
      rw [h1]
      exact (mul_le_of_le_one_left dist_nonneg s.2.2).trans (mem_closedBall.1 ht)
    have hmem : ∀ (s : I) (u : sphere (0 : E₃) 1), x + R • (u : E₃) ∈ U (T s) := fun s u =>
      hball _ (hTd s) (add_smul_mem_closedBall u hR0.le le_rfl)
    have hmem0 : ∀ s : I, x ∈ U (T s) := fun s => hball _ (hTd s) (mem_closedBall_self hR0.le)
    have key : A.Homotopic B := by
      have hTc : Continuous T := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      refine ⟨{ toFun := fun p => ⟨g (T p.1) (x + R • (p.2 : E₃)) - g (T p.1) x, fun e => ?_⟩
                continuous_toFun := ?_
                map_zero_left := fun u => Subtype.ext ?_
                map_one_left := fun u => Subtype.ext ?_ }⟩
      · exact add_smul_ne p.2 hR0 x
          (hgi _ (hmem p.1 p.2) (hmem0 p.1) (sub_eq_zero.1 e))
      · refine Continuous.subtype_mk (Continuous.sub ?_ ?_) _
        · exact continuousOn_ofSphereThree.comp_continuous
            (hc2.comp ((hTc.comp continuous_fst).prodMk (by fun_prop :
              Continuous fun p : I × sphere (0 : E₃) 1 => x + R • (p.2 : E₃))))
            fun p => hmem p.1 p.2
        · exact continuousOn_ofSphereThree.comp_continuous
            (hc2.comp ((hTc.comp continuous_fst).prodMk continuous_const))
            fun p => hmem0 p.1
      · have e : T 0 = t₀ := Subtype.ext (by simp [T])
        simp only [e, hA]
      · have e : T 1 = t := Subtype.ext (by simp [T])
        simp only [e, hB]
    rw [htransfer t₀ x (ht₀ (mem_closedBall_self hR0.le)),
      htransfer t x (ht' (mem_closedBall_self hR0.le))]
    exact ⟨fun h => hB'.of_homotopic (key.symm.trans (hA'.homotopic h)),
      fun h => hA'.of_homotopic (key.trans (hB'.homotopic h))⟩
  have h0 : P 0 := fun x _ => by
    have e : g 0 = id := funext fun y => by
      simp [g, S, hF0, ofSphereThree_toSphereThree]
    rw [e]
    exact hasLocalClass_id x
  have h1 : P 1 := by
    have := isPreconnected_univ.induction₂ (fun a b : I => P a ↔ P b)
      (fun a _ => mem_nhdsWithin_of_mem_nhds (hloc a))
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
      (mem_univ 0) (mem_univ 1)
    exact this.1 h0
  refine ⟨isOpen_univ, h.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal,
    fun p _ hp => isOrientationPreservingAt_iff.2 ?_⟩
  have hS1 : ∀ q, S 1 q = h q := fun q => by simp [S, hF1]
  have e : chartExpression (fun q : (univ : Set SphereThree) => h q) = g 1 :=
    funext fun y => by simp [chartExpression, g, hS1]
  rw [e]
  exact h1 p (by simpa [U, hS1] using hp)

end Port

end
