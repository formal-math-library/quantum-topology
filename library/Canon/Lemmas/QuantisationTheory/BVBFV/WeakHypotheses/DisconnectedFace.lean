/-
The hidden faces of disconnected graphs vanish.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GaugeGraphStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Limit

/-!
# Collapses of disconnected graphs

If the vertices of a graph collapsing at an interior point split into two sides with no edge
between them, one side can be moved against the other, up to a translation and a scaling of all,
without moving the direction of any edge.  The limit of the integrand vanishes on this vector, so
on a frame of the relative positions, and with it the fibre integral, for three and more vertices.
So only the connected graphs, which can be whole components, have to be looked at.

## Main results

* `QuantisationTheory.BVBFV.hiddenFaceIntegral_eq_zero_of_cut`: **the vanishing.**
-/

open Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n j : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

/-- **A cut graph has no face**: three or more vertices, a proper nonempty set of them that no edge
leaves, collapse with fibre integral zero. -/
theorem hiddenFaceIntegral_eq_zero_of_cut (heta : IsSmoothOnTwoPoints P G.eta)
    {τ : Fin (j + 1 + 2) → V.Monomial}
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q) {p : P.M}
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) (s : Fin (j + 1 + 2) → Bool)
    (hs : ∀ h h', Q h = some h' → s (collapseVertex V G h) = s (collapseVertex V G h'))
    (hs0 : ∃ a b, s a ≠ s b) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceIntegral V G τ Q p v = 0 := by
  classical
  let e : Fin (j + 1 + 2) ⊕ Fin 0 ≃ Fin (j + 1 + 2) := Equiv.sumEmpty _ _
  obtain ⟨α, hα, hlim⟩ := exists_interiorEdgeLimit P heta hp
  suffices h0 : ∀ ε : ℝ, ε ≠ 0 → ∫ u in interiorDomain ε,
      limUnder (𝓝[>] 0) (fun t => hiddenFaceIntegrand V G τ Q p ε v t u) = 0 by
    rw [hiddenFaceIntegral, h0 1 one_ne_zero, h0 (-1) (neg_ne_zero.2 one_ne_zero), sub_zero]
  intro ε hε
  refine setIntegral_eq_zero_of_forall_eq_zero fun u (hu : u ∈ interiorDomain ε) => ?_
  -- the limit as a product
  let ends : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Fin (j + 1 + 2) × Fin (j + 1 + 2) := fun g =>
    (collapseVertex V G g, collapseVertex V G ((Q g).getD g))
  let H : GraphSlot V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
      HomForm (InteriorSpace n (j + 1)) :=
    Sum.elim (Sum.elim (fun i => (V.coeffAt (τ i) p).comp (ContinuousLinearMap.fst ℝ _ _))
      fun b => b.elim0) fun g => interiorEdgeForm α ε u (ends g)
  let F := fun (t : ℝ) (a : GraphSlot V G (fun i => τ (e (Sum.inl i)))
      ([] : List (G.variables ι).Point)) => (⟨slotDegree (innerTarget e (τ := τ) Q) a,
    innerFormAt e Q (interiorPoints p ε t (0, u)) (interiorPointsDeriv p ε t u) a⟩ :
      HomForm (InteriorSpace n (j + 1)))
  have hedge : ∀ g, (Q g).isSome → (ends g).1 ≠ (ends g).2 ∧
      s (ends g).1 = s (ends g).2 ∧
      ∃ a b, g = Sum.inl ⟨(ends g).1, a⟩ ∧ (Q g).getD g = Sum.inl ⟨(ends g).2, b⟩ := by
    intro g hg
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hg
    have hg2 : (Q g).getD g = g' := by rw [hg']; rfl
    rcases g with ⟨a, i⟩ | g
    swap
    · exact g.1.elim0
    rcases g' with ⟨a', i'⟩ | g'
    swap
    · exact g'.1.elim0
    rw [show ends (Sum.inl ⟨a, i⟩) = (a, a') from
      Prod.ext rfl (congrArg (collapseVertex V G) hg2)]
    exact ⟨(hQ _ _ hg').2.2 _ _ rfl rfl, hs _ _ hg', i, i', rfl, hg2⟩
  have hF : ∀ a ∈ innerFactorSlots e (τ := τ) Q, TendstoFactor (𝓝[>] 0) (F · a) (H a) := by
    intro a ha
    simp only [innerFactorSlots, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨i, -, rfl⟩ | ⟨g, hg, rfl⟩
    · exact tendstoFactor_mk (((tendstoWithDeriv_interiorPoints hp ε u i).tendsto_pullback
        (((V.isSmooth _ p).continuousOn _ (mem_extChartAt_target p)).mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin p))).congr fun _ => rfl)
    · simp only [List.mem_filter, Bool.and_eq_true] at hg
      obtain ⟨hne, -, a, b, hga, hQg⟩ := hedge g hg.2.1
      refine ⟨n, _, _, hlim (j + 1) ε u (ends g).1 (ends g).2 (hu.ne hne), rfl,
        Eventually.of_forall fun t => ?_⟩
      show (⟨insertionDegree (innerTarget e (τ := τ) Q g),
        (insertionFormAt (interiorPoints p ε t (0, u))
          (fun b : Fin (boundaryCount G ([] : List (G.variables ι).Point)) => b.elim0) g
          (innerTarget e (τ := τ) Q g)).compContinuousLinearMap
            (interiorPointsDeriv p ε t u)⟩ : HomForm (InteriorSpace n (j + 1))) = _
      rw [show innerTarget e (τ := τ) Q g = Sum.inl (Sum.inl ⟨(ends g).2, b⟩) from
        congrArg Sum.inl hQg]
      generalize (ends g).1 = d at a hga ⊢
      subst hga
      rfl
  refine ((tendsto_wedgeValue_map _ hF _).congr fun t =>
    (hiddenFaceIntegrand_eq e (τ := τ) (Q := Q) p ε v t u).symm).limUnder_eq.trans ?_
  -- one side moved against the other
  set r := interiorRelative ε u with hr
  have hr0 : r 0 = 0 := (interiorRelative_zero_one ε u).1
  have hr1 : r 1 0 = ε := (interiorRelative_zero_one ε u).2
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin (n + 1)), x ≠ 0 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let d : Fin (j + 1 + 2) → EuclideanSpace ℝ (Fin (n + 1)) := fun w => if s w then x else 0
  let c : ℝ := (d 1 0 - d 0 0) / ε
  obtain ⟨ξ, hξ⟩ := interiorRelativeDeriv_surjective (fun w => d w - d 0 - c • r w)
    (by rw [hr0, smul_zero, sub_self, sub_zero]) (by
      simp only [PiLp.sub_apply, PiLp.smul_apply, hr1, smul_eq_mul, c]
      field_simp
      ring)
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    have hall : ∀ w, d w - d 0 = c • r w := fun w => by
      have h : (0 : EuclideanSpace ℝ (Fin (n + 1))) = d w - d 0 - c • r w := by simpa using hξ w
      exact (sub_eq_zero.1 h.symm)
    -- two of the three points lie on one side
    obtain ⟨a, b, hab, hsab⟩ := Fintype.exists_ne_map_eq_of_card_lt s (by simp)
    have hc : c = 0 := by
      have h : c • (r a - r b) = 0 := by
        rw [smul_sub, ← hall a, ← hall b]
        simp [d, hsab]
      exact (smul_eq_zero.1 h).resolve_right (sub_ne_zero.2 (hu.ne hab))
    obtain ⟨a, b, hne⟩ := hs0
    have h : d a = d b := by
      refine sub_left_injective (b := d 0) (?_ : d a - d 0 = d b - d 0)
      rw [hall a, hall b, hc, zero_smul, zero_smul]
    simp only [d] at h
    cases ha : s a <;> cases hb : s b
    · exact hne (ha.trans hb.symm)
    · rw [ha, hb] at h; exact hx (by simpa using h.symm)
    · rw [ha, hb] at h; exact hx (by simpa using h)
    · exact hne (ha.trans hb.symm)
  show wedgeValue _ (Fin.append (fun i => ((v i, 0) : InteriorSpace n (j + 1))) _) = 0
  have key := wedgeValue_append_eq_zero_of_kernel (coordinateBasis n (j + 1) 1)
    (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin (n + 1))) (ConfigurationVector n (j + 1) 1)) hξ0
    ((innerFactorSlots e (τ := τ) Q).map H) ?_ fun i => (v i, 0)
  · rw [coordinateBasis_eq_interiorFrame] at key
    exact key
  intro a ha w i hw
  replace ha := List.mem_map.1 ha
  obtain ⟨a', ha', hHa⟩ := ha
  subst hHa
  rcases a' with (k | b) | g
  · show (V.coeffAt (τ k) p).2 _ = 0
    refine (V.coeffAt (τ k) p).2.map_coord_zero i ?_
    show ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (ConfigurationVector n (j + 1) 1) (w i) = 0
    rw [hw]
    rfl
  · exact b.elim0
  have hg : (Q g).isSome := by
    simp only [innerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
      and_false, exists_false, false_or, exists_eq_right, List.mem_filter, Bool.and_eq_true] at ha'
    exact ha'.2.1
  obtain ⟨hne, hside, -⟩ := hedge g hg
  refine hα _ (sub_ne_zero.2 (hu.ne hne).symm) _ i (-c) ?_
  show interiorEdgeDeriv (ends g).1 (ends g).2 (w i) = _
  rw [hw]
  refine Prod.ext rfl ?_
  show interiorRelativeDeriv (ends g).2 ξ - interiorRelativeDeriv (ends g).1 ξ = -c • _
  rw [hξ, hξ, show d (ends g).2 = d (ends g).1 by simp [d, hside]]
  module

open Classical in
/-- **Only connected graphs matter**: for the forms of a gauge fixing, the face of a graph on three
or more vertices some of which no edge joins to the others is zero. -/
theorem collapsedGraphTotal_eq_zero_of_cut [Fintype ι] [DecidableEq ι]
    (heta : IsSmoothOnTwoPoints P G.eta)
    (E : Fin (j + 1 + 2) → Fin (j + 1 + 2) → ℕ) (s : Fin (j + 1 + 2) → Bool)
    (hs : ∀ u u', E u u' ≠ 0 → s u = s u') (hs0 : ∃ a b, s a ≠ s b) (w : List (ι ⊕ ι))
    (place : Fin w.length → Fin (j + 1 + 2)) {p : P.M} (hp : (𝓡∂ (n + 1)).IsInteriorPoint p)
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    collapsedGraphTotal V G (j + 1) E w place p v = 0 := by
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ => Finset.sum_eq_zero fun σ _ =>
    ?_
  obtain ⟨hJ, hE⟩ := (Finset.mem_filter.1 hQ).2
  have hone : ∀ h h', Q h = some h' → h.field.isLeft →
      s (collapseVertex V G h) = s (collapseVertex V G h') := fun h h' e hl => by
    refine hs _ _ ?_
    rw [← hE]
    exact Finset.card_ne_zero.2 ⟨h, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hl, by simp [e]⟩⟩
  have hboth : ∀ h h', Q h = some h' →
      s (collapseVertex V G h) = s (collapseVertex V G h') := fun h h' e => by
    obtain ⟨e', ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hJ h h' e
    · exact hone h h' e (by rw [h1]; rfl)
    · exact (hone h' h e' (by rw [h2]; rfl)).symm
  rw [hiddenFaceIntegral_eq_zero_of_cut heta hJ hp s hboth hs0 v, mul_zero, ite_self]

end QuantisationTheory.BVBFV
