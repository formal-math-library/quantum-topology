/-
A triangulated three-manifold has no simplex with five vertices.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Triangulation.StdSimplexMap
import Canon.TopManifold.Basic
import Canon.Triangulation.PositiveOrdering

/-!
# No simplex of a triangulated three-manifold has five vertices

An open simplex with five vertices would give, read in a chart, an injective continuous map from
an open set of four-space into three-space, which invariance of domain excludes.

## Main results

* `ShortProofs.TuraevViroExtended.card_le_four_of_isTopologicalManifold`
-/

open Set Function TriangulationB

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- Three-space as a hyperplane of four-space. -/
private def pad (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.snoc (fun i => z i) 0)

/-- No injective continuous map takes a nonempty open set of four-space into three-space. -/
private theorem false_of_injOn_threeSpace {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U)
    (hne : U.Nonempty) {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f U) (hinj : InjOn f U) : False := by
  have hpad : Continuous pad := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      fun_prop
    · simp only [Fin.snoc_castSucc]
      fun_prop
  have hpadi : Injective pad := fun a b h => PiLp.ext fun i => by
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y i.castSucc) h
    simpa [pad] using this
  have ho : IsOpen ((pad ∘ f) '' U) :=
    Brouwer.isOpen_image_of_injOn hU (hpad.comp_continuousOn hf) (hpadi.injOn.comp hinj (mapsTo_univ f U))
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho _ (mem_image_of_mem _ hx)
  have hmem : pad (f x) + PiLp.single 2 (3 : Fin 4) (ε / 2) ∈ Metric.ball (pad (f x)) ε := by
    rw [Metric.mem_ball, dist_self_add_left, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨y, -, hy⟩ := hball hmem
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) hy
  have hl : ∀ z, pad z (Fin.last 3) = 0 := fun z =>
    Fin.snoc_last (α := fun _ => ℝ) (0 : ℝ) (fun i => z i)
  simp only [PiLp.add_apply, show (3 : Fin 4) = Fin.last 3 from rfl, comp_apply, hl,
    PiLp.single_apply, if_true] at h
  linarith

/-- A triangulation of a topological three-manifold with boundary has no simplex with more than
four vertices. -/
theorem card_le_four_of_isTopologicalManifold {X : Type*} [TopologicalSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) (T : TriangulationB X)
    {a : Finset (Fin T.numVertices)} (ha : a ∈ T.faces) : a.card ≤ 4 := by
  classical
  by_contra h
  obtain ⟨b, hba, hb⟩ := Finset.exists_subset_card_eq (show 5 ≤ a.card by omega)
  let v : Fin 5 → Fin T.numVertices := ⇑(b.orderEmbOfFin hb)
  have hv : Injective v := (b.orderEmbOfFin hb).injective
  have hvb : Finset.univ.image v ∈ T.complex.faces := by
    rw [Finset.image_orderEmbOfFin_univ]
    exact T.down_closed a ha b hba (Finset.card_pos.1 (by omega))
  -- the open simplex in the manifold
  let p : openSimplex 4 → X := fun t => T.toHomeomorph ⟨stdSimplex.map v (barycentric t),
    T.complex.map_mem_realization v hvb (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j))
      (barycentric t)⟩
  have hp : Continuous p := by
    refine T.toHomeomorph.continuous.comp ((continuous_subtype_val.comp
      ((stdSimplex.continuous_map v).comp (Continuous.subtype_mk ?_ _))).subtype_mk _)
    refine continuous_pi fun j => Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      fun_prop
  have hpi : Injective p := fun t t' h => by
    have h1 := congrArg Subtype.val (T.toHomeomorph.injective h)
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have h2 := congrFun h1 (v i.succ)
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply] at h2
    rw [Finset.sum_eq_single i.succ, Finset.sum_eq_single i.succ] at h2
    · exact h2
    all_goals first
      | exact fun q hq hne => absurd (hv (Finset.mem_filter.1 hq).2) hne
      | simp
  -- a chart at a point of it gives coordinates in three-space
  let t₀ : openSimplex 4 :=
    ⟨WithLp.toLp 2 fun _ => 1 / 5, fun _ => by norm_num, by simp; norm_num⟩
  obtain ⟨O, ψ, hO, hxO, hψ, hψi⟩ : ∃ (O : Set X) (ψ : X → EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ p t₀ ∈ O ∧ ContinuousOn ψ O ∧ InjOn ψ O := by
    rcases hX.2.2 (p t₀) with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, -⟩
    · exact ⟨Φ.source, Φ, Φ.open_source, hΦ, Φ.continuousOn, Φ.injOn⟩
    · exact ⟨Φ.source, fun x => (Φ x).1, Φ.open_source, hΦ,
        continuous_subtype_val.comp_continuousOn Φ.continuousOn,
        Subtype.val_injective.injOn.comp Φ.injOn (mapsTo_univ _ _)⟩
  let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) :=
    fun y => if hy : y ∈ openSimplex 4 then ψ (p ⟨y, hy⟩) else 0
  have hfp : ∀ t : openSimplex 4, f t.1 = ψ (p t) := fun t => dif_pos t.2
  have hUo : IsOpen (Subtype.val '' (p ⁻¹' O)) :=
    (openSimplex 4).isOpen.isOpenMap_subtype_val _ (hO.preimage hp)
  refine false_of_injOn_threeSpace hUo ⟨_, t₀, hxO, rfl⟩ (f := f) ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine ContinuousAt.continuousWithinAt
      (((openSimplex 4).isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (g := f)).1 ?_)
    exact (ContinuousAt.comp (f := p) ((hψ.continuousAt (hO.mem_nhds ht))) hp.continuousAt).congr
      (Filter.Eventually.of_forall fun u => (hfp u).symm)
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
    rw [hfp, hfp] at h
    exact congrArg Subtype.val (hpi (hψi ht ht' h))

end ShortProofs.TuraevViroExtended
