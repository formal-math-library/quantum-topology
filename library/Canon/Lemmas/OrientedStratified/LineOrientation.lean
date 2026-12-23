/-
Orientations of the product of a manifold with the line.
-/
import Canon.Lemmas.OrientedStratified.CoordinateSign
import Canon.Lemmas.OrientedStratified.SmoothStructure

/-!
# Orientations of the product with the line

An orientation of the product of a topological manifold with the line is that of the product for one
orientation of the manifold.

## Main results

* `MaximalAtlas.mem_charts_iff_hasSign`: the charts of an oriented manifold are those whose
  coordinates have their sign.
* `MaximalAtlas.exists_prod_eq`: orientations of the product come from the manifold.
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped Manifold

namespace MaximalAtlas

variable {j : ℕ} {X : Type*} [TopologicalSpace X]

/-- Signed charts are compatible if their signs differ by the local degree of the change. -/
theorem symm_trans_mem_degreeGroupoid {e e' : OpenPartialHomeomorph X (SignedModel (fullSpace j))}
    (h : ∀ x ∈ e.source, x ∈ e'.source → ∀ g τ, HasLocalDegree τ g (e x).2 →
      (∀ᶠ y in 𝓝 x, ((e' y).2 : Fin j → ℝ) = g (e y).2) → (e' x).1 = (e x).1 * τ) :
    e.symm ≫ₕ e' ∈ degreeGroupoid (fullSpace j) := by
  refine mem_degreeGroupoid fun p hp => ⟨by simp [KeepsInterior, fullSpace], fun hi => ?_⟩
  obtain ⟨U, g, hU, hpU, hgc, hgi, hg⟩ := exists_isExtendedBy hp hi
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hgc hgi hpU
  refine ⟨g, hg, ?_⟩
  have hx : e.symm p ∈ e.source := e.map_target hp.1
  have hxp : e (e.symm p) = p := e.right_inv hp.1
  have h1 := h _ hx hp.2 g τ (by rwa [hxp]) (by
    filter_upwards [(e.continuousAt hx).eventually (by rwa [hxp]), e.open_source.mem_nhds hx]
      with y hy hy'
    rw [← hy.2]
    exact congrArg (fun z => ((e' z).2 : Fin j → ℝ)) (e.left_inv hy').symm)
  have h2 : ((e.symm ≫ₕ e') p).1 = p.1 * τ := h1.trans (congrArg (fun q => q.1 * τ) hxp)
  rwa [one_mul, h2, ← mul_assoc, Int.units_mul_self, one_mul]

/-- The charts of an oriented topological manifold are those whose coordinates have their sign. -/
theorem mem_charts_iff_hasSign {a : MaximalAtlas (degreeGroupoid (fullSpace j)) X}
    {e : OpenPartialHomeomorph X (SignedModel (fullSpace j))} :
    e ∈ a.charts ↔ ∀ x ∈ e.source, a.HasSign (e x).1 (fun y => (e y).2) x := by
  have key : ∀ c ∈ a.charts, ∀ x ∈ c.source, a.HasSign (c x).1 (fun y => (c y).2) x :=
    fun c hc x hx => ⟨c, hc, hx, id, by rw [Int.units_mul_self]; exact hasLocalDegree_id _,
      Eventually.of_forall fun _ => rfl⟩
  exact ⟨key e, fun h => a.mem_of_compatible e fun c hc => symm_trans_mem_degreeGroupoid
    fun x hx hxc g τ hτ hg => (key c hc x hxc).unique le_rfl (((h x hx).comp hτ).congr hg)⟩

/-- An orientation of the product of a topological manifold with the line comes from one of the
manifold. -/
theorem exists_prod_eq
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin j)), x ∈ φ.source)
    (b : MaximalAtlas (degreeGroupoid (fullSpace (j + 1))) (X × (univ : Set ℝ))) :
    ∃ a : MaximalAtlas (degreeGroupoid (fullSpace j)) X, a.prod univ
      (G' := degreeGroupoid (lastIn j univ)) (fun _ => liftPartial_mem_degreeGroupoid univ) = b := by
  let A : Set (OpenPartialHomeomorph X (SignedModel (fullSpace j))) :=
    {e | prodChart univ e ∈ b.charts}
  have hA : ∀ x, ∃ e ∈ A, x ∈ e.source := fun x => by
    obtain ⟨φ, hx⟩ := hX x
    obtain ⟨r, hr, hrφ⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hx)
    let U : Set X := φ.source ∩ φ ⁻¹' Metric.ball (φ x) r
    have hU : IsOpen U := φ.isOpen_inter_preimage Metric.isOpen_ball
    have hUp : IsPreconnected U := (φ.symm_image_eq_source_inter_preimage hrφ).subst
      ((convex_ball _ _).isPreconnected.image _ (φ.continuousOn_symm.mono hrφ))
    let q : X × (univ : Set ℝ) → Fin (j + 1) → ℝ := fun p => snocEquiv j (φ p.1, p.2)
    have hq : ContinuousOn q (U ×ˢ univ) := by
      refine (snocEquiv j).continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
      · exact (PiLp.continuous_ofLp 2 _).comp_continuousOn
          (φ.continuousOn.comp continuousOn_fst fun p hp => hp.1.1)
      · exact (continuous_subtype_val.comp continuous_snd).continuousOn
    have hqi : InjOn q (U ×ˢ univ) := fun p hp p' hp' h => by
      have h1 := (snocEquiv j).injective h
      exact Prod.ext (φ.injOn hp.1.1 hp'.1.1 (WithLp.ofLp_injective 2 (Prod.ext_iff.1 h1).1))
        (Subtype.ext (Prod.ext_iff.1 h1).2)
    have : PreconnectedSpace (univ : Set ℝ) := Subtype.preconnectedSpace isPreconnected_univ
    obtain ⟨σ, hσ⟩ := exists_hasSign_of_isPreconnected (a := b) (hU.prod isOpen_univ) hq hqi le_rfl
      (hUp.prod isPreconnected_univ)
    refine ⟨φ.restr U ≫ₕ (sheet j σ).symm, mem_charts_iff_hasSign.2 fun p hp => hσ p ?_, ?_⟩
    · have h1 : p.1 ∈ (φ.restr U).source := hp.1.1.1
      rw [φ.restr_source' U hU] at h1
      exact ⟨h1.2, trivial⟩
    · have h1 : x ∈ (φ.restr U).source := by
        rw [φ.restr_source' U hU]
        exact ⟨hx, hx, Metric.mem_ball_self hr⟩
      exact ⟨h1, trivial⟩
  have hcompat : ∀ e ∈ A, ∀ e' ∈ A, e.symm ≫ₕ e' ∈ degreeGroupoid (fullSpace j) :=
    fun e he e' he' => symm_trans_mem_degreeGroupoid fun x hx hx' g τ hτ hg => by
      let z : X × (univ : Set ℝ) := (x, ⟨0, trivial⟩)
      refine (mem_charts_iff_hasSign.1 he' z ⟨⟨hx', trivial⟩, trivial⟩).unique le_rfl
        (((mem_charts_iff_hasSign.1 he z ⟨⟨hx, trivial⟩, trivial⟩).comp (hτ.prod 0)).congr ?_)
      filter_upwards [continuous_fst.continuousAt.eventually hg] with y hy
      show snocEquiv j ((e' y.1).2, y.2) =
        snocEquiv j (Prod.map g id ((snocEquiv j).symm (snocEquiv j ((e y.1).2, y.2))))
      rw [(snocEquiv j).symm_apply_apply, hy]
      rfl
  let a := generate A hA hcompat
  refine ⟨a, ext_of_isIsoAt (G := degreeGroupoid (lastIn j univ)) fun p => ?_⟩
  obtain ⟨e, he, hp⟩ := hA p.1
  have hea : e ∈ a.charts := subset_generate _ _ he
  exact ⟨prodChart univ e, prodChart_mem_prod a _ hea, prodChart univ e, he,
    ⟨⟨hp, trivial⟩, trivial⟩, fun _ h => h, fun _ _ => rfl⟩

end MaximalAtlas
