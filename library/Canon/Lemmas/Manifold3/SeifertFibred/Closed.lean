import Canon.Lemmas.Manifold3.SeifertFibred.Basic

/-!
# The fibres of a Seifert fibration vary continuously

The pairs of points of a Seifert fibred space that lie on one fibre form a closed subset of the
product: the space of fibres is Hausdorff. In a fibred solid torus the pairs form a compact set,
the image of the circle action, and every fibre has a compact neighbourhood that is a union of
fibres and a fibred solid torus.
-/

open scoped Topology

namespace Manifold3

/-- The pairs of points of the solid torus that lie on one fibre of type `(p, q)` form a compact
set. -/
theorem isCompact_setOf_fibredSolidTorus_rel (p q : ℤ) :
    IsCompact {a : (Metric.closedBall (0 : ℂ) 1 × Circle) × (Metric.closedBall (0 : ℂ) 1 × Circle) |
      (fibredSolidTorus p q).r a.1 a.2} := by
  have h : {a : (Metric.closedBall (0 : ℂ) 1 × Circle) × (Metric.closedBall (0 : ℂ) 1 × Circle) |
      (fibredSolidTorus p q).r a.1 a.2} =
      Set.range fun b : Circle × (Metric.closedBall (0 : ℂ) 1 × Circle) =>
        (b.2, solidTorusAct p q b.1 b.2) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_range, fibredSolidTorus_rel_iff]
    constructor
    · rintro ⟨θ, h⟩
      exact ⟨(θ, a.1), Prod.ext rfl h.symm⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b.1, rfl⟩
  rw [h]
  exact isCompact_range (continuous_snd.prodMk (continuous_solidTorusAct p q))

variable {M : Type*} [TopologicalSpace M]

/-- The pairs of points of a Seifert fibred space that lie on one fibre form a closed subset of
the product. -/
theorem SeifertFibration.isClosed_setOf_rel (S : SeifertFibration M) :
    IsClosed {a : M × M | S.fibres.r a.1 a.2} := by
  have : T2Space M := S.isOrientableManifold.t2Space
  refine isClosed_of_closure_subset fun a ha => ?_
  obtain ⟨N, p, q, e, hN, hsat, -, -, he⟩ := S.exists_nhds a.1
  have hNa : N ∈ 𝓝 a.1 := mem_nhdsSet_iff_forall.mp hN a.1 (S.fibres.refl a.1)
  -- the pairs of points of `N` on one fibre form a compact set
  have hcont : Continuous fun b : (Metric.closedBall (0 : ℂ) 1 × Circle) ×
      (Metric.closedBall (0 : ℂ) 1 × Circle) => ((e.symm b.1 : M), (e.symm b.2 : M)) :=
    (continuous_subtype_val.comp (e.symm.continuous.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (e.symm.continuous.comp continuous_snd))
  have hKc := (isCompact_setOf_fibredSolidTorus_rel p q).image hcont
  have hsub : {b : M × M | S.fibres.r b.1 b.2} ∩ N ×ˢ Set.univ ⊆
      (fun b : (Metric.closedBall (0 : ℂ) 1 × Circle) × (Metric.closedBall (0 : ℂ) 1 × Circle) =>
        ((e.symm b.1 : M), (e.symm b.2 : M))) '' {b | (fibredSolidTorus p q).r b.1 b.2} := by
    rintro b ⟨hb, hbN, -⟩
    have hb2 : b.2 ∈ N := hsat _ hbN _ hb
    refine ⟨(e ⟨b.1, hbN⟩, e ⟨b.2, hb2⟩), (he ⟨b.1, hbN⟩ ⟨b.2, hb2⟩).mp hb, ?_⟩
    simp
  have ha' : a ∈ closure ({b : M × M | S.fibres.r b.1 b.2} ∩ N ×ˢ Set.univ) := by
    rw [mem_closure_iff_nhds] at ha ⊢
    intro t ht
    have hW : N ×ˢ (Set.univ : Set M) ∈ 𝓝 a := prod_mem_nhds hNa Filter.univ_mem
    obtain ⟨b, hb, hbR⟩ := ha _ (Filter.inter_mem ht hW)
    exact ⟨b, hb.1, hbR, hb.2⟩
  obtain ⟨b, hb, rfl⟩ := hKc.isClosed.closure_subset_iff.mpr hsub ha'
  have hb' : (fibredSolidTorus p q).r (e (e.symm b.1)) (e (e.symm b.2)) := by
    simpa using hb
  exact (he (e.symm b.1) (e.symm b.2)).mpr hb'

end Manifold3
