/-
A simple element of the group of a smooth surface runs around the core of a smooth open annulus.
-/
import Canon.Surface.SimpleElement
import Canon.Surface.Torus
import Canon.Manifold3.MappingTorus
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle
import Canon.Lemmas.Surface.CurveFlat
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.PuncturedClassification

/-!
# Smoothing a simple curve inside an open annulus around it

A topologically embedded circle of an oriented surface without boundary has a bicollar, which is
an open annulus.  As an open subset of the surface the annulus is a smooth surface with two
punctures, hence diffeomorphic to `Circle × ℝ`, and the core of the product is, up to its
orientation, freely homotopic to the given circle inside the annulus.  So every simple element of
the fundamental group runs once around the core of a smoothly embedded open annulus.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace FiniteOrderSimple

/-- The loop `z ↦ (z, t)` of the annulus at the height `t`. -/
def levelCircle (t : ℝ) : C(Circle, Circle × ℝ) := ⟨fun z => (z, t), by fun_prop⟩

/-- The annulus is homotopy equivalent to its core: `(z, t) ↦ (z, 0)` is homotopic to the
identity. -/
theorem levelCircle_comp_fst_homotopic :
    ((levelCircle 0).comp ContinuousMap.fst).Homotopic (ContinuousMap.id (Circle × ℝ)) :=
  ⟨⟨⟨fun p => (p.2.1, (p.1 : ℝ) * p.2.2), by fun_prop⟩, fun p => by simp [levelCircle],
    fun p => by simp⟩⟩

/-- The image of the core under a homeomorphism of the annulus is freely homotopic to the core or
to the core run backwards. -/
theorem homotopic_levelCircle_or_inv (e : Circle × ℝ ≃ₜ Circle × ℝ) :
    ((e : C(Circle × ℝ, Circle × ℝ)).comp (levelCircle 0)).Homotopic (levelCircle 0) ∨
      ((e : C(Circle × ℝ, Circle × ℝ)).comp (levelCircle 0)).Homotopic
        ((levelCircle 0).comp Circle.invMap) := by
  let h : C(Circle × ℝ, Circle × ℝ) := (e : C(Circle × ℝ, Circle × ℝ))
  let h' : C(Circle × ℝ, Circle × ℝ) := (e.symm : C(Circle × ℝ, Circle × ℝ))
  have hh : h'.comp h = ContinuousMap.id _ := by
    ext1 a
    exact e.symm_apply_apply a
  let u : C(Circle, Circle) := ContinuousMap.fst.comp (h.comp (levelCircle 0))
  let u' : C(Circle, Circle) := ContinuousMap.fst.comp (h'.comp (levelCircle 0))
  have h1 : (u'.comp u).Homotopic (ContinuousMap.id Circle) := by
    have e1 : u'.comp u = (ContinuousMap.fst.comp h').comp
        (((levelCircle 0).comp ContinuousMap.fst).comp (h.comp (levelCircle 0))) := rfl
    have e2 : ContinuousMap.id Circle = (ContinuousMap.fst.comp h').comp
        ((ContinuousMap.id _).comp (h.comp (levelCircle 0))) := by
      rw [ContinuousMap.id_comp, ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc h', hh,
        ContinuousMap.id_comp]
      rfl
    rw [e1, e2]
    exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _)
      (ContinuousMap.Homotopic.comp levelCircle_comp_fst_homotopic
        (ContinuousMap.Homotopic.refl _))
  have hdeg : Circle.degree u' * Circle.degree u = 1 := by
    rw [← Circle.degree_comp, Circle.degree_eq_of_homotopic h1, Circle.degree_id]
  have h2 : (h.comp (levelCircle 0)).Homotopic ((levelCircle 0).comp u) := by
    have := ContinuousMap.Homotopic.comp levelCircle_comp_fst_homotopic.symm
      (ContinuousMap.Homotopic.refl (h.comp (levelCircle 0)))
    rwa [ContinuousMap.id_comp] at this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdeg with hd | hd
  · left
    have h5 : u.Homotopic (ContinuousMap.id Circle) :=
      Circle.homotopic_of_degree_eq (by rw [hd.2, Circle.degree_id])
    have := h2.trans (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) h5)
    rwa [ContinuousMap.comp_id] at this
  · right
    have h5 : u.Homotopic Circle.invMap := by
      refine Circle.homotopic_of_degree_eq ?_
      have : Circle.invMap = ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
        ext1 z
        simp
      rw [hd.2, this, Circle.degree_zpow]
    exact h2.trans (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) h5)

/-- The homeomorphism of the line onto the open interval `(-1, 1)`, as a map into the line. -/
theorem exists_homeomorph_Ioo : ∃ e : ℝ ≃ₜ Ioo (-1 : ℝ) 1, (e 0 : ℝ) = 0 := by
  refine ⟨(orderIsoIooNegOneOne ℝ).toHomeomorph, ?_⟩
  simp [orderIsoIooNegOneOne, Set.codRestrict]

/-- An embedded circle is the middle of an open embedding of the annulus. -/
theorem exists_collar {S : Type*} [TopologicalSpace S] [T2Space S] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
    (o : Manifold.Orientation I S) {γ₀ : C(Circle, S)} (hemb : IsEmbedding γ₀) :
    ∃ b : Circle × ℝ → S, IsOpenEmbedding b ∧ ∀ z, b (z, 0) = γ₀ z := by
  -- a bicollar
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hch : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source := fun x =>
    ⟨Manifold.planarChart I x, Manifold.mem_planarChart_source.2
      ⟨mem_chart_source H x, BoundarylessManifold.isInteriorPoint⟩⟩
  have hcurve : IsSimpleClosedCurve (range γ₀) := ⟨γ₀, hemb, rfl⟩
  obtain ⟨c, hc, hci, hco, -, hc0⟩ := MarkedSurface.exists_collar_circle o (by simp) hemb
    (fun z => hcurve.planarAt hch (mem_range_self z)) isOpen_univ (subset_univ _)
  obtain ⟨σ, hσ⟩ := exists_homeomorph_Ioo
  let U : TopologicalSpace.Opens S := ⟨c '' (univ ×ˢ Ioo (-1 : ℝ) 1), hco⟩
  have hmem : ∀ q : Circle × ℝ, (q.1, (σ q.2 : ℝ)) ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := fun q =>
    ⟨mem_univ _, (σ q.2).2⟩
  have hsub : univ ×ˢ Ioo (-1 : ℝ) 1 ⊆ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono subset_rfl Ioo_subset_Icc_self
  let f : Circle × ℝ → U := fun q => ⟨c (q.1, (σ q.2 : ℝ)), mem_image_of_mem c (hmem q)⟩
  have hfc : Continuous f :=
    Continuous.subtype_mk ((hc.mono hsub).comp_continuous (by fun_prop) hmem) _
  have hfi : Function.Injective f := by
    intro q q' h
    have := hci (hsub (hmem q)) (hsub (hmem q')) (congrArg Subtype.val h)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    exact Prod.ext h1 (σ.injective (Subtype.ext h2))
  have hfs : Function.Surjective f := by
    rintro ⟨x, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨(z, σ.symm ⟨t, ht⟩), Subtype.ext ?_⟩
    simp [f]
  have hfo : IsOpenMap f := by
    intro V hV
    -- the closed annulus without the part over `V` has compact image
    let j : Circle × ℝ → Circle × ℝ := fun q => (q.1, (σ q.2 : ℝ))
    have hj : IsOpenEmbedding j :=
      IsOpenEmbedding.prodMap IsOpenEmbedding.id
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp σ.isOpenEmbedding)
    have hW : IsOpen (j '' V) := hj.isOpenMap V hV
    have hWs : j '' V ⊆ univ ×ˢ Ioo (-1 : ℝ) 1 := by
      rintro _ ⟨q, -, rfl⟩
      exact hmem q
    have hK : IsCompact (c '' ((univ ×ˢ Icc (-1 : ℝ) 1) \ j '' V)) :=
      ((isCompact_univ.prod isCompact_Icc).diff hW).image_of_continuousOn
        (hc.mono sdiff_subset)
    have himg : f '' V =
        Subtype.val ⁻¹' (c '' ((univ ×ˢ Icc (-1 : ℝ) 1) \ j '' V))ᶜ := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩ ⟨y, ⟨hy, hyV⟩, hxy⟩
        exact hyV ⟨q, hq, (hci hy (hsub (hmem q)) hxy).symm⟩
      · intro hx
        obtain ⟨q, rfl⟩ := hfs x
        by_contra hq
        refine hx ⟨j q, ⟨hsub (hmem q), ?_⟩, rfl⟩
        rintro ⟨q', hq', hqq⟩
        exact hq ⟨q', hq', congrArg f (hj.injective hqq)⟩
    rw [himg]
    exact hK.isClosed.isOpen_compl.preimage continuous_subtype_val
  refine ⟨fun q => (f q : S), IsOpenEmbedding.comp hco.isOpenEmbedding_subtypeVal
    (.of_continuous_injective_isOpenMap hfc hfi hfo), fun z => ?_⟩
  show c (z, (σ 0 : ℝ)) = γ₀ z
  rw [hσ, hc0]

/-- An open annulus of an oriented surface is smoothly embedded and round; the middle of the given
embedding runs once along its core, up to homotopy and direction. -/
theorem exists_smooth_annulus_of_isOpenEmbedding {S : Type*} [TopologicalSpace S] [T2Space S]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
    (o : Manifold.Orientation I S) {b : Circle × ℝ → S} (hb : IsOpenEmbedding b) :
    ∃ (U : TopologicalSpace.Opens S) (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), I⟯ U)
      (e : Circle × ℝ ≃ₜ Circle × ℝ), ∀ q, (Ψ (e q) : S) = b q := by
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  let U : TopologicalSpace.Opens S := ⟨range b, hb.isOpen_range⟩
  let hom : (Circle × ℝ) ≃ₜ U := hb.isEmbedding.toHomeomorph
  have hU : IsOfType U 0 0 2 := isOfType_circle_prod_real.of_homeomorph hom
  obtain ⟨Ψ, -⟩ := exists_diffeomorph_of_isOfType_punctured
    (circleOrientation.prod Manifold3.realLine) (o.restrictOpens U) isOfType_circle_prod_real hU
  refine ⟨U, Ψ, hom.trans Ψ.toHomeomorph.symm, fun q => ?_⟩
  show (Ψ.toHomeomorph (Ψ.toHomeomorph.symm (hom q)) : S) = b q
  rw [Ψ.toHomeomorph.apply_symm_apply]
  rfl

/-- A simple element runs once around the core of a smoothly embedded open annulus: the core of a
diffeomorphism of `Circle × ℝ` onto an open subset of the surface. -/
theorem exists_smooth_annulus {S : Type*} [TopologicalSpace S] [T2Space S] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
    (o : Manifold.Orientation I S) {x₀ : S} {g : FundamentalGroup S x₀}
    (hg : IsSimpleElement g) :
    ∃ (U : TopologicalSpace.Opens S) (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), I⟯ U)
      (γ : C(Circle, S)), (∀ z, γ z = (Ψ (z, 0) : S)) ∧
        (FundamentalGroup.RepresentsLoop g γ ∨ FundamentalGroup.RepresentsLoop g⁻¹ γ) := by
  obtain ⟨-, p, ℓ, γ₀, hgp, hp, hℓ, hemb⟩ := hg
  have hrep : FundamentalGroup.RepresentsLoop g γ₀ :=
    FundamentalGroup.representsLoop_iff_exists_homotopic.2 ⟨p, ℓ, hgp, hp, hℓ⟩
  obtain ⟨b, hb, hb0⟩ := exists_collar o hemb
  obtain ⟨U, Ψ, e, he⟩ := exists_smooth_annulus_of_isOpenEmbedding o hb
  let incl : C(Circle × ℝ, S) :=
    ⟨fun q => (Ψ q : S), continuous_subtype_val.comp Ψ.continuous⟩
  have hγ₀ : γ₀ = incl.comp ((e : C(Circle × ℝ, Circle × ℝ)).comp (levelCircle 0)) :=
    ContinuousMap.ext fun z => ((he (z, 0)).trans (hb0 z)).symm
  rw [hγ₀] at hrep
  refine ⟨U, Ψ, incl.comp (levelCircle 0), fun _ => rfl, ?_⟩
  rcases homotopic_levelCircle_or_inv e with h | h
  · exact Or.inl (hrep.of_homotopic
      (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl incl) h))
  · refine Or.inr (FundamentalGroup.RepresentsLoop.inv
      (γ := (incl.comp (levelCircle 0)).comp Circle.invMap) (hrep.of_homotopic
        (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl incl) h)) fun z => ?_)
    show incl (levelCircle 0 z) = incl (levelCircle 0 (z⁻¹)⁻¹)
    rw [inv_inv]

end FiniteOrderSimple

end Surface
