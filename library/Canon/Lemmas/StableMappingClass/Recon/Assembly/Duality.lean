/-
Duality and supports of push-forwards on Deligne–Mumford data.
-/
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Atlases
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.BoundaryPoints
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.IntegralUnique
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Hausdorff
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Facts
import Canon.Lemmas.StableMappingClass.Recon.Assembly.GlueGraph
import Canon.Lemmas.StableMappingClass.Recon.Connected.Boundary
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Orbifold

/-!
# The intersection facts of the Deligne–Mumford spaces

The spaces of stable curves have charts at all curves and are compact, so the spaces of
Deligne–Mumford data are compact orbifolds whose integrals are the given ones.  So the integrals
pair perfectly and a push-forward along the gluing map of a graph with edges, whose image consists
of singular curves, vanishes on the smooth curves.  As every point is joined to the boundary,
these data thus have the facts used for the reconstruction.

## Main results

* `exists_isOrbifoldAtlas_space_of`, `exists_isOrbifoldAtlas_space`: the atlas, with its integral.
* `eq_zero_of_integral_mul`, `exists_isPushforward_space`: the pairing and the push-forwards.
* `glueGraph_mem_boundary`, `pullback_smoothInclusion_eq_zero_of_mem_boundary`,
  `pullback_smoothInclusion_eq_zero`: the supports.
* `intersectionFacts_of_isDeligneMumford`: the facts.
-/

open Set Metric Topology DirectSum AlgebraicTopology ModuliIntersectionData
open StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- **Charts with a further property give an atlas with the integral of the data**, read through
homeomorphisms that normalise the integral on local universal families. -/
theorem exists_isOrbifoldAtlas_space_of {g n : ℕ} (e : M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hd : 3 * g + n - 3 ≠ 0)
    (hint : (∀ k (a : singularCohomologyB ℂ (M.space g n) ℂ k), k ≠ 2 * (3 * g + n - 3) →
        M.integral g n (ComplexCohomology.of k a) = 0) ∧
      ∀ φ C, StableNodalCurve.IsLocalFamily (g := g) (n := n) (3 * g + n - 3) φ C →
        CountsPoint (fun b => e.symm (φ b)) (C ⟨0, by simp⟩).automorphismCount (M.integral g n))
    {P : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n) → Prop}
    (hchart : ∀ C : StableNodalCurve g n,
      ∃ c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n),
        c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
        (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
          Nat.card (automorphisms C') = c.stabilizerCard v) ∧
        HasFamilies c ∧ LiftsFamilies c ∧ P c) :
    ∃ (_ : T2Space (M.space g n)) (_ : CompactSpace (M.space g n)) (weight : M.space g n → ℕ)
      (chart : M.space g n → OrbifoldChart (3 * g + n - 3) (M.space g n))
      (h : IsOrbifoldAtlas weight chart), M.integral g n = h.integral ∧
        ∀ y, ∃ c, P c ∧ chart y = c.mapHomeomorph e.symm := by
  obtain ⟨weight, chart, hatlas, hweight, hprop⟩ := exists_isOrbifoldAtlas_of hchart
  have hlift := hatlas.exists_lift fun x => (hprop x).1
  have := t2Space g n
  have := compactSpace_moduli g n
  have hT := e.symm.t2Space
  have hC := e.symm.compactSpace
  have h' := hatlas.mapHomeomorph e.symm
  refine ⟨hT, hC, _, _, h', h'.eq_integral hd hint.1 fun O hO hne => ?_,
    fun y => ⟨_, (hprop _).2, rfl⟩⟩
  obtain ⟨φ, B, hφ, hmem⟩ := exists_isLocalFamily
    (fun C => (hchart C).imp fun _ hc => ⟨hc.1, hc.2.2.1⟩)
    (hO.preimage e.symm.continuous) (hne.preimage e.symm.surjective)
  obtain ⟨U, ψ, hU, hUo, h0, hψ, hψs, heq⟩ := hlift φ B hφ
  have hw : weight (φ ⟨0, mem_ball_self one_pos⟩) =
      (B ⟨0, mem_ball_self one_pos⟩).automorphismCount := by
    rw [hφ.2.1]
    exact hweight _ (hφ.2.2.1 _)
  refine ⟨fun b => e.symm (φ b), _, e.symm.isOpenEmbedding.comp hφ.1, hmem, ?_,
    hint.2 φ B hφ, ?_⟩
  · obtain ⟨v, hv, hvx⟩ : φ ⟨0, mem_ball_self one_pos⟩ ∈
        (chart (φ ⟨0, mem_ball_self one_pos⟩)).target := ⟨ψ 0, hψs h0, heq 0 h0⟩
    rw [← hw, ← hvx, hatlas.weight_eq _ v hv]
    exact Nat.card_ne_zero.2 ⟨⟨⟨1, by rw [map_one]; rfl⟩⟩, inferInstance⟩
  have hcount := h'.countsPoint_integral (φ := fun b => e.symm (φ b))
    (e.symm.isOpenEmbedding.comp hφ.1) hUo h0 hU (f := ψ) hψ
    (by simpa [OrbifoldChart.mapHomeomorph] using hψs)
    (fun b hb => by simpa [OrbifoldChart.mapHomeomorph] using heq b hb)
  simpa [hw] using hcount

/-- **The spaces of Deligne–Mumford data are compact orbifolds with the given integrals.** -/
theorem exists_isOrbifoldAtlas_space (hM : M.IsDeligneMumford)
    {g n : ℕ} (hs : 2 < 2 * g + n) (hd : 3 * g + n - 3 ≠ 0) :
    ∃ (_ : T2Space (M.space g n)) (_ : CompactSpace (M.space g n)) (weight : M.space g n → ℕ)
      (chart : M.space g n → OrbifoldChart (3 * g + n - 3) (M.space g n))
      (h : IsOrbifoldAtlas weight chart), M.integral g n = h.integral := by
  obtain ⟨e, -, -, -, -, -, hint, -⟩ := hM
  obtain ⟨hT, hC, weight, chart, h, hi, -⟩ := exists_isOrbifoldAtlas_space_of (e g n) hd
    (hint g n hs) (P := fun _ => True)
    fun C => (exists_orbifoldChart hs C).imp fun _ hc =>
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, trivial⟩
  exact ⟨hT, hC, weight, chart, h, hi⟩

/-- The spaces of Deligne–Mumford data are compact. -/
theorem compactSpace_space (hM : M.IsDeligneMumford) (g n : ℕ) : CompactSpace (M.space g n) := by
  obtain ⟨e, -⟩ := hM
  have := compactSpace_moduli g n
  exact (e g n).symm.compactSpace

/-- A class on a point is its value times the unit. -/
theorem eq_valueAt_smul_one {X : Type 1} [TopologicalSpace X] [Subsingleton X] (p : X)
    (x : ComplexCohomology X) : x = ComplexCohomology.valueAt p x • (1 : ComplexCohomology X) := by
  refine eq_of_valueAt_eq ?_ (by rw [map_smul, ComplexCohomology.degreeZero_one]) fun q => by
    rw [map_smul, valueAt_unit, smul_eq_mul, mul_one, Subsingleton.elim q p]
  refine DirectSum.ext_component ℂ fun k => ?_
  by_cases hk : k = 0
  · subst hk
    exact DirectSum.component.lof_self ℂ 0 _
  · have := subsingleton_singularCohomology_of_subsingleton (R := ℂ) (A := ℂ) (X := X) hk
    exact Subsingleton.elim _ _

/-- **The integrals pair perfectly.** -/
theorem eq_zero_of_integral_mul (hM : M.IsDeligneMumford)
    {g n : ℕ} (hs : 2 < 2 * g + n) {x : ComplexCohomology (M.space g n)}
    (hx : ∀ y, M.integral g n (x * y) = 0) : x = 0 := by
  by_cases hd : 3 * g + n - 3 = 0
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    have := subsingleton_space_zero_three hM
    have hne : Nonempty (M.space 0 3) := by
      obtain ⟨e, -⟩ := hM
      obtain ⟨B, -⟩ := exists_threePointedSphere
      exact ⟨(e 0 3).symm (StableNodalCurve.Moduli.mk B)⟩
    obtain ⟨p⟩ := hne
    have hxp := eq_valueAt_smul_one p x
    have h1 := hx 1
    rw [mul_one, hxp, map_smul, (integralFacts_of_isDeligneMumford hM).integral_one,
      smul_eq_mul, mul_one] at h1
    rw [hxp, h1, zero_smul]
  · obtain ⟨hT, hC, weight, chart, h, hint⟩ :=
      exists_isOrbifoldAtlas_space hM hs hd
    exact h.eq_zero_of_forall_integral_mul hd fun y => hint ▸ hx y

/-- **The gluing maps of graphs with edges go into the boundary.** -/
theorem glueGraph_mem_boundary (hM : M.IsDeligneMumford) {g n : ℕ} {Γ : StableGraph g n}
    (hΓ : Γ.numEdges ≠ 0) (x : ∀ v, M.space (Γ.genus v) (Γ.valence v)) :
    M.glueGraph Γ x ∈ M.toModularGluingData.boundary g n := by
  obtain ⟨e, hrel, hsep, hnonsep, hglue, -⟩ := hM
  choose Cs hCs using fun v => exists_mk_eq (e _ _ (x v))
  obtain rfl : x = fun v => (e _ _).symm (StableNodalCurve.Moduli.mk (Cs v)) :=
    funext fun v => by rw [hCs, Homeomorph.symm_apply_apply]
  obtain ⟨C, hC⟩ := exists_isGluing (isGluingPattern_graph Γ) Cs
  rw [((e g n).eq_symm_apply).2 (hglue g n Γ Cs C (graphLeg Γ) (slot_graphLeg Γ) hC)]
  refine mem_boundary_of_nodes_ne_zero M e hrel hsep hnonsep C fun h0 => ?_
  have : IsEmpty (Fin C.nodes) := by rw [h0]; infer_instance
  obtain ⟨-, i, -, -, hnodes, -⟩ := hC
  obtain ⟨a, ha⟩ := (bijective_slot Γ).2 (Sum.inr (⟨0, Nat.pos_of_ne_zero hΓ⟩, false))
  obtain ⟨b, hb⟩ := (bijective_slot Γ).2 (Sum.inr (⟨0, Nat.pos_of_ne_zero hΓ⟩, true))
  have hmem : Sym2.map (fun p => i p.1 ((Cs p.1).mark p.2)) s(a, b) ∈ C.nodePairs :=
    hnodes ▸ Or.inr ⟨_, ⟨_, a, b, ha, hb, rfl⟩, rfl⟩
  obtain ⟨k, -⟩ := hmem
  exact isEmptyElim k

/-- **Push-forwards along maps into the boundary vanish on the smooth curves.** -/
theorem pullback_smoothInclusion_eq_zero_of_mem_boundary (hM : M.IsDeligneMumford) {g n : ℕ}
    (hs : 2 < 2 * g + n) (hd : 3 * g + n - 3 ≠ 0) {X : Type 1} [TopologicalSpace X]
    [CompactSpace X] {f : C(X, M.space g n)}
    (hf : ∀ x, f x ∈ M.toModularGluingData.boundary g n) {I : ComplexCohomology X →ₗ[ℂ] ℂ}
    {α : ComplexCohomology X} {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward f I (M.integral g n) α β) :
    ComplexCohomology.pullback (smoothInclusion M g n) β = 0 := by
  obtain ⟨hT, hC, weight, chart, h, hint⟩ := exists_isOrbifoldAtlas_space hM hs hd
  let U : Set (M.space g n) := (range f)ᶜ
  let j : C(((M.toModularGluingData.boundary g n)ᶜ : Set (M.space g n)), U) :=
    ⟨fun z => ⟨z, fun ⟨x, hx⟩ => z.2 (hx ▸ hf x)⟩, by fun_prop⟩
  have h0 := h.pullback_restrict_isPushforward_of_disjoint hd
    (U := U) (isCompact_range f.continuous).isClosed.isOpen_compl
    (fun x hx => hx (mem_range_self x)) (hint ▸ hβ)
  rw [show smoothInclusion M g n = ((ContinuousMap.id _).restrict U).comp j from rfl,
    ComplexCohomology.pullback, ← singularCohomologyRingMap_map]
  exact (congrArg _ h0).trans (map_zero _)

/-- **Push-forwards exist** into every stable space. -/
theorem exists_isPushforward_space (hM : M.IsDeligneMumford) {g n : ℕ} (hs : 2 < 2 * g + n)
    {X : Type 1} [TopologicalSpace X] (f : C(X, M.space g n))
    (I : ComplexCohomology X →ₗ[ℂ] ℂ) (α : ComplexCohomology X) :
    ∃ β, IsPushforward f I (M.integral g n) α β := by
  by_cases hd : 3 * g + n - 3 = 0
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    have := subsingleton_space_zero_three hM
    refine ⟨I α • 1, fun γ => ?_⟩
    obtain ⟨e, -⟩ := id hM
    obtain ⟨B, -⟩ := exists_threePointedSphere
    rw [eq_valueAt_smul_one ((e 0 3).symm (StableNodalCurve.Moduli.mk B)) γ]
    simp [(integralFacts_of_isDeligneMumford hM).integral_one, mul_comm]
  · obtain ⟨hT, hC, weight, chart, h, hint⟩ := exists_isOrbifoldAtlas_space hM hs hd
    exact hint ▸ (h.existsUnique_isPushforward hd f I α).exists

/-- **Push-forwards from graphs with edges vanish on the smooth curves.** -/
theorem pullback_smoothInclusion_eq_zero (hM : M.IsDeligneMumford)
    {g n : ℕ} {Γ : StableGraph g n} (hΓ : Γ.numEdges ≠ 0)
    {α : ComplexCohomology (∀ v, M.space (Γ.genus v) (Γ.valence v))}
    {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.glueGraph Γ) (M.productIntegral Γ.genus Γ.valence) (M.integral g n)
      α β) :
    ComplexCohomology.pullback (smoothInclusion M g n) β = 0 := by
  have hb := Γ.bounds
  have hv := Γ.numVertices_pos
  have := fun v => compactSpace_space hM (Γ.genus v) (Γ.valence v)
  exact pullback_smoothInclusion_eq_zero_of_mem_boundary hM (by omega) (by omega)
    (glueGraph_mem_boundary hM hΓ) hβ

/-- **The intersection facts hold on Deligne–Mumford data.** -/
theorem intersectionFacts_of_isDeligneMumford (hM : M.IsDeligneMumford) :
    IntersectionFacts M where
  toIntegralFacts := integralFacts_of_isDeligneMumford hM
  eq_zero_of_integral_mul _ _ hs _ hx := eq_zero_of_integral_mul hM hs hx
  stable_of_nonempty := stable_of_nonempty_space hM
  exists_boundary_joined g n h x := by
    refine Recon.exists_boundary_joined compactSpace_moduli (fun g n => ?_) hM h x
    by_cases hs : 2 < 2 * g + n
    · exact locallyPathConnectedSpace_moduli hs
    · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hs)
      exact ⟨fun x => isEmptyElim x⟩
  subsingleton_zero_three := subsingleton_space_zero_three hM
  glueGraph_of_noEdge _ _ Γ hΓ x := glueGraph_heq_of_noEdge hM Γ hΓ x
  pullback_smoothInclusion_eq_zero _ _ _ hΓ _ _ hβ :=
    pullback_smoothInclusion_eq_zero hM hΓ hβ

end StableMappingClass.Recon
