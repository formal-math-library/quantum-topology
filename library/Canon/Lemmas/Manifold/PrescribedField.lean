/-
Vector fields with given values on one compact set and values in convex sets on another one.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.OutwardFlow
import Canon.Lemmas.Manifold.SlideAlongArc

/-!
# Vector fields with prescribed values

A compact manifold with boundary has a smooth vector field, tangent to the boundary, which along
embedded patches in the interior has given values tangent to them, and along embedded curves values
in given open convex sets.

## Main results

* `Manifold.exists_field_mem_of_coordinates`: fields in convex sets, from local coordinates.
* `Manifold.exists_patchField`: local coordinates of a field along an immersed patch.
* `Manifold.exists_field_of_compact`: the vector field.
-/

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A field whose coordinates in one chart are smooth is smooth. -/
theorem contMDiffOn_coordinateField {x₀ : M} {U : Set M} (hU : U ⊆ (extChartAt I x₀).source)
    {u : M → E} (hu : ContMDiffOn I 𝓘(ℝ, E) ∞ u U) :
    ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, tangentCoordChange I x₀ x x (u x)⟩ : TangentBundle I M)) U := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  refine (e.contMDiffOn_iff fun x hx => e.mem_source.2 ?_).2
    ⟨contMDiffOn_id, hu.congr fun x hx => ?_⟩
  · have h := hU hx
    rwa [extChartAt_source] at h
  · exact (tangentCoordChange_comp ⟨⟨hU hx, mem_extChartAt_source x⟩, hU hx⟩).trans
      (tangentCoordChange_self (hU hx))

/-- Vector fields with values in convex sets are glued from local ones, which may be given by their
coordinates in a chart. -/
theorem exists_field_mem_of_coordinates [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    {t : M → Set E} (ht : ∀ x, Convex ℝ (t x))
    (h : ∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ u : M → E, ContMDiffOn I 𝓘(ℝ, E) ∞ u U ∧
      ∀ᶠ x in 𝓝 x₀, tangentCoordChange I x₀ x x (u x) ∈ t x) :
    ∃ V : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧ ∀ x, V x ∈ t x := by
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := I) (n := (⊤ : ℕ∞))
    (F_fiber := E) (TangentSpace I : M → Type _) t ht fun x₀ => by
      obtain ⟨U, hU, u, hu, hut⟩ := h x₀
      refine ⟨U ∩ ((extChartAt I x₀).source ∩ {x | tangentCoordChange I x₀ x x (u x) ∈ t x}),
        inter_mem hU (inter_mem (extChartAt_source_mem_nhds x₀) hut),
        fun x => tangentCoordChange I x₀ x x (u x),
        contMDiffOn_coordinateField (fun x hx => hx.2.1) (hu.mono inter_subset_left),
        fun x hx => hx.2.2⟩
  exact ⟨fun x => V x, V.contMDiff, hV⟩

/-- A vector field along an immersed patch has near each point smooth coordinates that are functions
on the manifold. -/
theorem exists_patchField [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : F → M} {O : Set F} (hO : IsOpen O)
    (hP : ContMDiffOn 𝓘(ℝ, F) I ∞ P O) {ξ : F → F} (hξ : ContDiff ℝ ∞ ξ) {q₀ : F} (hq₀ : q₀ ∈ O)
    (hd : Injective (mfderiv 𝓘(ℝ, F) I P q₀)) :
    ∃ U ∈ 𝓝 (P q₀), ∃ u : M → E, ContMDiffOn I 𝓘(ℝ, E) ∞ u U ∧ ∀ᶠ q in 𝓝 q₀,
      tangentCoordChange I (P q₀) (P q) (P q) (u (P q)) = mfderiv 𝓘(ℝ, F) I P q (ξ q) := by
  set φ := extChartAt I (P q₀) with hφ
  set G : F → E := φ ∘ P with hG
  set O' : Set F := O ∩ P ⁻¹' φ.source with hO'
  have hO'o : IsOpen O' := hP.continuousOn.isOpen_inter_preimage hO (isOpen_extChartAt_source _)
  have hq₀' : q₀ ∈ O' := ⟨hq₀, mem_extChartAt_source _⟩
  have hGs : ContDiffOn ℝ ∞ G O' := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (n := ∞)).comp (hP.mono inter_subset_left) fun q hq =>
      (extChartAt_source I (P q₀) ▸ hq.2 :))
  have hGd : ∀ q ∈ O', ∀ v, fderiv ℝ G q v =
      tangentCoordChange I (P q) (P q₀) (P q) (mfderiv 𝓘(ℝ, F) I P q v) := fun q hq v => by
    have hq' : P q ∈ (chartAt H (P q₀)).source := extChartAt_source I (P q₀) ▸ hq.2
    have h := mfderiv_comp q (mdifferentiableAt_extChartAt hq')
      ((hP.contMDiffAt (hO.mem_nhds hq.1)).mdifferentiableAt (by simp))
    exact (DFunLike.congr_fun (mfderiv_eq_fderiv.symm.trans h) v).trans
      (SlideAlongArc.mfderiv_extChartAt_apply hq' _)
  have hself : ∀ v : E, tangentCoordChange I (P q₀) (P q₀) (P q₀) v = v := fun v =>
    tangentCoordChange_self (mem_extChartAt_source _)
  have hinj : Injective (fderiv ℝ G q₀) := fun v w h => hd <|
    (hself _).symm.trans ((hGd q₀ hq₀' v).symm.trans (h.trans ((hGd q₀ hq₀' w).trans (hself _))))
  obtain ⟨B₀, hB₀⟩ := (fderiv ℝ G q₀ : F →ₗ[ℝ] E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  set B : E →L[ℝ] F := LinearMap.toContinuousLinearMap B₀
  have hB : ∀ v, B (fderiv ℝ G q₀ v) = v := fun v => LinearMap.congr_fun hB₀ v
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨Γ, hΓ₀, hΓO, hΓ, -, hΓs⟩ := exists_openPartialHomeomorph_contDiffOn hO'o hq₀'
    (G := fun q => B (G q)) (B.contDiff.comp_contDiffOn hGs) (A := ContinuousLinearEquiv.refl ℝ F)
    ((B.hasFDerivAt.comp q₀ ((hGs.differentiableOn (by simp)).differentiableAt
      (hO'o.mem_nhds hq₀')).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext hB))
  set U : Set M := φ.source ∩ φ ⁻¹' (B ⁻¹' Γ.target) with hU
  have hUo : IsOpen U := (continuousOn_extChartAt _).isOpen_inter_preimage
    (isOpen_extChartAt_source _) (Γ.open_target.preimage B.continuous)
  have hπ : ContMDiffOn I 𝓘(ℝ, F) ∞ (fun x => Γ.symm (B (φ x))) U :=
    hΓs.contMDiffOn.comp (B.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (n := ∞)).mono fun x hx => (extChartAt_source I (P q₀) ▸ hx.1 :)))
      fun x hx => hx.2
  have hmem : ∀ q ∈ Γ.source, P q ∈ U ∧ Γ.symm (B (φ (P q))) = q := fun q hq => by
    have h : B (φ (P q)) = Γ q := (hΓ q).symm
    exact ⟨⟨(hΓO hq).2, show B (φ (P q)) ∈ _ from h ▸ Γ.map_source hq⟩, h ▸ Γ.left_inv hq⟩
  refine ⟨U, hUo.mem_nhds (hmem q₀ hΓ₀).1,
    fun x => fderiv ℝ G (Γ.symm (B (φ x))) (ξ (Γ.symm (B (φ x)))), ?_, ?_⟩
  · have h : ContDiffOn ℝ ∞ (fun q => fderiv ℝ G q (ξ q)) O' :=
      (hGs.fderiv_of_isOpen hO'o (by simp)).clm_apply hξ.contDiffOn
    exact h.contMDiffOn.comp hπ fun x hx => hΓO (Γ.map_target hx.2)
  · filter_upwards [Γ.open_source.mem_nhds hΓ₀] with q hq
    rw [(hmem q hq).2, hGd q (hΓO hq)]
    exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, (hΓO hq).2⟩,
      mem_extChartAt_source _⟩).trans (tangentCoordChange_self (mem_extChartAt_source _))

end Coordinates

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- **Vector fields with given values on one compact set and values in convex sets on another
one**, tangent to the boundary. -/
theorem exists_field_of_compact {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] {g : A → M} (hg : Continuous g) (hgi : Injective g)
    (hgint : ∀ a, (𝓡∂ n).IsInteriorPoint (g a)) {w : A → EuclideanSpace ℝ (Fin n)}
    (hw : ∀ a₀, ∃ U ∈ 𝓝 (g a₀), ∃ u : M → EuclideanSpace ℝ (Fin n),
      ContMDiffOn (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ u U ∧ ∀ᶠ a in 𝓝 a₀,
        tangentCoordChange (𝓡∂ n) (g a₀) (g a) (g a) (u (g a)) = w a)
    {f : B → M} (hf : Continuous f) (hfi : Injective f) {Q : B → Set (EuclideanSpace ℝ (Fin n))}
    (hQ : ∀ b, Convex ℝ (Q b))
    (hQo : ∀ (b₀ : B) (v : B → EuclideanSpace ℝ (Fin n)),
      ContinuousAt (fun b => (⟨f b, v b⟩ : TangentBundle (𝓡∂ n) M)) b₀ → v b₀ ∈ Q b₀ →
        ∀ᶠ b in 𝓝 b₀, v b ∈ Q b)
    (hAB : ∀ a b, g a = f b → w a ∈ Q b)
    (hB : ∀ b, f b ∉ range g →
      ∃ v ∈ Q b, (𝓡∂ n).IsBoundaryPoint (f b) → v 0 = 0) :
    ∃ V : ∀ x : M, TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ n) M)) ∧
      (∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (V x) 0 = 0) ∧
      (∀ a, V (g a) = w a) ∧ ∀ b, V (f b) ∈ Q b := by
  let t : M → Set (EuclideanSpace ℝ (Fin n)) := fun x => {v | ((𝓡∂ n).IsBoundaryPoint x → v 0 = 0) ∧
    (∀ a, g a = x → v = w a) ∧ ∀ b, f b = x → v ∈ Q b}
  have ht : ∀ x, Convex ℝ (t x) := by
    rintro x v ⟨hv, hv', hv''⟩ v₁ ⟨hv₁, hv₁', hv₁''⟩ a b ha hb hab
    refine ⟨fun hx => by simp [hv hx, hv₁ hx], fun c hc => ?_, fun c hc =>
      hQ c (hv'' c hc) (hv₁'' c hc) ha hb hab⟩
    rw [hv' c hc, hv₁' c hc, ← add_smul, hab, one_smul]
  suffices h : ∀ x₀, ∃ U ∈ 𝓝 x₀, ∃ u : M → EuclideanSpace ℝ (Fin n),
      ContMDiffOn (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ u U ∧
      ∀ᶠ x in 𝓝 x₀, tangentCoordChange (𝓡∂ n) x₀ x x (u x) ∈ t x by
    obtain ⟨V, hV, h⟩ := exists_field_mem_of_coordinates ht h
    exact ⟨V, hV, fun x => (h x).1, fun a => (h _).2.1 a rfl, fun b => (h _).2.2 b rfl⟩
  intro x₀
  -- local coordinates with the first two properties
  have hself : ∀ v : EuclideanSpace ℝ (Fin n), tangentCoordChange (𝓡∂ n) x₀ x₀ x₀ v = v := fun v =>
    tangentCoordChange_self (mem_extChartAt_source _)
  obtain ⟨U, hU, u, hu, hb, ha, hQ₀⟩ : ∃ U ∈ 𝓝 x₀, ∃ u : M → EuclideanSpace ℝ (Fin n),
      ContMDiffOn (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ u U ∧
      (∀ᶠ x in 𝓝 x₀, (𝓡∂ n).IsBoundaryPoint x → tangentCoordChange (𝓡∂ n) x₀ x x (u x) 0 = 0) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ a, g a = x → tangentCoordChange (𝓡∂ n) x₀ x x (u x) = w a) ∧
      ∀ b, f b = x₀ → u x₀ ∈ Q b := by
    by_cases hx : x₀ ∈ range g
    · obtain ⟨a₀, rfl⟩ := hx
      obtain ⟨U, hU, u, hu, hua⟩ := hw a₀
      refine ⟨U, hU, u, hu, ?_, ?_, fun b hb => ?_⟩
      · filter_upwards [((𝓡∂ n).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).mem_nhds (hgint a₀)]
          with x hx hb
        exact absurd hb (((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx)
      · refine (hg.isClosedMap.eventually_nhds_fiber (p := fun a =>
          tangentCoordChange (𝓡∂ n) (g a₀) (g a) (g a) (u (g a)) = w a) _ fun a ha => ?_).mono
          fun x hx a ha => ha ▸ hx a ha
        rwa [hgi ha]
      · have h := hua.self_of_nhds
        rw [hself] at h
        exact h ▸ hAB a₀ b hb.symm
    · have hn : ∀ᶠ x in 𝓝 x₀, ∀ a, g a ≠ x := by
        filter_upwards [(isCompact_range hg).isClosed.isOpen_compl.mem_nhds hx] with x hx a ha
        exact hx ⟨a, ha⟩
      obtain ⟨v, hv, hvQ⟩ : ∃ v : EuclideanSpace ℝ (Fin n),
          ((𝓡∂ n).IsBoundaryPoint x₀ → v 0 = 0) ∧ ∀ b, f b = x₀ → v ∈ Q b := by
        by_cases hb : x₀ ∈ range f
        · obtain ⟨b, rfl⟩ := hb
          obtain ⟨v, hv, h0⟩ := hB b hx
          exact ⟨v, h0, fun b' hb' => hfi hb' ▸ hv⟩
        · exact ⟨0, fun _ => rfl, fun b hb' => absurd ⟨b, hb'⟩ hb⟩
      exact ⟨univ, univ_mem, fun _ => v, contMDiffOn_const,
        eventually_tangentCoordChange_apply_zero hv, hn.mono fun x hx a ha => absurd ha (hx a), hvQ⟩
  refine ⟨U, hU, u, hu, ?_⟩
  have hc : ContinuousAt (fun x => (⟨x, tangentCoordChange (𝓡∂ n) x₀ x x (u x)⟩ :
      TangentBundle (𝓡∂ n) M)) x₀ := by
    have h := contMDiffOn_coordinateField (I := 𝓡∂ n) (x₀ := x₀)
      (U := U ∩ (extChartAt (𝓡∂ n) x₀).source) inter_subset_right (hu.mono inter_subset_left)
    exact h.continuousOn.continuousAt (inter_mem hU (extChartAt_source_mem_nhds x₀))
  have hfQ : ∀ᶠ x in 𝓝 x₀, ∀ b, f b = x → tangentCoordChange (𝓡∂ n) x₀ x x (u x) ∈ Q b := by
    refine (hf.isClosedMap.eventually_nhds_fiber (p := fun b =>
      tangentCoordChange (𝓡∂ n) x₀ (f b) (f b) (u (f b)) ∈ Q b) x₀ fun b hb => ?_).mono
      fun x hx b hb => hb ▸ hx b hb
    obtain rfl : f b = x₀ := hb
    refine hQo b (fun b' => tangentCoordChange (𝓡∂ n) (f b) (f b') (f b') (u (f b'))) ?_ ?_
    · exact ContinuousAt.comp (f := f) hc hf.continuousAt
    · show tangentCoordChange (𝓡∂ n) (f b) (f b) (f b) (u (f b)) ∈ Q b
      rw [hself]
      exact hQ₀ b rfl
  filter_upwards [hb, ha, hfQ] with x h1 h2 h3 using ⟨h1, h2, h3⟩

end Manifold
