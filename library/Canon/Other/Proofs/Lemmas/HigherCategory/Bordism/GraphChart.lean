import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse

/-!
# Fibrewise submanifolds as graphs over their tangent spaces

Near each of its points a fibrewise submanifold is the set of values of a fibrewise smooth section
of any linear projection of the fibre space onto the tangent space of the member at that point.
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] {d : ℕ} {S : Set (E × P)}

/-- The tangent space at a point of a member of a fibrewise submanifold is the image of the
subspace of any chart under the derivative of the inverse chart. -/
theorem span_tangentConeAt_eq_map {p : E × P} (hp : p ∈ S)
    {Φ : OpenPartialHomeomorph (E × P) (E × P)} {L : Submodule ℝ E} (hpΦ : p ∈ Φ.source)
    (hsnd : ∀ q ∈ Φ.source, (Φ q).2 = q.2)
    (hs : IsSmoothAlongFibres (fun q ↦ (Φ q).1) Φ.source)
    (hs' : IsSmoothAlongFibres (fun q ↦ (Φ.symm q).1) Φ.target)
    (hmem : ∀ q ∈ Φ.source, (q ∈ S ↔ (Φ q).1 ∈ L)) :
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) =
        L.map (fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ p)).toLinearMap ∧
      (fibreDeriv (fun q ↦ (Φ q).1) p).comp (fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ p)) =
        ContinuousLinearMap.id ℝ E := by
  set φ := fun e ↦ (Φ (e, p.2)).1
  set ψ := fun e ↦ (Φ.symm (e, p.2)).1
  set A := fibreDeriv (fun q ↦ (Φ q).1) p
  set B := fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ p)
  set y₀ := (Φ p).1
  have hp2 : (Φ p).2 = p.2 := hsnd p hpΦ
  have hΦp : Φ p = (y₀, p.2) := Prod.ext rfl hp2
  have htgt : (y₀, p.2) ∈ Φ.target := hΦp ▸ Φ.map_source hpΦ
  have hψy : ψ y₀ = p.1 := by simp [ψ, ← hΦp, Φ.left_inv hpΦ]
  have hA : HasFDerivAt φ A p.1 := hs.hasFDerivAt hpΦ
  have hB : HasFDerivAt ψ B y₀ := by
    rw [show B = fibreDeriv (fun q ↦ (Φ.symm q).1) (y₀, p.2) from
      congrArg (fibreDeriv fun q ↦ (Φ.symm q).1) hΦp]
    exact hs'.hasFDerivAt htgt
  have hsrc : {e | (e, p.2) ∈ Φ.source} ∈ 𝓝 p.1 :=
    (Φ.open_source.preimage (Continuous.prodMk_left p.2)).mem_nhds hpΦ
  have htgt' : {e | (e, p.2) ∈ Φ.target} ∈ 𝓝 y₀ :=
    (Φ.open_target.preimage (Continuous.prodMk_left p.2)).mem_nhds htgt
  have hψφ : ∀ e, (e, p.2) ∈ Φ.source → ψ (φ e) = e := fun e he ↦ by
    have h : Φ (e, p.2) = (φ e, p.2) := Prod.ext rfl (hsnd _ he)
    simp [ψ, ← h, Φ.left_inv he]
  have hψsrc : ∀ y, (y, p.2) ∈ Φ.target → (ψ y, p.2) ∈ Φ.source ∧ φ (ψ y) = y := fun y hy ↦ by
    have h : Φ.symm (y, p.2) = (ψ y, p.2) := by
      refine Prod.ext rfl ?_
      rw [← hsnd _ (Φ.map_target hy), Φ.right_inv hy]
    exact ⟨h ▸ Φ.map_target hy, by simp [φ, ← h, Φ.right_inv hy]⟩
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E :=
    (HasFDerivAt.comp (g := ψ) (f := φ) p.1 hB hA).unique
      ((hasFDerivAt_id p.1).congr_of_eventuallyEq
        (Filter.eventually_of_mem hsrc fun e he ↦ hψφ e he))
  have hAB : A.comp B = ContinuousLinearMap.id ℝ E :=
    ((hψy.symm ▸ hA : HasFDerivAt φ A (ψ y₀)).comp y₀ hB).unique
      ((hasFDerivAt_id y₀).congr_of_eventuallyEq
        (Filter.eventually_of_mem htgt' fun y hy ↦ (hψsrc y hy).2))
  refine ⟨le_antisymm (Submodule.span_le.2 fun v hv ↦ ?_) ?_, hAB⟩
  · rw [← tangentConeAt_inter_nhds hsrc] at hv
    have h₁ := hA.hasFDerivWithinAt.mapsTo_tangent_cone hv
    have hsub : φ '' ({e | (e, p.2) ∈ S} ∩ {e | (e, p.2) ∈ Φ.source}) ⊆ L := by
      rintro _ ⟨e, ⟨he, he'⟩, rfl⟩
      exact (hmem _ he').1 he
    have hAv : A v ∈ L := by
      obtain ⟨α, F, hF, c, z, -, hmz, hlim⟩ :=
        exists_fun_of_mem_tangentConeAt (tangentConeAt_mono hsub h₁)
      refine L.closed_of_finiteDimensional.mem_of_tendsto hlim (hmz.mono fun a ha ↦
        L.smul_mem _ ?_)
      have hy₀ : y₀ ∈ L := (hmem p hpΦ).1 hp
      simpa [φ, y₀] using L.sub_mem ha hy₀
    exact ⟨A v, hAv, DFunLike.congr_fun hBA v⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine Submodule.subset_span ?_
    have hy₀ : y₀ ∈ L := (hmem p hpΦ).1 hp
    have hcone : v ∈ tangentConeAt ℝ ((L : Set E) ∩ {y | (y, p.2) ∈ Φ.target}) y₀ := by
      rw [tangentConeAt_inter_nhds htgt']
      simpa using mem_tangentConeAt_of_segment_subset (y := y₀ + v)
        (L.convex.segment_subset hy₀ (L.add_mem hy₀ hv))
    have h₂ := hB.hasFDerivWithinAt.mapsTo_tangent_cone hcone
    rw [hψy] at h₂
    refine tangentConeAt_mono ?_ h₂
    rintro _ ⟨y, ⟨hy, hyt⟩, rfl⟩
    refine (hmem _ (hψsrc y hyt).1).2 ?_
    show φ (ψ y) ∈ L
    rwa [(hψsrc y hyt).2]

/-- The members of a fibrewise `d`-dimensional submanifold have tangent spaces of dimension `d`. -/
theorem IsFibrewiseSubmanifold.finrank_span_tangentConeAt (hS : IsFibrewiseSubmanifold d S)
    {p : E × P} (hp : p ∈ S) :
    Module.finrank ℝ (Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1)) = d := by
  obtain ⟨Φ, L, hpΦ, hL, hsnd, hs, hs', hmem⟩ := hS p hp
  obtain ⟨hT, hAB⟩ := span_tangentConeAt_eq_map hp hpΦ hsnd hs hs' hmem
  rw [hT, ← hL]
  exact (Submodule.equivMapOfInjective _
    (Function.LeftInverse.injective fun v ↦ DFunLike.congr_fun hAB v) L).finrank_eq.symm

/-- Near each of its points a fibrewise submanifold consists of the values of a fibrewise smooth
section of a projection onto the tangent space at that point. -/
theorem IsFibrewiseSubmanifold.exists_graph (hS : IsFibrewiseSubmanifold d S) {p : E × P}
    (hp : p ∈ S) {T : Submodule ℝ E}
    (hT : T = Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1))
    (π : E →L[ℝ] T) (hπ : ∀ x : T, π x = x) :
    ∃ (O : Set (T × P)) (W : Set (E × P)) (σ : T × P → E),
      IsOpen O ∧ IsOpen W ∧ p ∈ W ∧ IsSmoothAlongFibres σ O ∧
        (∀ x ∈ O, (σ x, x.2) ∈ S ∧ π (σ x) = x.1) ∧
        ∀ q ∈ W, q ∈ S → (π q.1, q.2) ∈ O ∧ σ (π q.1, q.2) = q.1 := by
  obtain ⟨Φ, L, hpΦ, hL, hsnd, hs, hs', hmem⟩ := hS p hp
  obtain ⟨hTmap, hAB⟩ := span_tangentConeAt_eq_map hp hpΦ hsnd hs hs' hmem
  rw [← hT] at hTmap
  set B := fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ p)
  let U : Set (L × P) := {x | ((x.1 : E), x.2) ∈ Φ.target}
  let f : L × P → T := fun x ↦ π (Φ.symm ((x.1 : E), x.2)).1
  have hU : IsOpen U := Φ.open_target.preimage (by fun_prop)
  have hf : IsSmoothAlongFibres f U := (hs'.comp_left π).comp_right Φ.open_target L.subtypeL
  let x₀ : L × P := (⟨(Φ p).1, (hmem p hpΦ).1 hp⟩, p.2)
  have hx₀ : ((x₀.1 : E), x₀.2) = Φ p := Prod.ext rfl (hsnd p hpΦ).symm
  have hx₀U : x₀ ∈ U := show ((x₀.1 : E), x₀.2) ∈ Φ.target from hx₀ ▸ Φ.map_source hpΦ
  have hd : fibreDeriv f x₀ = (π.comp B).comp L.subtypeL := by
    have h := hs'.hasFDerivAt (show ((x₀.1 : E), x₀.2) ∈ Φ.target from hx₀U)
    exact ((π.hasFDerivAt.comp (L.subtypeL x₀.1) h).comp x₀.1 L.subtypeL.hasFDerivAt).fderiv.trans
      (by rw [hx₀])
  have hinj : Function.Injective ((π.comp B).comp L.subtypeL).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have hv' : π (B v) = 0 := hv
    have hBv : B v ∈ T := hTmap ▸ ⟨v, v.2, rfl⟩
    have h0 : (⟨B v, hBv⟩ : T) = 0 := (hπ _).symm.trans hv'
    exact Subtype.ext ((DFunLike.congr_fun hAB (v : E)).symm.trans
      (by simp [show B v = 0 from congrArg Subtype.val h0]))
  have hdim : Module.finrank ℝ L = Module.finrank ℝ T :=
    hL.trans (hT ▸ hS.finrank_span_tangentConeAt hp).symm
  let e := (LinearEquiv.ofBijective _
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩)
    |>.toContinuousLinearEquiv
  obtain ⟨G, hxG, hGU, hGf, hGs⟩ := hf.exists_openPartialHomeomorph hU hx₀U e
    (hd ▸ ContinuousLinearMap.ext fun v ↦ rfl)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : E →L[ℝ] L, ∀ y : L, ρ y = y := by
    obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective L.subtype L.ker_subtype
    exact ⟨ρ.toContinuousLinearMap, fun y ↦ DFunLike.congr_fun hρ y⟩
  have hG' : ∀ y ∈ G.target,
      ((((G.symm y).1 : L) : E), y.2) ∈ Φ.target ∧ f ((G.symm y).1, y.2) = y.1 := fun y hy ↦ by
    have h := (hGf _ (G.map_target hy)).symm.trans (G.right_inv hy)
    have h2 : (G.symm y).2 = y.2 := congrArg Prod.snd h
    exact ⟨h2 ▸ hGU (G.map_target hy), h2 ▸ congrArg Prod.fst h⟩
  refine ⟨G.target, Φ.source ∩ (fun q ↦ (ρ (Φ q).1, q.2)) ⁻¹' G.source,
    fun y ↦ (Φ.symm (((G.symm y).1 : E), y.2)).1, G.open_target,
    ((ρ.continuous.comp_continuousOn (continuous_fst.comp_continuousOn Φ.continuousOn)).prodMk
      continuous_snd.continuousOn).isOpen_inter_preimage Φ.open_source G.open_source,
    ⟨hpΦ, ?_⟩, hs'.comp (hGs.comp_left L.subtypeL) G.open_target Φ.open_target
      fun y hy ↦ (hG' y hy).1, fun y hy ↦ ⟨?_, (hG' y hy).2⟩, fun q hq hqS ↦ ?_⟩
  · show (ρ (x₀.1 : E), p.2) ∈ G.source
    rw [hρ]
    exact hxG
  · have hy' := (hG' y hy).1
    have h2 : (Φ.symm (((G.symm y).1 : E), y.2)).2 = y.2 := by
      rw [← hsnd _ (Φ.map_target hy'), Φ.right_inv hy']
    show ((Φ.symm (((G.symm y).1 : E), y.2)).1, y.2) ∈ S
    rw [show ((Φ.symm (((G.symm y).1 : E), y.2)).1, y.2) = Φ.symm (((G.symm y).1 : E), y.2) from
      Prod.ext rfl h2.symm]
    refine (hmem _ (Φ.map_target hy')).2 ?_
    rw [Φ.right_inv hy']
    exact (G.symm y).1.2
  · let y : L := ⟨(Φ q).1, (hmem q hq.1).1 hqS⟩
    have hρy : ρ (Φ q).1 = y := hρ y
    have hyG : (y, q.2) ∈ G.source := hρy ▸ hq.2
    have hback : Φ.symm ((y : E), q.2) = q := by
      rw [show ((y : E), q.2) = Φ q from Prod.ext rfl (hsnd q hq.1).symm, Φ.left_inv hq.1]
    have hGy : G (y, q.2) = (π q.1, q.2) := by
      rw [hGf _ hyG]
      simp [f, hback]
    refine ⟨hGy ▸ G.map_source hyG, ?_⟩
    show (Φ.symm (((G.symm (π q.1, q.2)).1 : E), q.2)).1 = q.1
    rw [← hGy, G.left_inv hyG, hback]

end Canon.Bordism
