import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Images of a compact manifold under a family of embeddings

A set which near a point consists of the values of a family of immersions, smooth along the
fibres, is there a fibrewise submanifold. So the images of the interior of a compact manifold
under a family of embeddings, smooth in finitely many parameters which depend continuously on a
point of a compact space, form a fibrewise submanifold.

## Main results

* `Canon.Bordism.exists_chart_of_parametrisation`
* `Canon.Bordism.exists_parametrisation`
* `Canon.Bordism.isFibrewiseSubmanifold_image`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

universe u

variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P : Type*} [TopologicalSpace P]

/-- Where a set is the set of values of a family of immersions it has straightening charts. -/
theorem exists_chart_of_parametrisation {O : Set (V × P)} (hO : IsOpen O) {g : V × P → E}
    (hg : IsSmoothAlongFibres g O) {x₀ : V × P} (hx₀ : x₀ ∈ O)
    (hinj : Injective (fibreDeriv g x₀)) {S : Set (E × P)}
    (hmem : ∀ x ∈ O, (g x, x.2) ∈ S)
    (hnear : ∀ O' ∈ 𝓝 x₀, ∀ᶠ q in 𝓝 (g x₀, x₀.2),
      q ∈ S → ∃ v, (v, q.2) ∈ O' ∧ g (v, q.2) = q.1) :
    ∃ (Φ : OpenPartialHomeomorph (E × P) (E × P)) (L : Submodule ℝ E),
      (g x₀, x₀.2) ∈ Φ.source ∧ Module.finrank ℝ L = Module.finrank ℝ V ∧
      (∀ q ∈ Φ.source, (Φ q).2 = q.2) ∧
      IsSmoothAlongFibres (fun q ↦ (Φ q).1) Φ.source ∧
      IsSmoothAlongFibres (fun q ↦ (Φ.symm q).1) Φ.target ∧
      ∀ q ∈ Φ.source, (q ∈ S ↔ (Φ q).1 ∈ L) := by
  set D := fibreDeriv g x₀
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range D.toLinearMap)
  let Dh : V × C →L[ℝ] E := D.coprod C.subtypeL
  have hbij : Bijective Dh := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
    · have hx' : D x.1 + (x.2 : E) = 0 := hx
      have h0 : D x.1 = 0 := by
        refine Submodule.disjoint_def.1 hC.disjoint _ ⟨_, rfl⟩ ?_
        rw [eq_neg_of_add_eq_zero_left hx']
        exact C.neg_mem x.2.2
      refine Prod.ext ((injective_iff_map_eq_zero D).1 hinj _ h0) (Subtype.ext ?_)
      simpa [h0] using hx'
    · obtain ⟨a, ⟨v, rfl⟩, c, hc, hac⟩ := Submodule.mem_sup.1
        (hC.sup_eq_top ▸ Submodule.mem_top : y ∈ LinearMap.range D.toLinearMap ⊔ C)
      exact ⟨(v, ⟨c, hc⟩), hac⟩
  let A : (V × C) ≃L[ℝ] E := (LinearEquiv.ofBijective Dh.toLinearMap hbij).toContinuousLinearEquiv
  let r : V × C →L[ℝ] V := ContinuousLinearMap.fst ℝ V C
  set O₁ : Set ((V × C) × P) := {q | (r q.1, q.2) ∈ O}
  have hO₁ : IsOpen O₁ := hO.preimage (by fun_prop)
  let h : (V × C) × P → E := fun q ↦ g (r q.1, q.2) + (q.1.2 : E)
  have hh : IsSmoothAlongFibres h O₁ :=
    (hg.comp_right hO r).add
      (IsSmoothAlongFibres.of_contDiff (g := fun e : V × C ↦ (e.2 : E))
        (C.subtypeL.comp (ContinuousLinearMap.snd ℝ V C)).contDiff)
  set q₀ : (V × C) × P := ((x₀.1, 0), x₀.2)
  have hq₀ : q₀ ∈ O₁ := hx₀
  have hA : (A : V × C →L[ℝ] E) = fibreDeriv h q₀ := by
    have h₁ : HasFDerivAt (fun e : V × C ↦ g (e.1, x₀.2) + (e.2 : E))
        (D.comp r + C.subtypeL.comp (ContinuousLinearMap.snd ℝ V C)) (x₀.1, 0) :=
      ((hg.hasFDerivAt hx₀).comp (f := r) (x₀.1, (0 : C)) r.hasFDerivAt).add
        (C.subtypeL.comp (ContinuousLinearMap.snd ℝ V C)).hasFDerivAt
    refine Eq.trans ?_ h₁.fderiv.symm
    exact ContinuousLinearMap.ext fun x ↦ rfl
  obtain ⟨G, hGq, hGO, hG, hGs⟩ := hh.exists_openPartialHomeomorph hO₁ hq₀ A hA
  have hGval : ∀ v s, ((v, (0 : C)), s) ∈ G.source → G ((v, 0), s) = (g (v, s), s) :=
    fun v s hvs ↦ by simp [hG _ hvs, h, r]
  have hGsnd : ∀ y ∈ G.target, (G.symm y).2 = y.2 := fun y hy ↦ by
    simpa [hG _ (G.map_target hy)] using congrArg Prod.snd (G.right_inv hy)
  let O' : Set (V × P) := {x | ((x.1, (0 : C)), x.2) ∈ G.source}
  have hO' : O' ∈ 𝓝 x₀ :=
    (G.open_source.preimage (by fun_prop)).mem_nhds (show x₀ ∈ O' from hGq)
  obtain ⟨W, hWsub, hWo, hpW⟩ := mem_nhds_iff.1 (hnear O' hO')
  let H : (V × C) × P ≃ₜ E × P := A.toHomeomorph.prodCongr (Homeomorph.refl P)
  let Φ := (G.symm.transHomeomorph H).restrOpen W hWo
  have hsrc : ∀ q ∈ Φ.source, q ∈ G.target ∧ q ∈ W := fun q hq ↦ ⟨hq.1, hq.2⟩
  have hpt : (g x₀, x₀.2) ∈ G.target := by
    have := G.map_source hGq
    rwa [hGval _ _ hGq] at this
  refine ⟨Φ, LinearMap.range (A.toLinearMap.comp (LinearMap.inl ℝ V C)), ⟨hpt, hpW⟩,
    LinearMap.finrank_range_of_inj (A.injective.comp fun a b hab ↦ congrArg Prod.fst hab),
    fun q hq ↦ hGsnd q (hsrc q hq).1, (hGs.comp_left (A : V × C →L[ℝ] E)).mono fun q hq ↦
      (hsrc q hq).1, ?_, fun q hq ↦ ?_⟩
  · have hto : IsSmoothAlongFibres (fun y : E × P ↦ h (A.symm y.1, y.2))
        {y | ((A.symm : E →L[ℝ] V × C) y.1, y.2) ∈ O₁} :=
      hh.comp_right hO₁ (A.symm : E →L[ℝ] V × C)
    refine ⟨fun y hy ↦ ?_, fun i ↦ ?_⟩
    · refine (hto.1 y (hGO hy.1)).congr_of_eventuallyEq ?_
      filter_upwards [(Φ.open_target.preimage (Continuous.prodMk_left y.2)).mem_nhds hy] with e he
      exact congrArg Prod.fst (hG _ (show (A.symm e, y.2) ∈ G.source from he.1))
    · refine ((hto.2 i).mono fun y hy ↦ hGO hy.1).congr fun y hy ↦ ?_
      refine (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ i).eq_of_nhds
      filter_upwards [(Φ.open_target.preimage (Continuous.prodMk_left y.2)).mem_nhds hy] with e he
      exact congrArg Prod.fst (hG _ (show (A.symm e, y.2) ∈ G.source from he.1))
  · obtain ⟨hqt, hqW⟩ := hsrc q hq
    constructor
    · intro hqS
      obtain ⟨v, hv, hvq⟩ := hWsub hqW hqS
      refine ⟨v, ?_⟩
      show A (v, 0) = A (G.symm q).1
      have : G.symm q = ((v, 0), q.2) := by
        rw [← G.left_inv hv, hGval _ _ hv, hvq]
      rw [this]
    · rintro ⟨v, hv⟩
      have hv' : (v, (0 : C)) = (G.symm q).1 := A.injective hv
      have hs : ((v, (0 : C)), q.2) ∈ G.source := by
        rw [hv', ← hGsnd q hqt]
        exact G.map_target hqt
      have hq' : (g (v, q.2), q.2) = q := by
        rw [← hGval _ _ hs, hv', ← hGsnd q hqt]
        exact G.right_inv hqt
      exact hq' ▸ hmem (v, q.2) (hGO hs)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {X : Type*}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {f : Q × X → E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- At an interior point a family of maps has a parametrisation by an open set, whose derivative
along the fibre is the differential of the member. -/
theorem exists_parametrisation (hf : ContMDiff (𝓘(ℝ, Q).prod I) 𝓘(ℝ, E) ∞ f) {φ : P → Q}
    (hφ : Continuous φ) {x₀ : X} (hx₀ : I.IsInteriorPoint x₀) (s₀ : P) :
    ∃ (U : Set V) (v₀ : V) (ψ : V → X), IsOpen U ∧ v₀ ∈ U ∧ ψ v₀ = x₀ ∧ ContinuousOn ψ U ∧
      (∀ v ∈ U, I.IsInteriorPoint (ψ v)) ∧ (∀ U' ∈ 𝓝 v₀, ψ '' (U' ∩ U) ∈ 𝓝 x₀) ∧
      IsSmoothAlongFibres (fun q : V × P ↦ f (φ q.2, ψ q.1)) (U ×ˢ univ) ∧
      fibreDeriv (fun q : V × P ↦ f (φ q.2, ψ q.1)) (v₀, s₀) =
        mfderiv I 𝓘(ℝ, E) (fun x ↦ f (φ s₀, x)) x₀ := by
  set e := extChartAt I x₀
  have hint : e x₀ ∈ interior e.target := I.isInteriorPoint_iff.1 hx₀
  have hψc : ContinuousOn e.symm (interior e.target) :=
    (continuousOn_extChartAt_symm x₀).mono interior_subset
  refine ⟨interior e.target, e x₀, e.symm, isOpen_interior, hint,
    e.left_inv (mem_extChartAt_source x₀), hψc, fun v hv ↦ ?_, fun U' hU' ↦ ?_, ?_, ?_⟩
  · have hvt := interior_subset hv
    have hsrc : e.symm v ∈ (chartAt H x₀).source := by
      have := e.map_target hvt
      rwa [extChartAt_source] at this
    refine (I.isInteriorPoint_iff_of_mem_atlas (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      (chart_mem_atlas H x₀) hsrc).2 ?_
    show e (e.symm v) ∈ interior ((chartAt H x₀).extend I).target
    rwa [e.right_inv hvt]
  · obtain ⟨U'', hU''sub, hU''o, hU''⟩ := mem_nhds_iff.1 hU'
    have hev : ∀ᶠ x in 𝓝 x₀, x ∈ e.source ∧ e x ∈ U'' ∩ interior e.target :=
      ((isOpen_extChartAt_source x₀).eventually_mem (mem_extChartAt_source x₀)).and
        ((continuousAt_extChartAt x₀).eventually_mem
          ((hU''o.inter isOpen_interior).mem_nhds ⟨hU'', hint⟩))
    exact mem_of_superset hev fun x hx ↦
      ⟨e x, ⟨hU''sub hx.2.1, hx.2.2⟩, e.left_inv hx.1⟩
  · have hjoint : ContDiffOn ℝ ∞ (fun q : V × Q ↦ f (q.2, e.symm q.1))
        (interior e.target ×ˢ univ) := by
      refine (hf.comp_contMDiffOn (contDiff_snd.contMDiff.contMDiffOn.prodMk ?_)).contDiffOn
      exact ((contMDiffOn_extChartAt_symm x₀).mono interior_subset).comp
        contDiff_fst.contMDiff.contMDiffOn fun q hq ↦ hq.1
    exact ((IsSmoothAlongFibres.of_contDiffOn_prod (isOpen_interior.prod isOpen_univ)
      hjoint).pullback hφ).mono fun q hq ↦ ⟨hq.1, trivial⟩
  · have hd : MDifferentiableAt I 𝓘(ℝ, E) (fun x ↦ f (φ s₀, x)) x₀ :=
      ((hf.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp) :)
    have hfd := hd.mfderiv
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe] at hfd
    rw [hfd, fderivWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hint)
      (interior_subset.trans (extChartAt_target_subset_range x₀)))]
    rfl

/-- The images of the interior of a compact manifold under a family of embeddings form a fibrewise
submanifold. -/
theorem isFibrewiseSubmanifold_image [CompactSpace X] [CompactSpace P] [T2Space P]
    (hf : ContMDiff (𝓘(ℝ, Q).prod I) 𝓘(ℝ, E) ∞ f) {φ : P → Q} (hφ : Continuous φ)
    (hinj : ∀ s, Injective fun x ↦ f (φ s, x))
    (hd : ∀ s x, Injective (mfderiv I 𝓘(ℝ, E) (fun x ↦ f (φ s, x)) x)) :
    IsFibrewiseSubmanifold (Module.finrank ℝ V)
      {q : E × P | ∃ x, I.IsInteriorPoint x ∧ f (φ q.2, x) = q.1} := by
  rintro ⟨p, s₀⟩ ⟨x₀, hx₀, hp⟩
  obtain rfl : f (φ s₀, x₀) = p := hp
  obtain ⟨U, v₀, ψ, hU, hv₀, hψ₀, -, hψint, hψnhds, hg, hgd⟩ :=
    exists_parametrisation hf hφ hx₀ s₀
  have h := exists_chart_of_parametrisation (hU.prod isOpen_univ) hg (x₀ := (v₀, s₀))
    ⟨hv₀, trivial⟩ (hgd ▸ hd s₀ x₀)
      (S := {q : E × P | ∃ x, I.IsInteriorPoint x ∧ f (φ q.2, x) = q.1})
    (fun x hx ↦ ⟨ψ x.1, hψint _ hx.1, rfl⟩) fun O' hO' ↦ ?_
  · simpa only [hψ₀] using h
  rw [nhds_prod_eq, mem_prod_iff] at hO'
  obtain ⟨U', hU', B, hB, hsub⟩ := hO'
  obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 (hψnhds U' hU')
  have hK : IsClosed ((fun q : X × P ↦ (f (φ q.2, q.1), q.2)) '' (Nᶜ ×ˢ univ)) :=
    ((hNo.isClosed_compl.isCompact.prod isCompact_univ).image
      ((hf.continuous.comp ((hφ.comp continuous_snd).prodMk continuous_fst)).prodMk
        continuous_snd)).isClosed
  have hp : (f (φ s₀, ψ v₀), s₀) ∉
      (fun q : X × P ↦ (f (φ q.2, q.1), q.2)) '' (Nᶜ ×ˢ univ) := by
    rintro ⟨⟨x, s⟩, ⟨hx, -⟩, he⟩
    obtain ⟨he₁, rfl⟩ := Prod.ext_iff.1 he
    exact hx (hinj s (he₁.trans (by rw [hψ₀])) ▸ hxN)
  filter_upwards [hK.isOpen_compl.mem_nhds hp,
    continuous_snd.continuousAt.preimage_mem_nhds hB] with q hq hqB
  rintro ⟨x, -, hx⟩
  have hxN' : x ∈ N := by_contra fun h' ↦ hq ⟨(x, q.2), ⟨h', trivial⟩, Prod.ext hx rfl⟩
  obtain ⟨v, hv, rfl⟩ := hN hxN'
  exact ⟨v, hsub ⟨hv.1, hqB⟩, hx⟩

end Canon.Bordism
