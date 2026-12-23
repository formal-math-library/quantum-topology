/-
An open surface has a function without critical points and a trivial tangent bundle.
-/
import Canon.Lemmas.Sutured.CountedSpinc.Frame
import Mathlib.RingTheory.Complex

/-!
# Trivialisations of open surfaces

A σ-compact Riemann surface without compact components carries a smooth function without critical
points.  One changes a function step by step along an exhaustion by compact sets: outside a larger
compact set every component of the complement of a compact set leaves every compact set, so the
critical points that a step creates can be pushed beyond the next one without a change near the
last.  The complex linear differential then trivialises the tangent bundle.

## Main results

* `Surface.exists_compact_forall_not_isCompact_component`: the bounded components of the outside
  of a compact set make up a compact set with it.
* `Surface.exists_contMDiff_noncritical`: the function.
* `Surface.exists_trivialisation`: the trivialisation.
-/

open Set Filter Topology Function Manifold Module Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- In a space without compact components every component of the complement of a compact set
that reaches outside a larger compact set leaves every compact set. -/
theorem exists_compact_forall_not_isCompact_component {S : Type*} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [LocallyConnectedSpace S]
    (hS : ∀ x : S, ¬ IsCompact (connectedComponent x)) {K : Set S} (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ K ⊆ L ∧
      ∀ x ∉ L, ¬ IsCompact (closure (connectedComponentIn Kᶜ x)) := by
  obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset hK
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hF : IsCompact (frontier K₁) :=
    hK₁.of_isClosed_subset isClosed_frontier hK₁.isClosed.frontier_subset
  have hFK : frontier K₁ ⊆ Kᶜ := fun y hy hyK => hy.2 (hKK₁ hyK)
  obtain ⟨t, ht⟩ := hF.elim_finite_subcover (fun f : S => connectedComponentIn Kᶜ f)
    (fun f => hKo.connectedComponentIn)
    fun y hy => mem_iUnion.2 ⟨y, mem_connectedComponentIn (hFK hy)⟩
  classical
  set t' := t.filter fun f => IsCompact (closure (connectedComponentIn Kᶜ f))
  refine ⟨K₁ ∪ ⋃ f ∈ t', closure (connectedComponentIn Kᶜ f),
    hK₁.union (t'.isCompact_biUnion fun f hf => (Finset.mem_filter.1 hf).2),
    (hKK₁.trans interior_subset).trans subset_union_left, fun x hx hc => hx (Or.inr ?_)⟩
  have hxK₁ : x ∉ K₁ := fun h => hx (Or.inl h)
  have hxK : x ∈ Kᶜ := fun h => hxK₁ (interior_subset (hKK₁ h))
  set C := connectedComponentIn Kᶜ x
  -- the component meets the frontier, for otherwise it would be closed
  obtain ⟨y, hyC, hyF⟩ : ∃ y ∈ C, y ∈ frontier K₁ := by
    by_contra! hne
    have hsub : C ⊆ K₁ᶜ := by
      refine isPreconnected_connectedComponentIn.subset_right_of_subset_union isOpen_interior
        hK₁.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) (fun z hz => ?_)
        ⟨x, mem_connectedComponentIn hxK, hxK₁⟩
      by_cases h : z ∈ K₁
      · exact Or.inl (by_contra fun h' => hne z hz ⟨subset_closure h, h'⟩)
      · exact Or.inr h
    have hcl : closure C ⊆ Kᶜ := by
      refine (closure_mono hsub).trans ?_
      rw [closure_compl, compl_subset_compl]
      exact hKK₁
    have hclC : closure C ⊆ C :=
      (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hxK)) hcl
    have hclopen : IsClopen C := ⟨closure_subset_iff_isClosed.1 hclC, hKo.connectedComponentIn⟩
    exact hS x (hc.of_isClosed_subset isClosed_connectedComponent
      ((hclopen.connectedComponent_subset (mem_connectedComponentIn hxK)).trans subset_closure))
  obtain ⟨f, hft, hyf⟩ := mem_iUnion₂.1 (ht hyF)
  have hfx : connectedComponentIn Kᶜ f = C :=
    (connectedComponentIn_eq hyf).trans (connectedComponentIn_eq hyC).symm
  exact mem_biUnion (Finset.mem_filter.2 ⟨hft, by rwa [hfx]⟩)
    (subset_closure (hfx.symm ▸ mem_connectedComponentIn hxK))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The determinant of multiplication by a complex number, over the reals. -/
theorem det_mulRight_pos {a : ℂ} (ha : a ≠ 0) :
    0 < ((ContinuousLinearMap.mul ℝ ℂ).flip a).det := by
  rw [ContinuousLinearMap.det,
    show (((ContinuousLinearMap.mul ℝ ℂ).flip a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      Algebra.lmul ℝ ℂ a from LinearMap.ext fun u => mul_comm u a,
    ← Algebra.norm_apply, Algebra.norm_complex_apply]
  exact Complex.normSq_pos.2 ha

/-- A continuous field without zeros is sent to `1` by one complex linear, continuous and
orientation preserving trivialisation. -/
theorem exists_trivialisation_of_field {W : Set S}
    {ξ : S → ℂ} (hW : IsOpen W) (hξ0 : ∀ p ∈ W, ξ p ≠ 0)
    (hξ : ∀ z : ℂ,
      ContinuousOn (fun p => (⟨p, (z * ξ p : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) W) :
    ∃ τ : ∀ p : S, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] ℂ,
      ContinuousOn (fun v : TangentBundle 𝓘(ℝ, ℂ) S => τ v.1 v.2)
        ((fun v : TangentBundle 𝓘(ℝ, ℂ) S => v.1) ⁻¹' W) ∧
      ∀ p ∈ W, 0 < ContinuousLinearMap.det (R := ℝ) (M := ℂ) (τ p) := by
  refine ⟨fun p => (ContinuousLinearMap.mul ℝ ℂ).flip (ξ p)⁻¹, ?_, fun p hp =>
    det_mulRight_pos (inv_ne_zero (hξ0 p hp))⟩
  have hπ : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) S => v.1 :=
    FiberBundle.continuous_proj ℂ (TangentSpace 𝓘(ℝ, ℂ))
  refine (hW.preimage hπ).continuousOn_iff.2 fun v₀ hv₀ => ?_
  set q := v₀.1
  set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  let σ : S → TangentBundle 𝓘(ℝ, ℂ) S := fun p => ⟨p, ((1 : ℂ) * ξ p : ℂ)⟩
  have hσ : ContinuousAt σ q := (hξ 1).continuousAt (hW.mem_nhds hv₀)
  have hnum : ContinuousAt (fun v : TangentBundle 𝓘(ℝ, ℂ) S => (e v).2) v₀ :=
    continuous_snd.continuousAt.comp (e.continuousAt (e.mem_source.2 hq))
  have hden : ContinuousAt (fun v : TangentBundle 𝓘(ℝ, ℂ) S => (e (σ v.1)).2) v₀ :=
    ContinuousAt.comp (f := fun v : TangentBundle 𝓘(ℝ, ℂ) S => v.1)
      (g := fun p => (e (σ p)).2)
      (continuous_snd.continuousAt.comp
        ((e.continuousAt (x := σ q) (e.mem_source.2 hq)).comp hσ))
      hπ.continuousAt
  have hread : ∀ p, p ∈ e.baseSet → ∀ u : ℂ,
      (e (⟨p, u⟩ : TangentBundle 𝓘(ℝ, ℂ) S)).2 = u * tangentCoordChange 𝓘(ℂ) p q p 1 := by
    intro p hp u
    show tangentCoordChange 𝓘(ℝ, ℂ) p q p u = _
    exact FloerAnalysis.tangentCoordChange_eq_mul (by simpa [e] using hp) u
  have hc : ∀ p, p ∈ e.baseSet → tangentCoordChange 𝓘(ℂ) p q p 1 ≠ 0 := by
    intro p hp h0
    have h1 := hread p hp 1
    rw [h0, mul_zero] at h1
    let u : TangentSpace 𝓘(ℝ, ℂ) p := show ℂ from 1
    have h2 : u = 0 := (e.linearEquivAt ℝ p hp).injective
      ((h1 : e.linearEquivAt ℝ p hp u = 0).trans (map_zero (e.linearEquivAt ℝ p hp)).symm)
    exact one_ne_zero (α := ℂ) h2
  have hq1 : (e (σ q)).2 ≠ 0 := by
    rw [hread q hq, one_mul]
    exact mul_ne_zero (hξ0 q hv₀) (hc q hq)
  refine ((hnum.div hden hq1).congr ?_)
  filter_upwards [((e.open_baseSet.inter hW).preimage hπ).mem_nhds ⟨hq, hv₀⟩] with v hv
  let u : ℂ := v.2
  show (e v).2 / (e (σ v.1)).2 = u * (ξ v.1)⁻¹
  rw [hread _ hv.1, show (e v).2 = u * _ from hread v.1 hv.1 u, one_mul,
    mul_div_mul_right _ _ (hc _ hv.1), div_eq_mul_inv]

omit [RiemannSurface S] in
/-- A diffeomorphism carries the critical points of a composite to those of the function. -/
theorem isCriticalPoint_of_comp {F : S → ℝ} (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F)
    (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) {z : S} (h : IsCriticalPoint 𝓘(ℝ, ℂ) (F ∘ φ) z) :
    IsCriticalPoint 𝓘(ℝ, ℂ) F (φ z) := by
  refine ⟨(hF _).mdifferentiableAt (by simp), ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨v', rfl⟩ := (φ.mfderivToContinuousLinearEquiv (by simp) z).surjective v
  have h' := mfderiv_comp z ((hF (φ z)).mdifferentiableAt (by simp))
    ((φ.contMDiff z).mdifferentiableAt (by simp))
  rw [h.2] at h'
  exact (DFunLike.congr_fun h' v').symm

omit [RiemannSurface S] in
/-- Being critical depends on the germ only. -/
theorem not_isCriticalPoint_of_eventuallyEq {F G : S → ℝ}
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F) {z : S} (hev : G =ᶠ[𝓝 z] F)
    (h : ¬ IsCriticalPoint 𝓘(ℝ, ℂ) F z) : ¬ IsCriticalPoint 𝓘(ℝ, ℂ) G z := fun h' =>
  h ⟨(hF z).mdifferentiableAt (by simp), by rw [← hev.mfderiv_eq]; exact h'.2⟩

/-- **The step.**  Let the components outside `K` that reach outside `L` leave every compact set.
A function without critical points on `L` changes, away from `K`, to one without critical points
on any given compact set. -/
theorem exists_noncritical_step {K L L' : Set S} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ L) (hhole : ∀ x ∉ L, ¬ IsCompact (closure (connectedComponentIn Kᶜ x)))
    (hL' : IsCompact L') {F : S → ℝ} (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F)
    (hFL : ∀ z ∈ L, ¬ IsCriticalPoint 𝓘(ℝ, ℂ) F z) :
    ∃ G : S → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G ∧
      (∀ z ∈ L', ¬ IsCriticalPoint 𝓘(ℝ, ℂ) G z) ∧ ∀ z ∈ K, G =ᶠ[𝓝 z] F := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have hint : ∀ z : S, 𝓘(ℝ, ℂ).IsInteriorPoint z := fun z =>
    BoundarylessManifold.isInteriorPoint' z
  have hO : IsOpen {z | IsCriticalPoint 𝓘(ℝ, ℂ) F z}ᶜ :=
    (Manifold.isClosed_setOf_isCriticalPoint (hF.of_le (by simp))).isOpen_compl
  obtain ⟨L₁, hL₁, hLL₁, hL₁O⟩ := exists_compact_between hL hO hFL
  obtain ⟨L₂, hL₂, hL₁L₂, hL₂O⟩ := exists_compact_between hL₁ hO hL₁O
  -- the part of `L'` to clear lies in finitely many components outside `K`
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  set Q := L' \ interior L₁
  have hQ : IsCompact Q := hL'.diff isOpen_interior
  have hQL : ∀ x ∈ Q, x ∉ L := fun x hx h => hx.2 (hLL₁ h)
  have hQK : Q ⊆ Kᶜ := fun x hx h => hQL x hx (hKL h)
  obtain ⟨t, ht, hQt⟩ := hQ.elim_nhds_subcover (connectedComponentIn Kᶜ)
    fun x hx => hKo.connectedComponentIn.mem_nhds (mem_connectedComponentIn (hQK hx))
  set 𝒰 : Finset (Set S) := t.image (connectedComponentIn Kᶜ)
  have hcomp : ∀ U ∈ 𝒰, ∀ U' ∈ 𝒰, ∀ z, z ∈ U → z ∈ U' → U = U' := by
    intro U hU U' hU' z hz hz'
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨f', -, rfl⟩ := Finset.mem_image.1 hU'
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
  -- in each a connected open piece that reaches outside `L'`
  have hpiece : ∀ U ∈ 𝒰, ∃ W : Set S, IsOpen W ∧ IsPreconnected W ∧ IsCompact (closure W) ∧
      closure W ⊆ U ∧ Q ∩ U ⊆ W ∧ (W \ L').Nonempty := by
    intro U hU
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hU
    set U := connectedComponentIn Kᶜ f
    obtain ⟨b, hbU, hbL'⟩ : ∃ b ∈ U, b ∉ L' := by
      by_contra h
      push Not at h
      exact hhole f (hQL f (ht f hf))
        (hL'.of_isClosed_subset isClosed_closure (closure_minimal h hL'.isClosed))
    have hQU : IsCompact (Q ∩ U) := by
      have hcl : closure U ∩ Kᶜ ⊆ U := fun z hz => by
        have hpre : IsPreconnected (U ∪ {z}) :=
          isPreconnected_connectedComponentIn.subset_closure subset_union_left
            (union_subset subset_closure (singleton_subset_iff.2 hz.1))
        exact hpre.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn
          (hQK (ht f hf)))) (union_subset (connectedComponentIn_subset _ _)
            (singleton_subset_iff.2 hz.2)) (Or.inr rfl)
      have hQeq : Q ∩ U = Q ∩ closure U := Subset.antisymm
        (inter_subset_inter_right _ subset_closure) fun z hz => ⟨hz.1, hcl ⟨hz.2, hQK hz.1⟩⟩
      rw [hQeq]
      exact hQ.inter_right isClosed_closure
    obtain ⟨W, hW, hWc, hsub, hWk, hWU⟩ := exists_isCompact_isPreconnected_superset_of_isOpen
      hKo.connectedComponentIn isPreconnected_connectedComponentIn (hQU.insert b)
      (insert_subset hbU inter_subset_right) hbU
    exact ⟨W, hW, hWc, hWk, hWU, (subset_insert _ _).trans hsub,
      b, hsub (mem_insert _ _), hbL'⟩
  choose! W hW hWc hWk hWU hQW hWne using hpiece
  -- a function with finitely many critical points there, the same as `F` near `L₁`
  set C₀ := L' ∪ ⋃ U ∈ 𝒰, closure (W U)
  have hC₀ : IsCompact C₀ := hL'.union (𝒰.isCompact_biUnion hWk)
  have hdisj : Disjoint (C₀ \ interior L₂) L₁ :=
    disjoint_left.2 fun z hz hz' => hz.2 (hL₁L₂ hz')
  obtain ⟨G, hG, hGS, -, hgood⟩ := BordismPresentation.exists_contMDiff_forall_nondegenerate
    hF hL₂ (fun z _ => hint z) (fun z hz h => absurd h (hL₂O hz))
    (hC₀.diff isOpen_interior) (fun z _ => hint z) hL₁.isClosed hdisj one_pos
  have hGF : ∀ z ∈ interior L₁, G =ᶠ[𝓝 z] F := fun z hz => by
    filter_upwards [isOpen_interior.mem_nhds hz] with y hy
    exact hGS y (interior_subset hy)
  have hG₁ : ∀ z ∈ interior L₁, ¬ IsCriticalPoint 𝓘(ℝ, ℂ) G z := fun z hz =>
    not_isCriticalPoint_of_eventuallyEq hF (hGF z hz) (hL₁O (interior_subset hz))
  have hfin : (C₀ ∩ {z | IsCriticalPoint 𝓘(ℝ, ℂ) G z}).Finite :=
    BordismPresentation.finite_setOf_isCriticalPoint_inter hG hC₀ fun z hz =>
      hgood z (if h : z ∈ interior L₂ then Or.inl (interior_subset h) else Or.inr ⟨hz, h⟩)
  -- push the critical points out, one component after another
  have hmove : ∀ s ⊆ 𝒰, ∃ Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ z, (∀ U ∈ s, z ∉ closure (W U)) → Φ z = z) ∧
      ∀ U ∈ s, ∀ z ∈ L', z ∈ U → ¬ IsCriticalPoint 𝓘(ℝ, ℂ) G (Φ z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨Diffeomorph.refl _ _ _, fun z _ => rfl, by simp⟩
    | insert U s hUs ih =>
      intro hs
      have hU : U ∈ 𝒰 := hs (Finset.mem_insert_self U s)
      obtain ⟨Φ, hΦ, hΦG⟩ := ih ((Finset.subset_insert U s).trans hs)
      set A := W U ∩ {z | IsCriticalPoint 𝓘(ℝ, ℂ) G z}
      have hA : A.Finite := hfin.subset (inter_subset_inter_left _
        (subset_closure.trans ((subset_biUnion_of_mem (u := fun U => closure (W U))
          (Finset.mem_coe.2 hU)).trans subset_union_right)))
      have : Finite A := hA.to_subtype
      obtain ⟨b, hb⟩ := hWne U hU
      obtain ⟨r, hr, hrA⟩ := (Sutured.CountedSpinc.infinite_of_isOpen_surface
        ((hW U hU).sdiff hL'.isClosed) hb).exists_subset_card_eq hA.toFinset.card
      let y : A → S := fun a => (Finset.equivOfCardEq hrA.symm ⟨a, hA.mem_toFinset.2 a.2⟩ : S)
      have hy : ∀ a, y a ∈ W U \ L' := fun a => hr (Finset.coe_mem _)
      have hyinj : Function.Injective y := fun a b h => Subtype.ext <| congrArg
        (Subtype.val : hA.toFinset → S)
          ((Finset.equivOfCardEq hrA.symm).injective (Subtype.ext h))
      obtain ⟨ψ, hψ, hψW, -, -⟩ := exists_diffeomorph_forall_apply_eq_of_isPreconnected
        (I := 𝓘(ℝ, ℂ)) (by rw [Complex.finrank_real_complex]; norm_num) (hW U hU) (hWc U hU)
        (fun z _ => hint z) hyinj Subtype.val_injective (fun a => (hy a).1) (fun a => a.2.1)
      -- the earlier pieces do not meet this component
      have hout : ∀ z ∈ U, ∀ V ∈ s, z ∉ closure (W V) := fun z hz V hV hzV =>
        hUs (hcomp U hU V (hs (Finset.mem_insert_of_mem hV)) z hz
          (hWU V (hs (Finset.mem_insert_of_mem hV)) hzV) ▸ hV)
      refine ⟨Φ.trans ψ, fun z hz => ?_, fun V hV z hzL hzV => ?_⟩
      · have h1 : Φ z = z := hΦ z fun V hV => hz V (Finset.mem_insert_of_mem hV)
        show ψ (Φ z) = z
        rw [h1]
        exact hψW z fun h => hz U (Finset.mem_insert_self U s) (subset_closure h)
      · show ¬ IsCriticalPoint 𝓘(ℝ, ℂ) G (ψ (Φ z))
        rcases Finset.mem_insert.1 hV with rfl | hV
        · rw [hΦ z (hout z hzV)]
          by_cases hzW : z ∈ W V
          · intro hcrit
            have hmem : ψ z ∈ W V := by
              by_contra h
              exact h ((ψ.injective (hψW (ψ z) h)).symm ▸ hzW)
            have : y ⟨ψ z, hmem, hcrit⟩ = z := ψ.injective (hψ _)
            exact (hy ⟨ψ z, hmem, hcrit⟩).2 (this.symm ▸ hzL)
          · rw [hψW z hzW]
            exact hG₁ z (by_contra fun h => hzW (hQW V hU ⟨⟨hzL, h⟩, hzV⟩))
        · have hΦU : Φ z ∉ W U := fun h => by
            have hzU' : Φ z ∈ U := hWU U hU (subset_closure h)
            have h1 : Φ z = z := Φ.injective (hΦ (Φ z) (hout _ hzU'))
            exact hUs (hcomp U hU V (hs (Finset.mem_insert_of_mem hV)) z (h1 ▸ hzU') hzV ▸ hV)
          rw [hψW _ hΦU]
          exact hΦG V hV z hzL hzV
  obtain ⟨Φ, hΦ, hΦG⟩ := hmove 𝒰 subset_rfl
  refine ⟨G ∘ Φ, hG.comp Φ.contMDiff, fun z hz hcrit => ?_, fun z hz => ?_⟩
  · have hcrit' := isCriticalPoint_of_comp hG Φ hcrit
    by_cases hzU : ∃ U ∈ 𝒰, z ∈ U
    · obtain ⟨U, hU, hzU⟩ := hzU
      exact hΦG U hU z hz hzU hcrit'
    · push Not at hzU
      rw [hΦ z fun U hU h => hzU U hU (hWU U hU h)] at hcrit'
      refine hG₁ z (by_contra fun h => ?_) hcrit'
      obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 (hQt (⟨hz, h⟩ : z ∈ Q))
      exact hzU _ (Finset.mem_image_of_mem _ hf) hzf
  · have hopen : IsOpen (⋃ U ∈ 𝒰, closure (W U))ᶜ :=
      (isClosed_biUnion_finset fun U _ => isClosed_closure).isOpen_compl
    have hzout : z ∈ (⋃ U ∈ 𝒰, closure (W U))ᶜ := fun h => by
      obtain ⟨U, hU, hzU⟩ := mem_iUnion₂.1 h
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hU
      exact connectedComponentIn_subset _ _ (hWU _ hU hzU) hz
    filter_upwards [hopen.mem_nhds hzout, hGF z (hLL₁ (hKL hz))] with w hw hGw
    show G (Φ w) = F w
    rw [hΦ w fun U hU h => hw (mem_biUnion hU h)]
    exact hGw

/-- **A function without critical points on an open surface.** -/
theorem exists_contMDiff_noncritical [SigmaCompactSpace S]
    (hS : ∀ p : S, ¬ IsCompact (connectedComponent p)) :
    ∃ F : S → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F ∧ ∀ z, ¬ IsCriticalPoint 𝓘(ℝ, ℂ) F z := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  set E := CompactExhaustion.choice S
  choose L hL hEL hhole using fun n =>
    exists_compact_forall_not_isCompact_component hS (E.isCompact n)
  let P : ℕ → (S → ℝ) → Prop := fun n F =>
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F ∧ ∀ z ∈ L n, ¬ IsCriticalPoint 𝓘(ℝ, ℂ) F z
  obtain ⟨F₀, hF₀⟩ : ∃ F, P 0 F := by
    obtain ⟨F, hF, hFL⟩ := Sutured.CountedSpinc.exists_noncriticalFunction hS (hL 0)
    exact ⟨F, hF, hFL⟩
  have hstep : ∀ (n : ℕ) (F : {F // P n F}), ∃ G : {G // P (n + 1) G},
      ∀ z ∈ E n, (G : S → ℝ) =ᶠ[𝓝 z] F := fun n F => by
    obtain ⟨G, hG, hGL, hGF⟩ := exists_noncritical_step (E.isCompact n) (hL n) (hEL n) (hhole n)
      (hL (n + 1)) F.2.1 F.2.2
    exact ⟨⟨G, hG, hGL⟩, hGF⟩
  choose next hnext using hstep
  let Fs : ∀ n, {F // P n F} := fun n => Nat.rec ⟨F₀, hF₀⟩ next n
  have hstable : ∀ n m, n ≤ m → ∀ z ∈ E n, (Fs m).1 =ᶠ[𝓝 z] (Fs n).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun z _ => EventuallyEq.refl _ _
    | succ m hnm ih =>
      exact fun z hz => ((hnext m (Fs m) z (E.subset hnm hz)).trans (ih z hz))
  let F : S → ℝ := fun z => (Fs (E.find z + 1)).1 z
  have hloc : ∀ z, F =ᶠ[𝓝 z] (Fs (E.find z + 1)).1 := fun z => by
    filter_upwards [isOpen_interior.mem_nhds (E.subset_interior_succ _ (E.mem_find z))] with w hw
    rcases le_total (E.find w + 1) (E.find z + 1) with h | h
    · exact ((hstable _ _ h w (E.subset (Nat.le_succ _) (E.mem_find w))).eq_of_nhds).symm
    · exact (hstable _ _ h w (interior_subset hw)).eq_of_nhds
  refine ⟨F, fun z =>
    ((Fs (E.find z + 1)).2.1 z).congr_of_eventuallyEq (hloc z), fun z =>
    not_isCriticalPoint_of_eventuallyEq (Fs (E.find z + 1)).2.1 (hloc z)
      ((Fs (E.find z + 1)).2.2 z ?_)⟩
  exact hEL _ (E.subset (Nat.le_succ _) (E.mem_find z))

/-- **An open surface has a trivial tangent bundle.**  A σ-compact Riemann surface without compact
components has a continuous, orientation preserving trivialisation of its tangent bundle. -/
theorem exists_trivialisation [SigmaCompactSpace S]
    (hS : ∀ p : S, ¬ IsCompact (connectedComponent p)) :
    ∃ τ : ∀ p : S, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] ℂ,
      Continuous (fun v : TangentBundle 𝓘(ℝ, ℂ) S => τ v.1 v.2) ∧
      ∀ p, 0 < ContinuousLinearMap.det (R := ℝ) (M := ℂ) (τ p) := by
  obtain ⟨F, hF, hFS⟩ := exists_contMDiff_noncritical hS
  obtain ⟨W, ξ, hW, hFW, hξ0, hξ⟩ := Sutured.CountedSpinc.exists_continuousOn_field_of_contMDiff hF
  obtain ⟨τ, hτ, hdet⟩ := exists_trivialisation_of_field hW hξ0 hξ
  refine ⟨τ, ?_, fun p => hdet p (hFW (hFS p))⟩
  rwa [eq_univ_of_forall fun p => hFW (hFS p), preimage_univ, continuousOn_univ] at hτ

end Surface
