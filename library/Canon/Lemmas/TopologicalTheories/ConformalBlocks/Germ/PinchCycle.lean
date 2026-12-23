/-
Fundamental cycles of two closed manifolds which agree over an open part of a common quotient.
-/
import Canon.Lemmas.Bordism.PoincareDual
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.LocalCyclePushOn
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Fundamental cycles over a common quotient

Two closed oriented surfaces map to one space `Y`, and an open part of the first is carried to
the second by a map preserving orientation, one to one over the points off an open subset `N` of
`Y`.  Then the images in `Y` of their fundamental cycles differ by a boundary and a chain in `N`.

## Main results

* `Manifold.IsLocalCycleAt.of_push_subtype`: local classes of chains in an open part.
* `FarTopology.ConformalBlocks.exists_boundary_eq_push_sub`: the comparison.
-/

open AlgebraicTopology Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [BoundarylessManifold I M]

/-- A chain whose image under an injective map is carried by a set is carried by its preimage. -/
theorem mem_singularChainsIn_preimage_of_push {X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] {n : ℕ} {f : C(X, X')} (hf : Function.Injective f) {T : Set X'}
    {c : singularChain X n} (h : singularChainPush n f c ∈ singularChainsIn X' T n) :
    c ∈ singularChainsIn X (f ⁻¹' T) n := by
  classical
  refine (mem_singularChainsIn_iff c).2 fun σ hσ t => ?_
  have hs : singularSimplexMap n f σ ∈ (singularChainPush n f c).support := by
    rw [singularChainPush, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_support_of_injective (singularSimplexMap_injective n hf)]
    exact Finset.mem_image_of_mem _ hσ
  have hT := (mem_singularChainsIn_iff _).1 h _ hs t
  rwa [toMap_singularSimplexMap] at hT

/-- A chain of an open part which represents the orientation in the manifold represents it in
the part. -/
theorem IsLocalCycleAt.of_push_subtype (o : Orientation I M) {n : ℕ}
    (hn : Module.finrank ℝ E = n) (U : Opens M) (x : U) {ν : singularChain U n}
    (h : IsLocalCycleAt o (singularChainPush n ⟨Subtype.val, continuous_subtype_val⟩ ν) x) :
    IsLocalCycleAt (o.restrictOpens U) ν x := by
  let ι : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hin : ∀ y : U, I.IsInteriorPoint y := fun y => BoundarylessManifold.isInteriorPoint
  obtain ⟨τ, -, hτ⟩ := exists_forall_isLocalCycleAt (o.restrictOpens U) hn
    (isCompact_singleton (x := x)) fun y _ => hin y
  have hpush := IsLocalCycleAt.push (o' := o) hn ι (hin x) BoundarylessManifold.isInteriorPoint
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (o.restrictOpens_preserves U x) (fun y hy => Subtype.ext hy) (hτ x rfl)
  obtain ⟨w, u, hu, hw⟩ := hpush.homologousRel hn BoundarylessManifold.isInteriorPoint h
  set a : singularChain M n := singularChainPush n ι ν with ha
  set b : singularChain M n := singularChainPush n ι τ with hb
  have hmem : ∀ c : singularChain U n, singularChainPush n ι c ∈ singularChainsIn M U n :=
    fun c => singularChainPush_mem_singularChainsIn_of_forall n ι (fun y => y.2) c
  obtain ⟨e, -, wU, hwU, wC, hwC, he⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    U.isOpen (isOpen_compl_singleton (x := (x : M))) (c := w)
    ((mem_singularChainsIn_iff w).2 fun σ _ t => by
      by_cases h' : SingularSimplex.toMap σ t = (x : M)
      · exact Or.inl (h' ▸ x.2)
      · exact Or.inr h')
    (by
      rw [hw]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.sub_mem _ (hmem ν) (hmem τ)))
        (Submodule.mem_sup_right hu))
  obtain ⟨wU', rfl⟩ : ∃ c, singularChainPush (n + 1) ι c = wU := by
    rw [singularChainsIn_eq_range_singularChainPush] at hwU
    exact hwU
  let d : singularChain U n := singularChainBoundary U (n + 1) wU'
  let r : singularChain U n := ν - τ - d
  let d' : singularChain M n := singularChainBoundary M (n + 1) wC
  have hr : singularChainPush n ι r = u + d' := by
    have h' := congrArg (singularChainBoundary M (n + 1)) he
    rw [map_sub, map_sub, singularChainBoundary_singularChainBoundary, hw,
      singularChainBoundary_singularChainPush] at h'
    have h'' : (a - b - u - singularChainPush n ι d - d' : singularChain M n) = 0 := h'.symm
    rw [← sub_eq_zero, ← h'', map_sub, map_sub]
    simp only [a, b]
    abel
  have hrM : singularChainPush n ι r ∈ singularChainsIn M {(x : M)}ᶜ n := by
    rw [hr]
    exact Submodule.add_mem _ hu (singularChainBoundary_mem_singularChainsIn (n := n + 1) hwC)
  refine (hτ x rfl).of_homologousRel ⟨wU', r, singularChainsIn_mono
    (S := ι ⁻¹' {(x : M)}ᶜ) (fun y hy h' => hy (congrArg Subtype.val h')) _
    (mem_singularChainsIn_preimage_of_push (f := ι) Subtype.val_injective hrM), ?_⟩
  show d = ν - τ - r
  simp only [r]
  abel

end Manifold

namespace FarTopology.ConformalBlocks

open BordismB Manifold

/-- **Fundamental cycles over a common quotient.**  The surfaces `S'` and `S` map to `Y` by `q`
and `n`; on the open set `O` of `S'` the map `f` to `S` lies over `Y`, preserves orientation and
takes each point off `n⁻¹ N` once, and `q` takes the rest of `S'` into `N`.  Then the images of
fundamental cycles differ by a boundary and a chain in `N`. -/
theorem exists_boundary_eq_push_sub {S S' : BordismB.ClosedOrientedManifold 2} {Y : Type}
    [TopologicalSpace Y] (n : C(S.carrier, Y)) (q : C(S'.carrier, Y)) (f : S'.carrier → S.carrier)
    (O : Opens S'.carrier) (hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f O)
    (ho : ∀ y ∈ O, S'.orientation.PreservesAt S.orientation f y) (hq : ∀ y ∈ O, n (f y) = q y)
    {N : Set Y} (hN : IsOpen N) (hcov : ∀ y ∉ O, q y ∈ N)
    (hbij : ∀ x, n x ∉ N → ∃! y, y ∈ O ∧ f y = x)
    {μ : singularChain S.carrier 2} (hμ : IsFundamentalCycle S.orientation μ)
    {μ' : singularChain S'.carrier 2} (hμ' : IsFundamentalCycle S'.orientation μ') :
    ∃ w : singularChain Y 3, ∃ u ∈ singularChainsIn Y N 2,
      singularChainBoundary Y 3 w =
        singularChainPush 2 q μ' - singularChainPush 2 n μ - u := by
  let ι : C(O, S'.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(O, S.carrier) := ⟨fun y => f y, hf.continuousOn.domRestrict⟩
  obtain ⟨e, -, cU, hcU, cV, hcV, he⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    O.isOpen (hN.preimage q.continuous) (c := μ')
    ((mem_singularChainsIn_iff μ').2 fun σ _ t => (em _).imp id (hcov _))
    (by rw [hμ'.boundary_eq_zero]; exact Submodule.zero_mem _)
  rw [singularChainsIn_eq_range_singularChainPush] at hcU
  obtain ⟨ν, rfl⟩ : ∃ ν, singularChainPush 2 ι ν = cU := hcU
  have hngι : n.comp g = q.comp ι := ContinuousMap.ext fun y => hq y y.2
  set κ := singularChainPush 2 g ν with hκ
  have hbd : singularChainBoundary S.carrier 2 κ ∈ singularChainsIn S.carrier (n ⁻¹' N) 1 := by
    have hν : singularChainBoundary O 2 ν ∈ singularChainsIn O {y | q y ∈ N} 1 := by
      let b₁ : singularChain S'.carrier 1 := singularChainBoundary S'.carrier 2 cV
      have h' := congrArg (singularChainBoundary S'.carrier 2) he
      rw [map_sub, map_sub, singularChainBoundary_singularChainBoundary, hμ'.boundary_eq_zero,
        singularChainBoundary_singularChainPush] at h'
      have h'' : (0 - singularChainPush 1 ι (singularChainBoundary O 2 ν) - b₁ :
          singularChain S'.carrier 1) = 0 := h'.symm
      refine mem_singularChainsIn_preimage_of_push (f := ι) (T := q ⁻¹' N) Subtype.val_injective ?_
      rw [zero_sub, sub_eq_zero, neg_eq_iff_eq_neg] at h''
      rw [h'']
      exact Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn (n := 2) hcV)
    rw [hκ, singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ g (fun y (hy : q y ∈ N) =>
      show n (f y) ∈ N by rwa [hq y y.2]) hν
  have hn2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hloc : ∀ x ∈ (n ⁻¹' N)ᶜ, HomologousRel {x}ᶜ (κ - μ) 0 := by
    intro x hx
    obtain ⟨y, ⟨hyO, rfl⟩, huniq⟩ := hbij x hx
    have hyN : q y ∉ N := hq y hyO ▸ hx
    have hν : IsLocalCycleAt S'.orientation (singularChainPush 2 ι ν) y :=
      (show IsLocalCycleAt S'.orientation μ' y from
        hμ'.2.2 y BoundarylessManifold.isInteriorPoint).of_homologousRel
        ⟨-e, -cV, Submodule.neg_mem _ (singularChainsIn_mono (S := q ⁻¹' N) (T := {y}ᶜ)
          (fun z (hz : q z ∈ N) (h' : z = y) => hyN (h' ▸ hz)) _ hcV),
          by rw [map_neg, he]; abel⟩
    have hfy : MDifferentiableAt (𝓡 2) (𝓡 2) f y :=
      (hf.contMDiffAt (O.isOpen.mem_nhds hyO)).mdifferentiableAt (by simp)
    have hκx : IsLocalCycleAt S.orientation κ (f y) :=
      IsLocalCycleAt.push (x := (⟨y, hyO⟩ : O)) hn2 g BoundarylessManifold.isInteriorPoint
        BoundarylessManifold.isInteriorPoint
        (hfy.comp (f := (Subtype.val : O → S'.carrier)) (⟨y, hyO⟩ : O)
          ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero))
        (Manifold.Orientation.PreservesAt.comp (x := (⟨y, hyO⟩ : O))
          (f := (Subtype.val : O → S'.carrier)) (ho y hyO)
          (S'.orientation.restrictOpens_preserves O ⟨y, hyO⟩) hfy
          ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero))
        (fun z hz => Subtype.ext (huniq z ⟨z.2, hz⟩))
        (IsLocalCycleAt.of_push_subtype S'.orientation hn2 O ⟨y, hyO⟩ hν)
    obtain ⟨w, u, hu, hw⟩ := IsLocalCycleAt.homologousRel hn2 BoundarylessManifold.isInteriorPoint
      hκx (hμ.2.2 (f y) BoundarylessManifold.isInteriorPoint)
    exact ⟨w, u, hu, by rw [hw]; abel⟩
  have hA : IsCompact (n ⁻¹' N)ᶜ := (hN.preimage n.continuous).isClosed_compl.isCompact
  obtain ⟨w, u, hu, hw⟩ := (isLocallyDetected_of_isInteriorPoint (I := 𝓡 2) hn2 hA
    fun x _ => BoundarylessManifold.isInteriorPoint).2 (κ - μ)
      (by
        rw [map_sub, hμ.boundary_eq_zero, sub_zero, compl_compl]
        exact hbd) hloc
  rw [compl_compl] at hu
  refine ⟨singularChainPush 3 q e - singularChainPush 3 n w,
    singularChainPush 2 q cV - singularChainPush 2 n u,
    Submodule.sub_mem _ (singularChainPush_mem_singularChainsIn _ q (fun _ hy => hy) hcV)
      (singularChainPush_mem_singularChainsIn _ n (fun _ hy => hy) hu), ?_⟩
  rw [map_sub, singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush]
  simp only [Nat.reduceSub]
  rw [he, hw, map_sub, map_sub, map_sub, map_sub, map_sub, hκ, ← singularChainPush_comp,
    ← singularChainPush_comp, hngι, map_zero]
  abel

end FarTopology.ConformalBlocks

end
