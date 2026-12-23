/-
Periodic domains of two families of circles that partly miss each other, killed by an isotopy.
-/
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.Sutured.DiagramOfField.Admissible
import Canon.Lemmas.Sutured.HomologyEndpoints

/-!
# Admissibility keeping two families apart

Let some lower circles miss some upper ones.  An isotopy of the upper circles keeps these apart
and makes every periodic domain that is non-negative at finitely many points constant on the
pieces, the components of the surface cut along both families.  Fingers of each further circle
detect its coefficient: those of the further upper circles fix the distinguished ones, and those
of the further lower circles, undone on the upper ones, fix the distinguished lower ones.  So if
every piece reaches the boundary, the two families stay apart in an admissible diagram.

## Main results

* `Sutured.exists_isotopy_constant_on_pieces`: the isotopy on a surface.
* `Sutured.BalancedDiagram.exists_isotopy_constant_on_pieces`: for a balanced diagram.
* `Sutured.BalancedDiagram.exists_admissible_isotopy_of_disjoint`: admissibility when every piece
  reaches the boundary.
* `Sutured.BalancedDiagram.exists_isAdmissible_isEmpty_generator`: then an isotopic diagram is
  admissible and has no generator.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open Manifold3 (circleSet IsAdmissibleDiagram IsPeriodicDomain)
open FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace Sutured

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [SigmaCompactSpace S] {n : ℕ}

/-- **Periodic domains constant on the pieces.**  Let the lower circles in `P` miss the upper
circles outside `R`, and let base points on a closed set that separates no component of either
complement meet all of them.  An isotopy of compact support that fixes the closed set keeps them
apart, is on the two families one homeomorphism, and makes a periodic domain that is non-negative
at finitely many points constant on the components of the complement of the two families. -/
theorem exists_isotopy_constant_on_pieces {A B : Fin n → Circle → S}
    (hA : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i))
    (hAd : Pairwise fun i j => Disjoint (range (A i)) (range (A j)))
    (hB : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B j))
    (hBd : Pairwise fun i j => Disjoint (range (B i)) (range (B j)))
    {P R : Set (Fin n)} (hPR : ∀ i ∈ P, ∀ j ∉ R, Disjoint (range (A i)) (range (B j)))
    {b Z : Set S} (hZ : IsClosed Z) (hbZ : b ⊆ Z) (hbc : b ⊆ closure Zᶜ)
    (hZA : Disjoint Z (circleSet A)) (hZB : Disjoint Z (circleSet B))
    (hTA : ∀ y ∈ b, IsPreconnected (connectedComponentIn (circleSet A)ᶜ y \ Z))
    (hTB : ∀ y ∈ b, IsPreconnected (connectedComponentIn (circleSet B)ᶜ y \ Z))
    (hAb : ∀ x ∉ circleSet A, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet A)ᶜ x)
    (hBb : ∀ x ∉ circleSet B, ∃ y ∈ b, y ∈ connectedComponentIn (circleSet B)ᶜ x) :
    ∃ L : Set S, IsCompact L ∧ ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (Z ∪ Lᶜ),
      HeegaardFloer.CurveFamily.Crosses A (fun j => Φ.map 1 ∘ B j) ∧
      (∀ i ∈ P, ∀ j ∉ R, Disjoint (range (A i)) (range (Φ.map 1 ∘ B j))) ∧
      (∃ e : S ≃ₜ S, EqOn e id (Z ∪ Lᶜ) ∧ (∀ i ∈ P, e '' range (A i) = range (A i)) ∧
        ∀ j ∉ R, e '' range (B j) = range (Φ.map 1 ∘ B j)) ∧
      ∃ Q : Set S, Q.Finite ∧ Disjoint Q (circleSet A ∪ circleSet fun j => Φ.map 1 ∘ B j) ∧
        ∀ φ : S → ℤ,
          IsPeriodicDomain univ (circleSet A) (circleSet fun j => Φ.map 1 ∘ B j) b φ →
          (∀ q ∈ Q, 0 ≤ φ q) →
          ∀ x ∉ circleSet A ∪ circleSet (fun j => Φ.map 1 ∘ B j),
          ∀ y ∉ circleSet A ∪ circleSet (fun j => Φ.map 1 ∘ B j),
            y ∈ connectedComponentIn
              ((⋃ i ∈ P, range (A i)) ∪ ⋃ j ∈ Rᶜ, range (Φ.map 1 ∘ B j))ᶜ x → φ y = φ x := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hE : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles hA hAd
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hB hBd
  have hFu : F.union = circleSet A := union_eq_circleSet (congrArg range (funext hF))
  have hGu : G.union = circleSet B := union_eq_circleSet (congrArg range (funext hG))
  have hjoin : ∀ {W : Set S}, IsClosed W →
      (∀ x ∉ W, ∃ y ∈ b, y ∈ connectedComponentIn Wᶜ x) →
      ∀ x, x ∉ W → ∃ y ∈ b, JoinedIn Wᶜ y x := by
    intro W hW hWb x hx
    obtain ⟨y, hy, hyx⟩ := hWb x hx
    exact ⟨y, hy, ((((hW.isOpen_compl.connectedComponentIn (x := x))
      |>.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hx)).joinedIn
        y hyx x (mem_connectedComponentIn hx)).mono (connectedComponentIn_subset _ _))⟩
  have hAc : IsClosed (circleSet A) := hFu ▸ F.isClosed_union
  have hBc : IsClosed (circleSet B) := hGu ▸ G.isClosed_union
  -- fingers of the upper circles in `R`
  obtain ⟨L₁, hL₁, Φ₁, Q₁, hQ₁, hQ₁Z, hQ₁G, hw₁⟩ :=
    exists_fingers_of_mem (I := 𝓘(ℝ, ℂ)) hE G R hZ hbZ hbc (hGu ▸ hZB) (hGu ▸ hTB)
      (hGu ▸ hjoin hBc hBb) (U := fun _ => (circleSet A)ᶜ)
      fun y hy => ⟨hAc.isOpen_compl, fun h => disjoint_left.1 hZA (hbZ hy) h⟩
  set Q₁' := Q₁ ∩ (circleSet A)ᶜ
  have hQ₁' : Q₁'.Finite := hQ₁.inter_of_left _
  set G₁ := G.comap (Φ₁.back 1)
  have hB₁ : ∀ j, G₁.curve j = range (Φ₁.map 1 ∘ B j) := fun j => by
    show Φ₁.back 1 ⁻¹' G.curve j = _
    rw [hG]
    exact Subset.antisymm (fun x hx => by
      obtain ⟨u, hu⟩ := hx
      exact ⟨u, (congrArg (Φ₁.map 1) hu).trans (Φ₁.map_back_one x)⟩)
      (range_subset_iff.2 fun u => ⟨u, (Φ₁.back_one_map _).symm⟩)
  have hkeep₁ : ∀ j ∉ R, range (Φ₁.map 1 ∘ B j) = range (B j) := fun j hj => by
    congr 1
    exact funext fun u => Φ₁.map_eq_self 1 _
      (Or.inr (mem_biUnion (show j ∈ Rᶜ from hj) (hG j ▸ mem_range_self u)))
  -- fingers of the lower circles outside `P`
  have hG₁c : IsClosed G₁.union := G₁.isClosed_union
  obtain ⟨L₂, hL₂, Ψ, Q₂, hQ₂, hQ₂Z, hQ₂F, hw₂⟩ :=
    exists_fingers_of_mem (I := 𝓘(ℝ, ℂ)) hE F Pᶜ (hZ.union hQ₁'.isClosed)
      (hbZ.trans subset_union_left)
      (fun y hy => by
        rw [compl_union, inter_comm]
        exact hQ₁'.isClosed.isOpen_compl.inter_closure
          ⟨fun h => disjoint_left.1 hQ₁Z h.1 (hbZ hy), hbc hy⟩)
      (hFu ▸ disjoint_union_left.2 ⟨hZA, disjoint_left.2 fun x hx h => hx.2 h⟩)
      (fun y hy => by
        rw [← Set.sdiff_sdiff, hFu]
        exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hE
          ((hAc.isOpen_compl.connectedComponentIn).sdiff hZ) (hTA y hy)
          (fun _ _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ))) hQ₁')
      (hFu ▸ hjoin hAc hAb) (U := fun _ => G₁.unionᶜ)
      fun y hy => ⟨hG₁c.isOpen_compl, fun h => by
        rw [G.union_comap, mem_preimage, Φ₁.back_eq_self 1 (Or.inl (Or.inl (hbZ hy))), hGu] at h
        exact disjoint_left.1 hZB (hbZ hy) h⟩
  set Q₂' := Q₂ ∩ G₁.unionᶜ
  have hΨP : ∀ i ∈ P, ∀ x ∈ range (A i), Ψ.inv.map 1 x = x := fun i hi x hx =>
    Ψ.inv.map_eq_self 1 x (Or.inr (mem_biUnion (show i ∈ Pᶜᶜ from fun h => h hi) (hF i ▸ hx)))
  -- the upper circles moved twice
  set G₂ := G₁.comap (Ψ.map 1).toHomeomorph
  set B₂ : Fin n → Circle → S := fun j => Ψ.inv.map 1 ∘ (Φ₁.map 1 ∘ B j) with hB₂def
  have hB₂ : ∀ j, G₂.curve j = range (B₂ j) := fun j => by
    show (Ψ.map 1).toHomeomorph ⁻¹' G₁.curve j = _
    rw [hB₁]
    exact Subset.antisymm (fun x hx => by
      obtain ⟨u, hu⟩ := hx
      exact ⟨u, (congrArg (Ψ.inv.map 1) hu).trans (Ψ.inv_map 1 x)⟩)
      (range_subset_iff.2 fun u => ⟨u, ((Ψ.map 1).apply_symm_apply _).symm⟩)
  have hG₂u : G₂.union = circleSet B₂ := union_eq_circleSet (congrArg range (funext hB₂))
  set Q := Q₁' ∪ Ψ.back 1 '' Q₂'
  have hQ : Q.Finite := hQ₁'.union ((hQ₂.inter_of_left _).image _)
  have hback : ∀ q, (Ψ.map 1).toHomeomorph (Ψ.back 1 q) = q := Ψ.map_back_one
  have hQoff : Disjoint Q (circleSet A ∪ circleSet B₂) := by
    rw [← hFu, ← hG₂u]
    refine disjoint_left.2 fun q hq h => ?_
    rcases hq with hq | ⟨p, hp, rfl⟩
    · rcases h with h | h
      · exact hq.2 (hFu ▸ h)
      · rw [G₁.union_comap, mem_preimage, G.union_comap, mem_preimage,
          show (Ψ.map 1).toHomeomorph q = q from
            Ψ.map_eq_self 1 q (Or.inl (Or.inl (Or.inr hq)))] at h
        exact disjoint_left.1 hQ₁G hq.1 (by rwa [G.union_comap])
    · rcases h with h | h
      · exact disjoint_left.1 hQ₂F hp.1 (by rwa [F.union_comap])
      · rw [G₁.union_comap, mem_preimage, hback] at h
        exact hp.2 h
  -- the coefficients off the two families
  have hcoef : ∀ (k : Fin n → ℤ) (m : Fin n → ℤ) (L : C(S, ℝ)), IsPeriodicLift F G₂ b k m L →
      (∀ q ∈ Q, 0 ≤ liftValue F G₂ k m L q) → (∀ i ∉ P, k i = 0) ∧ ∀ j ∈ R, m j = 0 := by
    intro k m L hL hpos
    let L' : C(S, ℝ) := L.comp ⟨Ψ.back 1, (Ψ.back 1).continuous⟩
    have hcomb : ∀ x, G₂.combo m (Ψ.back 1 x) = G₁.combo m x := fun x => by
      rw [G₁.combo_comap, hback]
    have hval : ∀ x, liftValue (F.comap (Ψ.back 1)) G₁ k m L' x =
        liftValue F G₂ k m L (Ψ.back 1 x) := fun x => by
      rw [liftValue, liftValue, F.combo_comap, hcomb]
      rfl
    have hL' : IsPeriodicLift (F.comap (Ψ.back 1)) G₁ b k m L' := by
      refine ⟨fun x => ?_, fun y hy => ?_⟩
      · have := hL.1 (Ψ.back 1 x)
        rw [hcomb] at this
        exact this
      · rw [hval, Ψ.back_eq_self 1 (Or.inl (Or.inl (Or.inl (hbZ hy))))]
        exact hL.2 y hy
    refine ⟨fun i hi => hL'.coeff_eq_zero_of_crossing (Q := Q₂') (fun q hq => ?_) i
      fun e he => ?_, fun j hj => ?_⟩
    · rw [hval]
      exact hpos _ (Or.inr (mem_image_of_mem _ hq))
    · obtain ⟨x, hx, y, hy, hyU, γ, hγ, h1, h2⟩ := hw₂ i hi e he
      exact ⟨x, hx, y, ⟨hy, hyU⟩, γ, hγ, h1, h2⟩
    obtain ⟨L₀, hL₀, hv⟩ := exists_periodicLift_move (F := F) (G := G₁)
      (e := Ψ.back) (e' := fun _ => Homeomorph.refl S) Ψ.continuous_back continuous_snd
      (fun y hy t => ⟨Ψ.back_eq_self t (Or.inl (Or.inl (Or.inl (hbZ hy)))), rfl⟩) 1 0
      (n := k) (m := m) (L := L') (by rwa [G₁.comap_eq_self fun _ => rfl])
    rw [F.comap_eq_self Ψ.back_zero, G₁.comap_eq_self fun _ => rfl] at hL₀
    refine hL₀.swap.coeff_eq_zero_of_crossing (Q := Q₁') (fun q hq => ?_) j fun e he => ?_
    · have hfix : ∀ t, Ψ.back t q = q := fun t => Ψ.back_eq_self t (Or.inl (Or.inl (Or.inr hq)))
      have := hv q fun t => ⟨hfix t, rfl⟩
      rw [F.comap_eq_self Ψ.back_zero, G₁.comap_eq_self fun _ => rfl, hval, hfix] at this
      rw [liftValue_swap, this]
      exact hpos q (Or.inl hq)
    · obtain ⟨x, hx, y, hy, hyU, γ, hγ, h1, h2⟩ := hw₁ j hj e he
      exact ⟨x, hx, y, ⟨hy, hyU⟩, γ, fun t => hFu ▸ hγ t, h1, h2⟩
  -- general position
  have hB₂e : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B₂ j) := fun j =>
    ((hB j).diffeomorph_comp (Φ₁.map 1)).diffeomorph_comp (Ψ.inv.map 1)
  have hB₂d : Pairwise fun i j => Disjoint (range (B₂ i)) (range (B₂ j)) := fun i j hij => by
    simp only [hB₂def, range_comp]
    exact disjoint_image_of_injective (Ψ.inv.map 1).injective
      (disjoint_image_of_injective (Φ₁.map 1).injective (hBd hij))
  have hB₂Z : ∀ j, Disjoint (range (B₂ j)) (Z ∪ Q) := fun j => by
    refine disjoint_union_right.2 ⟨disjoint_left.2 ?_,
      (hQoff.mono_right ((subset_iUnion (fun j => range (B₂ j)) j).trans subset_union_right)).symm⟩
    rintro _ ⟨u, rfl⟩ h
    have h1 : Φ₁.map 1 (B j u) ∈ Z := by
      have := (Ψ.inv.map 1).injective
        (Ψ.inv.map_eq_self 1 _ (Or.inl (Or.inl (Or.inl h)))).symm
      show (Φ₁.map 1 ∘ B j) u ∈ Z
      rw [this]
      exact h
    have h2 := (Φ₁.map 1).injective (Φ₁.map_eq_self 1 _ (Or.inl (Or.inl h1))).symm
    exact disjoint_left.1 hZB (h2 ▸ h1) (mem_iUnion.2 ⟨j, mem_range_self u⟩)
  have hPR₂ : ∀ i ∈ P, ∀ j ∉ R, Disjoint (range (A i)) (range (B₂ j)) := fun i hi j hj => by
    refine disjoint_left.2 fun x hxA hxB => ?_
    obtain ⟨u, rfl⟩ := hxB
    have h := (Ψ.inv.map 1).injective (hΨP i hi _ hxA)
    refine disjoint_left.1 (hPR i hi j hj) hxA ?_
    rw [show B₂ j u = (Φ₁.map 1 ∘ B j) u from h, ← hkeep₁ j hj]
    exact mem_range_self u
  obtain ⟨L₃, hL₃, Φ₃, hcr, hsep, Θ, hΘP, hΘ⟩ :=
    exists_transversalIsotopy hA hB₂e hB₂d P R hPR₂ (hZ.union hQ.isClosed) hB₂Z
  set L := L₁ ∪ (L₂ ∪ L₃) with hLdef
  have hLc : IsCompact L := hL₁.union (hL₂.union hL₃)
  have h₁ : Z ∪ Lᶜ ⊆ Z ∪ L₁ᶜ ∪ ⋃ j ∈ Rᶜ, G.curve j :=
    (union_subset_union_right _ (compl_subset_compl.2 subset_union_left)).trans subset_union_left
  have h₂ : Z ∪ Lᶜ ⊆ Z ∪ Q₁' ∪ L₂ᶜ ∪ ⋃ i ∈ Pᶜᶜ, F.curve i :=
    (union_subset_union subset_union_left
      (compl_subset_compl.2 (subset_union_left.trans subset_union_right))).trans subset_union_left
  have h₃ : Z ∪ Lᶜ ⊆ Z ∪ Q ∪ L₃ᶜ := union_subset_union subset_union_left
    (compl_subset_compl.2 (subset_union_right.trans subset_union_right))
  obtain ⟨Φ', hΦ'⟩ := (Φ₁.restrict h₁).exists_trans subset_rfl (Ψ.inv.restrict h₂)
  obtain ⟨Φ, hΦ⟩ := Φ'.exists_trans subset_rfl (Φ₃.restrict h₃)
  have hΦB : (fun j => Φ.map 1 ∘ B j) = fun j => Φ₃.map 1 ∘ B₂ j :=
    funext fun j => funext fun u => ((hΦ (B j u)).1).trans (congrArg (Φ₃.map 1) (hΦ' (B j u)).1)
  have hΦj : ∀ j, Φ.map 1 ∘ B j = Φ₃.map 1 ∘ B₂ j := congrFun hΦB
  refine ⟨L, hLc, Φ, ?_, fun i hi j hj => hΦj j ▸ hsep i hi j hj, ?_, Q, hQ, ?_⟩
  · rw [hΦB]
    exact fun i j s t h => hcr i j s t h
  · refine ⟨(Ψ.inv.map 1).toHomeomorph.trans (Θ.map 1).toHomeomorph, fun z hz => ?_,
      fun i hi => ?_, fun j hj => ?_⟩
    · show Θ.map 1 (Ψ.inv.map 1 z) = z
      rw [Ψ.inv.map_eq_self 1 z (h₂ hz), Θ.map_eq_self 1 z (h₃ hz)]
    · refine Subset.antisymm ?_ fun x hx => ⟨x, hx, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        show Θ.map 1 (Ψ.inv.map 1 x) ∈ _
        rwa [hΨP i hi x hx, hΘP i hi x hx]
      · show Θ.map 1 (Ψ.inv.map 1 x) = x
        rw [hΨP i hi x hx, hΘP i hi x hx]
    · rw [hΦj, hΘ j hj, hB₂def, range_comp (Θ.map 1), range_comp (Ψ.inv.map 1), hkeep₁ j hj,
        image_image]
      rfl
  have hfix₃ : ∀ q ∈ Q, ∀ t, Φ₃.back t q = q := fun q hq t =>
    Φ₃.back_eq_self t (Or.inl (Or.inr hq))
  set B₃ : Fin n → Circle → S := fun j => Φ₃.map 1 ∘ B₂ j
  set G₃ := G₂.comap (Φ₃.back 1)
  have hB₃ : ∀ j, G₃.curve j = range (B₃ j) := fun j => by
    show Φ₃.back 1 ⁻¹' G₂.curve j = _
    rw [hB₂]
    exact Subset.antisymm (fun x hx => by
      obtain ⟨u, hu⟩ := hx
      exact ⟨u, (congrArg (Φ₃.map 1) hu).trans (Φ₃.map_back_one x)⟩)
      (range_subset_iff.2 fun u => ⟨u, (Φ₃.back_one_map _).symm⟩)
  have hG₃u : G₃.union = circleSet B₃ := union_eq_circleSet (congrArg range (funext hB₃))
  have hQ₃ : Disjoint Q (F.union ∪ G₃.union) := by
    refine disjoint_left.2 fun q hq h => disjoint_left.1 hQoff hq ?_
    rw [G₂.union_comap, mem_union, mem_preimage, hfix₃ q hq 1] at h
    rwa [← hFu, ← hG₂u]
  simp only [hΦj]
  refine ⟨by rwa [← hFu, ← hG₃u], fun φ hφ hpos x hx y hy hyx => ?_⟩
  rw [← hFu, ← hG₃u] at hφ hx hy
  have hB₃e : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B₃ j) := fun j =>
    (hB₂e j).diffeomorph_comp (Φ₃.map 1)
  have hB₃d : Pairwise fun i j => Disjoint (range (B₃ i)) (range (B₃ j)) := fun i j hij => by
    simp only [B₃, range_comp]
    exact disjoint_image_of_injective (Φ₃.map 1).injective (hB₂d hij)
  have hX : ∀ p ∈ F.union ∩ G₃.union,
      ∃ c, Manifold3.IsCrossingChart univ F.union G₃.union p c := by
    rw [hFu, hG₃u]
    exact fun p hp => MOV.exists_isCrossingChart_of_crosses
      (Diag.isCurveFamily_of_isSmoothEmbedding hA hAd)
      (Diag.isCurveFamily_of_isSmoothEmbedding hB₃e hB₃d) hcr hp
  have hb : b ⊆ (F.union ∪ G₃.union)ᶜ := fun z hz h => by
    rcases h with h | h
    · exact disjoint_left.1 hZA (hbZ hz) (hFu ▸ h)
    · rw [G₂.union_comap, mem_preimage, Φ₃.back_eq_self 1 (Or.inl (Or.inl (hbZ hz))), hG₂u] at h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hB₂Z j) hj (Or.inl (hbZ hz))
  obtain ⟨k, m, L₀, hL₀, hv⟩ := exists_periodicLift_of_isPeriodicDomain hb hφ hX
  obtain ⟨L', hL', hv'⟩ := exists_periodicLift_move (F := F) (G := G₂)
    (e := fun _ => Homeomorph.refl S) (e' := Φ₃.back) continuous_snd Φ₃.continuous_back
    (fun z hz t => ⟨rfl, Φ₃.back_eq_self t (Or.inl (Or.inl (hbZ hz)))⟩) 1 0
    (n := k) (m := m) (L := L₀) (by rwa [F.comap_eq_self fun _ => rfl])
  rw [F.comap_eq_self fun _ => rfl, G₂.comap_eq_self Φ₃.back_zero] at hL'
  obtain ⟨hk, hm⟩ := hcoef k m L' hL' fun q hq => by
    have := hv' q fun t => ⟨rfl, hfix₃ q hq t⟩
    rw [F.comap_eq_self fun _ => rfl, G₂.comap_eq_self Φ₃.back_zero] at this
    rw [this, hv q fun h => disjoint_left.1 hQ₃ hq h]
    exact_mod_cast hpos q hq
  -- the values are constant on the pieces
  set X : Set S := (⋃ i ∈ P, range (A i)) ∪ ⋃ j ∈ Rᶜ, range (B₃ j)
  have hcont : ∀ z ∈ Xᶜ, ContinuousAt (liftValue F G₃ k m L₀) z := fun z hz =>
    (L₀.continuous.continuousAt).sub ((F.continuousAt_combo k fun i hi => by_contra fun h0 =>
      hz (Or.inl (mem_biUnion (not_not.1 fun h => h0 (hk i h)) (hF i ▸ hi)))).add
      (G₃.continuousAt_combo m fun j hj => by_contra fun h0 =>
        hz (Or.inr (mem_biUnion (show j ∈ Rᶜ from fun h => h0 (hm j h)) (hB₃ j ▸ hj)))))
  have : PreconnectedSpace (connectedComponentIn Xᶜ x) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hc : Continuous fun z : connectedComponentIn Xᶜ x => liftValue F G₃ k m L₀ z :=
    continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := liftValue F G₃ k m L₀)
      (hcont z (connectedComponentIn_subset _ _ z.2)) continuous_subtype_val.continuousAt
  have hxX : x ∈ connectedComponentIn Xᶜ x :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hyx⟩)
  have h := eq_of_forall_exists_int hc (fun z => hL₀.exists_int z) ⟨y, hyx⟩ ⟨x, hxX⟩
  simp only at h
  rw [hv y hy, hv x hx] at h
  exact_mod_cast h

end Surface

namespace BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ) {P R : Set (Fin D.size)}

/-- **Periodic domains constant on the pieces of a diagram.**  Let the lower circles in `P` miss
the upper ones outside `R`.  An isotopy of compact support of the upper circles keeps them apart,
moves the two families by one homeomorphism, and makes a periodic domain that vanishes in the
regions reaching the boundary and is non-negative at finitely many points constant on the pieces,
and zero on those that reach the boundary. -/
theorem exists_isotopy_constant_on_pieces
    (hPR : ∀ i ∈ P, ∀ j ∉ R, Disjoint (range (D.lower i)) (range (D.upper j))) :
    ∃ L : Set D.Surface, IsCompact L ∧ ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      HeegaardFloer.CurveFamily.Crosses D.lower (fun j => Φ.map 1 ∘ D.upper j) ∧
      (∀ i ∈ P, ∀ j ∉ R, Disjoint (range (D.lower i)) (range (Φ.map 1 ∘ D.upper j))) ∧
      ∃ e : D.Surface ≃ₜ D.Surface, EqOn e id Lᶜ ∧
        e '' ((⋃ i ∈ P, range (D.lower i)) ∪ ⋃ j ∈ Rᶜ, range (D.upper j)) =
          (⋃ i ∈ P, range (D.lower i)) ∪ (⋃ j ∈ Rᶜ, range (Φ.map 1 ∘ D.upper j)) ∧
      ∃ Q : Set D.Surface, Q.Finite ∧
        Disjoint Q (circleSet D.lower ∪ circleSet fun j => Φ.map 1 ∘ D.upper j) ∧
        ∀ φ : D.Surface → ℤ,
          IsPeriodicDomain univ (circleSet D.lower) (circleSet fun j => Φ.map 1 ∘ D.upper j)
            (D.reachingPoints (circleSet D.lower ∪ circleSet fun j => Φ.map 1 ∘ D.upper j)) φ →
          (∀ q ∈ Q, 0 ≤ φ q) →
          ∀ x ∉ circleSet D.lower ∪ circleSet (fun j => Φ.map 1 ∘ D.upper j),
          ∀ y ∉ circleSet D.lower ∪ circleSet (fun j => Φ.map 1 ∘ D.upper j),
            (y ∈ connectedComponentIn (e '' ((⋃ i ∈ P, range (D.lower i)) ∪
                ⋃ j ∈ Rᶜ, range (D.upper j)))ᶜ x → φ y = φ x) ∧
            ((closure (D.inclusion '' connectedComponentIn ((⋃ i ∈ P, range (D.lower i)) ∪
                ⋃ j ∈ Rᶜ, range (D.upper j))ᶜ (e.symm x)) ∩ (𝓡∂ 3).boundary M).Nonempty →
              φ x = 0) := by
  classical
  have : T2Space D.Surface := D.t2Space_surface
  have : SecondCountableTopology D.Surface := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  set A₀ := circleSet D.lower ∪ circleSet D.upper with hA₀
  have hcA : IsCompact (circleSet D.lower) := isCompact_iUnion fun i =>
    isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous
  have hcB : IsCompact (circleSet D.upper) := isCompact_iUnion fun i =>
    isCompact_range (D.upper_isSmoothEmbedding i).isEmbedding.continuous
  obtain ⟨Z, b, hZ, hbZ, hbc, hZA₀, hT, hmeet, hbA⟩ := D.exists_slits (hcA.union hcB)
    isCompact_empty isPreconnected_empty (fun W _ hW _ => by simpa using hW) (empty_disjoint _)
  simp only [union_empty] at hbc hT
  obtain ⟨hZA, hZB⟩ := disjoint_union_right.1 hZA₀
  obtain ⟨L, hL, Φ, hcr, hsep, ⟨e, he, heA, heB⟩, Q, hQ, hQd, hconst⟩ :=
    Sutured.exists_isotopy_constant_on_pieces D.lower_isSmoothEmbedding D.lower_pairwise_disjoint
      D.upper_isSmoothEmbedding D.upper_pairwise_disjoint hPR hZ hbZ hbc hZA hZB
      (fun y _ => hT _ subset_union_left hcA.isClosed y)
      (fun y _ => hT _ subset_union_right hcB.isClosed y)
      (fun x hx => hmeet _ subset_union_left x (D.lower_reaches x hx))
      (fun x hx => hmeet _ subset_union_right x (D.upper_reaches x hx))
  set X := (⋃ i ∈ P, range (D.lower i)) ∪ ⋃ j ∈ Rᶜ, range (D.upper j)
  have heX : e '' X = (⋃ i ∈ P, range (D.lower i)) ∪ ⋃ j ∈ Rᶜ, range (Φ.map 1 ∘ D.upper j) := by
    simp only [X, image_union, image_iUnion]
    exact congrArg₂ (· ∪ ·) (iUnion₂_congr heA) (iUnion₂_congr heB)
  have hZΦ : Disjoint Z (circleSet D.lower ∪ circleSet fun j => Φ.map 1 ∘ D.upper j) := by
    refine disjoint_union_right.2 ⟨hZA, disjoint_left.2 fun z hz h => ?_⟩
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 h
    have h' := (Φ.map 1).injective (Φ.map_eq_self 1 _ (Or.inl hz)).symm
    exact disjoint_left.1 hZB (h' ▸ hz) (mem_iUnion.2 ⟨j, mem_range_self u⟩)
  refine ⟨L, hL, Φ.restrict subset_union_right, hcr, hsep, e, fun z hz => he (Or.inr hz), heX, Q,
    hQ, hQd, fun φ hφ hpos x hx y hy => ?_⟩
  have hφ' : IsPeriodicDomain univ (circleSet D.lower)
      (circleSet fun j => Φ.map 1 ∘ D.upper j) b φ :=
    ⟨hφ.1, fun z hz => hφ.2.1 z (hbA _ hZΦ hz), hφ.2.2⟩
  refine ⟨fun hyx => hconst φ hφ' hpos x hx y hy (heX ▸ hyx), fun hne => ?_⟩
  obtain ⟨z, hz, hzx⟩ := hmeet X (union_subset_union (iUnion₂_subset fun i _ =>
    subset_iUnion (fun i => range (D.lower i)) i) (iUnion₂_subset fun j _ =>
    subset_iUnion (fun j => range (D.upper j)) j)) _ hne
  have hzoff : z ∉ circleSet D.lower ∪ circleSet fun j => Φ.map 1 ∘ D.upper j :=
    fun h => disjoint_left.1 hZΦ (hbZ hz) h
  rw [← hφ'.2.1 z hz]
  refine (hconst φ hφ' hpos x hx z hzoff (heX ▸ ?_)).symm
  have hxX : e.symm x ∈ Xᶜ := connectedComponentIn_nonempty_iff.1 ⟨z, hzx⟩
  have h := mem_image_of_mem e hzx
  rw [e.image_connectedComponentIn hxX, e.apply_symm_apply, image_compl_eq e.bijective,
    he (Or.inl (hbZ hz))] at h
  exact h

/-- **Admissibility keeping two families apart.**  If moreover every piece reaches the boundary,
an isotopy of compact support of the upper circles keeps the families apart and makes the diagram
admissible. -/
theorem exists_admissible_isotopy_of_disjoint
    (hPR : ∀ i ∈ P, ∀ j ∉ R, Disjoint (range (D.lower i)) (range (D.upper j)))
    (hreach : ∀ x ∉ (⋃ i ∈ P, range (D.lower i)) ∪ ⋃ j ∈ Rᶜ, range (D.upper j),
      (closure (D.inclusion '' connectedComponentIn
        ((⋃ i ∈ P, range (D.lower i)) ∪ ⋃ j ∈ Rᶜ, range (D.upper j))ᶜ x) ∩
          (𝓡∂ 3).boundary M).Nonempty) :
    ∃ L : Set D.Surface, IsCompact L ∧ ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      HeegaardFloer.CurveFamily.Crosses D.lower (fun j => Φ.map 1 ∘ D.upper j) ∧
      (∀ i ∈ P, ∀ j ∉ R, Disjoint (range (D.lower i)) (range (Φ.map 1 ∘ D.upper j))) ∧
      IsAdmissibleDiagram univ D.lower (fun j => Φ.map 1 ∘ D.upper j)
        (D.reachingPoints (circleSet D.lower ∪ circleSet fun j => Φ.map 1 ∘ D.upper j)) := by
  obtain ⟨L, hL, Φ, hcr, hsep, e, -, heX, Q, -, hQd, h⟩ := D.exists_isotopy_constant_on_pieces hPR
  refine ⟨L, hL, Φ, hcr, hsep, fun φ hφ hpos x hx => ?_⟩
  refine (h φ hφ (fun q hq => hpos q ⟨mem_univ q, disjoint_left.1 hQd hq⟩) x hx.2 x hx.2).2
    (hreach _ fun hmem => hx.2 ?_)
  have := heX.subset (mem_image_of_mem e hmem)
  rw [e.apply_symm_apply] at this
  exact this.imp
    (fun h => iUnion₂_subset (fun i _ => subset_iUnion (fun i => range (D.lower i)) i) h)
    fun h => iUnion₂_subset (fun j _ => subset_iUnion (fun j => range (Φ.map 1 ∘ D.upper j)) j) h

/-- **An admissible diagram without generators.**  When some lower and some upper circles,
together more than the circles of one kind, are disjoint and every piece they leave reaches the
boundary, an isotopic diagram is admissible and has no generator. -/
theorem exists_isAdmissible_isEmpty_generator {Pl Pu : Finset (Fin D.size)}
    (hcard : D.size < Pl.card + Pu.card)
    (hsep : ∀ i ∈ Pl, ∀ j ∈ Pu, Disjoint (range (D.lower i)) (range (D.upper j)))
    (hreach : ∀ x ∉ (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j),
      (closure (D.inclusion '' connectedComponentIn
        ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ x) ∩
          (𝓡∂ 3).boundary M).Nonempty) :
    ∃ E : BalancedDiagram γ, E.IsAdmissible ∧ IsEmpty E.Generator := by
  classical
  obtain ⟨L, hL, Φ, hcr, hdis, hadm⟩ := D.exists_admissible_isotopy_of_disjoint
    (P := (Pl : Set (Fin D.size))) (R := ((Pu : Set (Fin D.size)))ᶜ)
    (fun i hi j hj => hsep i hi j (not_not.1 hj))
    (by simpa only [compl_compl, Finset.mem_coe] using hreach)
  obtain ⟨E, -, h, -, hlow, hup, hEa⟩ := D.exists_isotoped_upper hL Φ hcr
  refine ⟨E, hEa hadm, E.isEmpty_generator_of_card_lt
    (Finset.univ.filter fun i => Fin.cast h i ∈ Pl)
    (Finset.univ.filter fun j => Fin.cast h j ∉ Pu) ?_ fun i hi j hj => ?_⟩
  · have he : ∀ s : Finset (Fin D.size),
        (Finset.univ.filter fun i => Fin.cast h i ∈ s).card = s.card := fun s =>
      Finset.card_bijective (Fin.cast h) (finCongr h).bijective (by simp)
    rw [he Pl, show (Finset.univ.filter fun j => Fin.cast h j ∉ Pu).card = Puᶜ.card by
      rw [← he Puᶜ]; simp, Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_univ Pu
    rw [Fintype.card_fin] at this
    omega
  have hi' := (Finset.mem_filter.1 hi).2
  have hj' : Fin.cast h j ∈ Pu := by simpa using hj
  refine disjoint_left.2 fun x hxa hxb => ?_
  obtain ⟨s, hs⟩ := hxa
  obtain ⟨t, ht⟩ := hxb
  obtain ⟨s', hs'⟩ := (hlow i).subset (mem_range_self s)
  obtain ⟨z, hz, hzt⟩ := (hup j).subset (mem_range_self t)
  have heq : D.inclusion (D.lower (Fin.cast h i) s') = D.inclusion z := by
    refine hs'.trans (Eq.trans ?_ hzt.symm)
    show E.inclusion (E.lower i s) = E.inclusion (E.upper j t)
    rw [hs, ht]
  rw [← range_comp] at hz
  exact disjoint_left.1 (hdis _ hi' _ (not_not.2 hj')) ⟨s', rfl⟩
    (D.isEmbedding.injective heq ▸ hz)

end BalancedDiagram

end Sutured
