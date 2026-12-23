import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapChain
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# A disc swap on nested stages

A disc swap on one of nested stages, away from the edges of the others, gives nested stages.  A
loop with values in a set deformed into another is homotopic to its image, so where the new edges
are carried into those before them, the old ones are.

## Main results

* `Canon.IsDeformedInto.exists_homotopic`
* `Canon.Chartwise.IsNestedStages.exists_swap`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.IsDeformedInto

variable {X : Type*} [TopologicalSpace X] {O S A : Set X} {ρ : X → X}

/-- A loop is homotopic to its image under a deformation into a set fixed pointwise, when its base
point lies in that set. -/
theorem exists_homotopic (hρ : IsDeformedInto O S A A ρ) (hA : A ⊆ S) {x : X} (hx : x ∈ A)
    (γ : Path x x) (hγ : ∀ t, γ t ∈ S) :
    ∃ δ : Path x x, (∀ t, δ t = ρ (γ t)) ∧ γ.Homotopic δ := by
  obtain ⟨H, hH, -, hH0, hH1⟩ := hρ.exists_homotopy
  let f : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(S, X) := ⟨fun y => ρ y, hρ.continuousOn.comp_continuous continuous_subtype_val (·.2)⟩
  let F : f.Homotopy g :=
    { toFun := fun p => H (p.2, p.1)
      continuous_toFun := hH.comp_continuous (by fun_prop) fun p => ⟨p.2.2, p.1.2⟩
      map_zero_left := fun y => hH0 y y.2
      map_one_left := fun y => hH1 y y.2 }
  have hfix : ρ x = x := hρ.eqOn hx
  let τ : Path x x := (F.evalAt ⟨x, hA hx⟩).cast rfl hfix.symm
  have key : ∀ c : Path x x, (∀ t, c t ∈ S) → ∀ c' : Path x x, (∀ t, c' t = ρ (c t)) →
      (c.trans τ).Homotopic (τ.trans c') := fun c hc c' hc' => by
    let p : Path (⟨x, hA hx⟩ : S) ⟨x, hA hx⟩ :=
      { toFun := fun t => ⟨c t, hc t⟩
        continuous_toFun := c.continuous.subtype_mk _
        source' := Subtype.ext c.source
        target' := Subtype.ext c.target }
    obtain ⟨G⟩ := Path.Homotopic.map_trans_evalAt F p
    refine ⟨(G.pathCast rfl hfix.symm).cast ?_ ?_⟩ <;> ext t <;>
      simp only [Path.trans_apply, Path.cast_coe] <;> split_ifs <;>
      simp [τ, p, f, g, hc', Path.map_coe]
  let δ : Path x x := (γ.map' (hρ.continuousOn.mono (range_subset_iff.2 hγ))).cast hfix.symm hfix.symm
  refine ⟨δ, fun t => rfl, Path.Homotopic.Quotient.eq.1 ?_⟩
  have h₁ := Path.Homotopic.Quotient.eq.2 (key γ hγ δ fun t => rfl)
  have h₂ := Path.Homotopic.Quotient.eq.2 (key δ (fun t => hA (hρ.mapsTo (hγ t))) δ fun t =>
    (hρ.eqOn (hρ.mapsTo (hγ t))).symm)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h₁ h₂
  have h := congrArg (·.trans (Path.Homotopic.Quotient.mk τ).symm) (h₁.trans h₂.symm)
  simpa using h

end Canon.IsDeformedInto

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- Points of one component of an edge are joined in the edge. -/
theorem IsCompactSide.exists_path_edge {h : N → ℝ} (hh : IsCompactSide h) {x y : N}
    (hx : h x = 0) (hy : y ∈ connectedComponentIn {z | h z = 0} x) :
    ∃ p : Path x y, ∀ t, h (p t) = 0 := by
  have := isCompact_iff_compactSpace.1 hh.isCompact_zeros
  have := (isTopologicalManifoldWithBoundary_zeros hh.contMDiff hh.regular
    hh.isCompact_zeros).locallyPathConnectedSpace
  rw [connectedComponentIn_eq_image (show x ∈ {z | h z = 0} from hx)] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  rw [← pathComponent_eq_connectedComponent] at hy'
  obtain ⟨q⟩ := hy'
  exact ⟨q.map continuous_subtype_val, fun t => (q t).2⟩

namespace IsNestedStages

open NormalSurfaces.TorusFiniteness

variable {O : Set N} {h : ℕ → N → ℝ} {n j : ℕ} {σ τ : ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- A disc swap of a stage gives nested stages; where their edges are carried, the old ones are. -/
theorem exists_swap [SigmaCompactSpace N] (hB : SpheresBoundBalls O) (hc : IsNestedStages O h n)
    (hjn : j ≤ n) (hσ : σ = 1 ∨ σ = -1) (he : IsMeridianChart (fun x => σ * h j x) e) (hτ : 0 < τ)
    (hsrc : slab (2 * τ) ⊆ e.source) (heO : e.target ⊆ O)
    (hother : ∀ i ≤ n, i ≠ j → Disjoint e.target {x | h i x = 0}) :
    ∃ s f' R, IsDiscSwap O (fun x => σ * h j x) e τ s f' R ∧
      IsNestedStages O (update h j fun x => σ * f' x) n ∧
      ∀ k < n, EdgesCarried (update h j fun x => σ * f' x) k → EdgesCarried h k := by
  classical
  obtain ⟨s, f', R, g', hS, hch⟩ := (hc.single hjn).exists_swap (j := 0) hB le_rfl hσ he hτ hsrc
    heO fun i hi hi0 => absurd (Nat.le_zero.1 hi) hi0
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hzero : ∀ k : N → ℝ, {x | σ * k x = 0} = {x | k x = 0} := fun k => by simp [hσ0]
  have hsub : slab τ ⊆ e.source := fun p hp => hsrc
    ⟨closedBall_subset_closedBall (by linarith) hp.1,
      Icc_subset_Icc (by linarith) (by linarith) hp.2⟩
  have hRO := hS.subset
  set F := {x | h j x = 0}
  set f₁ := fun x => σ * f' x with hf₁
  set F' := {x | f₁ x = 0} with hF'def
  have hFz : R ∩ {x | σ * h j x = 0} = R ∩ F := by rw [hzero]
  have hF'z : R ∩ {x | f' x = 0} = R ∩ F' := by rw [hF'def, hf₁, hzero]
  have hfiff : ∀ x ∉ R, (0 < f₁ x ↔ 0 < h j x) ∧ (f₁ x = 0 ↔ h j x = 0) := fun x hx =>
    hS.sign_iff hσ hx
  -- the region lies inside the stages before and outside those after
  have hne : ∀ i ≤ n, i ≠ j → ∀ x ∈ R, h i x ≠ 0 := fun i hi hij x hxR hx => by
    obtain ⟨c, hcc, hci, hcO, hcell⟩ := hS.exists_cell
    have hsubi := connectedComponentIn_subset {y | h i y = 0} x
    refine hc.not_component_subset_cell hi hx (isCompact_closedBall 0 1) (convex_closedBall 0 1)
      hcc hci hcO (hcell _ isPreconnected_connectedComponentIn
        ⟨x, mem_connectedComponentIn hx, hxR⟩ ?_ ?_)
    · exact (hzero (h j)).symm ▸ (hc.disjoint_edge hij hi hjn).mono_left hsubi
    · exact (hother i hi hij).symm.mono hsubi
        ((image_mono hsub).trans e.image_source_eq_target.subset)
  have hp0 : ((1 : ℂ), (0 : ℝ)) ∈ e.source :=
    hsrc ⟨mem_closedBall_zero_iff.2 (by simp; linarith), by constructor <;> linarith⟩
  set x₀ := e ((1 : ℂ), (0 : ℝ))
  have hx0R : x₀ ∈ R :=
    (hS.mem_band_iff 1 0 (by simp) (by simp [hτ.le])).2 (by simp [hτ.le])
  have hx0 : h j x₀ = 0 :=
    (mul_eq_zero.1 ((he.eq_zero_iff _ hp0).2 (by simp))).resolve_left hσ0
  have : Nonempty N := ⟨x₀⟩
  have hconst : ∀ i ≤ n, i ≠ j → ∀ x ∈ R, (0 < h i x ↔ 0 < h i x₀) := fun i hi hij x hx => by
    have himg := hS.isPreconnected.image _
      (hc.isCompactSide i hi).contMDiff.continuous.continuousOn
    constructor <;> intro hp <;> by_contra hn
    · obtain ⟨w, hw, hw0⟩ := himg.Icc_subset (mem_image_of_mem _ hx0R) (mem_image_of_mem _ hx)
        ⟨not_lt.1 hn, hp.le⟩
      exact hne i hi hij w hw hw0
    · obtain ⟨w, hw, hw0⟩ := himg.Icc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hx0R)
        ⟨not_lt.1 hn, hp.le⟩
      exact hne i hi hij w hw hw0
  have hbelow : ∀ i < j, R ⊆ {x | 0 < h i x} := fun i hij x hx =>
    (hconst i (hij.le.trans hjn) hij.ne x hx).2 (hc.pos_of_lt hij hjn hx0.ge)
  have habove : ∀ i, j < i → i ≤ n → ∀ x, 0 ≤ h i x → x ∉ R := fun i hji hi x hx hxR =>
    (hc.pos_of_lt hji hi (((hconst i hi hji.ne' x hxR).1
      (hx.lt_of_ne (hne i hi hji.ne' x hxR).symm)).le)).ne' hx0
  set S := {x | 0 ≤ h j x}
  set S' := {x | 0 ≤ f₁ x}
  have hN' : S' ⊆ S ∪ R := fun x hx => (em (x ∈ R)).elim .inr fun hR => .inl <| by
    rcases (show 0 ≤ f₁ x from hx).lt_or_eq with h' | h'
    · exact ((hfiff x hR).1.1 h').le
    · exact ((hfiff x hR).2.1 h'.symm).ge
  have hnest : IsNestedStages O (update h j f₁) n := by
    refine of_single (fun i hi => ?_) fun i hi x hx => ?_
    · rcases eq_or_ne i j with rfl | hij
      · rw [update_self]
        refine ⟨g', ?_⟩
        have e0 : update (fun _ : ℕ => h i) 0 f₁ 0 = f₁ := update_self ..
        exact
          { isCompactSide := fun _ _ => e0 ▸ hch.isCompactSide 0 le_rfl
            isConnected := fun _ _ => by simpa [e0] using hch.isConnected 0 le_rfl
            zero_subset := by simpa [e0] using hch.zero_subset
            nested := fun k hk => absurd hk k.not_lt_zero
            exists_disc_in_edge := fun _ _ => by simpa [e0] using hch.exists_disc_in_edge 0 le_rfl
            not_sphere := fun _ _ => e0 ▸ hch.not_sphere 0 le_rfl
            continuousOn := fun k hk => absurd hk k.not_lt_zero
            exists_lift_rim := fun k hk => absurd hk k.not_lt_zero
            exists_lift_succ := fun k hk => absurd hk k.not_lt_zero
            not_exists_lift_edge := fun k hk => absurd hk k.not_lt_zero }
      · rw [update_of_ne hij]
        exact ⟨_, hc.single hi⟩
    · rcases eq_or_ne i j with rfl | hij
      · rw [update_of_ne (by omega)] at hx
        rw [update_self]
        exact (hfiff x (habove (i + 1) (by omega) hi x hx)).1.2 (hc.nested i hi hx)
      · rw [update_of_ne hij]
        rcases eq_or_ne (i + 1) j with rfl | hij'
        · rw [update_self] at hx
          exact (hN' hx).elim (fun h' => hc.nested i hi h') fun h' => hbelow i i.lt_succ_self h'
        · rw [update_of_ne hij'] at hx
          exact hc.nested i hi hx
  refine ⟨s, f', R, hS, hnest, fun k hk hcar => ?_⟩
  have hj' : IsCompactSide f₁ := by simpa using hnest.isCompactSide j hjn
  -- the deformation
  obtain ⟨A, hA, hAO, hAF, hAR, hAσ⟩ : ∃ A, IsClosed A ∧ A ⊆ O ∧ F ⊆ A ∧ A ∩ R = R ∩ F ∧
      (σ = 1 ∧ A = F ∧ S' ⊆ S ∨ σ = -1 ∧ A = S ∧ S ⊆ S') := by
    have hFS : F ⊆ S := fun x hx => (show h j x = 0 from hx).ge
    have hcl := (hc.isCompactSide j hjn).isCompact_zeros.isClosed
    rcases hσ with rfl | rfl
    · refine ⟨F, hcl, hFS.trans (hc.subset hjn), subset_rfl, inter_comm _ _,
        .inl ⟨rfl, rfl, hN'.trans (union_subset subset_rfl fun x hx => ?_)⟩⟩
      show 0 ≤ h j x
      linarith [hS.nonneg x hx]
    · refine ⟨S, (hc.isCompactSide j hjn).isCompact.isClosed, hc.subset hjn, hFS, ?_,
        .inr ⟨rfl, rfl, fun x hx => ?_⟩⟩
      · refine Subset.antisymm (fun x hx => ⟨hx.2, le_antisymm ?_ hx.1⟩)
          fun x hx => ⟨hFS hx.2, hx.1⟩
        linarith [hS.nonneg x hx.2]
      · show 0 ≤ -1 * f' x
        by_cases hxR : x ∈ R
        · linarith [hS.nonpos x hxR]
        · rcases (show 0 ≤ h j x from hx).lt_or_eq with h' | h'
          · exact ((hfiff x hxR).1.2 h').le
          · exact ((hfiff x hxR).2.2 h'.symm).ge
  obtain ⟨ρ, hρ, hρb⟩ := hS.exists_deformation A hA hAO (by rw [hFz, hAR])
  rw [hFz, hF'z] at hρb
  have hsame : F' \ R = F \ R := Set.ext fun x =>
    and_congr_left fun hx => (hfiff x hx).2
  have hF'A : F' ⊆ A ∪ R := fun x hx => (em (x ∈ R)).elim .inr fun hR =>
    .inl (hAF ((hfiff x hR).2.1 hx))
  have hbij : BijOn ρ F' F := by
    have h1 : BijOn ρ (F' \ R) (F \ R) := by
      rw [hsame]
      exact (bijOn_id _).congr fun x hx => (hρ.eqOn (hAF hx.1)).symm
    have h2 := h1.union hρb <| by
      intro a ha b hb hab
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact h1.injOn ha hb hab
      · exact absurd (hab ▸ hρb.mapsTo hb).1 (h1.mapsTo ha).2
      · exact absurd (hab ▸ hρb.mapsTo ha).1 (h1.mapsTo hb).2
      · exact hρb.injOn ha hb hab
    rwa [inter_comm R F', sdiff_union_inter, inter_comm R F, sdiff_union_inter] at h2
  rcases eq_or_ne k j with rfl | hkj
  · intro x hx
    simp only [EdgesCarried, update_of_ne (show k + 1 ≠ k by omega), update_self] at hcar
    obtain ⟨y, hy, p, hp, hδ⟩ := hcar x hx
    rcases hAσ with ⟨-, -, hS'S⟩ | ⟨-, hAS, -⟩
    · -- the stage shrinks: move the end of the path out of the region
      obtain ⟨y₁, hy₁, hy₁R⟩ : ∃ y₁ ∈ connectedComponentIn F' y, y₁ ∉ R := by
        by_contra! hall
        refine hnest.not_component_subset_cell hjn (x := y) (by rw [update_self]; exact hy)
          (isCompact_closedBall (0 : ℂ) 1) (convex_closedBall 0 1)
          (e := capMap e τ (-s)) (isDiscMap_capMap hτ hsub ?_).continuousOn
          (isDiscMap_capMap hτ hsub ?_).injOn (fun z hz => ?_) ?_
        · rcases hS.side_eq with rfl | rfl <;> simp
        · rcases hS.side_eq with rfl | rfl <;> simp
        · exact hRO (hS.cap_eq.symm.subset (mem_image_of_mem _ hz)).1
        · simp only [update_self, ← hS.cap_eq, hF'z]
          exact fun w hw => ⟨hall w hw, connectedComponentIn_subset _ _ hw⟩
      obtain ⟨a, ha⟩ := hj'.exists_path_edge hy hy₁
      have hy₁F : y₁ ∈ F := (hfiff y₁ hy₁R).2.1 (connectedComponentIn_subset F' y hy₁)
      refine ⟨y₁, hy₁F, p.trans a, fun t => ?_, fun γ hγ => ?_⟩
      · rw [Path.trans_apply]
        split_ifs
        exacts [hS'S (hp _), hS'S (ha _).ge]
      obtain ⟨δ, hδz, hhom⟩ := hδ γ hγ
      have hδ₁ : ∀ t, (a.symm.trans (δ.trans a)) t ∈ F' := by
        refine range_subset_iff.1 ?_
        simp only [Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
        exact ⟨ha, hδz, ha⟩
      obtain ⟨δ', hδ', hhom'⟩ := hρ.exists_homotopic subset_union_left (hAF hy₁F)
        (a.symm.trans (δ.trans a)) fun t => hF'A (hδ₁ t)
      refine ⟨δ', fun t => hδ' t ▸ hbij.mapsTo (hδ₁ t), Path.Homotopic.Quotient.eq.1 ?_⟩
      rw [Path.Homotopic.Quotient.eq.2 hhom]
      simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.eq.2 hhom']
      simp [← Path.Homotopic.Quotient.trans_assoc]
    · -- the stage grows: push the path back
      have hxS : x ∈ A :=
        hAS.symm.subset (hc.pos_of_lt k.lt_succ_self hk (show h (k + 1) x = 0 from hx).ge).le
      have hpA : ∀ t, p t ∈ A ∪ R := fun t => hAS ▸ hN' (hp t)
      let p' : Path x (ρ y) :=
        (p.map' (hρ.continuousOn.mono (range_subset_iff.2 hpA))).cast (hρ.eqOn hxS).symm rfl
      refine ⟨ρ y, hbij.mapsTo hy, p', fun t => hAS.subset (hρ.mapsTo (hpA t)), fun γ hγ => ?_⟩
      obtain ⟨δ, hδz, hhom⟩ := hδ γ hγ
      let δ' : Path (ρ y) (ρ y) :=
        δ.map' (hρ.continuousOn.mono (range_subset_iff.2 fun t => hF'A (hδz t)))
      obtain ⟨L, hL, hhom'⟩ := hρ.exists_homotopic subset_union_left hxS
        (p.trans (δ.trans p.symm)) fun t => by
          simp only [Path.trans_apply]
          split_ifs
          exacts [hpA _, hF'A (hδz _), hpA _]
      refine ⟨δ', fun t => hbij.mapsTo (hδz t), hhom.trans (hhom'.trans ?_)⟩
      rw [show L = p'.trans (δ'.trans p'.symm) by
        ext t
        simp only [hL, Path.trans_apply]
        split_ifs <;> rfl]
  rcases eq_or_ne (k + 1) j with hk1 | hk1
  · intro x hx
    rw [hk1] at hx
    simp only [EdgesCarried, hk1, update_self, update_of_ne hkj] at hcar
    -- move the base point out of the region
    obtain ⟨x₁, hx₁, hx₁R⟩ : ∃ x₁ ∈ connectedComponentIn F x, x₁ ∉ R := by
      by_contra! hall
      have hC : connectedComponentIn F x ⊆ R ∩ F := fun w hw =>
        ⟨hall w hw, connectedComponentIn_subset _ _ hw⟩
      have hxC := hC (mem_connectedComponentIn (show x ∈ F from hx))
      have hcap := (hFz ▸ hS.isPreconnected_disc : IsPreconnected (R ∩ F))
      have hx0C : x₀ ∈ connectedComponentIn F x :=
        hcap.subset_connectedComponentIn hxC inter_subset_right ⟨hx0R, hx0⟩
      have hband : ∀ t ∈ Icc (-(2 * τ)) (2 * τ), ((1 : ℂ), t) ∈ e.source := fun t ht =>
        hsrc ⟨mem_closedBall_zero_iff.2 (by simp; linarith), ht⟩
      have hseg : e '' (({1} : Set ℂ) ×ˢ Icc (-(2 * τ)) (2 * τ)) ⊆ connectedComponentIn F x := by
        rw [connectedComponentIn_eq hx0C]
        refine ((isPreconnected_singleton.prod isPreconnected_Icc).image _
          (e.continuousOn.mono ?_)).subset_connectedComponentIn ⟨(1, 0), ⟨rfl, ?_⟩, rfl⟩ ?_
        · rintro ⟨u, t⟩ ⟨rfl, ht⟩
          exact hband t ht
        · constructor <;> linarith
        · rintro _ ⟨⟨u, t⟩, ⟨rfl, ht⟩, rfl⟩
          exact (mul_eq_zero.1 ((he.eq_zero_iff _ (hband t ht)).2 (by simp))).resolve_left hσ0
      have hmem : e ((1 : ℂ), -s * (2 * τ)) ∈ R := (hC (hseg ⟨(1, -s * (2 * τ)), ⟨rfl, by
        rcases hS.side_eq with rfl | rfl <;> constructor <;> linarith⟩, rfl⟩)).1
      have := (hS.mem_band_iff 1 _ (by simp) (by
        rcases hS.side_eq with rfl | rfl <;> simp [abs_of_pos hτ])).1 hmem
      rcases hS.side_eq with rfl | rfl <;> linarith
    obtain ⟨a, ha⟩ := (hc.isCompactSide j hjn).exists_path_edge hx hx₁
    have hx₁F : x₁ ∈ F := connectedComponentIn_subset _ _ hx₁
    have hx₁F' : x₁ ∈ F' := (hfiff x₁ hx₁R).2.2 hx₁F
    obtain ⟨y, hy, p, hp, hδ⟩ := hcar x₁ hx₁F'
    have hjs : ∀ z ∈ F, 0 ≤ h k z := fun z hz =>
      (hc.pos_of_lt (by omega) hjn (show h j z = 0 from hz).ge).le
    refine ⟨y, hy, a.trans p, fun t => ?_, fun γ hγ => ?_⟩
    · rw [Path.trans_apply]
      split_ifs
      exacts [hjs _ (ha _), hp _]
    have hγ₁ : ∀ t, (a.symm.trans (γ.trans a)) t ∈ F := by
      refine range_subset_iff.1 ?_
      simp only [Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
      exact ⟨ha, fun t => show h j (γ t) = 0 by rw [← hk1]; exact hγ t, ha⟩
    have hF'c : IsCompact F' := hj'.isCompact_zeros
    have hρc : ContinuousOn ρ F' := hρ.continuousOn.mono hF'A
    have hback : invFunOn ρ F' x₁ = x₁ := by
      conv_lhs => rw [show x₁ = ρ x₁ from (hρ.eqOn (hAF hx₁F)).symm]
      exact hbij.injOn.leftInvOn_invFunOn hx₁F'
    let γ' : Path x₁ x₁ := ((a.symm.trans (γ.trans a)).map' (f := invFunOn ρ F')
      ((continuousOn_invFunOn hF'c hρc hbij.injOn).mono
        ((range_subset_iff.2 hγ₁).trans hbij.image_eq.superset))).cast hback.symm hback.symm
    have hγ' : ∀ t, γ' t ∈ F' := fun t => invFunOn_mem (hbij.surjOn (hγ₁ t))
    obtain ⟨γ'', hγ'', hhom'⟩ := hρ.exists_homotopic subset_union_left (hAF hx₁F) γ'
      fun t => hF'A (hγ' t)
    rw [show γ'' = a.symm.trans (γ.trans a) from
      Path.ext (funext fun t => (hγ'' t).trans (invFunOn_eq (hbij.surjOn (hγ₁ t))))] at hhom'
    obtain ⟨δ, hδz, hhom⟩ := hδ γ' hγ'
    refine ⟨δ, hδz, Path.Homotopic.Quotient.eq.1 ?_⟩
    have h₁ := Path.Homotopic.Quotient.eq.2 (hhom'.symm.trans hhom)
    simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm] at h₁ ⊢
    calc Path.Homotopic.Quotient.mk γ = ((Path.Homotopic.Quotient.mk a).trans
          ((Path.Homotopic.Quotient.mk a).symm.trans ((Path.Homotopic.Quotient.mk γ).trans
            (Path.Homotopic.Quotient.mk a)))).trans (Path.Homotopic.Quotient.mk a).symm := by
          rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
            Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_assoc,
            Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
      _ = _ := by simp [h₁]
  · simp only [EdgesCarried, update_of_ne hkj, update_of_ne hk1] at hcar ⊢
    exact hcar

end IsNestedStages

end Canon.Chartwise
