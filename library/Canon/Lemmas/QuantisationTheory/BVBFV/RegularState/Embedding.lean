/-
Smooth forms on compactified configurations in two embeddings.
-/
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Coords
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth forms on compactified configurations in two embeddings

The compactified configurations of points of a closed manifold are the closure of the blown-up
configurations in an embedding.  The change of the embedding extends smoothly to this closure, since
a smooth map carries normalised relative positions along.  So a form that is smooth on the
compactified configurations in one embedding is smooth in every other one.

## Main results

* `QuantisationTheory.BVBFV.exists_blowupPullback_of_local`: local forms give a global one.
* `QuantisationTheory.BVBFV.exists_blowupTransition`: the change of the embedding.
* `QuantisationTheory.BVBFV.exists_blowupPullback_eq`: smooth in one embedding is smooth in another.
-/

open Set Filter Function
open FieldTheoryResults.BVBFV _root_.BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m q D D' : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- **Local forms give a global one**: a form that is near each limit of blown-up configurations the
pull-back of a smooth form is so globally. -/
theorem exists_blowupPullback_of_local {ε : N → EuclideanSpace ℝ (Fin D)}
    {γ : (Fin m → N) → (Fin q → PowerVector n m) → ℝ}
    (h : ∀ z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}),
      ∃ O ∈ 𝓝 z₀, ∃ Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ Θ O ∧ ∀ y, Injective y → blowupMap (ε ∘ y) ∈ O → ∀ w,
          γ y w = blowupPullback ε Θ y w) :
    ∃ Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ, ContDiff ℝ ∞ Θ ∧
      ∀ y, Injective y → ∀ w, γ y w = blowupPullback ε Θ y w := by
  let t : BlowupSpace D m → Set (BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ) := fun z =>
    {A | ∀ y : Fin m → N, Injective y → blowupMap (ε ∘ y) = z → ∀ w,
      γ y w = blowupPullback (n := n) ε (fun _ => A) y w}
  have ht : ∀ z, Convex ℝ (t z) := fun z A hA B hB a b _ _ hab y hy hz w => by
    have h1 := hA y hy hz w
    have h2 := hB y hy hz w
    simp only [blowupPullback, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [← h1, ← h2, ← add_mul, hab, one_mul]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, BlowupSpace D m)
    (n := ⊤) ht fun z => by
      by_cases hz : z ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y})
      · obtain ⟨O, hO, Θ, hΘ, hv⟩ := h z hz
        exact ⟨O, hO, Θ, contMDiffOn_iff_contDiffOn.2 hΘ, fun z' hz' y hy he w => by
          subst he
          exact hv y hy hz' w⟩
      · exact ⟨_, isClosed_closure.isOpen_compl.mem_nhds hz, 0, contMDiffOn_const,
          fun z' hz' y hy he => absurd (subset_closure (he ▸ mem_image_of_mem _ hy)) hz'⟩
  exact ⟨g, g.contMDiff.contDiff, fun y hy w => hg _ y hy rfl w⟩

variable {ε : N → EuclideanSpace ℝ (Fin D)} {ε' : N → EuclideanSpace ℝ (Fin D')}

/-- Two embeddings of a closed manifold differ by a smooth map defined near the image. -/
theorem exists_smooth_transition [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N]
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₁' : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D')) ∞ ε') (h₂' : Injective ε')
    (h₃' : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D')) ε' y)) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin D')))
      (F : EuclideanSpace ℝ (Fin D') → EuclideanSpace ℝ (Fin D)),
      IsOpen U ∧ ContDiffOn ℝ ∞ F U ∧ ∀ y, ε' y ∈ U ∧ F (ε' y) = ε y := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨univ, 0, isOpen_univ, contDiffOn_const, fun y => hN.elim y⟩
  · obtain ⟨U, r, hU, hr, hrU, hrε⟩ := Manifold.exists_smooth_retraction_of_embedding h₁' h₂' h₃'
    exact ⟨U, ε ∘ r, hU, contMDiffOn_iff_contDiffOn.1 (h₁.comp_contMDiffOn hr),
      fun y => ⟨hrU y, congrArg ε (hrε y)⟩⟩

/-- The relative positions of a cluster at a limit of configurations. -/
theorem add_smul_sub_of_mem_closure {z : BlowupSpace D m} (hz : IsBlowupLimit z)
    {S : Finset (Fin m)} (hS : 1 < S.card) {l i : Fin m} (hl : l ∈ S) (hi : i ∈ S) :
    z.1 l + clusterPairing z.1 (z.2 S) S • (z.2 S i - z.2 S l) = z.1 i := by
  rw [smul_sub, ← (hz.position S hS).2, ← (hz.position S hS).2, centredPositions_sub _ hi hl,
    add_sub_cancel]

/-- Positions of a limit of configurations lie in the manifold. -/
theorem exists_eq_of_mem_closure [CompactSpace N] (hε : Continuous ε) {z₀ : BlowupSpace D m}
    (hz₀ : z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}))
    (i : Fin m) : ∃ c, ε c = z₀.1 i := by
  have hmem : z₀.1 i ∈ closure (range ε) :=
    closure_mono (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact mem_range_self (y i))
      (image_closure_subset_closure_image ((continuous_apply i).comp continuous_fst)
        (mem_image_of_mem (fun z : BlowupSpace D m => z.1 i) hz₀))
  rwa [(isCompact_range hε).isClosed.closure_eq] at hmem

/-- **A smooth change of the embedding on one cluster.** Near a limit of configurations the images
of the points of a cluster are a common point plus a factor, positive on configurations, times
relative positions that depend smoothly on the limit and of which two differ. -/
theorem exists_clusterTransition [CompactSpace N] (hε : Injective ε) (hε' : Continuous ε')
    (hε'' : Injective ε') {U : Set (EuclideanSpace ℝ (Fin D'))}
    {F : EuclideanSpace ℝ (Fin D') → EuclideanSpace ℝ (Fin D)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (hFε : ∀ y, ε' y ∈ U ∧ F (ε' y) = ε y)
    {V : Set (EuclideanSpace ℝ (Fin D))}
    {G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D')} (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ G V) (hGε : ∀ y, ε y ∈ V ∧ G (ε y) = ε' y) {z₀ : BlowupSpace D' m}
    (hz₀ : z₀ ∈ closure ((fun y => blowupMap (ε' ∘ y)) '' {y : Fin m → N | Injective y}))
    {S : Finset (Fin m)} (hS : 2 ≤ S.card) :
    ∃ (O : Set (BlowupSpace D' m)) (c : BlowupSpace D' m → EuclideanSpace ℝ (Fin D))
      (M : BlowupSpace D' m → ℝ) (u : BlowupSpace D' m → Fin m → EuclideanSpace ℝ (Fin D)),
      IsOpen O ∧ z₀ ∈ O ∧ ContDiffOn ℝ ∞ u O ∧
      (∀ z ∈ O, IsBlowupLimit z → ∀ i ∈ S, F (z.1 i) = c z + M z • u z i) ∧
      (∀ z ∈ O, ∃ i ∈ S, ∃ j ∈ S, u z i ≠ u z j) ∧
      ∀ x : Fin m → EuclideanSpace ℝ (Fin D'), Injective x → 0 < M (blowupMap x) := by
  obtain ⟨c₀, hc₀⟩ := Classical.axiom_of_choice (exists_eq_of_mem_closure hε' hz₀)
  by_cases hA : ∀ i ∈ S, ∀ j ∈ S, z₀.1 i = z₀.1 j
  · have hlim : IsBlowupLimit z₀ := isBlowupLimit_of_mem_closure (closure_mono (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨ε' ∘ y, hε''.comp hy, rfl⟩) hz₀)
    obtain ⟨l, hl⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    -- relative positions of the images and back
    have hFa := hFε (c₀ l)
    have hGa := hGε (c₀ l)
    obtain ⟨H, W, hH, hW, haW, hHF, hH0⟩ := exists_relativePosition (g := F) (a := ε' (c₀ l))
      (eventually_of_mem (hU.mem_nhds hFa.1) fun x hx => hF.contDiffAt (hU.mem_nhds hx))
    obtain ⟨K, W', hK, hW', haW', hKG, hK0⟩ := exists_relativePosition (g := G) (a := ε (c₀ l))
      (eventually_of_mem (hV.mem_nhds hGa.1) fun x hx => hG.contDiffAt (hV.mem_nhds hx))
    set M : BlowupSpace D' m → ℝ := fun z => clusterPairing z.1 (z.2 S) S
    have hM : ContDiff ℝ ∞ M := contDiff_clusterPairing contDiff_fst (by fun_prop) S
    set u : BlowupSpace D' m → Fin m → EuclideanSpace ℝ (Fin D) := fun z i =>
      H (z.1 l, M z, z.2 S i - z.2 S l)
    have hu : ContDiff ℝ ∞ u := contDiff_pi.2 fun i => hH.comp
      ((show ContDiff ℝ ∞ fun z : BlowupSpace D' m => z.1 l by fun_prop).prodMk
        (hM.prodMk (by fun_prop)))
    set O₁ : Set (BlowupSpace D' m) := {z | ∀ a ∈ S, z.1 a ∈ W}
    have hO₁ : IsOpen O₁ := by
      rw [show O₁ = ⋂ a ∈ S, (fun z : BlowupSpace D' m => z.1 a) ⁻¹' W by ext; simp [O₁]]
      exact isOpen_biInter_finset fun a _ =>
        hW.preimage ((continuous_apply a).comp continuous_fst)
    have hz₁ : z₀ ∈ O₁ := fun a ha => by
      rw [hA a ha l hl, ← hc₀]
      exact haW
    have heq : ∀ z ∈ O₁, IsBlowupLimit z → ∀ i ∈ S, F (z.1 i) = F (z.1 l) + M z • u z i :=
      fun z hz hzl i hi => by
        have h1 := add_smul_sub_of_mem_closure hzl hS hl hi
        have h2 := hHF (z.1 l) (M z) (z.2 S i - z.2 S l) (hz l hl) (by rw [h1]; exact hz i hi)
        rwa [h1] at h2
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ S, z₀.2 S i ≠ z₀.2 S l := by
      obtain ⟨i, hi, j, hj, hij⟩ := hlim.exists_ne hS
      by_cases h : z₀.2 S i = z₀.2 S l
      · exact ⟨j, hj, fun h' => hij (h.trans h'.symm)⟩
      · exact ⟨i, hi, h⟩
    have hM0 : M z₀ = 0 := by
      have h1 := add_smul_sub_of_mem_closure hlim hS hl hi
      rw [hA i hi l hl, add_eq_left] at h1
      exact (smul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hne)
    have hul : u z₀ l = 0 := by
      simp only [u, hM0, sub_self]
      rw [hH0 _ _ (hz₁ l hl), map_zero]
    have hui : u z₀ i ≠ 0 := fun h0 => by
      have hUW : IsOpen (U ∩ F ⁻¹' W') := hF.continuousOn.isOpen_inter_preimage hU hW'
      set O₂ : Set (BlowupSpace D' m) :=
        O₁ ∩ ({z | z.1 l ∈ U ∩ F ⁻¹' W'} ∩ {z | z.1 i ∈ U ∩ F ⁻¹' W'})
      have hO₂ : IsOpen O₂ := hO₁.inter
        ((hUW.preimage ((continuous_apply l).comp continuous_fst)).inter
          (hUW.preimage ((continuous_apply i).comp continuous_fst)))
      have hl₂ : z₀.1 l ∈ U ∩ F ⁻¹' W' := by
        rw [← hc₀]
        exact ⟨hFa.1, by rw [mem_preimage, hFa.2]; exact haW'⟩
      have key := eq_of_mem_closure_image (b := fun y => blowupMap (ε' ∘ y)) hz₀ hO₂
        ⟨hz₁, hl₂, show z₀.1 i ∈ _ by rwa [hA i hi l hl]⟩ (F := fun z => z.2 S i - z.2 S l)
        (G := fun z => K (F (z.1 l), M z, u z i)) (Continuous.continuousOn (by fun_prop))
        (hK.continuous.comp_continuousOn
          ((hF.continuousOn.comp ((continuous_apply l).comp continuous_fst).continuousOn
            fun z hz => hz.2.1.1).prodMk (hM.continuous.continuousOn.prodMk
              (contDiff_pi.1 hu i).continuous.continuousOn)))
        fun y hy hyO => by
          have hx : Injective (ε' ∘ y) := hε''.comp hy
          have hlim' := isBlowupLimit_blowupMap hx
          have h1 := heq _ hyO.1 hlim' i hi
          have h2 := hKG (F (ε' (y l))) (M (blowupMap (ε' ∘ y))) (u (blowupMap (ε' ∘ y)) i)
            hyO.2.1.2 (h1 ▸ hyO.2.2.2)
          have h3 := add_smul_sub_of_mem_closure hlim' hS hl hi
          have h4 : M (blowupMap (ε' ∘ y)) ≠ 0 := by
            simp only [M]
            rw [clusterPairing_blowupMap hx hS]
            exact (clusterScale_pos hS hx).ne'
          refine smul_right_injective _ h4 ?_
          rw [← add_right_inj (ε' (y l))]
          refine h3.trans ?_
          have h5 : G (F (ε' (y i))) = ε' (y i) := by rw [(hFε _).2, (hGε _).2]
          have h6 : G (F (ε' (y l))) = ε' (y l) := by rw [(hFε _).2, (hGε _).2]
          rw [← h6]
          refine Eq.trans ?_ h2
          exact h5.symm.trans (congrArg G h1)
      simp only [hM0, h0] at key
      rw [hK0 _ _ hl₂.2, map_zero] at key
      exact hne (sub_eq_zero.1 key)
    refine ⟨O₁ ∩ (fun z => u z i - u z l) ⁻¹' {0}ᶜ, fun z => F (z.1 l), M, u,
      hO₁.inter (isOpen_compl_singleton.preimage
        ((contDiff_pi.1 hu i).continuous.sub (contDiff_pi.1 hu l).continuous)),
      ⟨hz₁, by simpa [hul] using hui⟩, hu.contDiffOn, fun z hz => heq z hz.1,
      fun z hz => ⟨i, hi, l, hl, sub_ne_zero.1 hz.2⟩, fun x hx => ?_⟩
    change 0 < clusterPairing (blowupMap x).1 ((blowupMap x).2 S) S
    rw [clusterPairing_blowupMap hx hS]
    exact clusterScale_pos hS hx
  · push Not at hA
    obtain ⟨i, hi, j, hj, hij⟩ := hA
    set O₁ : Set (BlowupSpace D' m) := {z | ∀ a, z.1 a ∈ U}
    have hO₁ : IsOpen O₁ := by
      rw [show O₁ = ⋂ a, (fun z : BlowupSpace D' m => z.1 a) ⁻¹' U from by ext; simp [O₁]]
      exact isOpen_iInter_of_finite fun a => hU.preimage ((continuous_apply a).comp continuous_fst)
    have hz₁ : z₀ ∈ O₁ := fun a => hc₀ a ▸ (hFε _).1
    have hu : ContDiffOn ℝ ∞ (fun (z : BlowupSpace D' m) a => F (z.1 a)) O₁ :=
      contDiffOn_pi.2 fun a => hF.comp (show ContDiff ℝ ∞ fun z : BlowupSpace D' m => z.1 a by
        fun_prop).contDiffOn fun z hz => hz a
    have hd : ContinuousOn (fun z : BlowupSpace D' m => F (z.1 i) - F (z.1 j)) O₁ :=
      (contDiffOn_pi.1 hu i).continuousOn.sub (contDiffOn_pi.1 hu j).continuousOn
    refine ⟨O₁ ∩ (fun z : BlowupSpace D' m => F (z.1 i) - F (z.1 j)) ⁻¹' {0}ᶜ, 0, 1, _,
      hd.isOpen_inter_preimage hO₁ isOpen_compl_singleton, ⟨hz₁, ?_⟩, hu.mono inter_subset_left,
      fun z _ _ a _ => by simp, fun z hz => ⟨i, hi, j, hj, sub_ne_zero.1 hz.2⟩, fun x _ => by simp⟩
    rw [mem_preimage, mem_compl_singleton_iff, sub_ne_zero, ← hc₀, ← hc₀, (hFε _).2, (hFε _).2]
    exact fun h => hij (by rw [← hc₀, ← hc₀, hε h])

variable [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N]

/-- **The change of the embedding extends smoothly to limits of configurations.** -/
theorem exists_blowupTransition (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    (h₁' : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D')) ∞ ε') (h₂' : Injective ε')
    (h₃' : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D')) ε' y))
    {z₀ : BlowupSpace D' m}
    (hz₀ : z₀ ∈ closure ((fun y => blowupMap (ε' ∘ y)) '' {y : Fin m → N | Injective y})) :
    ∃ (O : Set (BlowupSpace D' m)) (B : BlowupSpace D' m → BlowupSpace D m),
      IsOpen O ∧ z₀ ∈ O ∧ ContDiffOn ℝ ∞ B O ∧ ∀ y : Fin m → N, Injective y →
        blowupMap (ε' ∘ y) ∈ O → B (blowupMap (ε' ∘ y)) = blowupMap (ε ∘ y) := by
  obtain ⟨U, F, hU, hF, hFε⟩ := exists_smooth_transition h₁ h₁' h₂' h₃'
  obtain ⟨V, G, hV, hG, hGε⟩ := exists_smooth_transition h₁' h₁ h₂ h₃
  have hS : ∀ S : Finset (Fin m), ∃ (O : Set (BlowupSpace D' m))
      (c : BlowupSpace D' m → EuclideanSpace ℝ (Fin D)) (M : BlowupSpace D' m → ℝ)
      (u : BlowupSpace D' m → Fin m → EuclideanSpace ℝ (Fin D)),
      IsOpen O ∧ z₀ ∈ O ∧ ContDiffOn ℝ ∞ u O ∧ (2 ≤ S.card →
        (∀ z ∈ O, IsBlowupLimit z → ∀ i ∈ S, F (z.1 i) = c z + M z • u z i) ∧
        (∀ z ∈ O, ∃ i ∈ S, ∃ j ∈ S, u z i ≠ u z j) ∧
        ∀ x : Fin m → EuclideanSpace ℝ (Fin D'), Injective x → 0 < M (blowupMap x)) := fun S => by
    by_cases hS : 2 ≤ S.card
    · obtain ⟨O, c, M, u, hO, hz, hu, h⟩ := exists_clusterTransition h₂ h₁'.continuous h₂' hU hF
        hFε hV hG hGε hz₀ hS
      exact ⟨O, c, M, u, hO, hz, hu, fun _ => h⟩
    · exact ⟨univ, 0, 0, 0, isOpen_univ, mem_univ _, contDiffOn_const, fun h => absurd h hS⟩
  choose O c M u hO hzO hu hSu using hS
  set U₁ : Set (BlowupSpace D' m) := (⋂ S, O S) ∩ ⋂ a, (fun z : BlowupSpace D' m => z.1 a) ⁻¹' U
  have hU₁ : IsOpen U₁ := (isOpen_iInter_of_finite hO).inter
    (isOpen_iInter_of_finite fun a => hU.preimage ((continuous_apply a).comp continuous_fst))
  have hUO : ∀ S, U₁ ⊆ O S := fun S => inter_subset_left.trans (iInter_subset O S)
  have hlim : ∀ z ∈ closure ((fun y => blowupMap (ε' ∘ y)) '' {y : Fin m → N | Injective y}),
      IsBlowupLimit z := fun z hz => isBlowupLimit_of_mem_closure (closure_mono (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨ε' ∘ y, h₂'.comp hy, rfl⟩) hz)
  obtain ⟨B, V₁, hV₁, hsV, hB, hBv⟩ := exists_blowupLift hU₁
    (s := U₁ ∩ closure ((fun y => blowupMap (ε' ∘ y)) '' {y : Fin m → N | Injective y}))
    inter_subset_left c M u (x := fun z a => F (z.1 a))
    (contDiffOn_pi.2 fun a => hF.comp (show ContDiff ℝ ∞ fun z : BlowupSpace D' m => z.1 a by
      fun_prop).contDiffOn fun z hz => mem_iInter.1 hz.2 a)
    (fun S => (hu S).mono (hUO S))
    (fun S hS z hz => (hSu S hS).1 z (hUO S hz.1) (hlim z hz.2))
    (fun S hS z hz => (hSu S hS).2.1 z (hUO S hz.1))
  have hz₁ : z₀ ∈ U₁ := ⟨mem_iInter.2 hzO, mem_iInter.2 fun a => by
    obtain ⟨b, hb⟩ := exists_eq_of_mem_closure h₁'.continuous hz₀ a
    rw [mem_preimage, ← hb]
    exact (hFε b).1⟩
  refine ⟨U₁ ∩ V₁, B, hU₁.inter hV₁, ⟨hz₁, hsV ⟨hz₁, hz₀⟩⟩, hB.mono inter_subset_right,
    fun y hy hyO => ?_⟩
  rw [hBv _ ⟨hyO.1, subset_closure (mem_image_of_mem _ hy)⟩ fun S hS =>
    (hSu S hS).2.2 _ (h₂'.comp hy)]
  exact congrArg blowupMap (funext fun a => (hFε (y a)).2)

omit [CompactSpace N] [T2Space N] in
/-- Configurations in the charts at their points differentiate to the derivative of the
embedding. -/
theorem hasFDerivAt_chartImmersion (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (y : Fin m → N) :
    HasFDerivAt (fun (u : Fin m → EuclideanSpace ℝ (Fin n)) i => chartImmersion ε (y i) (u i))
      (embeddingTangent ε y) fun i => extChartAt (𝓡 n) (y i) (y i) := by
  refine hasFDerivAt_pi.2 fun i => ?_
  have h2 := (((contDiffOn_chartImmersion h₁ (y i)).contDiffAt
    ((isOpen_extChartAt_target _).mem_nhds (mem_extChartAt_target (y i)))).differentiableAt
      (by simp)).hasFDerivAt
  have h3 : fderiv ℝ (chartImmersion (n := n) ε (y i)) (extChartAt (𝓡 n) (y i) (y i)) =
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D) from
        mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y i)) := by
    ext1 v
    have h4 : ∀ x, x = y i → (show EuclideanSpace ℝ (Fin D) from
        mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε x (tangentCoordChange (𝓡 n) (y i) x x v)) =
          mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y i) v := by
      rintro _ rfl
      have h5 : tangentCoordChange (𝓡 n) (y i) (y i) (y i) v = v :=
        tangentCoordChange_self (I := 𝓡 n) (mem_extChartAt_source _)
      exact congrArg (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y i)) h5
    exact (fderiv_comp_extChartAt_symm h₁ (y i) (mem_extChartAt_target (y i)) v).trans
      (h4 _ (extChartAt_to_inv (I := 𝓡 n) (y i)))
  rw [h3] at h2
  exact HasFDerivAt.comp (g := chartImmersion ε (y i)) _ h2 (hasFDerivAt_apply (𝕜 := ℝ) i _)

omit [CompactSpace N] [T2Space N] in
/-- **Functions that agree on configurations have the same derivative along them**, even if the
configurations are blown up in different embeddings. -/
theorem comp_blowupTangent_eq (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) (h₁' : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D')) ∞ ε')
    (h₂' : Injective ε') {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : BlowupSpace D m → X} {F' : BlowupSpace D' m → X} {y : Fin m → N} (hy : Injective y)
    {L : BlowupSpace D m →L[ℝ] X} (hF : HasFDerivAt F L (blowupMap (ε ∘ y)))
    {L' : BlowupSpace D' m →L[ℝ] X} (hF' : HasFDerivAt F' L' (blowupMap (ε' ∘ y)))
    {O : Set (BlowupSpace D m)} (hO : O ∈ 𝓝 (blowupMap (ε ∘ y)))
    (h : ∀ y' : Fin m → N, Injective y' → blowupMap (ε ∘ y') ∈ O →
      F (blowupMap (ε ∘ y')) = F' (blowupMap (ε' ∘ y'))) :
    L.comp (blowupTangent ε y) = L'.comp (blowupTangent (n := n) ε' y) := by
  set u₀ : Fin m → EuclideanSpace ℝ (Fin n) := fun i => extChartAt (𝓡 n) (y i) (y i)
  set p : (Fin m → EuclideanSpace ℝ (Fin n)) → Fin m → N := fun u i =>
    (extChartAt (𝓡 n) (y i)).symm (u i)
  have hp₀ : p u₀ = y := funext fun i => extChartAt_to_inv (I := 𝓡 n) (y i)
  have hd := hasFDerivAt_chartImmersion h₁ y
  have hd' := hasFDerivAt_chartImmersion h₁' y
  have hε₀ : (fun i => chartImmersion ε (y i) (u₀ i)) = ε ∘ y := congrArg (ε ∘ ·) hp₀
  have hε₀' : (fun i => chartImmersion ε' (y i) (u₀ i)) = ε' ∘ y := congrArg (ε' ∘ ·) hp₀
  have hinj : ∀ᶠ u in 𝓝 u₀, Injective (p u) := by
    have h3 : ∀ᶠ u in 𝓝 u₀, ∀ a b, a ≠ b → ε (p u a) ≠ ε (p u b) :=
      eventually_all.2 fun a => eventually_all.2 fun b => eventually_imp_distrib_left.2 fun hab =>
        (((continuousAt_pi.1 hd.continuousAt a).sub (continuousAt_pi.1 hd.continuousAt b)
          ).tendsto.eventually_ne (b₂ := 0) (sub_ne_zero.2 fun h => hab (hy (h₂
            ((congrFun hε₀ a).symm.trans (h.trans (congrFun hε₀ b))))))).mono
          fun u hu => sub_ne_zero.1 hu
    exact h3.mono fun u hu a b hab => by_contra fun h => hu a b h (congrArg ε hab)
  have hb : HasFDerivAt (fun u => blowupMap fun i => chartImmersion ε (y i) (u i))
      (blowupTangent ε y) u₀ := by
    refine HasFDerivAt.comp (g := blowupMap) u₀ ?_ hd
    rw [hε₀]
    exact ((contDiffAt_blowupMap (h₂.comp hy)).differentiableAt (by simp)).hasFDerivAt
  have hb' : HasFDerivAt (fun u => blowupMap fun i => chartImmersion ε' (y i) (u i))
      (blowupTangent ε' y) u₀ := by
    refine HasFDerivAt.comp (g := blowupMap) u₀ ?_ hd'
    rw [hε₀']
    exact ((contDiffAt_blowupMap (h₂'.comp hy)).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun u => F (blowupMap fun i => chartImmersion ε (y i) (u i)))
      (L.comp (blowupTangent ε y)) u₀ := HasFDerivAt.comp u₀ (by rwa [hε₀]) hb
  have h5 : HasFDerivAt (fun u => F' (blowupMap fun i => chartImmersion ε' (y i) (u i)))
      (L'.comp (blowupTangent ε' y)) u₀ := HasFDerivAt.comp u₀ (by rwa [hε₀']) hb'
  refine h4.unique (h5.congr_of_eventuallyEq ?_)
  filter_upwards [hinj, hb.continuousAt.preimage_mem_nhds (by rwa [hε₀])] with u hu hu'
  exact h (p u) hu hu'

/-- **Smooth in one embedding is smooth in another.** -/
theorem exists_blowupPullback_eq (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    (h₁' : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D')) ∞ ε') (h₂' : Injective ε')
    (h₃' : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D')) ε' y))
    {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin q]→L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ Θ' : BlowupSpace D' m → BlowupSpace D' m [⋀^Fin q]→L[ℝ] ℝ, ContDiff ℝ ∞ Θ' ∧
      ∀ y : Fin m → N, Injective y → ∀ w : Fin q → PowerVector n m,
        blowupPullback ε Θ y w = blowupPullback ε' Θ' y w := by
  refine exists_blowupPullback_of_local fun z₀ hz₀ => ?_
  obtain ⟨O, B, hO, hz, hB, hBε⟩ := exists_blowupTransition h₁ h₂ h₃ h₁' h₂' h₃' hz₀
  refine ⟨O, hO.mem_nhds hz, fun z => (Θ (B z)).compContinuousLinearMap (fderiv ℝ B z),
    Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hΘ.comp_contDiffOn hB).prodMk (hB.fderiv_of_isOpen hO (by simp))), fun y hy hyO w => ?_⟩
  have h := comp_blowupTangent_eq h₁' h₂' h₁ h₂ hy (F := B) (F' := id)
    (((hB.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp)).hasFDerivAt)
    (hasFDerivAt_id _) (hO.mem_nhds hyO) hBε
  change Θ (blowupMap (ε ∘ y)) (fun a => blowupTangent ε y (w a)) =
    Θ (B (blowupMap (ε' ∘ y))) fun a =>
      ((fderiv ℝ B (blowupMap (ε' ∘ y))).comp (blowupTangent ε' y)) (w a)
  rw [h, hBε y hy hyO]
  rfl

end QuantisationTheory.BVBFV

end
