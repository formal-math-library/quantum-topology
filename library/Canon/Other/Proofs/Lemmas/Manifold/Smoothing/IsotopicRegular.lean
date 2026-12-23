import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicGluing

/-!
# Smoothing a homeomorphism of three-manifolds by an isotopy

The homeomorphisms that straighten a map in a ball of a parametrisation are, by the Alexander
trick, isotopic to the identity inside the ball. So a homeomorphism of smooth three-manifolds is
made regular on a compact set by an isotopy that keeps in place what lies outside a given
neighbourhood and in a given closed set of regular points, and a homeomorphism of a compact side
that fixes the edge is isotopic relative to the edge to one that is the identity near the edge and
smooth inside.

## Main results

* `Canon.isIsotopicToIdRel_compl_ball`: the Alexander trick in space.
* `Canon.IsIsotopicToIdRel.exists_extend`: isotopies of an open piece extended by the identity.
* `Canon.Smoothing.exists_isIsotopicToIdRel_regular`
* `Canon.Chartwise.IsCompactSide.exists_isIsotopicToIdRel_smooth`
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- The Alexander trick in space: a homeomorphism that is the identity outside the unit ball is
isotopic to the identity relative to that outside. -/
theorem isIsotopicToIdRel_compl_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (τ : E ≃ₜ E) (hτ : ∀ y, 1 ≤ ‖y‖ → τ y = y) :
    IsIsotopicToIdRel (ball (0 : E) 1)ᶜ τ := by
  classical
  have hout : ∀ y : E, ¬ ‖y‖ ≤ 1 → τ y = y := fun y hy => hτ y (not_le.1 hy).le
  have hiff : ∀ y : E, y ∈ closedBall (0 : E) 1 ↔ τ y ∈ closedBall (0 : E) 1 := fun y => by
    simp only [mem_closedBall_zero_iff]
    refine ⟨fun hy => by_contra fun h => ?_, fun h => by_contra fun hy => hy (hout y hy ▸ h)⟩
    exact h ((τ.injective (hout _ h)).symm ▸ hy)
  let g : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 := τ.subtype hiff
  obtain ⟨G, hG, hG0, hG1, hGs⟩ :=
    isIsotopicToIdRel_closedBall g fun x hx => Subtype.ext (hτ x hx.ge)
  have hGsymm : ∀ p, (G.symm p).1 = p.1 := fun p => by
    rw [← hG (G.symm p), G.apply_symm_apply]
  have hGs' : ∀ s (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 → G.symm (s, x) = (s, x) :=
    fun s x hx => G.symm_apply_eq.2 (hGs s x hx).symm
  let Φ : (I × closedBall (0 : E) 1 ≃ₜ I × closedBall (0 : E) 1) → I × E → I × E := fun K p =>
    (p.1, if h : ‖p.2‖ ≤ 1 then ((K (p.1, ⟨p.2, mem_closedBall_zero_iff.2 h⟩)).2 : E) else p.2)
  have hin : ∀ K s (x : closedBall (0 : E) 1), Φ K (s, x) = (s, ((K (s, x)).2 : E)) :=
    fun K s x => Prod.ext rfl (dif_pos (mem_closedBall_zero_iff.1 x.2))
  have hout' : ∀ K s x, (∀ s (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 → K (s, x) = (s, x)) →
      1 ≤ ‖x‖ → Φ K (s, x) = (s, x) := fun K s x hK hx => by
    rcases hx.lt_or_eq with h | h
    · exact Prod.ext rfl (dif_neg h.not_ge)
    · exact (hin K s ⟨x, mem_closedBall_zero_iff.2 h.ge⟩).trans (by rw [hK _ _ h.symm])
  have hinv : ∀ K, (∀ p, (K p).1 = p.1) → Function.LeftInverse (Φ K.symm) (Φ K) := fun K hK p => by
    obtain ⟨s, x⟩ := p
    by_cases h : ‖x‖ ≤ 1
    · rw [hin K s ⟨x, mem_closedBall_zero_iff.2 h⟩, hin,
        show (s, (K (s, ⟨x, mem_closedBall_zero_iff.2 h⟩)).2) =
          K (s, ⟨x, mem_closedBall_zero_iff.2 h⟩) from Prod.ext (hK (s, ⟨x, _⟩)).symm rfl,
        K.symm_apply_apply]
    · simp [Φ, h]
  have hcont : ∀ K, (∀ s (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 → K (s, x) = (s, x)) →
      Continuous (Φ K) := fun K hK => by
    rw [← continuousOn_univ, show (univ : Set (I × E)) =
      univ ×ˢ closedBall 0 1 ∪ univ ×ˢ {x | 1 ≤ ‖x‖} from (eq_univ_of_forall fun p =>
        (le_total ‖p.2‖ 1).imp (fun h => ⟨trivial, mem_closedBall_zero_iff.2 h⟩)
          fun h => ⟨trivial, h⟩).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr fun p hp =>
      hout' K p.1 p.2 hK hp.2) (isClosed_univ.prod isClosed_closedBall)
      (isClosed_univ.prod (isClosed_le continuous_const continuous_norm))
    rw [continuousOn_iff_continuous_domRestrict]
    let q : (univ ×ˢ closedBall (0 : E) 1 : Set (I × E)) → I × closedBall (0 : E) 1 :=
      fun p => (p.1.1, ⟨p.1.2, p.2.2⟩)
    have hq : Continuous q := by fun_prop
    exact ((continuous_fst.comp hq).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp (K.continuous.comp hq)))).congr
      fun p => (hin K p.1.1 ⟨p.1.2, p.2.2⟩).symm
  let F : I × E ≃ₜ I × E :=
    { toFun := Φ G
      invFun := Φ G.symm
      left_inv := hinv G hG
      right_inv := hinv G.symm hGsymm
      continuous_toFun := hcont G hGs
      continuous_invFun := hcont G.symm hGs' }
  refine ⟨F, fun p => rfl, fun x => ?_, fun x => ?_,
    fun s x hx => hout' G s x hGs (not_lt.1 fun h => hx (mem_ball_zero_iff.2 h))⟩
  · by_cases h : ‖x‖ ≤ 1
    · exact (hin G 0 ⟨x, mem_closedBall_zero_iff.2 h⟩).trans (by rw [hG0])
    · exact Prod.ext rfl (dif_neg h)
  · by_cases h : ‖x‖ ≤ 1
    · exact (hin G 1 ⟨x, mem_closedBall_zero_iff.2 h⟩).trans (by rw [hG1]; rfl)
    · exact Prod.ext rfl ((dif_neg h).trans (hout x h).symm)

/-- An isotopy of an open piece of a space that keeps in place all but a compact part of it
extends by the identity. -/
theorem IsIsotopicToIdRel.exists_extend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {A D : Set X} {f : X ≃ₜ X} (hf : IsIsotopicToIdRel A f) {j : X → Y}
    (hj : IsOpenEmbedding j) (hD : IsCompact D) (hDA : Dᶜ ⊆ A) :
    ∃ T : Y ≃ₜ Y, IsIsotopicToIdRel ((j '' D)ᶜ ∪ j '' A) T ∧ (∀ x, T (j x) = j (f x)) ∧
      ∀ y ∉ j '' D, T y = y := by
  obtain ⟨F, hF, hF0, hF1, hFA⟩ := hf
  obtain ⟨G, hGj, hGout⟩ := exists_homeomorph_extend (IsOpenEmbedding.id.prodMap hj) F
    (isCompact_univ.prod hD) fun p hp => hFA p.1 p.2 (hDA fun h => hp ⟨trivial, h⟩)
  obtain ⟨T, hTj, hTout⟩ := exists_homeomorph_extend hj f hD fun x hx =>
    congrArg Prod.snd ((hF1 x).symm.trans (hFA 1 x (hDA hx)))
  have hout : ∀ s y, y ∉ j '' D → G (s, y) = (s, y) := fun s y hy => hGout _ (by
    rintro ⟨⟨s', x⟩, ⟨-, hx⟩, h⟩
    exact hy ⟨x, hx, congrArg Prod.snd h⟩)
  have hin : ∀ s x, G (s, j x) = (s, j (F (s, x)).2) := fun s x =>
    (hGj (s, x)).trans (Prod.ext (hF _) rfl)
  refine ⟨T, ⟨G, fun p => ?_, fun y => ?_, fun y => ?_, fun s y hy => ?_⟩, hTj, hTout⟩
  · by_cases hp : p.2 ∈ j '' D
    · obtain ⟨x, -, hx⟩ := hp
      rw [show p = (p.1, j x) from Prod.ext rfl hx.symm, hin]
    · exact congrArg Prod.fst (hout p.1 p.2 hp)
  · by_cases hy : y ∈ j '' D
    · obtain ⟨x, -, rfl⟩ := hy
      rw [hin, hF0]
    · exact hout 0 y hy
  · by_cases hy : y ∈ j '' D
    · obtain ⟨x, -, rfl⟩ := hy
      rw [hin, hF1, hTj]
    · rw [hout 1 y hy, hTout y hy]
  · rcases hy with hy | ⟨x, hx, rfl⟩
    · exact hout s y hy
    · rw [hin, hFA s x hx]

namespace Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- A homeomorphism of smooth three-manifolds becomes regular on a compact set after composition
with a homeomorphism isotopic to the identity relative to the complement of a given neighbourhood
of the compact set and a closed set of regular points, which stay regular. -/
theorem exists_isIsotopicToIdRel_regular (f : M ≃ₜ N) {C K U : Set M} (hC : IsCompact C)
    (hK : IsClosed K) (hKr : K ⊆ regularSet f) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ φ : M ≃ₜ M, IsIsotopicToIdRel (Uᶜ ∪ K) φ ∧
      (∃ S, IsCompact S ∧ S ⊆ U \ K ∧ EqOn φ id Sᶜ) ∧ C ∪ K ⊆ regularSet (φ.trans f) := by
  classical
  have := ChartedSpace.locallyCompactSpace E3 M
  obtain ⟨L, hL, hCKL, hLr⟩ := exists_compact_between (hC.inter_right hK)
    (isOpen_regularSet f) fun x hx => hKr hx.2
  have hball : ∀ x : ↥(U \ K), ∃ ι : E3 → M, IsOpenEmbedding ι ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι ∧ ι 0 = x ∧ ι '' closedBall 0 1 ⊆ U \ K := fun x => by
    obtain ⟨ι, hι, hιd, hι0⟩ := exists_isOpenEmbedding_apply_zero (x : M)
    obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1
      (((hU.sdiff hK).preimage hι.continuous).mem_nhds (show ι 0 ∈ U \ K from hι0 ▸ x.2))
    let L := (ContinuousLinearEquiv.smulLeft (M₁ := E3) (R₁ := ℝ)
      (Units.mk0 δ hδ.ne')).toDiffeomorph
    have hL : ∀ y, L y = δ • y := fun y => rfl
    refine ⟨ι ∘ L, hι.comp L.toHomeomorph.isOpenEmbedding,
      fun y => (L.isLocalDiffeomorph y).comp (K := 𝓡 3) (P := M) (hιd _),
      by rw [Function.comp_apply, hL, smul_zero, hι0], ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine hδU (mem_closedBall_zero_iff.2 ?_)
    rw [hL, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right hδ.le (mem_closedBall_zero_iff.1 hy)
  choose ι hι hιd hι0 hιU using hball
  obtain ⟨t, ht⟩ := (hC.diff isOpen_interior).elim_finite_subcover
    (fun x => ι x '' ball 0 (1 / 2)) (fun x => (hι x).isOpenMap _ isOpen_ball) fun p hp =>
      mem_iUnion.2 ⟨⟨p, hCU hp.1, fun h => hp.2 (hCKL ⟨hp.1, h⟩)⟩, 0,
        mem_ball_self (by norm_num), hι0 _⟩
  have hKr' : ∀ (T : M ≃ₜ M) S, IsCompact S → S ⊆ U \ K → EqOn T id Sᶜ →
      K ⊆ regularSet (T.trans f) := fun T S hS hSU hT p hp =>
    mem_regularSet_of_eqOn hS.isClosed (fun z hz => congrArg f (hT hz)) (hKr hp)
      fun h => (hSU h).2 hp
  have key : ∀ t : Finset ↥(U \ K), ∃ T : M ≃ₜ M, IsIsotopicToIdRel (Uᶜ ∪ K) T ∧
      (∃ S, IsCompact S ∧ S ⊆ U \ K ∧ EqOn T id Sᶜ) ∧
      L ∪ ⋃ x ∈ t, ι x '' closedBall 0 (1 / 2) ⊆ regularSet (T.trans f) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨.refl M, isIsotopicToIdRel_refl _,
        ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩, union_subset hLr (by simp)⟩
    | @insert a t _ ih =>
      obtain ⟨T, hT, ⟨S, hS, hSU, hTS⟩, hreg⟩ := ih
      obtain ⟨T', τ, hτ, hT'ι, hT'out, -, hreg'⟩ := exists_regular_union (hι a) (hιd a)
        (T.trans f) (hL.isClosed.union (t.finite_toSet.isClosed_biUnion fun x _ =>
          ((isCompact_closedBall _ _).image (hι x).continuous).isClosed)) hreg
        (show (1 / 2 : ℝ) < 1 by norm_num)
      obtain ⟨T'', hT'', hT''ι, hT''out⟩ := (isIsotopicToIdRel_compl_ball τ hτ).exists_extend
        (hι a) (isCompact_closedBall 0 1) (compl_subset_compl.2 ball_subset_closedBall)
      have hiso : IsIsotopicToIdRel (Uᶜ ∪ K) T' := by
        obtain rfl : T' = T'' := Homeomorph.ext fun p => by
          by_cases hp : p ∈ ι a '' closedBall 0 1
          · obtain ⟨y, -, rfl⟩ := hp
            rw [hT'ι, hT''ι]
          · rw [hT'out p hp, hT''out p hp]
        refine hT''.mono fun p hp => .inl fun h => ?_
        exact hp.elim (fun h' => h' (hιU a h).1) (hιU a h).2
      refine ⟨T'.trans T, hiso.trans hT, ⟨S ∪ ι a '' closedBall 0 1,
        hS.union ((isCompact_closedBall _ _).image (hι a).continuous), union_subset hSU (hιU a),
        fun p hp => (congrArg T (hT'out p fun h => hp (.inr h))).trans
          (hTS fun h => hp (.inl h))⟩, ?_⟩
      rw [Finset.set_biUnion_insert, union_comm (ι a '' _), ← union_assoc]
      exact hreg'
  obtain ⟨φ, hφ, ⟨S, hS, hSU, hφS⟩, hreg⟩ := key t
  refine ⟨φ, hφ, ⟨S, hS, hSU, hφS⟩, union_subset (fun p hp => ?_) (hKr' φ S hS hSU hφS)⟩
  by_cases hpL : p ∈ interior L
  · exact hreg (.inl (interior_subset hpL))
  · obtain ⟨x, hx, y, hy, rfl⟩ := mem_iUnion₂.1 (ht ⟨hp, hpL⟩)
    exact hreg (.inr (mem_iUnion₂.2 ⟨x, hx, y, ball_subset_closedBall hy, rfl⟩))

end Smoothing

namespace Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- The edge of a compact side has a collar in the side. -/
theorem IsCompactSide.exists_edgeCollar (hh : IsCompactSide h) :
    ∃ c : {x : {x // 0 ≤ h x} | h x = 0} × Ico (0 : ℝ) 1 → {x // 0 ≤ h x},
      IsOpenEmbedding c ∧ ∀ x, c (x, ⟨0, left_mem_Ico.2 one_pos⟩) = x := by
  obtain ⟨ε, c, hε, hc, hct, hc0⟩ := hh.exists_slab
  let P : Set ({x | h x = 0} × Ioo (-1 : ℝ) 1) := c ⁻¹' {x | 0 ≤ h x}
  have hP : ∀ {q}, q ∈ P ↔ (0 : ℝ) ≤ q.2 := fun {q} => by
    show 0 ≤ h (c q) ↔ _
    rw [show h (c q) = ε * q.2 from hct q.1 q.2]
    exact ⟨fun hq => le_of_mul_le_mul_left (by rwa [mul_zero]) hε, fun hq => by positivity⟩
  let e : {x : {x // 0 ≤ h x} | h x = 0} × Ico (0 : ℝ) 1 ≃ₜ P :=
    { toFun := fun p => ⟨(⟨p.1.1.1, p.1.2⟩, ⟨p.2, by linarith [p.2.2.1], p.2.2.2⟩),
        hP.2 p.2.2.1⟩
      invFun := fun q => (⟨⟨q.1.1.1, le_of_eq q.1.1.2.symm⟩, q.1.1.2⟩,
        ⟨q.1.2, hP.1 q.2, q.1.2.2.2⟩)
      left_inv := fun p => rfl
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨({x | 0 ≤ h x}.restrictPreimage c) ∘ e,
    (hc.restrictPreimage _).comp e.isOpenEmbedding, fun x => Subtype.ext (hc0 _)⟩

/-- A homeomorphism of a compact side that fixes the edge is isotopic relative to the edge to one
that is the identity near the edge and a diffeomorphism of the open side. -/
theorem IsCompactSide.exists_isIsotopicToIdRel_smooth (hh : IsCompactSide h)
    (f : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}) (hf : ∀ x, h x.1 = 0 → f x = x) :
    ∃ φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel {x | h x.1 = 0} φ ∧
      ∃ ε > 0, (∀ x, h x.1 < ε → f (φ x) = x) ∧
        ∃ G : (⟨{x | 0 < h x}, hh.isOpen_pos⟩ : Opens N) ≃ₘ⟮𝓡 3, 𝓡 3⟯
            (⟨{x | 0 < h x}, hh.isOpen_pos⟩ : Opens N),
          ∀ x, (f (φ ⟨x.1, le_of_lt x.2⟩) : N) = G x := by
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  have hc : Continuous fun x : {x // 0 ≤ h x} => h x.1 :=
    hh.contMDiff.continuous.comp continuous_subtype_val
  obtain ⟨c, hc', hc0⟩ := hh.exists_edgeCollar
  obtain ⟨φ₀, hφ₀, U, hU, hAU, hfU⟩ :=
    exists_isIsotopicToIdRel_eqOn_nhds (isClosed_eq hc continuous_const) hc' hc0 hf
  -- a height below which the new map is the identity
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ x : {x // 0 ≤ h x}, h x.1 < ε → x ∈ U := by
    obtain he | hne := (Uᶜ).eq_empty_or_nonempty
    · exact ⟨1, one_pos, fun x _ => by simpa using (eq_empty_iff_forall_notMem.1 he) x⟩
    obtain ⟨m, hm, hle⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hne hc.continuousOn
    exact ⟨h m.1, lt_of_le_of_ne m.2 fun h0 => hm (hAU h0.symm),
      fun x hx => by_contra fun h' => (hle h').not_gt hx⟩
  let g := φ₀.trans f
  have hg0 : ∀ x, h x.1 = 0 → g x = x := fun x hx => hfU x (hAU hx)
  have hpos : ∀ x, 0 < h x.1 ↔ 0 < h (g x).1 := fun x => by
    refine ⟨fun hx => lt_of_le_of_ne (g x).2 fun h0 => hx.ne' ?_,
      fun hx => lt_of_le_of_ne x.2 fun h0 => hx.ne' ?_⟩
    · rw [← g.injective (hg0 (g x) h0.symm)]
      exact h0.symm
    · rw [hg0 x h0.symm]
      exact h0.symm
  let O : Opens N := ⟨{x | 0 < h x}, hh.isOpen_pos⟩
  let ι : O → {x // 0 ≤ h x} := fun x => ⟨x.1, le_of_lt x.2⟩
  have hι : IsOpenEmbedding ι := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
    rw [show range ι = {x | 0 < h x.1} from
      ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩]
    exact isOpen_lt continuous_const hc
  let gO : O ≃ₜ O :=
    { toFun := fun x => ⟨(g (ι x)).1, (hpos _).1 x.2⟩
      invFun := fun x => ⟨(g.symm (ι x)).1, (hpos _).2 (by rw [g.apply_symm_apply]; exact x.2)⟩
      left_inv := fun x => Subtype.ext (by
        have e := congrArg Subtype.val (g.symm_apply_apply (ι x))
        exact e)
      right_inv := fun x => Subtype.ext (by
        have e := congrArg Subtype.val (g.apply_symm_apply (ι x))
        exact e)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hco : Continuous fun x : O => h x.1 :=
    hh.contMDiff.continuous.comp continuous_subtype_val
  have hcpt : ∀ δ, 0 < δ → IsCompact {x : O | δ ≤ h x.1} := fun δ hδ => by
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    convert hh.isCompact.of_isClosed_subset
      (isClosed_le continuous_const hh.contMDiff.continuous)
      fun x (hx : δ ≤ h x) => hδ.le.trans hx using 1
    exact ext fun x =>
      ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, lt_of_lt_of_le hδ hx⟩, hx, rfl⟩⟩
  have hreg : {x : O | h x.1 ≤ ε / 2} ⊆ Smoothing.regularSet gO := fun x hx =>
    IsLocalDiffeomorphAt.congr_of_eventuallyEq
      ((Diffeomorph.refl (𝓡 3) O ∞).isLocalDiffeomorph x) (by
        filter_upwards [(isOpen_lt hco continuous_const).mem_nhds
          (show h x.1 < ε from lt_of_le_of_lt hx (half_lt_self hε))] with y hy
        have e := congrArg Subtype.val (hfU (ι y) (hεU (ι y) hy))
        exact Subtype.ext e)
  obtain ⟨ψ, hψ, -, hψr⟩ := Smoothing.exists_isIsotopicToIdRel_regular gO
    (hcpt (ε / 4) (by linarith)) (isClosed_le hco continuous_const) hreg isOpen_univ
    (subset_univ _)
  rw [compl_univ, empty_union] at hψ
  obtain ⟨T, hT, hTι, hTout⟩ := hψ.exists_extend hι (hcpt (ε / 2) (by linarith))
    fun x hx => show h x.1 ≤ ε / 2 from le_of_not_ge hx
  have hTe : ∀ x : {x // 0 ≤ h x}, h x.1 < ε / 2 → T x = x := fun x hx =>
    hTout x fun ⟨y, hy, e⟩ => hx.not_ge (e ▸ hy : ε / 2 ≤ h x.1)
  have hiso : IsIsotopicToIdRel {x : {x // 0 ≤ h x} | h x.1 = 0} T := hT.mono fun x hx =>
    .inl fun ⟨y, _, e⟩ => (e ▸ y.2 : 0 < h x.1).ne' hx
  have hall : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ψ.trans gO) := fun x =>
    hψr ((le_total (h x.1) (ε / 2)).elim .inr fun hx => .inl (by
      show ε / 4 ≤ h x.1
      linarith))
  refine ⟨T.trans φ₀, hiso.trans hφ₀, ε / 2, half_pos hε, fun x hx => ?_,
    hall.diffeomorphOfBijective (ψ.trans gO).bijective, fun x => ?_⟩
  · show f (φ₀ (T x)) = x
    rw [hTe x hx, hfU x (hεU x (hx.trans (half_lt_self hε)))]
  · show (g (T (ι x)) : N) = (g (ι (ψ x)) : N)
    rw [hTι]

end Chartwise

end Canon

end
