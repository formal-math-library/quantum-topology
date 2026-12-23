/-
The leaves of a collar of the seam, squashed at a small width, restrict to representatives of the
cohomology classes of the two pieces, whatever the representatives of the given gauge fixings are.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SquashedFamilies
import Canon.Lemmas.StatementNotions.BVBFV.PulledRepresentatives
import Canon.Lemmas.StatementNotions.BVBFV.SquashLift
import Canon.Lemmas.StatementNotions.BVBFV.TransportedBases

/-!
# Squashed representatives

Forms on the glued manifold which are joined from the representatives of two pieces are smooth away
from the seam alone. Pulled back along the squashing of a collar of the seam they are smooth, and
on each piece they become the pullback of the old representatives along a smooth map which fixes
the boundary. If some pair of gauge fixings has representatives which near the seam are zero or
pulled back from it, these pullbacks are again representatives of the same classes.

## Main results

* `StatementNotions.BVBFV.exists_isRestrictingFamilies_squashed`: for every small width there are
  gauge fixings of the pieces whose representatives are the restrictions of the squashed forms.
-/

open Set Filter Function
open Manifold Manifold.BoundaryKernel Manifold.LocalCohomology
open QuantisationTheory.BVBFV QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Fold

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The folding map is injective on the first piece. -/
theorem injective_fold_inl : Injective (G.fold ∘ Sum.inl) := fun x y h => by
  by_cases hx : x ∈ range (seamPointFst G) <;> by_cases hy : y ∈ range (seamPointFst G)
  · obtain ⟨s, rfl⟩ := hx
    obtain ⟨s', rfl⟩ := hy
    exact congrArg _ (G.isCutAlong.2.1.2.1.injective
      ((fold_seamPointFst G s).symm.trans (h.trans (fold_seamPointFst G s'))))
  · obtain ⟨s, rfl⟩ := hx
    exact (inl_notMem_preimage_seam G hy ⟨s, (fold_seamPointFst G s).symm.trans h⟩).elim
  · obtain ⟨s, rfl⟩ := hy
    exact (inl_notMem_preimage_seam G hx ⟨s, (fold_seamPointFst G s).symm.trans h.symm⟩).elim
  · exact Sum.inl_injective (injOn_fold_offSeam G (inl_notMem_preimage_seam G hx)
      (inl_notMem_preimage_seam G hy) h)

/-- The folding map is injective on the second piece. -/
theorem injective_fold_inr : Injective (G.fold ∘ Sum.inr) := fun x y h => by
  by_cases hx : x ∈ range (seamPointSnd G) <;> by_cases hy : y ∈ range (seamPointSnd G)
  · obtain ⟨s, rfl⟩ := hx
    obtain ⟨s', rfl⟩ := hy
    exact congrArg _ (G.isCutAlong.2.1.2.1.injective
      ((fold_seamPointSnd G s).symm.trans (h.trans (fold_seamPointSnd G s'))))
  · obtain ⟨s, rfl⟩ := hx
    exact (inr_notMem_preimage_seam G hy ⟨s, (fold_seamPointSnd G s).symm.trans h⟩).elim
  · obtain ⟨s, rfl⟩ := hy
    exact (inr_notMem_preimage_seam G hx ⟨s, (fold_seamPointSnd G s).symm.trans h.symm⟩).elim
  · exact Sum.inr_injective (injOn_fold_offSeam G (inr_notMem_preimage_seam G hx)
      (inr_notMem_preimage_seam G hy) h)

/-- A boundary point of the first piece off the seam is one of the glued manifold. -/
theorem isBoundaryPoint_fold_inl {z : P₁.N} (hz : P₁.incl z ∉ range (seamPointFst G)) :
    (𝓡∂ (n + 1)).IsBoundaryPoint ((G.fold ∘ Sum.inl) (P₁.incl z)) := by
  rcases G.isCutAlong.2.2.2.2.2.2.2.subset
    (ModelWithCorners.boundaryPoint_inl _ (isBoundaryPoint_incl P₁ z)) with h | ⟨s, hs⟩ | ⟨s, hs⟩
  · exact h
  · exact (hz ⟨s, Sum.inl_injective hs⟩).elim
  · exact (Sum.inr_ne_inl hs).elim

/-- A boundary point of the second piece off the seam is one of the glued manifold. -/
theorem isBoundaryPoint_fold_inr {z : P₂.N} (hz : P₂.incl z ∉ range (seamPointSnd G)) :
    (𝓡∂ (n + 1)).IsBoundaryPoint ((G.fold ∘ Sum.inr) (P₂.incl z)) := by
  rcases G.isCutAlong.2.2.2.2.2.2.2.subset
    (ModelWithCorners.boundaryPoint_inr _ (isBoundaryPoint_incl P₂ z)) with h | ⟨s, hs⟩ | ⟨s, hs⟩
  · exact h
  · exact (Sum.inl_ne_inr hs).elim
  · exact (hz ⟨s, Sum.inr_injective hs⟩).elim

end Fold

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold (n + 1)} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}

variable {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm (n + 1)}
  {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {t : P.M → ℝ} {δ : ℝ}

/-- **The squashed leaves restrict to representatives of the pieces**, for small widths, if one
pair of gauge fixings has representatives which near the seam are zero or pulled back from it. -/
theorem exists_isRestrictingFamilies_squashed (hC : IsSeamCollar (k := n + 1) G.seam V B p t δ)
    {k₁ : GaugeFixing P₁} {k₂ : GaugeFixing P₂}
    (hrep : HasSeamRepresentatives G (transportedBases c₁ k₁) (transportedBases c₂ k₂) p)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) (hval : IsSeamValued G c₁ c₂ p chi chiDual)
    (hA : ∀ R, IsLeafRegular G.seam V p t δ (chi R) fun y =>
      ∑ K, if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
        chiDifferential G c₁ c₂ R K • castForm h (chi K) y else 0)
    (hB : ∀ R, IsLeafRegular G.seam V p t δ (chiDual R) fun y =>
      ∑ K, if h : n + 2 - joinedDegree c₁ c₂ K = n + 2 - joinedDegree c₁ c₂ R + 1 then
        chiDualDifferential G c₁ c₂ R K • castForm h (chiDual K) y else 0) :
    ∃ η > 0, η ≤ δ / 8 ∧ ∀ ε ∈ Ioo 0 η, ∃ (g₁' : GaugeFixing P₁) (g₂' : GaugeFixing P₂)
      (χ : ∀ R, relativeForms (𝓡∂ (n + 2)) P.M (𝓡 (n + 1)) P.incl P.aPart (joinedDegree c₁ c₂ R))
      (ψ : ∀ R, relativeForms (𝓡∂ (n + 2)) P.M (𝓡 (n + 1)) P.incl P.bPart
        (n + 2 - joinedDegree c₁ c₂ R)),
      IsRestrictingFamilies G (transportedBases c₁ g₁') (transportedBases c₂ g₂') χ ψ ∧
      (∀ R, (χ R).1 = pullback (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) (seamSquash V B p t ε) (chi R)) ∧
      ∀ R, (ψ R).1 = pullback (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) (seamSquash V B p t ε) (chiDual R) := by
  have hd₁ : ∀ x, Bijective (mfderiv (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) (G.fold ∘ Sum.inl) x) :=
    fun x => bijective_foldTangentFst G x
  have hd₂ : ∀ x, Bijective (mfderiv (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) (G.fold ∘ Sum.inr) x) :=
    fun x => bijective_foldTangentSnd G x
  have ho₁ : IsOpen ((G.fold ∘ Sum.inl) '' (range (seamPointFst G))ᶜ) :=
    isOpen_image_of_isLocalDiffeomorphAt (isClosed_range_seamPointFst G).isOpen_compl
      fun x hx => isLocalDiffeomorphAt_fold_inl G hx
  have ho₂ : IsOpen ((G.fold ∘ Sum.inr) '' (range (seamPointSnd G))ᶜ) :=
    isOpen_image_of_isLocalDiffeomorphAt (isClosed_range_seamPointSnd G).isOpen_compl
      fun x hx => isLocalDiffeomorphAt_fold_inr G hx
  -- the representatives which the squashings fix
  obtain ⟨chi₀, chiDual₀, eta₀, hJ₀, hval₀⟩ :=
    exists_isSeamValued G (transportedBases c₁ k₁) (transportedBases c₂ k₂) p
  have hfst := fun {q : ℕ} {K : (y : P.M) → TangentSpace (𝓡∂ (n + 2)) y [⋀^Fin q]→L[ℝ] ℝ}
      {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ}
      {β : (s : G.S) → TangentSpace (𝓡 (n + 1)) s [⋀^Fin q]→L[ℝ] ℝ} =>
    hC.exists_pullback_seamSquash_eq (j := seamPointFst G) (K := K) (θ := θ) (β := β)
      G.contMDiff_fold_inl (fun x => (hd₁ x).2) (fold_seamPointFst G)
      (fun x hx => inl_notMem_preimage_seam G hx) ho₁
  have hsnd := fun {q : ℕ} {K : (y : P.M) → TangentSpace (𝓡∂ (n + 2)) y [⋀^Fin q]→L[ℝ] ℝ}
      {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ}
      {β : (s : G.S) → TangentSpace (𝓡 (n + 1)) s [⋀^Fin q]→L[ℝ] ℝ} =>
    hC.exists_pullback_seamSquash_eq (j := seamPointSnd G) (K := K) (θ := θ) (β := β)
      G.contMDiff_fold_inr (fun x => (hd₂ x).2) (fold_seamPointSnd G)
      (fun x hx => inr_notMem_preimage_seam G hx) ho₂
  choose e1 he1 hr1 using fun k => hfst (fun x hx => hJ₀.pullback_chi_fst (.inl k) hx)
    (hrep.chi_fst k) (hval₀.chi_seam (.inl k))
  choose e2 he2 hr2 using fun k => hsnd (fun x hx => hJ₀.pullback_chi_snd (.inr k) hx)
    (fun s => (hrep.chi_snd k s).mono fun y hy => hy.trans (zero_eq_pullback_seam _ y))
    (hval₀.chi_seam (.inr k))
  choose e3 he3 hr3 using fun k => hfst (fun x hx => hJ₀.pullback_chiDual_fst (.inl k) hx)
    (fun s => (hrep.chiDual_fst k s).mono fun y hy => hy.trans (zero_eq_pullback_seam _ y))
    (hval₀.chiDual_seam (.inl k))
  choose e4 he4 hr4 using fun k => hsnd (fun x hx => hJ₀.pullback_chiDual_snd (.inr k) hx)
    (hrep.chiDual_snd k) (hval₀.chiDual_seam (.inr k))
  have hev : ∀ᶠ e in 𝓝 (0 : ℝ), e < δ / 8 ∧ (∀ k, e < e1 k ∧ e < e3 k) ∧
      ∀ k, e < e2 k ∧ e < e4 k :=
    (eventually_lt_nhds (by linarith [hC.pos])).and <|
      (eventually_all.2 fun k => (eventually_lt_nhds (he1 k)).and (eventually_lt_nhds (he3 k))).and
      (eventually_all.2 fun k => (eventually_lt_nhds (he2 k)).and (eventually_lt_nhds (he4 k)))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min η (δ / 8), lt_min hη (by linarith [hC.pos]), min_le_right _ _, fun ε hε => ?_⟩
  obtain ⟨hεδ, h1, h2⟩ := hball (y := ε) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
    linarith [hε.2, min_le_left η (δ / 8)])
  have hε8 : ε ∈ Ioo 0 (δ / 8) := ⟨hε.1, hεδ⟩
  -- the lifts of the squashing
  obtain ⟨σ₁, hσ₁, hfσ₁⟩ := exists_squashLift hC G.contMDiff_fold_inl (injective_fold_inl G)
    (fun x => (hd₁ x).1) (fold_seamPointFst G) ho₁ hε8
  obtain ⟨σ₂, hσ₂, hfσ₂⟩ := exists_squashLift hC G.contMDiff_fold_inr (injective_fold_inr G)
    (fun x => (hd₂ x).1) (fold_seamPointSnd G) ho₂ hε8
  have hfix₁ : ∀ z, σ₁ (P₁.incl z) = P₁.incl z := fun z => by
    refine squashLift_eq_self hC (injective_fold_inl G) hfσ₁ ?_
    by_cases hz : P₁.incl z ∈ range (seamPointFst G)
    · obtain ⟨s, hs⟩ := hz
      exact Or.inl ⟨s, by rw [← hs]; exact (fold_seamPointFst G s).symm⟩
    · exact Or.inr fun hV => ((𝓡∂ (n + 2)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hC.isInteriorPoint _ hV) (isBoundaryPoint_fold_inl G hz)
  have hfix₂ : ∀ z, σ₂ (P₂.incl z) = P₂.incl z := fun z => by
    refine squashLift_eq_self hC (injective_fold_inr G) hfσ₂ ?_
    by_cases hz : P₂.incl z ∈ range (seamPointSnd G)
    · obtain ⟨s, hs⟩ := hz
      exact Or.inl ⟨s, by rw [← hs]; exact (fold_seamPointSnd G s).symm⟩
    · exact Or.inr fun hV => ((𝓡∂ (n + 2)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hC.isInteriorPoint _ hV) (isBoundaryPoint_fold_inr G hz)
  have hL₁ := fun {q : ℕ} {K : (y : P.M) → TangentSpace (𝓡∂ (n + 2)) y [⋀^Fin q]→L[ℝ] ℝ}
      {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ} hK hs =>
    pullback_seamSquash_eq_pullback_squashLift (K := K) (θ := θ) hC G.contMDiff_fold_inl
      (fun x => (hd₁ x).1) (contMDiff_seamPointFst G) (fold_seamPointFst G) hε8 hK hs hσ₁ hfσ₁
  have hL₂ := fun {q : ℕ} {K : (y : P.M) → TangentSpace (𝓡∂ (n + 2)) y [⋀^Fin q]→L[ℝ] ℝ}
      {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ} hK hs =>
    pullback_seamSquash_eq_pullback_squashLift (K := K) (θ := θ) hC G.contMDiff_fold_inr
      (fun x => (hd₂ x).1) (contMDiff_seamPointSnd G) (fold_seamPointSnd G) hε8 hK hs hσ₂ hfσ₂
  have hz₁ : ∀ (g : GaugeFixing P₁) k, (fun _ => 0) = pullback (𝓡 (n + 1)) (𝓡∂ (n + 2))
      (seamPointFst G) ((transportedBases c₁ g).gaugeData.chiDual k) := fun g k =>
    (pullback_seamPointFst_eq_zero G (g.repB _ (c₁.basisB k.1 k.2)).1.2.2).symm
  have hz₂ : ∀ (g : GaugeFixing P₂) k, (fun _ => 0) = pullback (𝓡 (n + 1)) (𝓡∂ (n + 2))
      (seamPointSnd G) ((transportedBases c₂ g).gaugeData.chi k) := fun g k =>
    (pullback_seamPointSnd_eq_zero G (g.repA _ (c₂.basisA k.1 k.2)).1.2.2).symm
  have h0₁ : ∀ q, (fun _ => 0) = pullback (𝓡 (n + 1)) (𝓡∂ (n + 2)) (seamPointFst G)
      (0 : (x : P₁.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ) := fun q => (pullback_zero _).symm
  have h0₂ : ∀ q, (fun _ => 0) = pullback (𝓡 (n + 1)) (𝓡∂ (n + 2)) (seamPointSnd G)
      (0 : (x : P₂.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin q]→L[ℝ] ℝ) := fun q => (pullback_zero _).symm
  have hp : ∀ {q : ℕ} {s : G.S} {a : TangentSpace (𝓡∂ (n + 2)) (G.seam s) [⋀^Fin q]→L[ℝ] ℝ}
      {β β' : (s : G.S) → TangentSpace (𝓡 (n + 1)) s [⋀^Fin q]→L[ℝ] ℝ}, β = β' →
      a = pullback (𝓡∂ (n + 2)) (𝓡 (n + 1)) p β (G.seam s) →
      a = pullback (𝓡∂ (n + 2)) (𝓡 (n + 1)) p β' (G.seam s) := fun h ha => h ▸ ha
  -- the gauge fixings of the pieces
  obtain ⟨g₁', hA₁, hB₁⟩ := exists_gaugeFixing_pullback (g₀ := k₁) c₁ hσ₁ hfix₁
    (fun r => (hL₁ (fun x hx => hJ₀.pullback_chi_fst (.inl r) hx)
      (hval₀.chi_seam (.inl r))).symm.trans (hr1 r ε ⟨hε.1, (h1 r).1⟩))
    (fun r => (hL₁ (fun x hx => hJ₀.pullback_chiDual_fst (.inl r) hx)
      (fun s => hp (hz₁ k₁ r) (hval₀.chiDual_seam (.inl r) s))).symm.trans
        (hr3 r ε ⟨hε.1, (h1 r).2⟩))
  obtain ⟨g₂', hA₂, hB₂⟩ := exists_gaugeFixing_pullback (g₀ := k₂) c₂ hσ₂ hfix₂
    (fun r => (hL₂ (fun x hx => hJ₀.pullback_chi_snd (.inr r) hx)
      (fun s => hp (hz₂ k₂ r) (hval₀.chi_seam (.inr r) s))).symm.trans (hr2 r ε ⟨hε.1, (h2 r).1⟩))
    (fun r => (hL₂ (fun x hx => hJ₀.pullback_chiDual_snd (.inr r) hx)
      (hval₀.chiDual_seam (.inr r))).symm.trans (hr4 r ε ⟨hε.1, (h2 r).2⟩))
  have hlA := fun R => squash_joined_leaf hC hA hε8 hε8 R
  have hlB := fun R => squash_joined_leaf hC hB hε8 hε8 R
  refine ⟨g₁', g₂', fun R => ⟨_, (hlA R).1, fun z hz =>
      (pullback_incl_seamSquash hC hε8 (chi R) z).trans (hJ.pullback_incl_chi_eq_zero R hz)⟩,
    fun R => ⟨_, (hlB R).1, fun z hz =>
      (pullback_incl_seamSquash hC hε8 (chiDual R) z).trans
        (hJ.pullback_incl_chiDual_eq_zero R hz)⟩,
    ⟨fun r => (hL₁ (fun x hx => hJ.pullback_chi_fst (.inl r) hx)
        (hval.chi_seam (.inl r))).trans (hA₁ r).symm,
      fun r => (hL₁ (θ := 0) (fun x hx => hJ.pullback_chi_fst (.inr r) hx)
        (fun s => hp (h0₁ _) (hval.chi_seam (.inr r) s))).trans (pullback_zero _),
      fun r => (hL₂ (fun x hx => hJ.pullback_chi_snd (.inr r) hx)
        (fun s => hp (hz₂ g₂ r) (hval.chi_seam (.inr r) s))).trans (hA₂ r).symm,
      fun r => (hL₁ (fun x hx => hJ.pullback_chiDual_fst (.inl r) hx)
        (fun s => hp (hz₁ g₁ r) (hval.chiDual_seam (.inl r) s))).trans (hB₁ r).symm,
      fun r => (hL₂ (θ := 0) (fun x hx => hJ.pullback_chiDual_snd (.inl r) hx)
        (fun s => hp (h0₂ _) (hval.chiDual_seam (.inl r) s))).trans (pullback_zero _),
      fun r => (hL₂ (fun x hx => hJ.pullback_chiDual_snd (.inr r) hx)
        (hval.chiDual_seam (.inr r))).trans (hB₂ r).symm, ?_, ?_⟩,
    fun R => rfl, fun R => rfl⟩
  · rw [chiDifferential_transportedBases]
    exact fun R => (hlA R).2.1
  · rw [chiDualDifferential_transportedBases]
    exact fun R => (hlB R).2.1

end StatementNotions.BVBFV

end
