/-
The squashed leaves of a gluing as families that restrict to the representatives of the pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPoints
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedLeaves
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashSide

/-!
# The squashed leaves restrict to the representatives

Let the representatives of the pieces be near the seam zero or pulled back from the seam by the
retraction of its collar.  Squashed by a small width, the joined representatives are smooth forms
with the conditions on the parts of the glued manifold, which restrict to the representatives of
the pieces and have the differential of the seam.

## Main definitions

* `QuantisationTheory.BVBFV.HasSeamRepresentatives`: the representatives near the seam.

## Main results

* `QuantisationTheory.BVBFV.exists_isRestrictingFamilies_squashed`: the families.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open Manifold Manifold.BoundaryKernel _root_.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- **The representatives near the seam**: pulled back from the seam by `p` on the piece where the
seam is not their part of the boundary, and zero on the other. -/
structure HasSeamRepresentatives (p : P.M → G.S) : Prop where
  /-- An `A`-representative of the first piece. -/
  chi_fst : ∀ r s, ∀ᶠ y in 𝓝 (seamPointFst G s), c₁.gaugeData.chi r y =
    pullback (𝓡∂ (n + 1)) (𝓡 n) (p ∘ (G.fold ∘ Sum.inl))
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi r)) y
  /-- A `B`-representative of the first piece. -/
  chiDual_fst : ∀ r s, ∀ᶠ y in 𝓝 (seamPointFst G s), c₁.gaugeData.chiDual r y = 0
  /-- An `A`-representative of the second piece. -/
  chi_snd : ∀ r s, ∀ᶠ y in 𝓝 (seamPointSnd G s), c₂.gaugeData.chi r y = 0
  /-- A `B`-representative of the second piece. -/
  chiDual_snd : ∀ r s, ∀ᶠ y in 𝓝 (seamPointSnd G s), c₂.gaugeData.chiDual r y =
    pullback (𝓡∂ (n + 1)) (𝓡 n) (p ∘ (G.fold ∘ Sum.inr))
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual r)) y

variable {G c₁ c₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

omit c₁ c₂ in
/-- A pull-back of zero from the seam is zero. -/
theorem zero_eq_pullback_seam {Q : PolarisedManifold n} (g : Q.M → G.S) {k : ℕ} (y : Q.M) :
    (0 : TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin k]→L[ℝ] ℝ) =
      pullback (𝓡∂ (n + 1)) (𝓡 n) g (fun _ => 0) y :=
  ContinuousAlternatingMap.ext fun _ => by rw [pullback_apply]; rfl

omit c₁ c₂ in
/-- The outer boundary over the first piece is off the seam. -/
theorem incl_notMem_seamPointFst {z : P.N} {y : P₁.N} (h : G.outer z = Sum.inl y) :
    P₁.incl y ∉ range (seamPointFst G) := by
  rintro ⟨s, hs⟩
  rcases G.outer_spec.2.2.1.subset (mem_range_self z) with ⟨y', hy', e⟩ | ⟨y', -, e⟩
  · exact hy' ⟨s, (injective_incl P₁ hs).trans (Sum.inl_injective (e.trans h)).symm⟩
  · exact Sum.inr_ne_inl (e.trans h)

omit c₁ c₂ in
/-- The outer boundary over the second piece is off the seam. -/
theorem incl_notMem_seamPointSnd {z : P.N} {y : P₂.N} (h : G.outer z = Sum.inr y) :
    P₂.incl y ∉ range (seamPointSnd G) := by
  rintro ⟨s, hs⟩
  rcases G.outer_spec.2.2.1.subset (mem_range_self z) with ⟨y', -, e⟩ | ⟨y', hy', e⟩
  · exact Sum.inl_ne_inr (e.trans h)
  · exact hy' ⟨s, (injective_incl P₂ hs).trans (Sum.inr_injective (e.trans h)).symm⟩

omit c₁ c₂ in
/-- A form vanishes on the boundary where its pull-back to the first piece does. -/
theorem pullback_incl_eq_zero_of_inl {q : ℕ}
    {K : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ} {z : P.N} {y : P₁.N}
    (h : G.outer z = Sum.inl y)
    (h0 : ∀ u : Fin q → TangentSpace (𝓡 n) y,
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) K (P₁.incl y)
        (fun i => mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl y (u i)) = 0) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl K z = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply]
  have hz : P.incl z = G.fold (Sum.inl (P₁.incl y)) := by
    rw [G.outer_spec.2.2.2.1 z, h]
    rfl
  refine Eq.trans ?_ ((pullback_apply _ _ _ _).symm.trans
    (h0 fun i => mfderiv (𝓡 n) (𝓡 n) G.outer z (v i)))
  exact (congrArg (fun w => (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from K w) fun i =>
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (v i)) hz).trans (congrArg _ (funext fun i =>
      DFunLike.congr_fun (mfderiv_incl_of_outer_inl G h) (v i)))

omit c₁ c₂ in
/-- A form vanishes on the boundary where its pull-back to the second piece does. -/
theorem pullback_incl_eq_zero_of_inr {q : ℕ}
    {K : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ} {z : P.N} {y : P₂.N}
    (h : G.outer z = Sum.inr y)
    (h0 : ∀ u : Fin q → TangentSpace (𝓡 n) y,
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) K (P₂.incl y)
        (fun i => mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₂.incl y (u i)) = 0) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl K z = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply]
  have hz : P.incl z = G.fold (Sum.inr (P₂.incl y)) := by
    rw [G.outer_spec.2.2.2.1 z, h]
    rfl
  refine Eq.trans ?_ ((pullback_apply _ _ _ _).symm.trans
    (h0 fun i => mfderiv (𝓡 n) (𝓡 n) G.outer z (v i)))
  exact (congrArg (fun w => (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from K w) fun i =>
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (v i)) hz).trans (congrArg _ (funext fun i =>
      DFunLike.congr_fun (mfderiv_incl_of_outer_inr G h) (v i)))

omit c₁ c₂ in
/-- A product of forms with a vanishing one vanishes on linear maps of the vectors. -/
theorem seamFibre_apply_eq_zero {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : G.S → List (HomForm (PointVector n × SeamVector n))} {A : E →L[ℝ] PointVector n}
    (hcomp : seamFibre G.seamOrientation q (fun s => (F s).map
        (·.comp (A.prodMap (ContinuousLinearMap.id ℝ (SeamVector n))))) =
      (seamFibre G.seamOrientation q F).compContinuousLinearMap A)
    (h : ∀ s, ∃ a ∈ F s, ∀ w : Fin a.1 → E × SeamVector n,
      a.2 (fun i => A.prodMap (ContinuousLinearMap.id ℝ (SeamVector n)) (w i)) = 0)
    (u : Fin q → E) : seamFibre G.seamOrientation q F (A ∘ u) = 0 := by
  refine (congrArg (fun b : E [⋀^Fin q]→L[ℝ] ℝ => b u) hcomp).symm.trans ?_
  rw [seamFibre_eq_smul (F := fun s => (F s).map
    (·.comp (A.prodMap (ContinuousLinearMap.id ℝ (SeamVector n))))) 0 fun s N w => ?_, zero_smul]
  · rfl
  obtain ⟨a, ha, h0⟩ := h s
  rw [zero_mul]
  refine wedgeValue_eq_zero_of_mem (q := a.1) (List.mem_map.2 ⟨a, ha, ?_⟩) w
  exact congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun w => h0 w)

/-- The joined `A`-representatives vanish on the `A`-part. -/
theorem IsJoinedForms.pullback_incl_chi_eq_zero (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) {z : P.N} (hz : z ∈ P.aPart) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (chi R) z = 0 := by
  rw [G.outer_spec.2.2.2.2] at hz
  rcases hz with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
  · refine pullback_incl_eq_zero_of_inl he.symm fun u => ?_
    rw [hJ.pullback_chi_fst R (incl_notMem_seamPointFst he.symm)]
    rcases R with r | r
    · exact (pullback_apply P₁.incl (c₁.gaugeData.chi r) y u).symm.trans
        (DFunLike.congr_fun ((gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.2 y hy) u)
    · rfl
  · refine pullback_incl_eq_zero_of_inr he.symm fun u => ?_
    have hx := incl_notMem_seamPointSnd he.symm
    rw [hJ.pullback_chi_snd R hx]
    rcases R with r | r
    · refine mul_eq_zero_of_right _ (seamFibre_apply_eq_zero
        (A := (show SeamVector n →L[ℝ] PointVector n from
          mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₂.incl y))
        (seamFibre_crossLeafA_comp G c₁ c₂ r hx _) (fun s => ⟨_, List.mem_cons_self, fun w => ?_⟩)
        u)
      exact gf₂.isPropagator.2.1 y hy (seamPointSnd G s) (fun e => hx ⟨s, e.symm⟩)
        (fun i => (w i).1) fun i => seamTangentSnd G s (w i).2
    · exact (pullback_apply P₂.incl (c₂.gaugeData.chi r) y u).symm.trans
        (DFunLike.congr_fun ((gf₂.repA _ (c₂.basisA r.1 r.2)).1.2.2 y hy) u)

/-- The joined `B`-representatives vanish on the `B`-part. -/
theorem IsJoinedForms.pullback_incl_chiDual_eq_zero (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) {z : P.N} (hz : z ∈ P.bPart) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (chiDual R) z = 0 := by
  have hza : z ∉ P.aPart := hz
  rw [G.outer_spec.2.2.2.2] at hza
  rcases he : G.outer z with y | y
  · have hy : y ∈ P₁.bPart := fun hy => hza (Or.inl ⟨y, hy, he.symm⟩)
    refine pullback_incl_eq_zero_of_inl he fun u => ?_
    have hx := incl_notMem_seamPointFst he
    rw [hJ.pullback_chiDual_fst R hx]
    rcases R with r | r
    · exact (pullback_apply P₁.incl (c₁.gaugeData.chiDual r) y u).symm.trans
        (DFunLike.congr_fun ((gf₁.repB _ (c₁.basisB r.1 r.2)).1.2.2 y hy) u)
    · refine seamFibre_apply_eq_zero
        (A := (show SeamVector n →L[ℝ] PointVector n from
          mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl y))
        (seamFibre_crossLeafB_comp G c₁ c₂ r hx _)
        (fun s => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun w => ?_⟩) u
      exact gf₁.isPropagator.2.2.1 y hy (seamPointFst G s) (fun e => hx ⟨s, e⟩)
        (fun i => (w i).1) fun i => seamTangentFst G s (w i).2
  · have hy : y ∈ P₂.bPart := fun hy => hza (Or.inr ⟨y, hy, he.symm⟩)
    refine pullback_incl_eq_zero_of_inr he fun u => ?_
    rw [hJ.pullback_chiDual_snd R (incl_notMem_seamPointSnd he)]
    rcases R with r | r
    · rfl
    · exact (pullback_apply P₂.incl (c₂.gaugeData.chiDual r) y u).symm.trans
        (DFunLike.congr_fun ((gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.2 y hy) u)

variable {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {t : P.M → ℝ} {δ ε : ℝ}
  (hC : IsSeamCollar (k := n) G.seam V B p t δ)
include hC

omit c₁ c₂ in
/-- Squashing does not change a form on the boundary. -/
theorem pullback_incl_seamSquash (hε : ε ∈ Ioo 0 (δ / 8)) {q : ℕ}
    (K : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ) (z : P.N) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε) K) z =
      pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl K z := by
  obtain ⟨hm, hmV, -, hfix⟩ := hC.middle_properties
  refine pullback_congr_apply ?_
  have hnot : P.incl z ∉ V := fun hV =>
    ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hC.isInteriorPoint _ hV)
      (isBoundaryPoint_incl P z)
  refine (pullback_congr_of_eventuallyEq (g := id) (eventually_of_mem
    (hm.isOpen_compl.mem_nhds fun h => hnot (hmV h)) fun y hy => hfix ε hε y hy) K).trans ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, mfderiv_id]
  rfl

/-- **The squashed leaves restrict to the representatives of the pieces**, for small widths. -/
theorem exists_isRestrictingFamilies_squashed (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hval : IsSeamValued G c₁ c₂ p chi chiDual) (hrep : HasSeamRepresentatives G c₁ c₂ p)
    (hA : ∀ R, IsLeafRegular G.seam V p t δ (chi R) fun y =>
      ∑ K, if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
        chiDifferential G c₁ c₂ R K • castForm h (chi K) y else 0)
    (hB : ∀ R, IsLeafRegular G.seam V p t δ (chiDual R) fun y =>
      ∑ K, if h : n + 1 - joinedDegree c₁ c₂ K = n + 1 - joinedDegree c₁ c₂ R + 1 then
        chiDualDifferential G c₁ c₂ R K • castForm h (chiDual K) y else 0) :
    ∃ η > 0, η ≤ δ / 8 ∧ ∀ ε ∈ Ioo 0 η, ∃ χ ψ, IsRestrictingFamilies G c₁ c₂ χ ψ ∧
      (∀ R, (χ R).1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε) (chi R)) ∧
      ∀ R, (ψ R).1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε) (chiDual R) := by
  have hd₁ : ∀ x, Surjective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) x) :=
    fun x => (bijective_foldTangentFst G x).2
  have hd₂ : ∀ x, Surjective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) x) :=
    fun x => (bijective_foldTangentSnd G x).2
  have ho₁ : IsOpen ((G.fold ∘ Sum.inl) '' (range (seamPointFst G))ᶜ) :=
    isOpen_image_of_isLocalDiffeomorphAt (isClosed_range_seamPointFst G).isOpen_compl
      fun x hx => isLocalDiffeomorphAt_fold_inl G hx
  have ho₂ : IsOpen ((G.fold ∘ Sum.inr) '' (range (seamPointSnd G))ᶜ) :=
    isOpen_image_of_isLocalDiffeomorphAt (isClosed_range_seamPointSnd G).isOpen_compl
      fun x hx => isLocalDiffeomorphAt_fold_inr G hx
  have hfst := fun {q : ℕ} {K : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
      {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
      {β : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ} =>
    hC.exists_pullback_seamSquash_eq (j := seamPointFst G) (K := K) (θ := θ) (β := β)
      G.contMDiff_fold_inl hd₁ (fold_seamPointFst G) (fun x hx => inl_notMem_preimage_seam G hx) ho₁
  have hsnd := fun {q : ℕ} {K : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
      {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
      {β : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ} =>
    hC.exists_pullback_seamSquash_eq (j := seamPointSnd G) (K := K) (θ := θ) (β := β)
      G.contMDiff_fold_inr hd₂ (fold_seamPointSnd G) (fun x hx => inr_notMem_preimage_seam G hx) ho₂
  choose e1 he1 hr1 using fun k => hfst (fun x hx => hJ.pullback_chi_fst (.inl k) hx)
    (hrep.chi_fst k) (hval.chi_seam (.inl k))
  choose e2 he2 hr2 using fun k => hfst (θ := fun _ => 0)
    (fun x hx => hJ.pullback_chi_fst (.inr k) hx)
    (fun _ => Eventually.of_forall fun y => zero_eq_pullback_seam _ y) (hval.chi_seam (.inr k))
  choose e3 he3 hr3 using fun k => hsnd (fun x hx => hJ.pullback_chi_snd (.inr k) hx)
    (fun s => (hrep.chi_snd k s).mono fun y hy => hy.trans (zero_eq_pullback_seam _ y))
    (hval.chi_seam (.inr k))
  choose e4 he4 hr4 using fun k => hfst (fun x hx => hJ.pullback_chiDual_fst (.inl k) hx)
    (fun s => (hrep.chiDual_fst k s).mono fun y hy => hy.trans (zero_eq_pullback_seam _ y))
    (hval.chiDual_seam (.inl k))
  choose e5 he5 hr5 using fun k => hsnd (θ := fun _ => 0)
    (fun x hx => hJ.pullback_chiDual_snd (.inl k) hx)
    (fun _ => Eventually.of_forall fun y => zero_eq_pullback_seam _ y) (hval.chiDual_seam (.inl k))
  choose e6 he6 hr6 using fun k => hsnd (fun x hx => hJ.pullback_chiDual_snd (.inr k) hx)
    (hrep.chiDual_snd k) (hval.chiDual_seam (.inr k))
  have hev : ∀ᶠ e in 𝓝 (0 : ℝ), e < δ / 8 ∧ (∀ k, e < e1 k ∧ e < e4 k ∧ e < e5 k) ∧
      ∀ k, e < e2 k ∧ e < e3 k ∧ e < e6 k :=
    (eventually_lt_nhds (by linarith [hC.pos])).and <|
      (eventually_all.2 fun k => (eventually_lt_nhds (he1 k)).and
        ((eventually_lt_nhds (he4 k)).and (eventually_lt_nhds (he5 k)))).and
      (eventually_all.2 fun k => (eventually_lt_nhds (he2 k)).and
        ((eventually_lt_nhds (he3 k)).and (eventually_lt_nhds (he6 k))))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min η (δ / 8), lt_min hη (by linarith [hC.pos]), min_le_right _ _, fun ε hε => ?_⟩
  obtain ⟨hεδ, h1, h2⟩ := hball (y := ε) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
    linarith [hε.2, min_le_left η (δ / 8)])
  have hlA := fun R => squash_joined_leaf hC hA ⟨hε.1, hεδ⟩ ⟨hε.1, hεδ⟩ R
  have hlB := fun R => squash_joined_leaf hC hB ⟨hε.1, hεδ⟩ ⟨hε.1, hεδ⟩ R
  refine ⟨fun R => ⟨_, (hlA R).1, fun z hz =>
      (pullback_incl_seamSquash hC ⟨hε.1, hεδ⟩ (chi R) z).trans
        (hJ.pullback_incl_chi_eq_zero R hz)⟩,
    fun R => ⟨_, (hlB R).1, fun z hz =>
      (pullback_incl_seamSquash hC ⟨hε.1, hεδ⟩ (chiDual R) z).trans
        (hJ.pullback_incl_chiDual_eq_zero R hz)⟩,
    ⟨fun k => hr1 k ε ⟨hε.1, (h1 k).1⟩, fun k => hr2 k ε ⟨hε.1, (h2 k).1⟩,
      fun k => hr3 k ε ⟨hε.1, (h2 k).2.1⟩, fun k => hr4 k ε ⟨hε.1, (h1 k).2.1⟩,
      fun k => hr5 k ε ⟨hε.1, (h1 k).2.2⟩, fun k => hr6 k ε ⟨hε.1, (h2 k).2.2⟩,
      fun R => (hlA R).2.1, fun R => (hlB R).2.1⟩, fun R => rfl, fun R => rfl⟩

end QuantisationTheory.BVBFV

end
