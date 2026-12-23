import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Circles.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Compression

/-!
# A sheet whose crossings with given discs are arcs

A sheet that misses the mouths and is transversal to a cored disc system, for instance those of a
frame or of a disc system, can be swapped, without losing Euler characteristic and without changing
the edge or the class, for one that meets the discs only in components that reach the edge or a
core, and that agrees with the old one near the edge and the cores. The discs do not move. For a
sheet that misses the cores these components are arcs from edge to edge.

Route: a component without points of the edge or of a core is a circle and bounds a disc in the
discs, along which the sheet is compressed clear of the components that reach the edge or a core;
this removes such a component and adds none. At the end the components of the sheet away from the
edge are dropped.

## Main results

* `Canon.Sutured.IsCoredDiscSystem.exists_swap_arcs_off_mouths`
* `Canon.Sutured.IsCoredDiscSystem.exists_swap_arcs`: a sheet off the cores.
* `Canon.Sutured.Frame.exists_swap_arcs`: the discs of a frame.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {n : ℕ} {k : Fin n → N → ℝ} {ψ φ φ' : N → ℂ}

namespace IsCoredDiscSystem

/-- A swap of `φ₀` that is the same near the edge, the discs and the cores, transversal to them. -/
private structure IsSwap (P : Piece N) (k : Fin n → N → ℝ) (ψ φ₀ φ : N → ℂ) : Prop where
  isSheet : P.IsSheet φ
  sphereFree : SphereFree (P.sheet φ)
  eqOn : EqOn φ φ₀ P.edge
  exists_angle : ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
    ∀ x ∈ P.side, φ x = φ₀ x * (Circle.exp (θ x) : ℂ)
  chi_le : eulerCharacteristic ↥(P.sheet φ₀) ≤ eulerCharacteristic ↥(P.sheet φ)
  eventuallyEq : ∀ x ∈ P.sheet φ, (x ∈ discSet P k ψ ∨ x ∈ P.edge ∨ ∃ i, 0 ≤ k i x) →
    φ =ᶠ[𝓝 x] φ₀
  off_mouths : ∀ i x, P.height x = 0 → 0 ≤ k i x → φ x ≠ 1
  transverse : ∀ x ∈ discSet P k ψ, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
    (fun y => ((φ y).im, (ψ y).im)) x)
  transverse_edge : ∀ x ∈ discSet P k ψ, P.height x = 0 → φ x = 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, (ψ y).im)) x)

/-- A change that keeps the map near the part of the new sheet on the discs or at the cores keeps
the position. -/
private theorem IsSwap.of_eventuallyEq {φ₀ : N → ℂ} (h : IsSwap P k ψ φ₀ φ) (hφ' : P.IsSheet φ')
    (hfree : SphereFree (P.sheet φ'))
    (hchi : eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ'))
    (hedge : EqOn φ' φ P.edge)
    (hθ : ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, φ' x = φ x * (Circle.exp (θ x) : ℂ))
    (hev : ∀ x ∈ P.sheet φ',
      (x ∈ discSet P k ψ ∨ x ∈ P.edge ∨ ∃ i, 0 ≤ k i x) →
      φ' =ᶠ[𝓝 x] φ) : IsSwap P k ψ φ₀ φ' where
  isSheet := hφ'
  sphereFree := hfree
  eqOn x hx := (hedge hx).trans (h.eqOn hx)
  exists_angle := by
    obtain ⟨a, ha, ha'⟩ := h.exists_angle
    obtain ⟨b, hb, hb'⟩ := hθ
    refine ⟨fun x => a x + b x, ha.add hb, fun x hx => ?_⟩
    rw [hb' x hx, ha' x hx, Circle.exp_add, Circle.coe_mul, mul_assoc]
  chi_le := h.chi_le.trans hchi
  off_mouths i x h0 hi h1 := h.off_mouths i x h0 hi ((hedge h0).symm.trans h1)
  eventuallyEq x hx hd := by
    have he := hev x hx hd
    exact he.trans (h.eventuallyEq x ⟨hx.1, he.eq_of_nhds.symm.trans hx.2⟩ hd)
  transverse x hx h1 := by
    have he := hev x ⟨hx.1.1, h1⟩ (.inl hx)
    rw [(show (fun y => ((φ' y).im, (ψ y).im)) =ᶠ[𝓝 x] fun y => ((φ y).im, (ψ y).im)
      from he.mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact h.transverse x hx (he.eq_of_nhds ▸ h1)
  transverse_edge x hx h0 h1 := by
    have he := hev x ⟨hx.1.1, h1⟩ (.inl hx)
    rw [(show (fun y => (P.height y, (φ' y).im, (ψ y).im)) =ᶠ[𝓝 x]
      fun y => (P.height y, (φ y).im, (ψ y).im) from
      he.mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact h.transverse_edge x hx h0 (he.eq_of_nhds ▸ h1)

variable (hk : IsCoredDiscSystem P k ψ)
include hk

variable [T2Space N] in
/-- The components of the crossings after a change that keeps the map near them are old ones. -/
private theorem connectedComponentIn_of_eventuallyEq (hφ' : P.IsSheet φ')
    (hev : ∀ x ∈ P.sheet φ', x ∈ discSet P k ψ → φ' =ᶠ[𝓝 x] φ) {x : N}
    (hx : x ∈ discSet P k ψ ∩ φ' ⁻¹' {1}) :
    x ∈ discSet P k ψ ∩ φ ⁻¹' {1} ∧
      connectedComponentIn (discSet P k ψ ∩ φ' ⁻¹' {1}) x =
        connectedComponentIn (discSet P k ψ ∩ φ ⁻¹' {1}) x := by
  have hsub : discSet P k ψ ∩ φ' ⁻¹' {1} ⊆ discSet P k ψ ∩ φ ⁻¹' {1} :=
    fun z hz => ⟨hz.1, (hev z ⟨hz.1.1.1, hz.2⟩ hz.1).eq_of_nhds.symm.trans hz.2⟩
  refine ⟨hsub hx, connectedComponentIn_of_clopen hsub ?_ (fun z hz => ?_) hx⟩
  · rw [show discSet P k ψ ∩ φ' ⁻¹' {1} =
      P.sheet φ' ∩ discSet P k ψ from Set.ext fun z =>
        ⟨fun hz => ⟨⟨hz.1.1.1, hz.2⟩, hz.1⟩, fun hz => ⟨hz.2, hz.1.2⟩⟩]
    exact ((isClosed_le continuous_const P.continuous_height).inter
      (isClosed_singleton.preimage hφ'.contMDiff.continuous)).inter hk.isCompact_discSet.isClosed
  · filter_upwards [hev z ⟨hz.1.1.1, hz.2⟩ hz.1] with y hy hyA
    exact ⟨hyA.1, hy.trans hyA.2⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]

/-- One circle less. -/
private theorem exists_lt {φ₀ : N → ℂ} (hN : IsOrientableManifold 3 N)
    (h : IsSwap P k ψ φ₀ φ) {x : N} (hx : x ∈ discSet P k ψ) (hx1 : φ x = 1)
    (hdis : ∀ y ∈ connectedComponentIn (discSet P k ψ ∩ φ ⁻¹' {1}) x,
      P.height y ≠ 0 ∧ ∀ i, k i y ≠ 0) :
    ∃ φ', IsSwap P k ψ φ₀ φ' ∧
      {K ∈ connectedComponentIn (discSet P k ψ ∩ φ' ⁻¹' {1}) '' (discSet P k ψ ∩ φ' ⁻¹' {1}) |
        ∀ y ∈ K, P.height y ≠ 0 ∧ ∀ i, k i y ≠ 0}.ncard <
      {K ∈ connectedComponentIn (discSet P k ψ ∩ φ ⁻¹' {1}) '' (discSet P k ψ ∩ φ ⁻¹' {1}) |
        ∀ y ∈ K, P.height y ≠ 0 ∧ ∀ i, k i y ≠ 0}.ncard := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨g, hg, hrim, hgD, hgc⟩ := hk.exists_disc_of_disjoint h.isSheet h.transverse
    h.transverse_edge ⟨hx, hx1⟩ hdis
  set A := discSet P k ψ ∩ φ ⁻¹' {1}
  -- the components that reach the edge or a core form a closed set, left alone by the compression
  let R : Set N := {w | w ∈ A ∧
    ¬ ∀ v ∈ connectedComponentIn A w, P.height v ≠ 0 ∧ ∀ i, k i v ≠ 0}
  have hR : IsClosed R := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun w hw => by
    by_cases hwA : w ∈ A
    · have hfree : ∀ v ∈ connectedComponentIn A w, P.height v ≠ 0 ∧ ∀ i, k i v ≠ 0 := by
        by_contra hnf
        exact hw ⟨hwA, hnf⟩
      filter_upwards [mem_nhdsWithin_iff_eventually.1 (hk.connectedComponentIn_mem_nhdsWithin
        h.isSheet h.transverse h.transverse_edge hwA fun i =>
          (hwA.1.1.2 i).lt_of_ne ((hfree w (mem_connectedComponentIn hwA)).2 i))]
        with v hv hvR
      exact hvR.2 (connectedComponentIn_eq (hv hvR.1) ▸ hfree)
    · filter_upwards [((hk.isCompact_discSet.inter_right
        (isClosed_singleton.preimage
          h.isSheet.contMDiff.continuous)).isClosed.isOpen_compl).mem_nhds
        hwA] with v hv hvR
      exact hv hvR.1)
  let U : Set N := ({y | 0 < P.height y} ∩ (⋂ i, {y | k i y < 0}) ∩ {y | 0 < (ψ y).re}) \ R
  have hU : IsOpen U := (((isOpen_lt continuous_const P.continuous_height).inter
    (isOpen_iInter_of_finite fun i =>
      isOpen_lt (hk.contMDiff_core i).continuous continuous_const)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hk.contMDiff.continuous))).sdiff hR
  have hUd : ∀ y ∈ U, (ψ y).im = 0 → y ∈ discSet P k ψ := by
    rintro y ⟨⟨⟨hy0, hyk⟩, hyre⟩, -⟩ him
    have hoff : y ∈ offCores P k :=
      ⟨(show 0 < P.height y from hy0).le, fun i => (mem_iInter.1 hyk i).le⟩
    exact ⟨hoff, hk.eq_one_of_im_eq_zero hoff him hyre⟩
  have hdu : ∀ y, y ∈ discSet P k ψ → y ∈ U → (ψ y).im = 0 := fun y hy _ => by
    simp [show ψ y = 1 from hy.2]
  have hdisc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im :=
    Complex.imCLM.contMDiff.comp hk.contMDiff
  obtain ⟨φ', hφ', hfree, hchi, hedge, hev, ⟨y, hyU, hy0, hy1, hy'⟩, hθ⟩ :=
    h.isSheet.exists_compressed hN h.sphereFree hU (fun y hy => hy.1.1.1) hdisc
      (fun y hy h0 => hk.regular y (hUd y hy h0)) hg
      (fun z hz => by
        obtain ⟨hzD, hz0, hzk⟩ := hgD z hz
        have h1 : ψ (g z) = 1 := hzD.2
        exact ⟨⟨⟨⟨hz0, mem_iInter.2 hzk⟩, by simp [h1]⟩, fun hR => hR.2 (hgc z hz hR.1.2)⟩,
          by simp [h1]⟩)
      hrim fun y hy h0 h1 => surjective_mfderiv_swap_pair (hdisc.mdifferentiableAt (by simp))
        (h.isSheet.contMDiff_im.mdifferentiableAt (by simp)) (h.transverse y (hUd y hy h0) h1)
  have hev' : ∀ z ∈ P.sheet φ', (z ∈ discSet P k ψ ∨ z ∈ P.edge ∨
      ∃ i, 0 ≤ k i z) → φ' =ᶠ[𝓝 z] φ := fun z hz hd => hev z hz fun hzU =>
    hd.elim (fun hd => hdu z hd hzU) fun hd => hd.elim (fun he => absurd he hzU.1.1.1.ne')
      fun ⟨i, hi⟩ => absurd (mem_iInter.1 hzU.1.1.2 i) (not_lt.2 hi)
  refine ⟨φ', h.of_eventuallyEq hφ' hfree hchi hedge hθ hev', ?_⟩
  refine ncard_lt_ncard ⟨?_, fun hle => ?_⟩
    (hk.finite_circles h.isSheet h.transverse h.transverse_edge h.off_mouths)
  · rintro _ ⟨⟨z, hz, rfl⟩, hfree'⟩
    obtain ⟨hzA, heq⟩ :=
      hk.connectedComponentIn_of_eventuallyEq hφ' (fun w hw hd => hev' w hw (.inl hd)) hz
    exact ⟨⟨z, hzA, heq.symm⟩, hfree'⟩
  · have hyA : y ∈ discSet P k ψ ∩ φ ⁻¹' {1} := ⟨hUd y hyU hy0, hy1⟩
    have hK : ∀ w ∈ connectedComponentIn (discSet P k ψ ∩ φ ⁻¹' {1}) y,
        P.height w ≠ 0 ∧ ∀ i, k i w ≠ 0 := not_not.1 fun hn => hyU.2 ⟨hyA, hn⟩
    obtain ⟨⟨z, hz, heq⟩, -⟩ := hle ⟨mem_image_of_mem _ hyA, hK⟩
    exact hy' (connectedComponentIn_subset _ _ (heq ▸ mem_connectedComponentIn hyA)).2

/-- All circles go. -/
private theorem exists_arcs {φ₀ : N → ℂ} (hN : IsOrientableManifold 3 N)
    (h : IsSwap P k ψ φ₀ φ) :
    ∃ φ', IsSwap P k ψ φ₀ φ' ∧ ∀ x ∈ discSet P k ψ, φ' x = 1 →
      (connectedComponentIn (discSet P k ψ ∩ φ' ⁻¹' {1}) x ∩
        {y | P.height y = 0 ∨ ∃ i, k i y = 0}).Nonempty := by
  induction hn : {K ∈ connectedComponentIn (discSet P k ψ ∩ φ ⁻¹' {1}) ''
      (discSet P k ψ ∩ φ ⁻¹' {1}) | ∀ y ∈ K, P.height y ≠ 0 ∧
        ∀ i, k i y ≠ 0}.ncard using Nat.strong_induction_on
    generalizing φ with
  | _ n ih =>
    by_cases harcs : ∀ x ∈ discSet P k ψ, φ x = 1 →
        (connectedComponentIn (discSet P k ψ ∩ φ ⁻¹' {1}) x ∩
          {y | P.height y = 0 ∨ ∃ i, k i y = 0}).Nonempty
    · exact ⟨φ, h, harcs⟩
    push Not at harcs
    obtain ⟨x, hx, hx1, he⟩ := harcs
    obtain ⟨φ', h', hlt⟩ := hk.exists_lt hN h hx hx1 fun y hy =>
      ⟨fun h0 => he.subset ⟨hy, .inl h0⟩, fun i hi => he.subset ⟨hy, .inr ⟨i, hi⟩⟩⟩
    exact ih _ (hn ▸ hlt) h' rfl

/-- **The swap of a crossed sheet.** A sheet that meets the edge with each component, misses the
mouths and is transversal to the discs can be swapped for one of the class with the
same values on the edge and no less Euler characteristic that has no circle on the discs and agrees
with it near the discs, the edge and the cores. -/
theorem exists_swap_arcs_off_mouths (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hmouth : ∀ i x, P.height x = 0 → 0 ≤ k i x → φ x ≠ 1)
    (htr : ∀ x ∈ discSet P k ψ, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (ψ y).im)) x))
    (htre : ∀ x ∈ discSet P k ψ, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (ψ y).im)) x)) :
    ∃ φ', P.IsSheet φ' ∧ P.MeetsEdge φ' ∧ SphereFree (P.sheet φ') ∧ EqOn φ' φ P.edge ∧
      (∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') ∧
      (∀ x ∈ discSet P k ψ, φ' x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((φ' y).im, (ψ y).im)) x)) ∧
      (∀ x ∈ discSet P k ψ, P.height x = 0 → φ' x = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, (φ' y).im, (ψ y).im)) x)) ∧
      (∀ x ∈ discSet P k ψ, φ' x = 1 → (connectedComponentIn (discSet P k ψ ∩ φ' ⁻¹' {1}) x ∩
        {y | P.height y = 0 ∨ ∃ i, k i y = 0}).Nonempty) ∧
      ∀ x ∈ P.sheet φ', (x ∈ discSet P k ψ ∨ x ∈ P.edge ∨ ∃ i, 0 ≤ k i x) → φ' =ᶠ[𝓝 x] φ := by
  have hfree : SphereFree (P.sheet φ) := fun x hx => ⟨fun e => by
    obtain ⟨y, hy, hye⟩ := hm x hx
    exact hφ.height_ne_zero_of_sphere hy e hye⟩
  obtain ⟨φ₁, h₁, harcs⟩ := hk.exists_arcs hN (φ₀ := φ) (φ := φ)
    ⟨hφ, hfree, fun x _ => rfl, ⟨fun _ => 0, continuousOn_const, fun x _ => by simp⟩, le_rfl,
      fun x _ _ => .rfl, hmouth, htr, htre⟩
  -- drop the components away from the edge
  obtain ⟨φ₂, hφ₂, hm₂, hfree₂, hedge, hχ, -, hev, hθ⟩ :=
    h₁.isSheet.exists_meetsEdge hN h₁.sphereFree
  have h₂ := h₁.of_eventuallyEq hφ₂ hfree₂ hχ hedge hθ fun x hx _ => hev x hx
  obtain ⟨θ, hθc, hθe⟩ := h₂.exists_angle
  refine ⟨φ₂, hφ₂, hm₂, hfree₂, h₂.eqOn, ⟨θ, hθc, fun x hx => ?_⟩, h₂.chi_le,
    h₂.transverse, h₂.transverse_edge, fun x hx hx1 => ?_, h₂.eventuallyEq⟩
  · rw [hθe x hx, Circle.coe_exp, mul_comm]
  · obtain ⟨hxA, heq⟩ := hk.connectedComponentIn_of_eventuallyEq hφ₂
      (fun w hw _ => hev w hw) ⟨hx, hx1⟩
    rw [heq]
    exact harcs x hx hxA.2

/-- **The swap to arcs.** A sheet that meets the edge with each component, misses the cores and is
transversal to the discs can be swapped for one of the class with the same values on the edge and
no less Euler characteristic that meets the discs in arcs only and agrees with it near these arcs
and near the edge. -/
theorem exists_swap_arcs (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ)
    (hcores : ∀ i x, 0 ≤ P.height x → 0 ≤ k i x → φ x ≠ 1)
    (htr : ∀ x ∈ discSet P k ψ, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (ψ y).im)) x))
    (htre : ∀ x ∈ discSet P k ψ, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (ψ y).im)) x)) :
    ∃ φ', P.IsSheet φ' ∧ P.MeetsEdge φ' ∧ SphereFree (P.sheet φ') ∧ EqOn φ' φ P.edge ∧
      (∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') ∧
      (∀ i x, 0 ≤ P.height x → 0 ≤ k i x → φ' x ≠ 1) ∧
      (∀ x ∈ discSet P k ψ, φ' x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((φ' y).im, (ψ y).im)) x)) ∧
      (∀ x ∈ discSet P k ψ, P.height x = 0 → φ' x = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, (φ' y).im, (ψ y).im)) x)) ∧
      (∀ x ∈ discSet P k ψ, φ' x = 1 →
        (connectedComponentIn (discSet P k ψ ∩ φ' ⁻¹' {1}) x ∩ P.edge).Nonempty) ∧
      ∀ x ∈ P.sheet φ', (x ∈ discSet P k ψ ∨ x ∈ P.edge) → φ' =ᶠ[𝓝 x] φ := by
  obtain ⟨φ', hφ', hm', hfree, hedge, hθ, hχ, htr', htre', harcs, hev⟩ :=
    hk.exists_swap_arcs_off_mouths hN hφ hm (fun i x h0 => hcores i x h0.ge) htr htre
  have hcores' : ∀ i x, 0 ≤ P.height x → 0 ≤ k i x → φ' x ≠ 1 := fun i x hx hi h1 =>
    hcores i x hx hi ((hev x ⟨hx, h1⟩ (.inr (.inr ⟨i, hi⟩))).eq_of_nhds ▸ h1)
  refine ⟨φ', hφ', hm', hfree, hedge, hθ, hχ, hcores', htr', htre', fun x hx h1 => ?_,
    fun x hx hd => hev x hx (hd.imp_right .inl)⟩
  obtain ⟨y, hy, h0 | ⟨i, hi⟩⟩ := harcs x hx h1
  · exact ⟨y, hy, h0⟩
  · exact absurd (connectedComponentIn_subset _ _ hy).2
      (hcores' i y (connectedComponentIn_subset _ _ hy).1.1.1 hi.ge)

end IsCoredDiscSystem

namespace Frame

variable {O : Set N} (F : Frame O P)

/-- The discs of a frame outside its cores are a cored disc system. -/
theorem isCoredDiscSystem : IsCoredDiscSystem P F.core F.disc where
  contMDiff := F.contMDiff
  contMDiff_core i := (F.isStage i).isCompactSide.contMDiff
  norm_eq_one := F.norm_eq_one
  regular := F.regular
  transverse_edge := F.transverse_edge
  transverse_core := F.transverse_core
  isDisc := F.isDisc

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]

/-- **The swap to arcs.** A sheet that meets the edge with each component, misses the cores and is
transversal to the discs can be swapped for one of the class with the same values on the edge and
no less Euler characteristic that meets the discs in arcs only and agrees with it near these arcs
and near the edge. -/
theorem exists_swap_arcs (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ)
    (hcores : ∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x ≠ 1)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (htre : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (F.disc y).im)) x)) :
    ∃ φ', P.IsSheet φ' ∧ P.MeetsEdge φ' ∧ SphereFree (P.sheet φ') ∧ EqOn φ' φ P.edge ∧
      (∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') ∧
      (∀ i x, 0 ≤ P.height x → 0 ≤ F.core i x → φ' x ≠ 1) ∧
      (∀ x ∈ discSet P F.core F.disc, φ' x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((φ' y).im, (F.disc y).im)) x)) ∧
      (∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ' x = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, (φ' y).im, (F.disc y).im)) x)) ∧
      (∀ x ∈ discSet P F.core F.disc, φ' x = 1 →
        (connectedComponentIn (discSet P F.core F.disc ∩ φ' ⁻¹' {1}) x ∩ P.edge).Nonempty) ∧
      ∀ x ∈ P.sheet φ', (x ∈ discSet P F.core F.disc ∨ x ∈ P.edge) → φ' =ᶠ[𝓝 x] φ :=
  F.isCoredDiscSystem.exists_swap_arcs hN hφ hm hcores htr htre

end Frame

end Canon.Sutured

end
