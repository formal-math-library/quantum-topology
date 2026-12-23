import Canon.Other.Proofs.Lemmas.Analysis.EquivariantZeroCount.Basic
import Canon.Other.Proofs.Lemmas.Analysis.RegularParameter
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Homotopy invariance of the count of orbits of zeros

When finitely many equivariant fields span the equations at each point, a small combination of
them added to an equivariant map makes its zeros regular, for almost every combination. So a
homotopy of equivariant maps without zeros on the frontier joins maps with the same count as soon
as the zeros of its ends are regular.

## Main results

* `Canon.OrbitAtlas.orbitCount_eq`
-/

noncomputable section

open Matrix Set Filter Topology Function MeasureTheory
open scoped ContDiff

namespace Canon.OrbitAtlas

variable {K : Type*} [Group K] {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq γ] {α : Type*} [Fintype α]
  {A : OrbitAction K ι κ γ} {D Ω : Set (ι → ℝ)} (B : OrbitAtlas A α D)
  {P : Type*} [Fintype P] {η : (ι → ℝ) → Matrix κ P ℝ}
  (hη : ∀ r p, ContDiffOn ℝ ∞ (fun z => η z r p) D)
  (hηc : ∀ k, ∀ z ∈ D, η (A.act k *ᵥ z) = A.actEq k * η z)
  (hηs : ∀ z ∈ D, Surjective (η z).mulVec)

include hη in
omit [Fintype α] [DecidableEq ι] [DecidableEq κ] in
/-- A combination of the fields depends smoothly on the point and the coefficients. -/
theorem contDiffOn_combination :
    ContDiffOn ℝ 2 (fun q : (ι → ℝ) × (P → ℝ) => η q.1 *ᵥ q.2) (D ×ˢ univ) :=
  contDiffOn_pi.2 fun r => by
    simp only [mulVec, dotProduct]
    exact ContDiffOn.sum fun p _ => (((hη r p).of_le (WithTop.coe_le_coe.2 le_top)).comp
      contDiffOn_fst fun q hq => hq.1).mul ((contDiff_apply ℝ ℝ p).comp contDiff_snd).contDiffOn

include B hη hηc hηs in
/-- For almost every combination of the fields the zeros of the sum with a map are regular. -/
theorem ae_regular {G : (ι → ℝ) → κ → ℝ} (hG : ContDiffOn ℝ 2 G D) (hc : A.Commutes G D)
    (hΩo : IsOpen Ω) (hΩi : ∀ k, ∀ z ∈ Ω, A.act k *ᵥ z ∈ Ω) (hΩD : closure Ω ⊆ D) :
    ∀ᵐ b : P → ℝ, ∀ z ∈ Ω, G z + η z *ᵥ b = 0 →
      (A.completedMatrix (fun x => G x + η x *ᵥ b) z).det ≠ 0 := by
  let Φ : α → (κ → ℝ) × (P → ℝ) → κ → ℝ := fun a q =>
    G (B.sliceInsert a q.1) + η (B.sliceInsert a q.1) *ᵥ q.2
  have hΦ : ∀ a, ContDiffOn ℝ 2 (Φ a) (B.sliceDomain Ω a ×ˢ univ) := fun a =>
    ((B.contDiffOn_slice hG a).comp contDiffOn_fst fun q hq => hq.1).add
      ((contDiffOn_combination (η := η) hη).comp
        (((B.sliceInsert a).contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun q hq => ⟨hq.1.1.2.1, trivial⟩)
  have hnull : ∀ a, volume {b : P → ℝ | ∃ w, (w, b) ∈ B.sliceDomain Ω a ×ˢ univ ∧
      Φ a (w, b) = 0 ∧ ∃ v ≠ 0, fderiv ℝ (Φ a) (w, b) (v, 0) = 0} = 0 := fun a => by
    refine measure_setOf_singular_solution_eq_zero _ rfl
      ((B.isOpen_sliceDomain hΩo a).prod isOpen_univ) ((hΦ a).of_le (by norm_num))
      fun q hq _ y => ?_
    obtain ⟨c, hc'⟩ := hηs _ hq.1.1.2.1 y
    refine ⟨(0, c), ?_⟩
    have hd := ((hΦ a).differentiableOn (by simp)).differentiableAt
      (((B.isOpen_sliceDomain hΩo a).prod isOpen_univ).mem_nhds hq)
    have h1 : HasFDerivAt (fun b => Φ a (q.1, b))
        ((fderiv ℝ (Φ a) q).comp (.inr ℝ (κ → ℝ) (P → ℝ))) q.2 :=
      hd.hasFDerivAt.comp q.2 (f := fun b => (q.1, b)) (hasFDerivAt_prodMk_right q.1 q.2)
    have h1' : HasFDerivAt (fun b => Φ a (q.1, b))
        (η (B.sliceInsert a q.1)).mulVecLin.toContinuousLinearMap q.2 :=
      ((η (B.sliceInsert a q.1)).mulVecLin.toContinuousLinearMap.hasFDerivAt).const_add
        (G (B.sliceInsert a q.1))
    have h2 := DFunLike.congr_fun (h1.unique h1') c
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h2
    rw [h2, ← hc']
    rfl
  rw [ae_iff]
  refine measure_mono_null (fun b hb => ?_) ((measure_iUnion_null_iff).2 hnull)
  simp only [mem_ofPred_eq, not_forall, not_not] at hb
  obtain ⟨z, hz, h0, hdet⟩ := hb
  have hzD := hΩD (subset_closure hz)
  obtain ⟨a, ha⟩ := B.exists_weight_pos z hzD
  have hcb : A.Commutes (fun x => G x + η x *ᵥ b) D := fun k x hx => by
    simp only [hc k x hx, hηc k x hx, ← mulVec_mulVec, mulVec_add]
  have hGb : ContDiffOn ℝ 2 (fun x => G x + η x *ᵥ b) D :=
    hG.add ((contDiffOn_combination (η := η) hη).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun x hx => ⟨hx, trivial⟩)
  obtain ⟨w, hw, hw0, he⟩ := B.exists_sliceInsert hΩi hΩD hcb hz h0 ha
  obtain ⟨k, hk⟩ := A.orbitClass_eq_iff.1 he
  have h1 := A.zeroSign_act B.isOpen_domain B.act_mem hcb (hGb.differentiableOn (by simp)) k
    hw.1.2.1
  rw [hk, B.zeroSign_sliceInsert hGb hcb a hw hw0, OrbitAction.zeroSign, hdet, sign_zero,
    SignType.coe_zero] at h1
  have hdet' : (fderiv ℝ (fun v => Φ a (v, b)) w).det = 0 := by
    by_contra hne
    rcases Int.units_eq_one_or (Equiv.Perm.sign ((B.coord a).symm.trans A.frame)) with hu | hu <;>
      rcases lt_or_gt_of_ne hne with hn | hn <;>
      simp [hu, sign_neg, sign_pos, hn, Φ, comp_def] at h1
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.1 hdet')
  refine mem_iUnion.2 ⟨a, w, ⟨hw, trivial⟩, hw0, v, hv0, ?_⟩
  have hd := ((hΦ a).differentiableOn (by simp)).differentiableAt
    (((B.isOpen_sliceDomain hΩo a).prod isOpen_univ).mem_nhds 
      (x := (w, b)) (mem_prod.2 ⟨hw, mem_univ b⟩))
  have h2 := DFunLike.congr_fun
    (hd.hasFDerivAt.comp w (f := fun v => (v, b)) (hasFDerivAt_prodMk_left w b)).fderiv v
  exact h2.symm.trans hv

include B in
omit [Fintype α] in
/-- The completed differential of a family of equivariant maps is continuous. -/
theorem continuousOn_det_completedMatrix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X → (ι → ℝ) → κ → ℝ} (hG : ContDiffOn ℝ 2 (uncurry G) (univ ×ˢ D))
    (hO : ∀ i l, ContinuousOn (fun z => A.orbit z i l) D) :
    ContinuousOn (fun q : X × (ι → ℝ) => (A.completedMatrix (G q.1) q.2).det) (univ ×ˢ D) := by
  have hopen : IsOpen ((univ : Set X) ×ˢ D) := isOpen_univ.prod B.isOpen_domain
  have hd : ∀ q ∈ (univ : Set X) ×ˢ D, fderiv ℝ (G q.1) q.2 =
      (fderiv ℝ (uncurry G) q).comp (.inr ℝ X (ι → ℝ)) := fun q hq =>
    (((hG.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hq)).hasFDerivAt.comp q.2
      (f := fun z => (q.1, z)) (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  have hJ : ∀ r i, ContinuousOn (fun q : X × (ι → ℝ) => jacobianMatrix (G q.1) q.2 r i)
      (univ ×ˢ D) := fun r i => by
    refine ContinuousOn.congr (f := fun q =>
      (fderiv ℝ (uncurry G) q).comp (.inr ℝ X (ι → ℝ)) (Pi.single i 1) r) ?_ fun q hq => ?_
    · exact (continuous_apply r).comp_continuousOn
        (((hG.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_comp continuousOn_const).clm_apply
          continuousOn_const)
    · rw [jacobianMatrix, hd q hq, LinearMap.toMatrix'_apply]
      rfl
  refine Continuous.comp_continuousOn (g := det) (continuous_id.matrix_det)
    (continuousOn_pi.2 fun r => continuousOn_pi.2 fun i => ?_)
  simp only [OrbitAction.completedMatrix, submatrix_apply, id]
  rcases A.frame.symm r with r' | l
  · exact hJ r' i
  · exact (hO i l).comp continuousOn_snd fun q hq => hq.2

include B hη hηc hηs in
/-- The ends of a homotopy of equivariant maps without zeros on the frontier have the same count
of orbits of zeros, when these are regular. -/
theorem orbitCount_eq (hO : ∀ i l, ContinuousOn (fun z => A.orbit z i l) D)
    (hΩo : IsOpen Ω) (hΩi : ∀ k, ∀ z ∈ Ω, A.act k *ᵥ z ∈ Ω) (hΩc : IsCompact (closure Ω))
    (hΩD : closure Ω ⊆ D) {H : ℝ → (ι → ℝ) → κ → ℝ}
    (hH : ContDiffOn ℝ 2 (uncurry H) (univ ×ˢ D)) (hc : ∀ t, A.Commutes (H t) D)
    (hfr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closure Ω, H t z = 0 → z ∈ Ω)
    (h₀ : A.IsRegularOn D Ω (H 0)) (h₁ : A.IsRegularOn D Ω (H 1)) :
    A.orbitCount (H 0) Ω = A.orbitCount (H 1) Ω := by
  classical
  obtain ⟨χ, δ, hδ, hχ, hχi, hχ0, hχI, hχ1⟩ := B.exists_partition hΩc hΩD
  have hχ2 : ∀ s : Finset α, ContDiffOn ℝ 2 (fun z => ∑ a ∈ s, χ a z) D := fun s =>
    ContDiffOn.sum fun a _ => (hχ a).of_le (WithTop.coe_le_coe.2 le_top)
  -- the map at the times `u z` plus `v z` times a combination of the fields
  let J : ((ι → ℝ) → ℝ) → ((ι → ℝ) → ℝ) → (P → ℝ) → (ι → ℝ) → κ → ℝ :=
    fun u v b z => H (u z) z + v z • (η z *ᵥ b)
  have hJ : ∀ {u v}, ContDiffOn ℝ 2 u D → ContDiffOn ℝ 2 v D →
      ContDiffOn ℝ 2 (uncurry (J u v)) (univ ×ˢ D) := fun {u v} hu hv =>
    (hH.comp ((hu.comp contDiffOn_snd fun q hq => hq.2).prodMk contDiffOn_snd)
      fun q hq => ⟨trivial, hq.2⟩).add ((hv.comp contDiffOn_snd fun q hq => hq.2).smul
        ((contDiffOn_combination (η := η) hη).comp
          (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq => ⟨hq.2, trivial⟩))
  -- small combinations keep the frontier free of zeros
  have hfr' : ∀ᶠ b : P → ℝ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z ∈ closure Ω, H t z + s • (η z *ᵥ b) = 0 → z ∈ Ω := by
    let L := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (closure Ω \ Ω)
    have hL : IsCompact L := (isCompact_Icc.prod isCompact_Icc).prod (hΩc.diff hΩo)
    have hne : ∀ q ∈ L, ∀ᶠ p : (P → ℝ) × ((ℝ × ℝ) × (ι → ℝ)) in 𝓝 (0, q),
        H p.2.1.1 p.2.2 + p.2.1.2 • (η p.2.2 *ᵥ p.1) ≠ 0 := fun q hq => by
      have hopen : IsOpen {p : (P → ℝ) × ((ℝ × ℝ) × (ι → ℝ)) | p.2.2 ∈ D} :=
        B.isOpen_domain.preimage (continuous_snd.comp continuous_snd)
      have hcont : ContinuousOn (fun p : (P → ℝ) × ((ℝ × ℝ) × (ι → ℝ)) =>
          H p.2.1.1 p.2.2 + p.2.1.2 • (η p.2.2 *ᵥ p.1)) {p | p.2.2 ∈ D} :=
        (hH.continuousOn.comp ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)).continuousOn fun p hp => ⟨trivial, hp⟩).add
          ((continuous_snd.comp (continuous_fst.comp continuous_snd)).continuousOn.smul
            ((contDiffOn_combination (η := η) hη).continuousOn.comp
              ((continuous_snd.comp continuous_snd).prodMk continuous_fst).continuousOn
              fun p hp => ⟨hp, trivial⟩))
      refine (hcont.continuousAt (hopen.mem_nhds (hΩD hq.2.1))).eventually_ne ?_
      simpa using fun h => hq.2.2 (hfr _ hq.1.1 _ hq.2.1 h)
    refine (hL.eventually_forall_of_forall_eventually
      (P := fun b q => H q.1.1 q.2 + q.1.2 • (η q.2 *ᵥ b) ≠ 0) hne).mono
        fun b hb t ht s hs z hz h0 =>
      by_contra fun hn => hb ((t, s), z) ⟨⟨ht, hs⟩, hz, hn⟩ h0
  -- small combinations keep the regular zeros of the ends regular
  have hend : ∀ t₀ ∈ Icc (0 : ℝ) 1, A.IsRegularOn D Ω (H t₀) → ∀ s : Finset α,
      ∀ᶠ b : P → ℝ in 𝓝 0, ∀ z ∈ Ω, J (fun _ => t₀) (fun z => ∑ a ∈ s, χ a z) b z = 0 →
        (A.completedMatrix (J (fun _ => t₀) (fun z => ∑ a ∈ s, χ a z) b) z).det ≠ 0 := by
    intro t₀ ht₀ hr s
    set M := J (fun _ => t₀) fun z => ∑ a ∈ s, χ a z
    have hM : ContDiffOn ℝ 2 (uncurry M) (univ ×ˢ D) := hJ contDiffOn_const (hχ2 s)
    have hM0 : M 0 = H t₀ := funext fun z => by simp [M, J]
    have hne : ∀ z ∈ closure Ω, ∀ᶠ q : (P → ℝ) × (ι → ℝ) in 𝓝 (0, z),
        M q.1 q.2 ≠ 0 ∨ (A.completedMatrix (M q.1) q.2).det ≠ 0 := fun z hz => by
      have hq : ((0 : P → ℝ), z) ∈ univ ×ˢ D := ⟨trivial, hΩD hz⟩
      have hn := (isOpen_univ.prod B.isOpen_domain).mem_nhds hq
      by_cases h0 : M 0 z = 0
      · refine (((B.continuousOn_det_completedMatrix hM hO).continuousAt hn).eventually_ne
          ?_).mono fun _ => Or.inr
        simp only [hM0] at h0 ⊢
        exact hr.regular z (hr.mem_of_zero z hz h0) h0
      · exact ((hM.continuousOn.continuousAt hn).eventually_ne h0).mono fun _ => Or.inl
    exact (hΩc.eventually_forall_of_forall_eventually
      (P := fun b z => M b z ≠ 0 ∨ (A.completedMatrix (M b) z).det ≠ 0) hne).mono
        fun b hb z hz h0 =>
      (hb z (subset_closure hz)).resolve_left (not_not.2 h0)
  -- a combination good for all of these
  have hmid : ∀ᵐ b : P → ℝ, ∀ s : Finset α, ∀ z ∈ Ω,
      H (∑ a ∈ s, χ a z) z + η z *ᵥ b = 0 →
        (A.completedMatrix (fun x => H (∑ a ∈ s, χ a x) x + η x *ᵥ b) z).det ≠ 0 :=
    ae_all_iff.2 fun s => B.ae_regular hη hηc hηs
      (hH.comp ((hχ2 s).prodMk contDiffOn_id) fun z hz => ⟨trivial, hz⟩)
      (fun k z hz => by simp only [hχi _ k z hz, hc _ k z hz]) hΩo hΩi hΩD
  have hev : ∀ᶠ b : P → ℝ in 𝓝 0, (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ closure Ω,
      H t z + s • (η z *ᵥ b) = 0 → z ∈ Ω) ∧ (∀ s : Finset α, ∀ z ∈ Ω,
      J (fun _ => 0) (fun z => ∑ a ∈ s, χ a z) b z = 0 →
        (A.completedMatrix (J (fun _ => 0) (fun z => ∑ a ∈ s, χ a z) b) z).det ≠ 0) ∧
      ∀ s : Finset α, ∀ z ∈ Ω, J (fun _ => 1) (fun z => ∑ a ∈ s, χ a z) b z = 0 →
        (A.completedMatrix (J (fun _ => 1) (fun z => ∑ a ∈ s, χ a z) b) z).det ≠ 0 :=
    hfr'.and ((eventually_all.2 fun s => hend 0 (left_mem_Icc.2 zero_le_one) h₀ s).and
      (eventually_all.2 fun s => hend 1 (right_mem_Icc.2 zero_le_one) h₁ s))
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1 hev
  obtain ⟨b, hbV, hbmid⟩ : ∃ b ∈ V, ∀ s : Finset α, ∀ z ∈ Ω,
      H (∑ a ∈ s, χ a z) z + η z *ᵥ b = 0 →
        (A.completedMatrix (fun x => H (∑ a ∈ s, χ a x) x + η x *ᵥ b) z).det ≠ 0 := by
    by_contra! hnot
    refine (hVo.measure_pos volume ⟨0, hV0⟩).ne' (measure_mono_null (fun b hb => ?_)
      (ae_iff.1 hmid))
    obtain ⟨s, z, h1, h2, h3⟩ := hnot b hb
    exact fun h => h s z h1 h2 h3
  obtain ⟨hbfr, hb0, hb1⟩ := hV b hbV
  have hcomm : ∀ t s : ℝ, A.Commutes (fun z => H t z + s • (η z *ᵥ b)) D := fun t s k z hz => by
    simp only [hc t k z hz, hηc k z hz, ← mulVec_mulVec, mulVec_add, mulVec_smul]
  -- the ends move to their perturbations
  have hside : ∀ t₀ ∈ Icc (0 : ℝ) 1, (∀ s : Finset α, ∀ z ∈ Ω,
      J (fun _ => t₀) (fun z => ∑ a ∈ s, χ a z) b z = 0 →
        (A.completedMatrix (J (fun _ => t₀) (fun z => ∑ a ∈ s, χ a z) b) z).det ≠ 0) →
      A.orbitCount (H t₀) Ω = A.orbitCount (fun z => H t₀ z + η z *ᵥ b) Ω := fun t₀ ht₀ hb' => by
    have := B.orbitCount_eq_of_forall_regular hΩo hΩi hΩc hΩD
      (H := fun s z => H t₀ z + s • (η z *ᵥ b)) ?_ (hcomm t₀) (fun s hs => hbfr t₀ ht₀ s hs)
      hδ hχ hχi hχ0 hχI hχ1 hb'
    · simpa using this
    · exact (hH.comp (contDiff_const.prodMk contDiff_snd).contDiffOn
        fun q hq => ⟨trivial, hq.2⟩).add
        (contDiffOn_fst.smul ((contDiffOn_combination (η := η) hη).comp
          (contDiff_snd.prodMk contDiff_const).contDiffOn fun q hq => ⟨hq.2, trivial⟩))
  rw [hside 0 (left_mem_Icc.2 zero_le_one) hb0, hside 1 (right_mem_Icc.2 zero_le_one) hb1]
  refine B.orbitCount_eq_of_forall_regular hΩo hΩi hΩc hΩD
    (H := fun t z => H t z + η z *ᵥ b) ?_ (fun t => by simpa using hcomm t 1)
    (fun t ht z hz h0 => hbfr t ht 1 (right_mem_Icc.2 zero_le_one) z hz (by simpa using h0))
    hδ hχ hχi hχ0 hχI hχ1 hbmid
  exact hH.add ((contDiffOn_combination (η := η) hη).comp
    (contDiff_snd.prodMk contDiff_const).contDiffOn fun q hq => ⟨hq.2, trivial⟩)

end Canon.OrbitAtlas

end
