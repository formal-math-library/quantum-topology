/-
The Pontryagin numbers of the framings of an alternating sum are affine.
-/
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberExists
import Canon.Lemmas.Manifold.Pontryagin.SphereFilling
import Canon.Lemmas.Manifold.TranslationFilling
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.FamilyPieces
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.MemberFraming
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.BoxLocality
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.MemberGluing
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.StepData
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# The framing numbers of an alternating sum

The framings of the manifolds of an alternating sum of Y-graphs are filled at infinity by one
frame of a small ball.  The difference of the Pontryagin numbers of such a framing and of the
framing of the manifold is a sum of boxes, one for each surgered member, and a box is that of the
member alone.  So the numbers are affine in the subfamily and their alternating sum vanishes for at
least two members, provided the handles of each surgery have the difference of the signatures.

## Main results

* `Manifold3.KKT.sum_neg_one_pow_card_mul_eq_zero`: alternating sums of affine functions.
* `Manifold3.KKT.GluedFamily.exists_sub_eq_sum`: the numbers are affine.
* `Manifold3.KKT.GluedFamily.exists_asymptoticNumber_sum_eq_zero`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Function Filter
open scoped Manifold ContDiff Topology Real
open BordismPresentation.Signature.HandleCobordism (HasSignatureDifference exists_stepData_sub_eq
  box)

noncomputable section

namespace Manifold3.KKT

open Manifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ

/-- An alternating sum over all subfamilies of a function which ignores one member vanishes. -/
theorem sum_neg_one_pow_card_mul_eq_zero_of_insert {d : ℕ} {f : Finset (Fin d) → ℝ} (j : Fin d)
    (hf : ∀ s, j ∉ s → f (insert j s) = f s) :
    ∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card * f s = 0 := by
  classical
  have hu : (Finset.univ : Finset (Finset (Fin d))) =
      (insert j (Finset.univ.erase j) : Finset (Fin d)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ j), Finset.powerset_univ]
  rw [hu, Finset.sum_powerset_insert (Finset.notMem_erase j _), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hj : j ∉ t := fun h => Finset.notMem_erase j _ (Finset.mem_powerset.1 ht h)
  rw [Finset.card_insert_of_notMem hj, hf t hj, pow_succ]
  ring

/-- **The alternating sum of an affine function of at least two members vanishes.** -/
theorem sum_neg_one_pow_card_mul_eq_zero {d : ℕ} (hd : 2 ≤ d) {f : Finset (Fin d) → ℝ} (a : ℝ)
    (c : Fin d → ℝ) (hf : ∀ s, f s = a + ∑ i ∈ s, c i) :
    ∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card * f s = 0 := by
  classical
  have hind : ∀ s : Finset (Fin d), ∑ i ∈ s, c i = ∑ i, if i ∈ s then c i else 0 := fun s => by
    simp
  simp only [hf, hind, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [sum_neg_one_pow_card_mul_eq_zero_of_insert (f := fun _ => a) ⟨0, by omega⟩ fun _ _ => rfl,
    zero_add, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨j, hj⟩ := exists_ne i
  exact sum_neg_one_pow_card_mul_eq_zero_of_insert (f := fun s => if i ∈ s then c i else 0) j
    fun s _ => by simp [Ne.symm hj]

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → V₃ → M.carrier} {U : Fin d → Set M.carrier}

/-- A filled framing is the framing on the piece of a set which misses the filled ball. -/
theorem eq_of_isFilledFraming_of_mem_piece {s : Finset (Fin d)}
    {N : BordismB.ClosedOrientedManifold 3}
    (G : ParallelGluing M.orientation (memberTubes κ) (memberSet S s) N.orientation)
    {e : E₃ → M.carrier} {ρ : ℝ} {h : E₃ → E₃ ≃ₗ[ℝ] E₃}
    {σ σ' : (p : N.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hfill : IsFilledFraming (G.map ∘ e) ρ h σ σ') {O : Set M.carrier}
    (hO : Disjoint O (e '' Metric.closedBall 0 ρ))
    (hcore : ∀ w ∈ Metric.closedBall (0 : E₃) ρ,
      e w ∉ coresOn (memberTubes κ) (memberSet S s))
    {y : N.carrier} (hy : y ∈ G.piece O) : σ' y = σ y := by
  refine hfill.1 y ?_
  rintro ⟨w, hw, he⟩
  rcases hy with ⟨x, hx, rfl⟩ | ⟨c, hc, -, t, rfl⟩
  · exact disjoint_left.1 hO (G.injOn_map (hcore w hw) hx.2 he ▸ hx.1) (mem_image_of_mem e hw)
  · exact G.tube_notMem c hc t ⟨e w, hcore w hw, he⟩

namespace GluedFamily

variable {O' : Fin d → Set M.carrier} (P : GluedFamily κ O') {τ : (p : M.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  (D : MemberTurns κ U τ) (hU : Pairwise fun i j => Disjoint (U i) (U j))
  (hD : D.support = P.support)
  (hsurg : ∀ s : Finset (Fin d), Clasper.IsTubeSurgery M.orientation
    (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (P.manifold s).orientation)

open Classical in
include hU hD in
/-- **The numbers are affine.**  The difference of the numbers of the filled framings is a sum of
one term for each surgered member. -/
theorem exists_sub_eq_sum [Nonempty M.carrier]
    (hσ : ∀ s, HasSignatureDifference ((P.gluing s).isFramedSurgeryGluing_memberSet (hsurg s)))
    {e : E₃ → M.carrier} {ρ r : ℝ} {h : E₃ → E₃ ≃ₗ[ℝ] E₃}
    (hend : IsEndParametrisation M.orientation e) (hρr : ρ < r) (hr1 : r ≤ 1)
    (he : ∀ i, ∀ w ∈ Metric.ball (0 : E₃) 1, e w ∉ P.support i)
    {T : (p : M.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {q : ℝ}
    (hfill : IsFilledFraming e ρ h τ T) (hT : IsFramingNumber M.orientation T q)
    {T' : ∀ s, (p : (P.manifold s).carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {q' : Finset (Fin d) → ℝ}
    (hfill' : ∀ s, IsFilledFraming ((P.gluing s).map ∘ e) ρ h (D.framing (P.gluing s)) (T' s))
    (hT' : ∀ s, IsFramingNumber (P.manifold s).orientation (T' s) (q' s)) :
    ∃ c : Fin d → ℝ, ∀ s, q' s = q + ∑ i ∈ s, c i := by
  have : ∀ s, Nonempty (P.manifold s).carrier := fun s => ⟨(P.gluing s).map (e 0)⟩
  have hball : Metric.closedBall (0 : E₃) ρ ⊆ Metric.ball 0 1 :=
    (Metric.closedBall_subset_ball hρr).trans (Metric.ball_subset_ball hr1)
  have hcore : ∀ (s : Finset (Fin d)), ∀ w ∈ Metric.closedBall (0 : E₃) ρ,
      e w ∉ coresOn (memberTubes κ) (memberSet S s) := fun s w hw hc => by
    obtain ⟨p, -, t, hpt⟩ := mem_coresOn.1 hc
    exact he p.1 w (hball hw) (hpt ▸ P.tube_mem p t 0 (by simp))
  have hec : IsClosed (e '' Metric.closedBall 0 ρ) :=
    ((isCompact_closedBall (0 : E₃) ρ).image_of_continuousOn fun w hw =>
      (hend.1 ⟨w, hball hw⟩).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  let O : Fin d → Set M.carrier := fun i => O' i ∩ (e '' Metric.closedBall 0 ρ)ᶜ
  have hO : ∀ i, IsOpen (O i) := fun i => (P.isOpen_nbhd i).inter hec.isOpen_compl
  have hOball : ∀ i, Disjoint (O i) (e '' Metric.closedBall 0 ρ) := fun i =>
    disjoint_compl_left.mono_left inter_subset_right
  have hOU : Pairwise fun i j => Disjoint (O i) (O j) := fun i j hij =>
    (P.disjoint_nbhd hij).mono inter_subset_left inter_subset_left
  have hsupp : ∀ i, P.support i ⊆ O i := fun i x hx => ⟨P.support_subset i hx,
    fun ⟨w, hw, hwx⟩ => he i w (hball hw) (hwx.symm ▸ hx)⟩
  have : LocallyCompactSpace M.carrier :=
    ChartedSpace.locallyCompactSpace E₃ M.carrier
  choose B hB hKB hBO using fun i =>
    exists_compact_between (P.isCompact_support i) (hO i) (hsupp i)
  have htube : ∀ (p : memberCores S) (w : Circle × ℂ), ‖w.2‖ < 1 →
      memberTubes κ p (Complex.arg (w.1 : ℂ), w.2) ∈ P.support p.1 := fun p w hw =>
    P.tube_mem p _ _ hw.le
  -- the data of each surgery
  let J : ∀ s : Finset (Fin d), s → Set (memberSet S s) := fun s k => {p | p.1.1 = k.1}
  have hstep : ∀ s, ∃ Z : BordismPresentation.Signature.HandleCobordism.StepData
      ((P.gluing s).isFramedSurgeryGluing_memberSet (hsurg s)) T (T' s) (⋃ k : s, B k.1),
      q' s - q = ∑ k : s, Z.boxIntegral
        (box ((P.gluing s).isFramedSurgeryGluing_memberSet (hsurg s)) (B k.1) (J s k)) := by
    intro s
    set G := P.gluing s
    refine exists_stepData_sub_eq (K := ⋃ k : s, P.support k.1)
      (V := fun k : s => O k.1) _ hT (hT' s)
      (isClosed_iUnion_of_finite fun k => (P.isCompact_support k.1).isClosed)
      (fun k => hB k.1) (fun k => hO k.1) (fun k => hBO k.1)
      (fun k l hkl => hOU fun h => hkl (Subtype.ext h)) (iUnion_mono fun k => hKB k.1) ?_ ?_
      (fun p => ⟨⟨p.1.1, p.2⟩, rfl⟩) ?_ (hσ s)
    · rintro x hx
      obtain ⟨p, z, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨⟨p.1.1, p.2⟩, htube p.1 (z, 0) (by simp)⟩
    · rintro k p hp w hw
      exact interior_subset (hKB k.1 ((show p.1.1 = k.1 from hp) ▸ htube p.1 w hw))
    · intro x hx v
      have hxs : ∀ i ∈ s, x ∉ D.support i := fun i hi hxi =>
        hx (mem_iUnion.2 ⟨⟨i, hi⟩, hD ▸ hxi⟩)
      have hxc : x ∉ coresOn (memberTubes κ) (memberSet S s) := fun hc => by
        obtain ⟨p, hp, t, hpt⟩ := mem_coresOn.1 hc
        exact hxs p.1 hp (hpt ▸ D.tube_mem p t 0 (by simp))
      by_cases hxe : x ∈ e '' Metric.closedBall 0 ρ
      swap
      · rw [hfill.1 x hxe, (hfill' s).1 _ fun ⟨w, hw, hwx⟩ =>
          hxe ⟨w, hw, G.injOn_map (hcore s w hw) hxc hwx⟩]
        exact D.framing_map G hU hxs v
      obtain ⟨w, hw, rfl⟩ := hxe
      refine ((hfill' s).2 w hw v).trans ?_
      rw [hfill.2 w hw v]
      have hchain := mfderiv_comp w
        ((G.contMDiffAt_map (hcore s w hw)).mdifferentiableAt (by simp))
        ((hend.1 ⟨w, hball hw⟩).mdifferentiableAt (by simp))
      exact DFunLike.congr_fun hchain (h w v)
  choose Z hZ using hstep
  refine ⟨fun i => (Z {i}).boxIntegral
    (box ((P.gluing {i}).isFramedSurgeryGluing_memberSet (hsurg {i})) (B i) univ), fun s => ?_⟩
  rw [← Finset.sum_coe_sort s, show q' s = q + (q' s - q) by ring, hZ s]
  refine congrArg (q + ·) (Finset.sum_congr rfl fun k _ => ?_)
  obtain ⟨i, hi⟩ := k
  let G := P.gluing s
  let G' := P.gluing {i}
  let ι' : memberSet S ({i} : Finset (Fin d)) → memberSet S s := fun p =>
    ⟨p.1, by
      have hp := mem_memberSet.1 p.2
      rw [Finset.mem_singleton] at hp
      exact mem_memberSet.2 (by rw [hp]; exact hi)⟩
  have hmem : ∀ p : memberSet S ({i} : Finset (Fin d)), p.1.1 = i := fun p =>
    Finset.mem_singleton.1 (mem_memberSet.1 p.2)
  have hrange : range ι' = J s ⟨i, hi⟩ := by
    ext p
    constructor
    · rintro ⟨p', rfl⟩
      exact hmem p'
    · intro hp
      exact ⟨⟨p.1, mem_memberSet.2 (Finset.mem_singleton.2 hp)⟩, rfl⟩
  have hBi : ∀ (t : Finset (Fin d)), (⋃ k : t, B k.1) ∩ O i ⊆ B i := by
    rintro t x ⟨hx, hxO⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    by_contra hxB
    have hki : k.1 ≠ i := fun h => hxB (h ▸ hk)
    exact disjoint_left.1 (hOU hki) (hBO k.1 hk) hxO
  have hsep : ∀ j, (j ∈ s ↔ j ∈ ({i} : Finset (Fin d))) ∨ Disjoint (O i) (D.support j) :=
    fun j => by
      rcases eq_or_ne j i with rfl | hji
      · exact .inl (by simp [hi])
      · exact .inr ((hOU hji.symm).mono_right (hD ▸ hsupp j))
  have hIJ := D.disjoint_coresOn (s := s) (s' := {i}) hsep
  rw [← hrange]
  refine BordismPresentation.Signature.HandleCobordism.StepData.boxIntegral_eq (Z s) (Z {i})
    (e := ι') (fun p p' h => Subtype.ext (congrArg (fun a : memberSet S s => a.1) h))
    (fun p => rfl) ?_ ?_ (hO i) (hB i).isClosed (hBO i) (hBi s) (hBi {i})
    (tr := G.transfer G') (fun x _ hx => G.transfer_map G' fun hc => hx ?_) ?_ ?_
  · intro p w hw
    have h := htube p.1 w hw
    rw [hmem p] at h
    exact hsupp i h
  · intro p hp w hw hmemO
    have hne : p.1.1 ≠ i := fun h => hp (hrange ▸ h)
    exact disjoint_left.1 (hOU hne) (hsupp _ (htube p.1 w hw)) hmemO
  · obtain ⟨p, hp, t, hpt⟩ := mem_coresOn.1 hc
    refine mem_iUnion.2 ⟨⟨p, hp⟩, Circle.exp t, ?_⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    show memberTubes κ p (Complex.arg (Circle.exp t : ℂ), 0) = x
    rw [hk]
    exact ((periodic_memberTubes (hsurg s) hp 0).int_mul k t).trans hpt
  · intro p z
    exact G.transfer_tube G' (ι' p).2 p.2 _ _
  · intro y hy
    have hyp : y ∈ G.piece (O i) := by
      rcases hy with ⟨x, hxO, hxc, rfl⟩ | ⟨p, z, rfl⟩
      · refine G.map_mem_piece hxO fun hc => hxc ?_
        obtain ⟨p, hp, t, hpt⟩ := mem_coresOn.1 hc
        refine mem_iUnion.2 ⟨⟨p, hp⟩, Circle.exp t, ?_⟩
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
        show memberTubes κ p (Complex.arg (Circle.exp t : ℂ), 0) = x
        rw [hk]
        exact ((periodic_memberTubes (hsurg s) hp 0).int_mul k t).trans hpt
      · refine Or.inr ⟨p.1, (ι' p).2, range_subset_iff.2 fun t => hsupp i ?_, _, rfl⟩
        have h := P.tube_mem p.1 t 0 (by simp)
        rw [hmem p] at h
        exact h
    refine ⟨(((G.contMDiffOn_transfer G' hIJ (hO i)) y hyp).contMDiffAt
      ((G.isOpen_piece (hO i)).mem_nhds hyp)).mdifferentiableAt (by simp), fun v => ?_⟩
    rw [eq_of_isFilledFraming_of_mem_piece G' (hfill' {i}) (hOball i) (hcore {i})
        (G.transfer_mem_piece G' hIJ hyp),
      eq_of_isFilledFraming_of_mem_piece G (hfill' s) (hOball i) (hcore s) hyp]
    exact (D.framing_transfer G hU G' (hO i) hsep hyp v).symm

include hU hD in
/-- **The framings have numbers whose alternating sum vanishes.** -/
theorem exists_asymptoticNumber_sum_eq_zero
    (hσ : ∀ [Nonempty M.carrier] (s : Finset (Fin d)),
      HasSignatureDifference ((P.gluing s).isFramedSurgeryGluing_memberSet (hsurg s)))
    {e : E₃ → M.carrier} {r : ℝ} (hτ : IsStandardAtInfinity M.orientation e r τ)
    (he : ∀ i, ∀ w ∈ Metric.ball (0 : E₃) 1, e w ∉ P.support i) :
    ∃ p : Finset (Fin d) → ℝ,
      (∀ s, IsAsymptoticFramingNumber (P.manifold s).orientation ((P.gluing s).map ∘ e) r
        (D.framing (P.gluing s)) (p s)) ∧
      (2 ≤ d → ∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card * p s = 0) := by
  have : Nonempty M.carrier := ⟨e 0⟩
  obtain ⟨φ, e₀, hφ, he₀, hφi, hei, hr, hglue, ho⟩ := exists_translationChart
  obtain ⟨τ₀, -, -, hτ₀, hs₀, -⟩ := exists_filledTranslations hφ he₀ hφi hei hr hglue ho
  have hr0 : 0 < r := hτ.2.1
  set a : ℝ := min r (1 / 2)
  have ha : 0 < a := lt_min hr0 (by norm_num)
  have hρr : a / 2 < r := (half_lt_self ha).trans_le (min_le_left _ _)
  have hstd : ∀ s, IsStandardAtInfinity (P.manifold s).orientation ((P.gluing s).map ∘ e) r
      (D.framing (P.gluing s)) := fun s =>
    D.isStandardAtInfinity_framing (P.gluing s) hU hτ
      fun i _ w hw => hD ▸ he i w hw
  obtain ⟨T, hfill, hF, hfr⟩ := hτ.exists_isFilledFraming_capFrame (half_pos ha) hρr
  choose T' hfill' hF' hfr' using fun s =>
    (hstd s).exists_isFilledFraming_capFrame (half_pos ha) hρr
  obtain ⟨T₀, hfill₀, hF₀, hfr₀⟩ :=
    (hs₀.of_eqOn hs₀.1 ha (min_le_right _ _) fun _ _ => rfl).exists_isFilledFraming_capFrame
      (half_pos ha) (half_lt_self ha)
  obtain ⟨q, hq⟩ := exists_isFramingNumber hF hfr
  choose q' hq' using fun s => exists_isFramingNumber (hF' s) (hfr' s)
  obtain ⟨q₀, hq₀⟩ := exists_isFramingNumber hF₀ hfr₀
  obtain ⟨c, hc⟩ := P.exists_sub_eq_sum D hU hD hsurg hσ hτ.1 hρr hτ.2.2.1 he hfill hq hfill' hq'
  refine ⟨fun s => q' s - q₀, fun s => ⟨hstd s, a / 2, capFrame (a / 2), e₀, φ, τ₀, T₀, T' s,
    q' s, q₀, half_pos ha, hρr, hs₀.1, hφ, hφi, hr, fun w hw _ => hglue w hw, hτ₀, hfill' s,
    hfill₀, hq' s, hq₀, rfl⟩, fun hd => ?_⟩
  exact sum_neg_one_pow_card_mul_eq_zero hd (q - q₀) c fun s => by rw [hc s]; ring

end GluedFamily

end Manifold3.KKT

end
