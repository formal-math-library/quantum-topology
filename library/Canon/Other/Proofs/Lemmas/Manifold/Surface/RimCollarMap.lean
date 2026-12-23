import Canon.Other.Proofs.Lemmas.Manifold.Surface.RimCollar
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Maps of surface parts that respect the collars of their rims

A part with a compact collared rim is pushed off its rim along the collar, keeping the path classes
between rim points up to the segments of the collar. So a homeomorphism of two such parts along the
rims can be changed, keeping the path classes between rim points, to one that is the product map on
the collars near the rims.

## Main results

* `Canon.RimCollar.exists_push`
* `Canon.RimCollar.exists_homeomorph_collar`
-/

noncomputable section

open Set Function Filter Topology
open scoped unitInterval
open Path.Homotopic (Quotient)

namespace Canon

variable {Y R : Type*} [TopologicalSpace Y] [TopologicalSpace R] {κ : R × ℝ → Y} {Q : Set Y}

/-- Homotopic paths read with other names of their ends. -/
private theorem homotopic_of_eq {X : Type*} [TopologicalSpace X] {a b a' b' : X} {p q : Path a b}
    {p' q' : Path a' b'} (hp : ∀ t, p t = p' t) (hq : ∀ t, q t = q' t) (h : p.Homotopic q) :
    p'.Homotopic q' := by
  obtain rfl : a = a' := p.source.symm.trans ((hp 0).trans p'.source)
  obtain rfl : b = b' := p.target.symm.trans ((hp 1).trans p'.target)
  rwa [← Path.ext (funext hp), ← Path.ext (funext hq)]

/-- The part pushed off its rim: a homotopy from the identity to an embedding onto the part less
the lowest unit of the collar, along the lines of the collar. -/
theorem RimCollar.exists_push [T2Space Y] [CompactSpace R] (h : RimCollar κ Q) (hQ : IsCompact Q) :
    ∃ (φ : C(Q, Q)) (H : ContinuousMap.Homotopy (ContinuousMap.id Q) φ), IsEmbedding φ ∧
      (∀ p, (φ (h.rimIncl p) : Y) = κ (p, 1)) ∧
      (∀ p (s : I), (H (s, h.rimIncl p) : Y) = κ (p, s)) ∧
      (∀ y : Q, (y : Y) ∈ κ '' (univ ×ˢ Icc (0 : ℝ) 1) ∨ y ∈ range φ) ∧
      ∀ y p t, (φ y : Y) = κ (p, t) → t ≤ 1 → t = 1 ∧ y = h.rimIncl p := by
  classical
  let ψ : ℝ → ℝ → ℝ := fun s t => t + s * max 0 (1 - t / 2)
  have hψ2 : ∀ s t, 2 ≤ t → ψ s t = t := fun s t ht => by
    show t + s * max 0 (1 - t / 2) = t
    rw [max_eq_left (by linarith), mul_zero, add_zero]
  have hψ0 : ∀ s : I, ∀ t, 0 ≤ t → 0 ≤ ψ s t := fun s t ht =>
    add_nonneg ht (mul_nonneg s.2.1 (le_max_left _ _))
  have hψmono : StrictMono (ψ 1) := fun a b hab => by
    have : max 0 (1 - a / 2) - max 0 (1 - b / 2) ≤ (b - a) / 2 := by
      rcases max_cases 0 (1 - a / 2) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases max_cases 0 (1 - b / 2) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> linarith
    show a + 1 * _ < b + 1 * _
    linarith
  let e : R × ℝ ≃ₜ range κ := h.isOpenEmbedding.isEmbedding.toHomeomorph
  have he : ∀ q (hq : κ q ∈ range κ), e.symm ⟨κ q, hq⟩ = q := fun q hq =>
    e.symm_apply_eq.2 (Subtype.ext rfl)
  let F : I × Q → Y := fun z => if hy : (z.2 : Y) ∈ range κ then
    κ ((e.symm ⟨z.2, hy⟩).1, ψ z.1 (e.symm ⟨z.2, hy⟩).2) else z.2
  have hFκ : ∀ (s : I) q (hq : κ q ∈ Q), F (s, ⟨κ q, hq⟩) = κ (q.1, ψ s q.2) := fun s q hq => by
    show dite _ _ _ = _
    rw [dif_pos (mem_range_self q), he]
  have hFout : ∀ (s : I) (y : Q), (y : Y) ∉ range κ → F (s, y) = y := fun s y hy => dif_neg hy
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : (z.2 : Y) ∈ range κ
    · have hU : IsOpen {z : I × Q | (z.2 : Y) ∈ range κ} := h.isOpenEmbedding.isOpen_range.preimage
        (continuous_subtype_val.comp continuous_snd)
      refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hU.mem_nhds hz)
      have hco : Continuous fun w : {z : I × Q | (z.2 : Y) ∈ range κ} =>
          e.symm ⟨(w.1.2 : Y), w.2⟩ := e.symm.continuous.comp (by fun_prop)
      have hs : Continuous fun w : {z : I × Q | (z.2 : Y) ∈ range κ} => (w.1.1 : ℝ) := by fun_prop
      have hψc : Continuous fun w : {z : I × Q | (z.2 : Y) ∈ range κ} =>
          ψ w.1.1 (e.symm ⟨(w.1.2 : Y), w.2⟩).2 :=
        (continuous_snd.comp hco).add (hs.mul (continuous_const.max
          (continuous_const.sub ((continuous_snd.comp hco).div_const 2))))
      exact (h.isOpenEmbedding.continuous.comp ((continuous_fst.comp hco).prodMk hψc)).congr
        fun w => by
          obtain ⟨⟨u, y, hy'⟩, q, hq : κ q = y⟩ := w
          subst hq
          exact (congrArg κ (by simp [he])).trans (hFκ u q hy').symm
    · have hK : IsClosed (κ '' (univ ×ˢ Icc (0 : ℝ) 2)) :=
        ((isCompact_univ.prod isCompact_Icc).image h.isOpenEmbedding.continuous).isClosed
      refine ((continuous_subtype_val.comp continuous_snd).continuousAt (x := z)).congr ?_
      filter_upwards [(hK.isOpen_compl.preimage
        (continuous_subtype_val.comp continuous_snd)).mem_nhds
          (fun h' => hz (image_subset_range _ _ h'))] with w hw
      obtain ⟨s, y, hy⟩ := w
      by_cases hyr : y ∈ range κ
      · obtain ⟨⟨p, t⟩, rfl⟩ := hyr
        rw [hFκ, hψ2 s t (le_of_not_ge fun ht =>
          hw ⟨(p, t), ⟨mem_univ _, (h.mem_iff _).1 hy, ht⟩, rfl⟩)]
        rfl
      · rw [hFout s ⟨y, hy⟩ hyr]
        rfl
  have hFQ : ∀ z, F z ∈ Q := by
    rintro ⟨s, y, hy⟩
    by_cases hyr : y ∈ range κ
    · obtain ⟨q, rfl⟩ := hyr
      rw [hFκ, h.mem_iff]
      exact hψ0 s _ ((h.mem_iff q).1 hy)
    · rw [hFout s ⟨y, hy⟩ hyr]
      exact hy
  let φ : C(Q, Q) := ⟨fun y => ⟨F (1, y), hFQ _⟩,
    (hFc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hφκ : ∀ q (hq : κ q ∈ Q), (φ ⟨κ q, hq⟩ : Y) = κ (q.1, ψ 1 q.2) := fun q hq => hFκ 1 q hq
  have hφi : Injective φ := fun y z hyz => by
    have hyz' : F (1, y) = F (1, z) := congrArg Subtype.val hyz
    obtain ⟨y, hy⟩ := y
    obtain ⟨z, hz⟩ := z
    by_cases hyr : y ∈ range κ <;> by_cases hzr : z ∈ range κ
    · obtain ⟨q, rfl⟩ := hyr
      obtain ⟨q', rfl⟩ := hzr
      rw [hFκ, hFκ] at hyz'
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.isOpenEmbedding.injective hyz')
      exact Subtype.ext (congrArg κ (Prod.ext h1 (hψmono.injective h2)))
    · obtain ⟨q, rfl⟩ := hyr
      rw [hFκ, hFout _ ⟨z, hz⟩ hzr] at hyz'
      exact absurd ⟨_, hyz'⟩ hzr
    · obtain ⟨q, rfl⟩ := hzr
      rw [hFκ, hFout _ ⟨y, hy⟩ hyr] at hyz'
      exact absurd ⟨_, hyz'.symm⟩ hyr
    · rw [hFout _ ⟨y, hy⟩ hyr, hFout _ ⟨z, hz⟩ hzr] at hyz'
      exact Subtype.ext hyz'
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  refine ⟨φ, ⟨⟨fun z => ⟨F z, hFQ z⟩, hFc.subtype_mk _⟩, fun y => Subtype.ext ?_, fun y => rfl⟩,
    (φ.continuous.isClosedEmbedding hφi).isEmbedding, fun p => ?_, fun p s => ?_, fun y => ?_,
    fun y p t hyt ht => ?_⟩
  · show F (0, y) = y
    by_cases hyr : (y : Y) ∈ range κ
    · obtain ⟨y, hy⟩ := y
      obtain ⟨q, rfl⟩ := hyr
      rw [hFκ]
      simp [ψ]
    · exact hFout 0 y hyr
  · show (φ ⟨κ (p, 0), _⟩ : Y) = _
    rw [hφκ]
    simp [ψ]
  · show F (s, ⟨κ (p, 0), _⟩) = _
    rw [hFκ]
    simp [ψ]
  · obtain ⟨y, hy⟩ := y
    by_cases hyr : y ∈ range κ
    · obtain ⟨⟨p, t⟩, rfl⟩ := hyr
      by_cases ht : t ≤ 1
      · exact .inl ⟨(p, t), ⟨mem_univ _, (h.mem_iff _).1 hy, ht⟩, rfl⟩
      · refine .inr ?_
        rcases le_total 2 t with h2 | h2
        · exact ⟨⟨κ (p, t), hy⟩, Subtype.ext (by rw [hφκ, hψ2 1 t h2])⟩
        · have hu : 0 ≤ 2 * (t - 1) := by linarith [not_le.1 ht]
          refine ⟨⟨κ (p, 2 * (t - 1)), (h.mem_iff _).2 hu⟩, Subtype.ext ?_⟩
          rw [hφκ]
          show κ (p, 2 * (t - 1) + 1 * max 0 (1 - 2 * (t - 1) / 2)) = κ (p, t)
          rw [max_eq_right (by linarith)]
          ring_nf
    · exact .inr ⟨⟨y, hy⟩, Subtype.ext (hFout 1 ⟨y, hy⟩ hyr)⟩
  · obtain ⟨y, hy⟩ := y
    by_cases hyr : y ∈ range κ
    · obtain ⟨⟨p', u⟩, rfl⟩ := hyr
      rw [hφκ] at hyt
      obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 (h.isOpenEmbedding.injective hyt)
      have hu := (h.mem_iff _).1 hy
      have h1 : (1 : ℝ) ≤ ψ 1 u := (le_of_eq (by simp [ψ])).trans (hψmono.monotone hu)
      have ht1 : t = 1 := le_antisymm ht (h1.trans_eq h2)
      obtain rfl : u = 0 := hψmono.injective (h2.trans (ht1.trans (by simp [ψ])))
      exact ⟨ht1, rfl⟩
    · exact absurd ⟨_, ((hFout 1 ⟨y, hy⟩ hyr).symm.trans hyt).symm⟩ hyr

variable {Y' R' : Type*} [TopologicalSpace Y'] [TopologicalSpace R'] {κ' : R' × ℝ → Y'}
  {Q' : Set Y'}

/-- The product map on the collars near the rims, continued by a map of the pushed parts. -/
private theorem exists_glue [T2Space Y] [CompactSpace R] (h : RimCollar κ Q)
    (h' : RimCollar κ' Q') (hQ : IsCompact Q) {φ : C(Q, Q)} {φ' : C(Q', Q')} (hφe : IsEmbedding φ)
    (hφ' : ∀ p, (φ' (h'.rimIncl p) : Y') = κ' (p, 1))
    (hcov : ∀ y : Q, (y : Y) ∈ κ '' (univ ×ˢ Icc (0 : ℝ) 1) ∨ y ∈ range φ)
    (hback : ∀ y p t, (φ y : Y) = κ (p, t) → t ≤ 1 → t = 1 ∧ y = h.rimIncl p)
    (b : C(R, R')) (g : C(Q, Q')) (hg : ∀ p, g (h.rimIncl p) = h'.rimIncl (b p)) :
    ∃ G : C(Q, Q'), (∀ y, G (φ y) = φ' (g y)) ∧
      ∀ p t (ht : t ∈ Icc (0 : ℝ) 1), G ⟨κ (p, t), (h.mem_iff _).2 ht.1⟩ =
        ⟨κ' (b p, t), (h'.mem_iff _).2 ht.1⟩ := by
  classical
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  let S := {q : R × ℝ // q.2 ∈ Icc (0 : ℝ) 1}
  let c : C(S, Q) := ⟨fun q => ⟨κ q.1, (h.mem_iff _).2 q.2.1⟩,
    (h.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hce : IsEmbedding c := .of_comp c.continuous continuous_subtype_val
    (h.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal)
  have hcovc : ∀ y : Q, y ∈ range c ∨ y ∈ range φ := fun y => (hcov y).imp_left
    fun ⟨q, ⟨_, hq⟩, hqy⟩ => ⟨⟨q, hq⟩, Subtype.ext hqy⟩
  let f : Q → Q' := fun y => if hy : y ∈ range c then
      ⟨κ' (b hy.choose.1.1, hy.choose.1.2), (h'.mem_iff _).2 hy.choose.2.1⟩
    else φ' (g ((hcovc y).resolve_left hy).choose)
  have hfc : ∀ q : S, f (c q) = ⟨κ' (b q.1.1, q.1.2), (h'.mem_iff _).2 q.2.1⟩ := fun q => by
    have hq : c q ∈ range c := mem_range_self q
    simp only [f, dif_pos hq, hce.injective hq.choose_spec]
  have hfφ : ∀ y, f (φ y) = φ' (g y) := fun y => by
    by_cases hy : φ y ∈ range c
    · obtain ⟨q, hq⟩ := hy
      obtain ⟨ht, rfl⟩ := hback y q.1.1 q.1.2 (congrArg Subtype.val hq).symm q.2.2
      rw [← hq, hfc, hg]
      exact Subtype.ext ((congrArg (fun s => κ' (b q.1.1, s)) ht).trans (hφ' _).symm)
    · simp only [f, dif_neg hy, hφe.injective ((hcovc (φ y)).resolve_left hy).choose_spec]
  have hS : IsCompact {q : R × ℝ | q.2 ∈ Icc (0 : ℝ) 1} := by
    convert (isCompact_univ (X := R)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ext q
    simp
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hcc : IsClosed (range c) := (isCompact_range c.continuous).isClosed
  have h1 : ContinuousOn f (range c) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have := hce.toHomeomorph.symm
    rw [← hce.toHomeomorph.comp_continuous_iff']
    exact ((h'.isOpenEmbedding.continuous.comp
      (((b.continuous.comp continuous_fst).prodMk continuous_snd).comp
        continuous_subtype_val)).subtype_mk fun q : S => (h'.mem_iff _).2 q.2.1).congr
      fun q => (hfc q).symm
  have h2 : ContinuousOn f (range φ) := by
    rw [continuousOn_iff_continuous_domRestrict, ← hφe.toHomeomorph.comp_continuous_iff']
    exact (φ'.continuous.comp g.continuous).congr fun y => (hfφ y).symm
  have hfcont : Continuous f := by
    rw [← continuousOn_univ, show (univ : Set Q) = range c ∪ range φ from
      (eq_univ_of_forall hcovc).symm]
    exact h1.union_of_isClosed h2 hcc (isCompact_range φ.continuous).isClosed
  exact ⟨⟨f, hfcont⟩, hfφ, fun p t ht => hfc ⟨(p, t), ht⟩⟩

/-- A homeomorphism of two parts along their rims can be changed, keeping the path classes
between rim points, to one that is the product map on the collars near the rims. -/
theorem RimCollar.exists_homeomorph_collar [T2Space Y] [T2Space Y'] [CompactSpace R]
    [CompactSpace R'] (h : RimCollar κ Q) (h' : RimCollar κ' Q') (hQ : IsCompact Q)
    (hQ' : IsCompact Q') (b : R ≃ₜ R') (g : Q ≃ₜ Q')
    (hg : ∀ p, g (h.rimIncl p) = h'.rimIncl (b p)) :
    ∃ (G : Q ≃ₜ Q') (hG : ∀ p, G (h.rimIncl p) = h'.rimIncl (b p)),
      (∀ p t (ht : t ∈ Icc (0 : ℝ) 1), (G ⟨κ (p, t), (h.mem_iff _).2 ht.1⟩ : Y') = κ' (b p, t)) ∧
      ∀ p q γ, quotientHomeomorphEquiv G (hG p) (hG q) γ =
        quotientHomeomorphEquiv g (hg p) (hg q) γ := by
  obtain ⟨φ, H, hφe, hφ, hH, hcov, hback⟩ := h.exists_push hQ
  obtain ⟨φ', H', hφe', hφ', hH', hcov', hback'⟩ := h'.exists_push hQ'
  have hgs : ∀ p, g.symm (h'.rimIncl p) = h.rimIncl (b.symm p) := fun p => by
    rw [g.symm_apply_eq, hg, b.apply_symm_apply]
  obtain ⟨G, hGφ, hGc⟩ := exists_glue h h' hQ hφe hφ' hcov hback (b : C(R, R')) (g : C(Q, Q')) hg
  obtain ⟨K, hKφ, hKc⟩ := exists_glue h' h hQ' hφe' hφ hcov' hback' (b.symm : C(R', R))
    (g.symm : C(Q', Q)) hgs
  have hKG : ∀ y, K (G y) = y := fun y => by
    rcases hcov y with ⟨⟨p, t⟩, ⟨-, ht⟩, hy⟩ | ⟨z, rfl⟩
    · obtain ⟨y, hy'⟩ := y
      obtain rfl : κ (p, t) = y := hy
      exact ((congrArg K (hGc p t ht)).trans (hKc (b p) t ht)).trans (Subtype.ext (by simp))
    · rw [hGφ, hKφ]
      simp
  have hGK : ∀ y, G (K y) = y := fun y => by
    rcases hcov' y with ⟨⟨p, t⟩, ⟨-, ht⟩, hy⟩ | ⟨z, rfl⟩
    · obtain ⟨y, hy'⟩ := y
      obtain rfl : κ' (p, t) = y := hy
      exact ((congrArg G (hKc p t ht)).trans (hGc (b.symm p) t ht)).trans (Subtype.ext (by simp))
    · rw [hKφ, hGφ]
      simp
  let Gh : Q ≃ₜ Q' := ⟨⟨G, K, hKG, hGK⟩, G.continuous, K.continuous⟩
  have hG : ∀ p, Gh (h.rimIncl p) = h'.rimIncl (b p) := fun p => hGc p 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨Gh, hG, fun p t ht => congrArg Subtype.val (hGc p t ht), fun p q γ => ?_⟩
  induction γ using Path.Homotopic.Quotient.ind with | mk α => ?_
  let α₁ : Path (h'.rimIncl (b p)) (h'.rimIncl (b q)) :=
    (α.map Gh.continuous).cast (hG p).symm (hG q).symm
  let α₀ : Path (h'.rimIncl (b p)) (h'.rimIncl (b q)) :=
    (α.map g.continuous).cast (hg p).symm (hg q).symm
  let V : ∀ r, Path (h'.rimIncl r) (φ' (h'.rimIncl r)) := fun r => H'.evalAt (h'.rimIncl r)
  have hV : ∀ (r : R) (t : I), G (H.evalAt (h.rimIncl r) t) = V (b r) t := fun r t => by
    show G (H (t, h.rimIncl r)) = H' (t, h'.rimIncl (b r))
    rw [show H (t, h.rimIncl r) = ⟨κ (r, t), (h.mem_iff _).2 t.2.1⟩ from Subtype.ext (hH r t),
      hGc r t t.2]
    exact Subtype.ext (hH' (b r) t).symm
  have h0 : (α₀.trans (V (b q))).Homotopic ((V (b p)).trans (α₀.map φ'.continuous)) :=
    homotopic_of_eq (fun t => rfl) (fun t => rfl) (Path.Homotopic.map_trans_evalAt H' α₀)
  have h1 : (α₁.trans (V (b q))).Homotopic ((V (b p)).trans (α₀.map φ'.continuous)) := by
    refine homotopic_of_eq (fun t => ?_) (fun t => ?_)
      ((Path.Homotopic.map_trans_evalAt H α).map G)
    · simp only [Path.map_coe, comp_apply, Path.trans_apply]
      split_ifs
      · rfl
      · exact hV q _
    · simp only [Path.map_coe, comp_apply, Path.trans_apply]
      split_ifs
      · exact hV p _
      · exact hGφ _
  have h01 := Path.Homotopic.Quotient.eq.2 (h1.trans h0.symm)
  simp only [Path.Homotopic.Quotient.mk_trans] at h01
  have := congrArg (fun r => Quotient.trans r (Path.Homotopic.Quotient.mk (V (b q))).symm) h01
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at this
  exact this

end Canon

end
