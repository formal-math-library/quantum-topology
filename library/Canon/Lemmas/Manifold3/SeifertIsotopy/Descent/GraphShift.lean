/-
Shifting a graph along the second coordinate of a chart by an isotopy.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.CableCore
import Canon.Lemmas.Manifold3.SeifertIsotopy.RadialStretch
import Canon.Lemmas.Topology.SpaceShear
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

/-!
# Shifts of graphs

In an open set of a product with the line, embedded openly in a space, a compact graph over the
first factor is moved onto another one by an isotopy of the space when the vertical segments
between them stay in the open set.

## Main results

* `Manifold3.SeifertIsotopy.exists_isotopicThrough_graph_shift`
-/

open Set Function Filter Topology
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The shifts from `p` to a continuous `q` depend continuously on all their parameters. -/
theorem continuous_shiftProfile {X : Type*} [TopologicalSpace X] {p q R s : X → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hR : Continuous R) (hs : Continuous s)
    (hpR : ∀ x, p x ∈ Ioo 0 (R x)) :
    Continuous fun x => shiftProfile (p x) (q x) (R x) (s x) :=
  hs.add ((hq.sub hp).mul (continuous_const.max ((hs.div hp fun x => (hpR x).1.ne').min
    ((hR.sub hs).div (hR.sub hp) fun x => (sub_pos.2 (hpR x).2).ne'))))

/-- **Shifts of graphs.** If `κ` is a compact set over which the segments from the graph of `lam`
to the graph of `tau` lie in an open set `Ω` of `P × ℝ`, then for an open embedding `e` of `Ω` in
`M` an isotopy of `M` carries the point over `(p, lam p)` to that over `(p, tau p)`. -/
theorem exists_isotopicThrough_graph_shift {P M : Type*} [TopologicalSpace P] [T2Space P]
    [LocallyCompactSpace P] [NormalSpace P] [TopologicalSpace M] [T2Space M] {Ω : Set (P × ℝ)}
    (hΩ : IsOpen Ω) {e : Ω → M} (he : IsOpenEmbedding e) {κ : Set P} (hκ : IsCompact κ)
    {lam tau : P → ℝ} (hlam : ContinuousOn lam κ) (htau : Continuous tau)
    (hseg : ∀ p ∈ κ, ∀ l ∈ uIcc (lam p) (tau p), (p, l) ∈ Ω) :
    ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ h 1 ∧ ∀ x : Ω, (x : P × ℝ).1 ∈ κ →
      (x : P × ℝ).2 = lam (x : P × ℝ).1 →
        ∃ y : Ω, (y : P × ℝ) = ((x : P × ℝ).1, tau (x : P × ℝ).1) ∧ h (e x) = e y := by
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq hκ.isClosed
    ⟨κ.domRestrict lam, hlam.domRestrict⟩
  have hLκ : ∀ p ∈ κ, L p = lam p := fun p hp => congrArg (fun f : C(κ, ℝ) => f ⟨p, hp⟩) hL
  -- the swept set with a margin
  let Φ : P × ℝ × ℝ → P × ℝ := fun a => (a.1, L a.1 + a.2.1 * (tau a.1 - L a.1) + a.2.2)
  have hΦ : Continuous Φ := by fun_prop
  obtain ⟨δ, hδ, N, hN, hκN, hNΩ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∃ N : Set P, IsOpen N ∧ κ ⊆ N ∧
      ∀ p ∈ N, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-δ) δ, Φ (p, θ, s) ∈ Ω := by
    obtain ⟨U, V, hU, hV, hκU, hseg', hUV⟩ := generalized_tube_lemma hκ
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_singleton (x := (0 : ℝ))))
      (hΩ.preimage hΦ) (by
        rintro ⟨p, θ, s⟩ ⟨hp, hθ, rfl : s = 0⟩
        refine hseg p hp _ ?_
        simp only [hLκ p hp, add_zero]
        rw [← segment_eq_uIcc, segment_eq_image']
        exact ⟨θ, hθ, rfl⟩)
    obtain ⟨U', V', -, hV', hIU, h0V, hUV'⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ))) hV hseg'
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hV'.mem_nhds (h0V (mem_singleton 0)))
    refine ⟨δ, hδ, U, hU, hκU, fun p hp θ hθ s hs => hUV (mk_mem_prod hp (hUV' ⟨hIU hθ, hball ?_⟩))⟩
    rwa [Real.closedBall_eq_Icc, zero_sub, zero_add]
  obtain ⟨S, hS, hκS, hSN⟩ := exists_compact_between hκ hN hκN
  obtain ⟨ψ, hψ1, hψ0, -, hψI⟩ := exists_continuous_one_zero_of_isCompact hκ
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hκS)
  -- the shift
  let lo : P → ℝ := fun p => min (L p) (tau p) - δ
  let R : P → ℝ := fun p => |tau p - L p| + 2 * δ
  let u : P → ℝ := fun p => L p - lo p
  let v : I → P → ℝ := fun t p => u p + t * ψ p * (tau p - L p)
  have hu : ∀ p, u p ∈ Ioo 0 (R p) ∧ u p + (tau p - L p) ∈ Ioo 0 (R p) := fun p => by
    simp only [u, lo, R, mem_Ioo]
    rcases le_total (L p) (tau p) with h | h
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hv : ∀ t p, v t p ∈ Ioo 0 (R p) := fun t p => by
    obtain ⟨h1, h2⟩ := hu p
    have hw : (t : ℝ) * ψ p ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg t.2.1 (hψI p).1, mul_le_one₀ t.2.2 (hψI p).1 (hψI p).2⟩
    have := (convex_Ioo (0 : ℝ) (R p)) h1 h2 (sub_nonneg.2 hw.2) hw.1 (by ring)
    convert this using 1
    simp only [v, smul_eq_mul]
    ring
  have hLc : Continuous L := L.continuous
  have hψcont : Continuous ψ := ψ.continuous
  have hloc : Continuous lo := (hLc.min htau).sub continuous_const
  have hRc : Continuous R := ((htau.sub hLc).abs).add continuous_const
  have huc : Continuous u := hLc.sub hloc
  let G : I × (P × ℝ) → P × ℝ := fun a =>
    (a.2.1, lo a.2.1 + shiftProfile (u a.2.1) (v a.1 a.2.1) (R a.2.1) (a.2.2 - lo a.2.1))
  let G' : I × (P × ℝ) → P × ℝ := fun a =>
    (a.2.1, lo a.2.1 + shiftProfile (v a.1 a.2.1) (u a.2.1) (R a.2.1) (a.2.2 - lo a.2.1))
  have hGG : ∀ t x, G' (t, G (t, x)) = x ∧ G (t, G' (t, x)) = x := fun t x => by
    constructor <;> simp only [G, G'] <;> refine Prod.ext rfl ?_ <;>
      simp [shiftProfile_shiftProfile, (hu x.1).1, hv t x.1]
  have hGc : Continuous G := (continuous_fst.comp continuous_snd).prodMk
    ((hloc.comp (continuous_fst.comp continuous_snd)).add (continuous_shiftProfile
      (by fun_prop) (by simp only [v]; fun_prop) (by fun_prop) (by fun_prop)
      fun a => (hu a.2.1).1))
  -- the compact support
  set C : Set (P × ℝ) := Φ '' (S ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-δ) δ) with hCdef
  have hC : IsCompact C := (hS.prod (isCompact_Icc.prod isCompact_Icc)).image hΦ
  have hCΩ : C ⊆ Ω := by
    rintro _ ⟨⟨p, θ, s⟩, ⟨hp, hθ, hs⟩, rfl⟩
    exact hNΩ p (hSN hp) θ hθ s hs
  have hfix : ∀ t, ∀ x ∉ C, G (t, x) = x := fun t x hx => by
    rcases em (x.1 ∈ interior S) with hS' | hS'
    · have hout : x.2 - lo x.1 ≤ 0 ∨ R x.1 ≤ x.2 - lo x.1 := by
        by_contra! h
        refine hx ?_
        obtain ⟨θ, hθ, s, hs, he'⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-δ) δ,
            x.2 = L x.1 + θ * (tau x.1 - L x.1) + s := by
          rcases le_total (L x.1) (tau x.1) with hle | hle
          · simp only [lo, R, min_eq_left hle, abs_of_nonneg (sub_nonneg.2 hle)] at h
            obtain ⟨θ, hθ, he'⟩ :=
              exists_mem_Icc_abs_sub_le hδ.le hle (t := x.2) (by linarith) (by linarith)
            exact ⟨θ, hθ, _, abs_le.1 he', by ring⟩
          · simp only [lo, R, min_eq_right hle, abs_of_nonpos (sub_nonpos.2 hle)] at h
            obtain ⟨θ, hθ, he'⟩ :=
              exists_mem_Icc_abs_sub_le hδ.le hle (t := x.2) (by linarith) (by linarith)
            refine ⟨1 - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, _, abs_le.1 he', by ring⟩
        exact ⟨(x.1, θ, s), ⟨interior_subset hS', hθ, hs⟩, Prod.ext rfl he'.symm⟩
      refine Prod.ext rfl ?_
      simp only [G, shiftProfile_of_notMem (hu x.1).1 hout]
      ring
    · refine Prod.ext rfl ?_
      simp [G, v, hψ0 hS', shiftProfile]
  have hinj : ∀ t, Injective fun x => G (t, x) := fun t x y h => by
    have := congrArg (fun z => G' (t, z)) h
    simpa [(hGG t x).1, (hGG t y).1] using this
  have hmem : ∀ t, ∀ x ∈ Ω, G (t, x) ∈ Ω := fun t x hx => by
    by_cases h : G (t, x) ∈ C
    · exact hCΩ h
    · rwa [show G (t, x) = x from hinj t (hfix t _ h)]
  have hmem' : ∀ t, ∀ x ∈ Ω, G' (t, x) ∈ Ω := fun t x hx => by
    by_cases h : G' (t, x) ∈ C
    · exact hCΩ h
    · have := hfix t _ h
      rw [(hGG t x).2] at this
      rwa [← this]
  let GΩ : I × Ω → Ω := fun a => ⟨G (a.1, (a.2 : P × ℝ)), hmem a.1 _ a.2.2⟩
  obtain ⟨h, hh, hhe, -⟩ := exists_isotopicThrough_of_supported he (G := GΩ)
    ((hGc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
    (fun t => ⟨fun x y hxy => Subtype.ext (hinj t (congrArg Subtype.val hxy)),
      fun y => ⟨⟨G' (t, (y : P × ℝ)), hmem' t _ y.2⟩, Subtype.ext (hGG t _).2⟩⟩)
    (fun x => Subtype.ext (Prod.ext rfl (by simp [GΩ, G, v, shiftProfile])))
    (K := Subtype.val ⁻¹' C) (IsInducing.subtypeVal.isCompact_preimage' hC (by simpa using hCΩ))
    (fun t x hx => Subtype.ext (hfix t _ hx))
  refine ⟨h, hh, fun x hxκ hx => ?_⟩
  refine ⟨GΩ (1, x), Prod.ext rfl ?_, hhe x⟩
  obtain ⟨hu1, -⟩ := hu (x : P × ℝ).1
  have hψx : ψ (x : P × ℝ).1 = 1 := hψ1 hxκ
  simp only [GΩ, G]
  rw [show (x : P × ℝ).2 - lo (x : P × ℝ).1 = u (x : P × ℝ).1 by rw [hx, ← hLκ _ hxκ],
    shiftProfile_of_le hu1 ⟨hu1.1.le, le_rfl⟩, div_mul_cancel₀ _ hu1.1.ne']
  simp [v, u, hψx]

end Manifold3.SeifertIsotopy

end
