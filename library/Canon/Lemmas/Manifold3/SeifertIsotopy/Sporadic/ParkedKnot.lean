/-
A stretch of the knot parked in another sheet of its band.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.WidthStable

/-!
# Parked knots

On an interval of one period the knot leaves a left edge of the band a little, by a multiple `s`
of a profile, and so lies in one sheet there. It is isotopic to the old knot. For small `s` it is
regular where the old one is, its width has not grown, it has no critical height in a slab where
the old one has none, and it misses any given compact part of the strip that meets the edge away
from the interval.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.parkedCurve`, `Manifold3.SeifertIsotopy.Thin.parkedKnot`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsParking.exists_isotopic`
* `Manifold3.SeifertIsotopy.Thin.IsParking.eventually_heights`
* `Manifold3.SeifertIsotopy.Thin.IsParking.eventually_apart`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- The line `y = lam * u + ν` of the edge `x = -1` moved into the strip by `s * χ u`. -/
def parkedCurve (χ : ℝ → ℝ) (lam ν s u : ℝ) : ℝ × ℝ :=
  (-1 + s * χ u, lam * u + ν)

variable {M : Type*}

/-- The image of the moved line, repeated with period one from the window at `u₀`. -/
def parkedKnot (a : ℝ × ℝ → M) (χ : ℝ → ℝ) (lam ν u₀ s u : ℝ) : M :=
  a (parkedCurve χ lam ν s (inWindow u₀ u))

/-- The profile `χ` lives inside `(p, q)` in the window at `u₀`, and the line is an edge over the
knot. -/
structure IsParking (γ : ℝ → M) (α : ℕ) (a : ℝ × ℝ → M) (χ : ℝ → ℝ) (ν u₀ p q : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  mem : ∀ u, χ u ∈ Icc (0 : ℝ) 1
  support : ∀ u, χ u ≠ 0 → u ∈ Ioo p q
  lower : u₀ < p
  lt : p < q
  upper : q < u₀ + 1
  edge : ∀ u, a (-1, (α : ℝ)⁻¹ * u + ν) = γ u

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {γ : ℝ → M} {α : ℕ}
  {a : ℝ × ℝ → M} {h : M → ℝ} {χ : ℝ → ℝ} {ν u₀ p q : ℝ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Off the interval, and without moving, the curve is on the edge over the knot. -/
theorem IsParking.apply_edge (P : IsParking γ α a χ ν u₀ p q) {s u : ℝ}
    (hu : u ∉ Ioo p q ∨ s = 0) : a (parkedCurve χ (α : ℝ)⁻¹ ν s u) = γ u := by
  rw [← P.edge u, parkedCurve]
  rcases hu with hu | rfl
  · rw [not_not.1 (mt (P.support u) hu), mul_zero, add_zero]
  · rw [zero_mul, add_zero]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Outside the interval and its translates the parked knot is the knot. -/
theorem IsParking.parkedKnot_eq (P : IsParking γ α a χ ν u₀ p q) (hper : Periodic γ 1) {s u : ℝ}
    (hu : inWindow u₀ u ∉ Ioo p q ∨ s = 0) : parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s u = γ u := by
  rw [parkedKnot, P.apply_edge hu, apply_inWindow hper]

/-- The parked knot depends smoothly on both variables. -/
theorem IsParking.contMDiff_parkedKnot (P : IsParking γ α a χ ν u₀ p q) (B : IsBandMap γ α a) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun z : ℝ × ℝ => parkedKnot a χ (α : ℝ)⁻¹ ν u₀ z.1 z.2 := by
  intro z
  by_cases hz : inWindow u₀ z.2 ∈ Icc p q
  · set k : ℝ := (⌊z.2 - u₀⌋ : ℝ)
    have hw : inWindow u₀ z.2 = z.2 - k := rfl
    have hin : z.2 - k ∈ Ioo u₀ (u₀ + 1) :=
      ⟨P.lower.trans_le (hw ▸ hz.1), (hw ▸ hz.2).trans_lt P.upper⟩
    have hs : ContDiff ℝ ∞ fun w : ℝ × ℝ => parkedCurve χ (α : ℝ)⁻¹ ν w.1 (w.2 - k) :=
      (contDiff_const.add (contDiff_fst.mul (P.smooth.comp (contDiff_snd.sub contDiff_const)))
        ).prodMk ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).add contDiff_const)
    refine ((B.smooth.comp hs.contMDiff) z).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun w : ℝ × ℝ => w.2 - k) z := by fun_prop
    filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds hin)] with w hw'
    simp only [parkedKnot, comp_apply]
    congr 2
    have h1 := inWindow_add_int u₀ (w.2 - k) ⌊z.2 - u₀⌋
    rw [show w.2 - k + (⌊z.2 - u₀⌋ : ℝ) = w.2 by simp [k]] at h1
    rw [h1, inWindow_of_mem (Ioo_subset_Ico_self hw')]
  · have hev : ∀ᶠ w : ℝ × ℝ in 𝓝 z, inWindow u₀ w.2 ∉ Icc p q :=
      (continuous_snd.continuousAt (x := z)).eventually
        ((isClosed_setOf_inWindow_mem (u₀ := u₀) isCompact_Icc
          (Icc_subset_Ico_iff P.lt.le |>.2 ⟨P.lower.le, P.upper⟩)).isOpen_compl.mem_nhds hz)
    refine ((B.knot_smooth.comp contDiff_snd.contMDiff) z).congr_of_eventuallyEq
      (hev.mono fun w hw => ?_)
    exact P.parkedKnot_eq B.knot_period (Or.inl fun h' => hw (Ioo_subset_Icc_self h'))

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]

/-- **The parked knot is isotopic to the knot.** -/
theorem IsParking.exists_isotopic (P : IsParking γ α a χ ν u₀ p q)
    (o : Manifold.Orientation (𝓡 3) M) (B : IsBandMap γ α a) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      f ∘ γ = parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s := by
  set lam := (α : ℝ)⁻¹
  set N := {u | χ u ≠ 0}
  have hNI : closure N ⊆ Icc p q :=
    closure_minimal (fun u hu => Ioo_subset_Icc_self (P.support u hu)) isClosed_Icc
  have hlam : ContDiff ℝ ∞ fun u : ℝ => lam * u + ν :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  obtain ⟨f, hf, hfO, hfout⟩ := B.exists_isotopic_replace o (O := Ioo u₀ (u₀ + 1)) (N := N)
    (L := fun u => (-1, lam * u + ν)) (c := parkedCurve χ lam ν s) isOpen_Ioo
    (isCompact_Icc.of_isClosed_subset isClosed_closure hNI)
    (hNI.trans (Icc_subset_Ioo P.lower P.upper)) subset_rfl
    (contDiff_const.prodMk hlam).contDiffOn
    ((contDiff_const.add (contDiff_const.mul P.smooth)).prodMk hlam).contDiffOn
    (fun _ _ => Or.inr rfl) (fun u _ => P.edge u)
    (fun u _ hu => by simp [parkedCurve, not_not.1 hu])
    (fun u hu => by
      have h1 : 0 < χ u := (P.mem u).1.lt_of_ne' hu
      simp only [parkedCurve, abs_lt]
      constructor <;> nlinarith [hs.1, hs.2, (P.mem u).2])
    (fun u hu r hr k he => by
      have h2 := congrArg Prod.snd he
      simp only [parkedCurve, Prod.snd_add] at h2
      have hu' := P.support u hu
      have hr' := P.support r hr
      have h3 : u = r + ((α * k : ℤ) : ℝ) := by
        have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
        simp only [lam] at h2
        field_simp at h2
        push_cast
        linarith
      exact (eq_of_eq_add_int h3 (by linarith [hu'.2, hr'.1, P.upper, P.lower])
        (by linarith [hr'.2, hu'.1, P.upper, P.lower])).symm)
    (fun u _ h0 => by
      have hd : HasDerivAt (parkedCurve χ lam ν s) (s * deriv χ u, lam) u :=
        (((P.smooth.differentiable (by simp) u).hasDerivAt.const_mul s).const_add (-1)).prodMk
          (((hasDerivAt_id u).const_mul lam).add_const ν |>.congr_deriv (mul_one lam))
      rw [hd.deriv] at h0
      have := (Prod.ext_iff.1 h0).2
      simp only [lam, Prod.snd_zero, inv_eq_zero, Nat.cast_eq_zero] at this
      have := B.two_le
      omega)
  refine ⟨f, hf, funext fun u => ?_⟩
  show f (γ u) = _
  rw [← apply_inWindow B.knot_period u₀ u, parkedKnot]
  by_cases hu : inWindow u₀ u ∈ Ioo u₀ (u₀ + 1)
  · exact hfO _ hu
  · rw [hfout _ (inWindow_mem u₀ u) hu, P.apply_edge]
    exact Or.inl fun h => hu (Ioo_subset_Ioo P.lower.le P.upper.le h)

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) 1 M] in
/-- **The heights of a slightly parked knot.** It stays regular, no wider, without critical height
in the slab, and below a level under which the interval is. -/
theorem IsParking.eventually_heights (P : IsParking γ α a χ ν u₀ p q) (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hmorse : ∀ r, deriv (h ∘ γ) r = 0 → deriv (deriv (h ∘ γ)) r ≠ 0)
    (hreg : ∀ r, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ r) ≠ 0) {c d : ℝ}
    (hknot : ∀ r, h (γ r) ∈ Icc c d → deriv (h ∘ γ) r ≠ 0) {t : ℝ}
    (hlow : ∀ u ∈ Icc p q, h (γ u) < t) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (∀ r, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s r) ≠ 0) ∧
      HasFiniteExtrema (h ∘ parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s) ∧
      pairWidth (h ∘ parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s) ≤ pairWidth (h ∘ γ) ∧
      (∀ r, h (parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s r) ∈ Icc c d →
        deriv (h ∘ parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s) r ≠ 0) ∧
      ∀ u ∈ Icc p q, h (parkedKnot a χ (α : ℝ)⁻¹ ν u₀ s u) < t := by
  set K : ℝ × ℝ → M := fun z => parkedKnot a χ (α : ℝ)⁻¹ ν u₀ z.1 z.2
  have hK : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ K := P.contMDiff_parkedKnot B
  set G : ℝ × ℝ → ℝ := h ∘ K
  have hG : ContDiff ℝ ∞ G := (hh.comp hK).contDiff
  have hK0 : ∀ r, K (0, r) = γ r := fun r => P.parkedKnot_eq B.knot_period (Or.inr rfl)
  have hperK : ∀ s, Periodic (fun r => K (s, r)) 1 := fun s r => by
    show a (parkedCurve χ _ ν s (inWindow u₀ (r + 1))) = a (parkedCurve χ _ ν s (inWindow u₀ r))
    rw [← Int.cast_one (R := ℝ), inWindow_add_int]
  have hG0 : (fun r => G (0, r)) = h ∘ γ := funext fun r => congrArg h (hK0 r)
  have hd : ∀ s r, HasDerivAt (fun x => G (s, x)) (fderiv ℝ G (s, r) (0, 1)) r := fun s r =>
    (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r s).prodMk (hasDerivAt_id r))
  have hD : Continuous fun z => fderiv ℝ G z (0, 1) :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hper : ∀ s, Periodic (fun r => G (s, r)) 1 := fun s r => congrArg h (hperK s r)
  have hW := eventually_morse_pairWidth_le hG hper (by rw [hG0]; exact hmorse)
  rw [hG0] at hW
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (K (s, r)) ≠ 0 ∧ (G (s, r) ∈ Icc c d → fderiv ℝ G (s, r) (0, 1) ≠ 0) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r _ => ?_
    refine ((hK.continuous.continuousAt (x := ((0 : ℝ), r))).eventually
      ((isOpen_setOf_mfderiv_ne_zero hh).mem_nhds (by rw [mem_ofPred, hK0]; exact hreg r))).and ?_
    by_cases hm : G (0, r) ∈ Icc c d
    · refine (hD.continuousAt.eventually_ne ?_).mono fun z hz _ => hz
      rw [← (hd 0 r).deriv, hG0]
      exact hknot r (by rwa [show h (γ r) = G (0, r) from congrArg h (hK0 r).symm])
    · exact (hG.continuous.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hm)).mono
        fun z hz h' => absurd h' hz
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ Icc p q, G (s, u) < t :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      hG.continuous.continuousAt.eventually (gt_mem_nhds
        (show G (0, u) < t by rw [show G (0, u) = h (γ u) from congrArg h (hK0 u)]; exact hlow u hu))
  filter_upwards [hW, h1, h2] with s ⟨hm, hw⟩ hreg' hlow'
  refine ⟨fun r => ?_, (hasFiniteExtrema_of_morse (hG.comp (contDiff_const.prodMk contDiff_id))
    hm).1, hw, fun r hr => ?_, hlow'⟩
  · have h3 := (hreg' _ ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩).1
    rwa [show K (s, Int.fract r) = K (s, r) from apply_fract_of_periodic (hperK s) r] at h3
  · have hf : Int.fract r = r - (⌊r⌋ : ℝ) := rfl
    have he : ∀ x, G (s, x - ⌊r⌋) = G (s, x) := fun x => by
      simpa using (hper s).sub_int_mul_eq ⌊r⌋ (x := x)
    have h3 := (hreg' _ ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩).2 (by
      rw [hf, he]; exact hr)
    rw [← (hd s (Int.fract r)).deriv, hf] at h3
    show deriv (fun x => G (s, x)) r ≠ 0
    rwa [← deriv_comp_sub_const, funext he] at h3

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] in
/-- **The parked line misses compact sets of the strip** which meet the edge away from the
interval and its translates. -/
theorem IsParking.eventually_apart (P : IsParking γ α a χ ν u₀ p q) {S : Set (ℝ × ℝ)}
    (hS : IsCompact S)
    (hedge : ∀ θ, ((-1 : ℝ), θ) ∈ S → ∀ u ∈ Icc p q, ∀ k : ℤ, θ ≠ (α : ℝ)⁻¹ * u + ν + k) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ Icc p q, ∀ k : ℤ,
      parkedCurve χ (α : ℝ)⁻¹ ν s u + (0, (k : ℝ)) ∉ S := by
  set c : ℝ × ℝ → ℝ × ℝ := fun z => parkedCurve χ (α : ℝ)⁻¹ ν z.1 z.2
  have hc : Continuous c := (continuous_const.add (continuous_fst.mul
    (P.smooth.continuous.comp continuous_snd))).prodMk
    ((continuous_const.mul continuous_snd).add continuous_const)
  obtain ⟨R, hR⟩ := (hS.image continuous_snd).isBounded.subset_closedBall 0
  obtain ⟨R', hR'⟩ := ((isCompact_Icc (a := p) (b := q)).image (f := fun u => (α : ℝ)⁻¹ * u + ν)
    (by fun_prop)).isBounded.subset_closedBall 0
  set n := ⌈R + R'⌉
  have hn : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k ∈ Finset.Icc (-n) n, ∀ u ∈ Icc p q,
      c (s, u) + (0, (k : ℝ)) ∉ S := by
    rw [Finset.eventually_all]
    intro k _
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    have hck : ContinuousAt (fun z => c z + (0, (k : ℝ))) ((0 : ℝ), u) :=
      (hc.add continuous_const).continuousAt
    refine hck.eventually (hS.isClosed.isOpen_compl.mem_nhds fun hm => ?_)
    simp only [c, parkedCurve, zero_mul, add_zero, Prod.mk_add_mk] at hm
    exact hedge _ hm u hu k rfl
  filter_upwards [hn] with s hs u hu k hm
  refine hs k (Finset.mem_Icc.2 ?_) u hu hm
  have h1 := hR (mem_image_of_mem Prod.snd hm)
  have h2 := hR' (mem_image_of_mem (fun u => (α : ℝ)⁻¹ * u + ν) hu)
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le, parkedCurve, Prod.snd_add]
    at h1 h2
  have hk : |(k : ℝ)| ≤ (n : ℝ) :=
    le_trans (abs_le.2 ⟨by linarith, by linarith⟩) (Int.le_ceil (R + R'))
  exact abs_le.1 (by exact_mod_cast hk)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] in
/-- A closed curve crosses a level at which its height is regular finitely often. -/
theorem finite_range_inter_level (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1) {T : ℝ}
    (hT : ∀ r, h (γ r) = T → deriv (h ∘ γ) r ≠ 0) : (range γ ∩ h ⁻¹' {T}).Finite := by
  have hd : Differentiable ℝ (h ∘ γ) := (hh.comp hγ).contDiff.differentiable (by simp)
  have hfin : {r | r ∈ Icc (0 : ℝ) 1 ∧ h (γ r) = T}.Finite := by
    refine finite_setOf_of_isolated isCompact_Icc (isClosed_eq hd.continuous continuous_const)
      fun r hr => ?_
    filter_upwards [eventually_nhdsWithin_iff.1 ((hd r).hasDerivAt.eventually_ne
      (hT r hr) (c := T))] with r' hr' hrT
    exact by_contra fun hne => hr' hne hrT
  refine (hfin.image γ).subset ?_
  rintro x ⟨⟨r, rfl⟩, hr⟩
  refine ⟨Int.fract r, ⟨⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, ?_⟩,
    apply_fract_of_periodic hper r⟩
  rw [mem_preimage, mem_singleton_iff] at hr
  rw [apply_fract_of_periodic hper r, hr]

end Manifold3.SeifertIsotopy.Thin

end
