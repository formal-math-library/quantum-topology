import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.ArcSlots
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Product
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Runs
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible

/-!
# A band inside a transverse rim

A link that crosses a circle transversally meets a thin open band inside it in one arc for each
crossing point.

## Main results

* `Link.IsRimList.exists_hasEulerChar_band`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

/-- Just inside a transverse rim the link consists of as many arcs as it has points on the rim. -/
theorem Link.IsRimList.exists_hasEulerChar_band {L : Link} {c : ℝ × ℝ} {r : ℝ} {b : ℕ}
    {e : Fin b → PictureEnd} (he : L.IsRimList c r e) {a : ℝ} (ha : 0 ≤ a) (har : a < r) :
    ∃ ρ ∈ Ioo a r, HasEulerChar
      ↥(L.image ∩ cylinderOver (openRoundDisc c r \ roundDisc c ρ)) b := by
  let d2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2
  have hd2 : Continuous d2 := by fun_prop
  choose i s hs hspeed using fun j => he.1 j
  let Φ : Fin b → ℝ → EuclideanSpace ℝ (Fin 3) := fun j u => L.curve (i j) (s j + u)
  have hΦ : ∀ j, Continuous (Φ j) := fun j =>
    (L.smooth (i j)).continuous.comp (continuous_const_add (s j))
  have hΦ0 : ∀ j, Φ j 0 = (e j).1 := fun j => by simp [Φ, hs j]
  have he0 : ∀ j, d2 (Φ j 0) = r ^ 2 := fun j => by
    rw [hΦ0]
    exact le_antisymm (he.mem_roundDisc j) (not_lt.1 (he.notMem_openRoundDisc j))
  let g : Fin b → ℝ → ℝ := fun j u => d2 (Φ j u)
  have hg : ∀ j, HasStrictDerivAt (g j) (2 * L.radialSpeed c (i j) (s j)) 0 := fun j => by
    let f : ℝ → ℝ := fun v => d2 (L.curve (i j) v)
    have hf : ContDiff ℝ 1 f := by
      have hcv : ContDiff ℝ 1 (L.curve (i j)) := (L.smooth (i j)).of_le (by simp)
      have h₀ := contDiff_euclidean.1 hcv 0
      have h₁ := contDiff_euclidean.1 hcv 1
      exact ((h₀.sub contDiff_const).pow 2).add ((h₁.sub contDiff_const).pow 2)
    have hd := ((L.contDiff_shadow (i j)).differentiable (by simp) (s j)).hasDerivAt
    have h₁ : HasDerivAt (fun u => (L.shadow (i j) u).1) (deriv (L.shadow (i j)) (s j)).1 (s j) :=
      hd.fst
    have h₂ : HasDerivAt (fun u => (L.shadow (i j) u).2) (deriv (L.shadow (i j)) (s j)).2 (s j) :=
      hd.snd
    have hdf : HasDerivAt f (2 * L.radialSpeed c (i j) (s j)) (s j) := by
      refine (((h₁.sub_const c.1).fun_pow 2).add ((h₂.sub_const c.2).fun_pow 2)).congr_deriv ?_
      simp only [Link.radialSpeed]
      push_cast
      ring
    have hgf : HasDerivAt (g j) (2 * L.radialSpeed c (i j) (s j)) 0 := by
      have := HasDerivAt.comp_const_add (s j) 0 (by simpa using hdf)
      exact this
    exact (hf.comp (contDiff_const.add contDiff_id)).contDiffAt.hasStrictDerivAt'
      hgf one_ne_zero
  have hne : ∀ j, 2 * L.radialSpeed c (i j) (s j) ≠ 0 := fun j =>
    mul_ne_zero two_ne_zero (hspeed j).1
  have hdist : Function.Injective fun j => (e j).1 := fun j k h =>
    he.injective_shadow (ha.trans_lt har) (congrArg (fun x => (x 0, x 1)) h)
  obtain ⟨δ, hδ, hinj⟩ : ∃ δ > 0, ∀ u ∈ Icc (-δ) δ, ∀ v ∈ Icc (-δ) δ, ∀ j k,
      (g j u = g k v → j = k → u = v) ∧ (Φ j u = Φ k v → j = k) := by
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), ∀ j k,
        (g j q.1 = g k q.2 → j = k → q.1 = q.2) ∧ (Φ j q.1 = Φ k q.2 → j = k) := by
      refine eventually_all.2 fun j => eventually_all.2 fun k => ?_
      rcases eq_or_ne j k with rfl | hjk
      · have h := (hg j).eventually_left_inverse (hne j)
        rw [nhds_prod_eq]
        filter_upwards [h.prod_mk h] with q hq
        exact ⟨fun hgq _ => hq.1.symm.trans ((congrArg _ hgq).trans hq.2), fun _ => rfl⟩
      · have hopen : IsOpen {q : ℝ × ℝ | Φ j q.1 ≠ Φ k q.2} :=
          isOpen_ne_fun ((hΦ j).comp continuous_fst) ((hΦ k).comp continuous_snd)
        filter_upwards [hopen.mem_nhds (show Φ j 0 ≠ Φ k 0 by
          rw [hΦ0, hΦ0]; exact hdist.ne hjk)] with q hq
        exact ⟨fun _ h => absurd h hjk, fun h => absurd h hq⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε / 2, half_pos hε, fun u hu v hv => hball (y := (u, v)) ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs, Real.dist_0_eq_abs]
    constructor <;> rw [abs_lt] <;> constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  obtain ⟨ρ, hρ, hlevel⟩ : ∃ ρ ∈ Ioo a r, ∀ τ ∈ Ioo (ρ ^ 2) (r ^ 2),
      (∀ j, τ ∈ g j '' Icc (-δ) δ) ∧ ∀ x ∈ L.image, d2 x = τ →
        ∃ j, ∃ u ∈ Icc (-δ) δ, Φ j u = x := by
    have hsurj : ∀ᶠ τ in 𝓝 (r ^ 2), ∀ j, τ ∈ g j '' Icc (-δ) δ := eventually_all.2 fun j => by
      have h := (hg j).map_nhds_eq (hne j)
      rw [show g j 0 = r ^ 2 from he0 j] at h
      rw [← h]
      exact image_mem_map (Icc_mem_nhds (by linarith) hδ)
    have hcov : ∀ᶠ τ in 𝓝 (r ^ 2), ∀ m, ∀ v ∈ Icc (0 : ℝ) 1, d2 (L.curve m v) = τ →
        ∃ j, ∃ u ∈ Icc (-δ) δ, Φ j u = L.curve m v := by
      refine eventually_all.2 fun m =>
        isCompact_Icc.eventually_forall_of_forall_eventually fun v _ => ?_
      by_cases hv : d2 (L.curve m v) = r ^ 2
      · obtain ⟨j, hj⟩ := he.2.1 m v hv
        obtain ⟨rfl, n, hn⟩ := L.eq_imp _ _ _ _ ((hs j).trans hj)
        have hcont : Tendsto (fun z : ℝ × ℝ => z.2 - s j - n) (𝓝 (r ^ 2, v)) (𝓝 0) := by
          have : Continuous fun z : ℝ × ℝ => z.2 - s j - (n : ℝ) := by fun_prop
          simpa [hn] using this.tendsto (r ^ 2, v)
        filter_upwards [hcont (Icc_mem_nhds (show -δ < 0 by linarith) hδ)] with z hz _
        refine ⟨j, z.2 - s j - n, hz, ?_⟩
        show L.curve (i j) (s j + (z.2 - s j - n)) = L.curve (i j) z.2
        rw [show s j + (z.2 - s j - n) = z.2 - n by ring]
        simpa using (L.periodic (i j)).sub_int_mul_eq n (x := z.2)
      · have hopen : IsOpen {z : ℝ × ℝ | d2 (L.curve m z.2) ≠ z.1} :=
          isOpen_ne_fun (hd2.comp ((L.smooth m).continuous.comp continuous_snd)) continuous_fst
        filter_upwards [hopen.mem_nhds hv] with z hz h using absurd h hz
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hsurj.and hcov)
    obtain ⟨ρ, hρ, hρε⟩ : ∃ ρ ∈ Ioo a r, r ^ 2 - ε < ρ ^ 2 := by
      have hpow : Tendsto (fun x : ℝ => x ^ 2) (𝓝[<] r) (𝓝 (r ^ 2)) :=
        ((continuous_pow 2).tendsto r).mono_left nhdsWithin_le_nhds
      obtain ⟨ρ, hρ, hρ'⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsLT har)
        (hpow.eventually (eventually_gt_nhds (show r ^ 2 - ε < r ^ 2 by linarith))))
      exact ⟨ρ, hρ, hρ'⟩
    refine ⟨ρ, hρ, fun τ hτ => ?_⟩
    have hτε : dist τ (r ^ 2) < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2]
    refine ⟨(hball hτε).1, fun x hx hxτ => ?_⟩
    obtain ⟨m, v, rfl⟩ := L.exists_eq_curve hx
    have hper : L.curve m (Int.fract v) = L.curve m v := by
      rw [Int.fract]
      simpa using (L.periodic m).sub_int_mul_eq ⌊v⌋ (x := v)
    rw [← hper] at hxτ ⊢
    exact (hball hτε).2 m _ ⟨Int.fract_nonneg v, (Int.fract_lt_one v).le⟩ hxτ
  let Φ' : Icc (-δ) δ × Fin b → EuclideanSpace ℝ (Fin 3) := fun q => Φ q.2 q.1
  have hΦ' : Continuous Φ' :=
    (continuous_prod_of_discrete_right (f := Φ')).2 fun j =>
      (hΦ j).comp continuous_subtype_val
  let Ψ : Icc (-δ) δ × Fin b → ℝ × Fin b := fun q => (d2 (Φ' q), q.2)
  have hΨ : Topology.IsEmbedding Ψ := by
    refine ((hd2.comp hΦ').prodMk continuous_snd).isClosedEmbedding (fun q q' h => ?_)
      |>.isEmbedding
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext (Subtype.ext ((hinj _ q.1.2 _ q'.1.2 q.2 q'.2).1 h₁ h₂)) h₂
  have hemb : Topology.IsEmbedding Φ' := by
    refine hΦ'.isClosedEmbedding (fun q q' h => ?_) |>.isEmbedding
    have h₂ : q.2 = q'.2 := (hinj _ q.1.2 _ q'.1.2 q.2 q'.2).2 h
    exact Prod.ext (Subtype.ext ((hinj _ q.1.2 _ q'.1.2 q.2 q'.2).1
      (show d2 (Φ' q) = d2 (Φ' q') by rw [h]) h₂)) h₂
  let P : Set (Icc (-δ) δ × Fin b) := {q | d2 (Φ' q) ∈ Ioo (ρ ^ 2) (r ^ 2)}
  have hN : Φ' '' P = L.image ∩ cylinderOver (openRoundDisc c r \ roundDisc c ρ) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨L.mem_image_curve _ _, hq.2, not_le.2 hq.1⟩
    · rintro ⟨hx, hlt, hgt⟩
      have hτ : d2 x ∈ Ioo (ρ ^ 2) (r ^ 2) := ⟨not_le.1 hgt, hlt⟩
      obtain ⟨j, u, hu, rfl⟩ := (hlevel _ hτ).2 x hx rfl
      exact ⟨(⟨u, hu⟩, j), hτ, rfl⟩
  have hΨP : Ψ '' P = Ioo (ρ ^ 2) (r ^ 2) ×ˢ univ := by
    ext ⟨τ, j⟩
    constructor
    · rintro ⟨q, hq, hq'⟩
      rw [← hq']
      exact ⟨hq, trivial⟩
    · rintro ⟨hτ, -⟩
      obtain ⟨u, hu, rfl⟩ := (hlevel τ hτ).1 j
      exact ⟨(⟨u, hu⟩, j), hτ, rfl⟩
  have : ContractibleSpace ↥(Ioo (ρ ^ 2) (r ^ 2)) := (convex_Ioo _ _).contractibleSpace
    (nonempty_Ioo.2 (pow_lt_pow_left₀ hρ.2 (ha.trans hρ.1.le) two_ne_zero))
  have hbase : HasEulerChar (↥(Ioo (ρ ^ 2) (r ^ 2)) × Fin b) b := by
    simpa using (hasEulerChar_of_contractible (X := ↥(Ioo (ρ ^ 2) (r ^ 2)))).prod_finite (Fin b)
  refine ⟨ρ, hρ, ?_⟩
  rw [← hN]
  exact hbase.of_homeomorph ((((hΨ.homeomorphImage P).trans
    (Homeomorph.setCongr hΨP)).trans ((Homeomorph.Set.prod _ _).trans
      ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _)))).symm.trans
        (hemb.homeomorphImage P))

end Canon

end
