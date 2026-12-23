/-
The index of a holomorphic current of flat data.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.Flat.TubeIndex
import Canon.Lemmas.EmbeddedContact.Index.TwoFormsChern
import Canon.Lemmas.EmbeddedContact.Index.TwoFormsIntersection
import Canon.Lemmas.EmbeddedContact.IndexLimits.MultiplePoints
import Canon.Lemmas.EmbeddedContact.IndexLimits.OtherFrame
import Canon.Lemmas.EmbeddedContact.Nearby.Cylinders
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatOrbits
import Canon.Lemmas.SeibergWitten.VortexSurface.ShortOrbits

/-!
# The index of a current of flat data

The contact form `α'` and its tamed structure are flat near the short closed orbits of the contact
form `α`. The index of a current for `α'` is computed with the indices of the closed orbits for `α`.
The relative numbers of the surfaces are the same for both forms, and the indices of the orbits are
those of the linear flows of the flat data.

## Main results

* `EmbeddedContact.HasOrbitIndex.exists_of_isFrameOn`: a closed orbit has indices in all frames.
* `SeibergWitten.VortexSurface.IsFlatPath.exists_orbit_eq_of_isTamedCurrent`: the closed orbits at
  the ends of a current.
* `SeibergWitten.VortexSurface.IsFlatPath.exists_eq_of_hasTamedIndex`: **the index of a current** of
  flat data.
-/

open EmbeddedContact EmbeddedContact.Flat Manifold Manifold3 MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

/-- **The indices of a closed orbit** exist in all frames if they exist in one. -/
theorem EmbeddedContact.HasOrbitIndex.exists_of_isFrameOn {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hψ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M))
    {C : Set M} (hψC : IsFrameOn α ψ' C) {k : ℕ} {n : ℤ} (h : HasOrbitIndex α J ψ C k n) :
    ∃ n', HasOrbitIndex α J ψ' C k n' := by
  obtain ⟨hk, hψ, -, -, -, φ, γ, T, hφ, hγ, rfl, hn, -⟩ := h
  refine ⟨_, hk, hψC, fun y hy => (hJ.2.2.2 y _ (hψC y hy).1).2 (hψC y hy).2,
    hψ'.continuous.continuousOn, fun y _ => (IsSmoothEndomorphism.continuousAt_apply hJ.1
      hψ'.continuous.continuousAt).continuousWithinAt, φ, γ, T, hφ, hγ, rfl, fun v hv => ?_, rfl⟩
  have hx : γ 0 ∈ range γ := mem_range_self 0
  have hγT : φ (k * T) (γ 0) = γ 0 := by
    rw [flow_trajectory hα hφ hγ.2.1, add_zero, (hγ.2.2.1.nat_mul k).eq]
  have h1 := frameCoord_mul_framedFlow hα hJ hφ hψ hψC hx (t := k * T) (hγT.symm ▸ hx) v
  rw [hv, hγT] at h1
  exact (mul_eq_zero.1 (hn _ h1.symm)).resolve_left
    (frameCoord_ne_zero hα hJ (hψ _ hx) (hψC _ hx).1 (hψC _ hx).2)

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {L : ℝ}
  {ι : Type*} [Fintype ι] {T : ι → LinearTube (P.frame 0)}

omit [Fintype ι] in
/-- The core of a tube as the range of a path. -/
private theorem orbit_eq_range (i : ι) : (T i).orbit = range fun t => T i (t, 0) := by
  ext y
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p.1, by rw [← h, ← (hp : p.2 = 0)]⟩, fun ⟨t, h⟩ => ⟨(t, 0), rfl, h⟩⟩

omit [Fintype ι] in
/-- **The closed orbits at the ends of a current** of flat data are cores of tubes. -/
theorem IsFlatPath.exists_orbit_eq_of_isTamedCurrent (hα : IsContactForm o α)
    (hP : IsFlatPath P o α α' v L T) {p m : Set Y →₀ ℕ} (hpα : IsOrbitSet α p)
    (hp : action α p < L) {𝒞 : Set (ℝ × Y) →₀ ℕ}
    (h : IsTamedCurrent α' (leftMul (P.isLocalFrameOn 0) v) p m 𝒞) :
    action α' p < L ∧ action α' m < L ∧ ∀ C ∈ p.support ∪ m.support, ∃ i, (T i).orbit = C := by
  have hα' : IsContactForm o α' := hP.isReebFrame.isContactForm
  have hT (i : ι) : IsReebOrbit α' (fun t => T i (t, 0)) (T i).period :=
    LinearTube.isReebOrbit hP.isReebFrame (hP.isFlatBelow.field_eq i)
  have h1 (C) (hC : C ∈ p.support) : ∃ i, (T i).orbit = C :=
    hP.exists_orbit_eq_of_mem hα hpα hp hC
  have h2 : action α' p = action α p := Finset.sum_congr rfl fun C hC => by
    obtain ⟨i, rfl⟩ := h1 C hC
    rw [orbit_eq_range, sInf_period_eq hα' (hT i), sInf_period_eq hα (hP.isReebOrbit i)]
  have h3 : action α' m < L :=
    (h.action_le hα' (isTamedStructure_leftMul hP.isReebFrame)).trans_lt (h2.trans_lt hp)
  refine ⟨h2.trans_lt hp, h3, fun C hC => (Finset.mem_union.1 hC).elim (h1 C) fun hC => ?_⟩
  obtain ⟨γ, τ, hγ, rfl⟩ := h.isOrbitSet.2 C hC
  have h4 : IsMIntegralCurve γ fun y => ∑ k, v y k • P.frame 0 k y := by
    rw [funext fun y => Reeb.eq_field hα' (hP.isReebFrame.isReebVector y)]
    exact Reeb.isMIntegralCurve_field hα' hγ.2.1
  obtain ⟨i, t, hi⟩ := hP.isFlatBelow.exists_eq γ h4 τ
    ⟨hγ.1, (sInf_period_eq hα' hγ ▸ sInf_period_le_action hC).trans_lt h3⟩ hγ.2.2.1.eq
  exact ⟨i, eq_of_mem_reebOrbits hα' ⟨_, _, hT i, (orbit_eq_range i).symm⟩ ⟨γ, τ, hγ, rfl⟩
    ⟨(t, 0), rfl, hi.symm⟩ (mem_range_self 0)⟩

omit [Fintype ι] in
/-- A section of the planes of `α'` that is the second field of the frame along the cores is the
projection of a section of the planes of `α` with the same values there. -/
private theorem exists_section (hα : IsContactForm o α) (hP : IsFlatPath P o α α' v L T)
    {ψ : (y : Y) → TangentSpace (𝓡 3) y}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) Y))
    (hψα : ∀ y, α' y (fun _ => ψ y) = 0) (hψT : ∀ i, ∀ y ∈ (T i).orbit, ψ y = P.frame 0 1 y) :
    ∃ ψ' : (y : Y) → TangentSpace (𝓡 3) y,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, ψ' y⟩ : TangentBundle (𝓡 3) Y)) ∧
      (∀ y, α y (fun _ => ψ' y) = 0) ∧ (∀ i, ∀ y ∈ (T i).orbit, ψ' y = ψ y) ∧
      ∀ y, ψ y = ψ' y - α' y (fun _ => ψ' y) • ∑ k, v y k • P.frame 0 k y := by
  have hα' : IsContactForm o α' := hP.isReebFrame.isContactForm
  let R (y : Y) : TangentSpace (𝓡 3) y := ∑ k, v y k • P.frame 0 k y
  let a (y : Y) : ℝ := α y (fun _ => ψ y) / α y fun _ => R y
  have h1 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, R y⟩ : TangentBundle (𝓡 3) Y) :=
    (funext fun y => Reeb.eq_field hα' (hP.isReebFrame.isReebVector y) : R = Reeb.field hα') ▸
      Reeb.contMDiff_reebField hα'
  have h2 {s : (y : Y) → TangentSpace (𝓡 3) y}
      (hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, s y⟩ : TangentBundle (𝓡 3) Y)) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => α y fun _ => s y := fun y =>
    hα.1.contMDiffAt_along contMDiffAt_id fun _ => hs y
  have h3 (β : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (y) :
      β y (fun _ => ψ y - a y • R y) = β y (fun _ => ψ y) - a y * β y fun _ => R y :=
    (map_sub (Reeb.linearForm (β y)) _ _).trans (congrArg _ (map_smul _ _ _))
  refine ⟨fun y => ψ y - a y • R y, hψ.sub_section
    (((h2 hψ).div₀ (h2 h1) fun y => (hP.apply_pos y).ne').smul_section h1), fun y => ?_,
      fun i y hy => ?_, fun y => ?_⟩
  · rw [h3, div_mul_cancel₀ _ (hP.apply_pos y).ne', sub_self]
  · have h4 : α y (fun _ => ψ y) = 0 := by
      obtain ⟨⟨t, z⟩, rfl : z = 0, rfl⟩ := hy
      obtain ⟨ρ, H, -, hH, -⟩ := hP.exists_isContactTube i
      rw [hψT i _ ⟨_, rfl, rfl⟩, ← (T i).mfderiv_one (t, 0) (by simpa using (T i).radius_pos)]
      exact (hH.form_apply (t, 0) (0, 1) (by simpa using hH.radius_pos)).trans (by simp)
    simp only [a, h4, zero_div, zero_smul, sub_zero]
  · rw [h3, hψα, (hP.isReebFrame.isReebVector y).1, mul_one, zero_sub, neg_smul, sub_neg_eq_add,
      sub_add_cancel]

/-- **The index of a current of flat data** in terms of the contact form `α'` and of the linear
flows along the closed orbits. -/
theorem IsFlatPath.exists_eq_of_hasTamedIndex (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hP : IsFlatPath P o α α' v L T)
    {ψ : (y : Y) → TangentSpace (𝓡 3) y}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) Y))
    (hψα : ∀ y, α' y (fun _ => ψ y) = 0) (hψT : ∀ i, ∀ y ∈ (T i).orbit, ψ y = P.frame 0 1 y)
    {Φ : ι → ℝ → ℂ →L[ℝ] ℂ} (hΦ0 : ∀ i, Φ i 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ i t z, HasDerivAt (fun s => Φ i s z)
      (VortexLine.flow ((T i).rotation t) ((T i).shear t) (Φ i t z)) t)
    {p m : Set Y →₀ ℕ} (hp : action α p < L) {𝒞 : Set (ℝ × Y) →₀ ℕ} {I : ℤ}
    (h : HasTamedIndex α J α' (leftMul (P.isLocalFrameOn 0) v) p m 𝒞 I) :
    ∃ (w : ↥𝒞.support → Parametrisation Y) (c : ↥𝒞.support → ℤ)
      (q : ↥𝒞.support → ↥𝒞.support → ℤ),
      IsResolution α' (leftMul (P.isLocalFrameOn 0) v) p m 𝒞 w ∧
      (∀ k, HasRelativeChernNumber α' ψ (w k) (c k)) ∧
      (∀ k l, HasRelativeIntersection α' ψ (w k) (w l) (q k l)) ∧
      I = ∑ k : ↥𝒞.support, (𝒞 k : ℤ) * c k +
        ∑ k : ↥𝒞.support, ∑ l : ↥𝒞.support, (𝒞 k : ℤ) * 𝒞 l * q k l +
        ∑ i, (∑ k ∈ Finset.Icc 1 (p (T i).orbit), conleyZehnderIndex (Φ i) (k * (T i).period) -
          ∑ k ∈ Finset.Icc 1 (m (T i).orbit), conleyZehnderIndex (Φ i) (k * (T i).period)) := by
  classical
  obtain ⟨ψ₀, w, -, -, hw, ⟨Q, N, hends, hQ, hN⟩, hI⟩ := h
  obtain ⟨c₀, -, n₀, hc₀, -, hn₀, -⟩ := id hI
  have hα' : IsContactForm o α' := hP.isReebFrame.isContactForm
  have he := P.isLocalFrameOn 0
  have hends' : HasFamilyEnds α w (fun k => 𝒞 (k : Set (ℝ × Y))) p m :=
    ⟨Q, N, fun k => (hends k).of_isFramedSurface hα hα' (hc₀ k).1, hQ, hN⟩
  obtain ⟨hp', hm', hpm⟩ := hP.exists_orbit_eq_of_isTamedCurrent hα hends'.isOrbitSet.1 hp
    ⟨w, Q, N, fun k => ⟨(hw k).1, (hw k).2, hends k⟩, hQ, hN⟩
  obtain ⟨ψ₁, hψ₁, hψ₁α, hψ₁T, hψ₁'⟩ := exists_section hα hP hψ hψα hψT
  have hframe (i : ι) : IsFrameOn α ψ₁ (T i).orbit ∧ IsFrameOn α' ψ (T i).orbit := by
    have h1 (y) (hy : y ∈ (T i).orbit) : ψ y ≠ 0 := by
      rw [hψT i y hy, ← he.toBasisAt_coe (mem_univ y)]
      exact (he.toBasisAt (mem_univ y)).ne_zero 1
    exact ⟨fun y hy => ⟨hψ₁α y, (hψ₁T i y hy).trans_ne (h1 y hy)⟩, fun y hy => ⟨hψα y, h1 y hy⟩⟩
  have hz (k) (z) (hz : z ∈ (w k).punctures) : ∃ σ i n, (w k).IsEnd α z σ (T i).orbit n ∧
      (w k).IsEnd α' z σ (T i).orbit n := by
    obtain ⟨σ', C', n', h', h1, h2⟩ := hends k
    obtain ⟨σ, C, n, h3, -⟩ := (hc₀ k).1.2.2.2.2 z hz
    obtain ⟨rfl, rfl, rfl⟩ := h3.unique_of_isContactForm hα hα' (h' z hz)
    have h4 {r : Set Y →₀ ℕ} {Q : ↥𝒞.support → Set Y →₀ ℕ}
        (hr : r = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × Y)) • Q k) : (Q k).support ⊆ r.support :=
      fun C hC => by
        rw [hr, Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
        exact fun h5 => mul_ne_zero (Finsupp.mem_support_iff.1 k.2) (Finsupp.mem_support_iff.1 hC)
          (Finset.sum_eq_zero_iff.1 h5 k (Finset.mem_univ k))
    obtain ⟨i, hi⟩ := hpm (C' z) (Finset.union_subset_union (h4 hQ) (h4 hN)
      (h1 ▸ h2 ▸ mem_support_union hz h3.1))
    exact ⟨σ' z, i, n' z, hi ▸ h3, hi ▸ h' z hz⟩
  have hu (k) : IsFramedSurface α ψ₁ (w k) ∧ IsFramedSurface α' ψ (w k) := by
    obtain ⟨h1, h2, h3, h4, -⟩ := (hc₀ k).1
    refine ⟨⟨h1, h2, h3, h4, fun z h => ?_⟩, h1, h2, h3, h4, fun z h => ?_⟩ <;>
      obtain ⟨σ, i, n, h5, h6⟩ := hz k z h
    · exact ⟨σ, _, n, h5, (hframe i).1, fun y _ => hψ₁.continuous.continuousAt⟩
    · exact ⟨σ, _, n, h6, (hframe i).2, fun y _ => hψ.continuous.continuousAt⟩
  choose c hc using fun k => exists_hasRelativeChernNumber hα hψ₁ hψ₁α (hu k).1
  choose q hq using fun k l => exists_hasRelativeIntersection hα he hψ₁ (hu k).1 (hu l).1
  have hn (C : Set Y) (k : ℕ) : ∃ n, C ∈ p.support ∪ m.support →
      k ∈ Finset.Icc 1 (max (p C) (m C)) → HasOrbitIndex α J ψ₁ C k n := by
    by_cases h : C ∈ p.support ∪ m.support ∧ k ∈ Finset.Icc 1 (max (p C) (m C))
    · obtain ⟨i, rfl⟩ := hpm C h.1
      obtain ⟨n, hn⟩ := (hn₀ _ h.1 k h.2).exists_of_isFrameOn hα hJ hψ₁ (hframe i).1
      exact ⟨n, fun _ _ => hn⟩
    · exact ⟨0, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose n hn using hn
  refine ⟨w, c, q, isResolution_of_isNondegenerateBelow hα' he
    (isTamedStructure_leftMul hP.isReebFrame) (hP.isFlatBelow.isNondegenerateBelow hP.isReebFrame)
      hp' hm' hw ⟨Q, N, hends, hQ, hN⟩, fun k => (hc k).of_isReebVector hα hα'
        hP.isReebFrame.isReebVector hP.apply_pos hψ₁' (hu k).2, fun k l => (hq k l).of_eqOn hα hα'
          he hψ (hu k).2 (hu l).2 (S := range fun i => (T i).orbit) ?_ ?_ ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ y hy
    exact (hψ₁T i y hy).symm
  · intro z h
    obtain ⟨σ, i, n, h5, -⟩ := hz k z h
    exact ⟨σ, _, ⟨i, rfl⟩, n, h5⟩
  · intro z h
    obtain ⟨σ, i, n, h5, -⟩ := hz l z h
    exact ⟨σ, _, ⟨i, rfl⟩, n, h5⟩
  · have hinj : Function.Injective fun i => (T i).orbit := fun i j hij => by
      by_contra h
      obtain ⟨x, hx, h1⟩ : T i 0 ∈ (T j).orbit := hij.subset ⟨0, rfl, rfl⟩
      exact disjoint_left.1 (hP.isFlatBelow.disjoint h) ⟨0, by simpa using (T i).radius_pos, rfl⟩
        ⟨x, by simpa [show x.2 = 0 from hx] using (T j).radius_pos, h1⟩
    have h1 {r : Set Y →₀ ℕ} (hr : r.support ⊆ p.support ∪ m.support)
        (hr' : ∀ C, r C ≤ max (p C) (m C)) : coverSum n r =
          ∑ i, ∑ k ∈ Finset.Icc 1 (r (T i).orbit),
            conleyZehnderIndex (Φ i) (k * (T i).period) := by
      have h2 (i) (k) (hk : k ∈ Finset.Icc 1 (r (T i).orbit)) :
          n (T i).orbit k = conleyZehnderIndex (Φ i) (k * (T i).period) := by
        obtain ⟨ρ, H, B, hH, hB, hB0, hBn, hB1⟩ := hP.exists_isContactTube i
        obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hk
        have h5 := hn (T i).orbit k (hr (Finsupp.mem_support_iff.2
          (Nat.one_le_iff_ne_zero.1 (h3.trans h4))))
          (Finset.mem_Icc.2 ⟨h3, h4.trans (hr' _)⟩)
        refine hH.eq_conleyZehnderIndex hα (hP.isReebOrbit i) hB hB0 hBn (fun t => ?_)
          (by simpa only [← orbit_eq_range] using h5) (hΦ0 i) fun t z => (hΦ i t z).congr_deriv ?_
        · rw [hψ₁T i _ ⟨_, rfl, rfl⟩, hψT i _ ⟨_, rfl, rfl⟩]
          exact ((T i).mfderiv_one (t, 0) (by simpa using (T i).radius_pos)).symm
        · rw [hB1, flow, starRingEnd_apply]
          linear_combination (T i).shear t * star (Φ i t z) * Complex.I_sq
      have h3 : r.support ⊆ Finset.univ.image fun i => (T i).orbit := fun C hC => by
        obtain ⟨i, hi⟩ := hpm C (hr hC)
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩
      rw [coverSum, Finset.sum_subset h3 fun C _ hC => by simp [Finsupp.notMem_support_iff.1 hC],
        Finset.sum_image hinj.injOn]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (h2 i)
    rw [← hI.unique hα hJ he hends' ⟨c, q, n, hc, hq, fun C hC k hk => hn C k hC hk, rfl⟩,
      indexValue, h1 Finset.subset_union_left fun C => le_max_left _ _,
      h1 Finset.subset_union_right fun C => le_max_right _ _, Finset.sum_sub_distrib]

end SeibergWitten.VortexSurface
