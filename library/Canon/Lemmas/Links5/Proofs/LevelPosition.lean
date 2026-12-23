/-
Upright bands over a strip are framed tangles with the blackboard framing, and generic bands are
Morse tangles with further conditions at the critical points.
-/
import Canon.Models.Published5.CurveSystem
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Skein.StripModel.Levels
import Canon.Topology.Knot.Kontsevich.Tangle

/-!
# The position of a band over a strip

The tangles over the ideal triangle are given by curves in `ℝ³` with vectors along them.  Such a
band is upright when the vectors are its blackboard framing.  A generic band is a Morse tangle: the
first coordinate, the level, has only non-degenerate critical points on it.  The rest of the
condition prepares the band to be cut along the levels near a critical point.

## Main results

* `Links5.isUprightBand_iff`: the upright bands are those with the blackboard framing.
* `Links5.isGeneric_iff`: the generic bands are the Morse tangles with four further properties at
  each critical point of the level.
-/

open Set Filter Published5
open Canon.Skein.StripModel (IsBand IsUprightBand IsGeneric IsUpVec critTimes critPoints)
open Canon.Skein.Bigon (Spot dom uniqueDiffOn_dom)
open Skein (coreDomain)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {b : Bool} {n m : ℕ} {c : Fin n ⊕ Fin m → ℝ → Spot × Spot}

/-- A triple of coordinates, as a point or vector of the thickened plane. -/
abbrev planeSpot : Spot ≃L[ℝ] (ℝ × ℝ) × ℝ := (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm

/-- The set of the points of a band. -/
def bandPoints (c : Fin n ⊕ Fin m → ℝ → Spot × Spot) : Set ((ℝ × ℝ) × ℝ) :=
  ⋃ k, (fun t => planeSpot (c k t).1) '' dom k

/-- The points of a band at its times. -/
theorem mem_bandPoints (c : Fin n ⊕ Fin m → ℝ → Spot × Spot) {k : Fin n ⊕ Fin m} {t : ℝ}
    (ht : t ∈ dom k) : planeSpot (c k t).1 ∈ bandPoints c :=
  mem_iUnion.2 ⟨k, t, ht, rfl⟩

/-- The field `v` on the points of a band consists of its framing vectors. -/
def IsBandField (c : Fin n ⊕ Fin m → ℝ → Spot × Spot) (v : bandPoints c → (ℝ × ℝ) × ℝ) : Prop :=
  ∀ k, ∀ t (ht : t ∈ dom k), v ⟨planeSpot (c k t).1, mem_bandPoints c ht⟩ = planeSpot (c k t).2

/-- The parameters of a component without repetition are times of the component. -/
theorem coreDomain_subset_dom (k : Fin n ⊕ Fin m) : coreDomain n m k ⊆ dom k := by
  rcases k with i | j
  · exact subset_univ _
  · exact subset_rfl

/-- The curves of a band, and its framing vectors, continued beyond the ends of the arcs. -/
theorem exists_continuation (h : IsBand b c) : ∃ d : Fin n ⊕ Fin m → ℝ → Spot × Spot,
    (∀ k, ContDiff ℝ ∞ (d k)) ∧ (∀ i, Function.Periodic (d (.inl i)) 1) ∧
      ∀ k, EqOn (d k) (c k) (dom k) := by
  have h1 : ∀ k, ∃ g : ℝ → Spot × Spot, ContDiff ℝ ∞ g ∧ EqOn g (c k) (dom k) := by
    rintro (i | j)
    · exact ⟨c (.inl i), contDiffOn_univ.1 (h.smooth (.inl i)), fun _ _ => rfl⟩
    · exact Canon.exists_contDiff_eqOn_Icc zero_lt_one (h.smooth (.inr j))
  choose d hd hdc using h1
  refine ⟨d, hd, fun i t => ?_, hdc⟩
  rw [hdc (.inl i) (mem_univ _), hdc (.inl i) (mem_univ _), h.periodic i t]

/-- The velocity of the curves of a continuation at the times of the band. -/
theorem deriv_continuation {d : Fin n ⊕ Fin m → ℝ → Spot × Spot} (hd : ∀ k, ContDiff ℝ ∞ (d k))
    (hdc : ∀ k, EqOn (d k) (c k) (dom k)) (k : Fin n ⊕ Fin m) {t : ℝ} (ht : t ∈ dom k) :
    deriv (fun u => planeSpot (d k u).1) t =
      planeSpot (derivWithin (fun u => (c k u).1) (dom k) t) := by
  have h1 : HasDerivAt (fun u => (d k u).1) (deriv (fun u => (d k u).1) t) t :=
    (((hd k).fst.differentiable (by simp)) t).hasDerivAt
  have h2 : derivWithin (fun u => (c k u).1) (dom k) t = deriv (fun u => (d k u).1) t := by
    rw [← h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_dom k t ht)]
    exact derivWithin_congr (fun u hu => by rw [hdc k hu]) (by rw [hdc k ht])
  rw [h2]
  exact (planeSpot.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h1).deriv

/-- The continued curves of a band form a system of curves. -/
theorem isCurveSystem_continuation (h : IsBand b c) {d : Fin n ⊕ Fin m → ℝ → Spot × Spot}
    (hd : ∀ k, ContDiff ℝ ∞ (d k)) (hper : ∀ i, Function.Periodic (d (.inl i)) 1)
    (hdc : ∀ k, EqOn (d k) (c k) (dom k)) : IsCurveSystem fun k t => planeSpot (d k t).1 where
  contDiff k := planeSpot.contDiff.comp ((hd k).fst.of_le (by norm_cast))
  periodic i t := by
    show planeSpot (d (.inl i) (t + 1)).1 = planeSpot (d (.inl i) t).1
    rw [hper i t]
  velocity_ne_zero k t ht := by
    rw [deriv_continuation hd hdc k (coreDomain_subset_dom k ht)]
    exact planeSpot.map_ne_zero_iff.2
      (LinearIndependent.ne_zero 0 (h.independent k t (coreDomain_subset_dom k ht)))
  injective k k' t ht t' ht' e := by
    have e' := planeSpot.injective e
    rw [hdc k (coreDomain_subset_dom k ht), hdc k' (coreDomain_subset_dom k' ht')] at e'
    obtain ⟨rfl, h1⟩ := h.injective k k' t (coreDomain_subset_dom k ht) t'
      (coreDomain_subset_dom k' ht') e'
    refine ⟨rfl, ?_⟩
    rcases h1 with h1 | ⟨⟨i, rfl⟩, j, h1⟩
    · exact h1
    · have h2 : t ∈ Ico (0 : ℝ) 1 := ht
      have h3 : t' ∈ Ico (0 : ℝ) 1 := ht'
      have h4 : |(j : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      have h5 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
      rw [h1, h5, Int.cast_zero, add_zero]

/-- Every time of a component is a parameter in its domain, up to a shift that does not change the
component. -/
theorem exists_shift {d : Fin n ⊕ Fin m → ℝ → Spot × Spot}
    (hper : ∀ i, Function.Periodic (d (.inl i)) 1) (k : Fin n ⊕ Fin m) {t : ℝ} (ht : t ∈ dom k) :
    ∃ a : ℝ, t - a ∈ coreDomain n m k ∧ ∀ s, d k (s - a) = d k s := by
  rcases k with i | j
  · refine ⟨⌊t⌋, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, fun s => ?_⟩
    have h1 := (hper i).sub_int_mul_eq (x := s) ⌊t⌋
    rwa [mul_one] at h1
  · exact ⟨0, by rwa [sub_zero], fun s => by rw [sub_zero]⟩

/-- The continued curves of a band run through its points. -/
theorem curveSet_continuation {d : Fin n ⊕ Fin m → ℝ → Spot × Spot}
    (hper : ∀ i, Function.Periodic (d (.inl i)) 1)
    (hdc : ∀ k, EqOn (d k) (c k) (dom k)) :
    curveSet (fun k t => planeSpot (d k t).1) = bandPoints c := by
  refine iUnion_congr fun k => Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, coreDomain_subset_dom k ht, by simp only [hdc k (coreDomain_subset_dom k ht)]⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨a, ha, hda⟩ := exists_shift hper k ht
    exact ⟨t - a, ha, by simp only [hda, hdc k ht]⟩

/-- The framing vectors of a band are a field on its points. -/
theorem exists_isBandField (h : IsBand b c) : ∃ v, IsBandField c v := by
  have h1 : ∀ p : bandPoints c, ∃ w, ∃ k, ∃ t ∈ dom k, planeSpot (c k t).1 = p ∧
      w = planeSpot (c k t).2 := by
    rintro ⟨p, hp⟩
    obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact ⟨_, k, t, ht, rfl, rfl⟩
  choose v k t ht hp hv using h1
  refine ⟨v, fun l s hs => ?_⟩
  set p : bandPoints c := ⟨planeSpot (c l s).1, mem_bandPoints c hs⟩
  obtain ⟨e, h2⟩ := h.injective _ _ _ (ht p) _ hs (planeSpot.injective (hp p))
  rw [hv]
  congr 2
  rw [e]
  rcases h2 with h2 | ⟨⟨i, h2⟩, j, h3⟩
  · rw [h2]
  · rw [← e, h2, h3]
    have h4 := (h.periodic i).int_mul j (t p)
    rw [mul_one] at h4
    exact h4.symm

/-- The framing vectors of a band are nowhere multiples of the velocities. -/
theorem framing_ne_smul_velocity (h : IsBand b c) {d : Fin n ⊕ Fin m → ℝ → Spot × Spot}
    (hd : ∀ k, ContDiff ℝ ∞ (d k)) (hdc : ∀ k, EqOn (d k) (c k) (dom k)) (k : Fin n ⊕ Fin m) {t : ℝ}
    (ht : t ∈ dom k) (r : ℝ) :
    planeSpot (d k t).2 ≠ r • deriv (fun u => planeSpot (d k u).1) t := by
  rw [deriv_continuation hd hdc k ht, hdc k ht, ← map_smul]
  intro e
  have h1 := LinearIndependent.pair_iff.1 (h.independent k t ht) r (-1)
    (by rw [← planeSpot.injective e]; simp)
  exact absurd h1.2 (by norm_num)

/-- **Upright bands.**  A band is upright exactly when its framing vectors are the blackboard
framing of its points. -/
theorem isUprightBand_iff (h : IsBand b c) {v : bandPoints c → (ℝ × ℝ) × ℝ} (hv : IsBandField c v) :
    IsUprightBand c ↔ IsBlackboardFraming 𝓘(ℝ, ℝ × ℝ) (bandPoints c) v := by
  obtain ⟨d, hd, hper, hdc⟩ := exists_continuation h
  have key : ∀ K : Set ((ℝ × ℝ) × ℝ), curveSet (fun k t => planeSpot (d k t).1) = K →
      ∀ v : K → (ℝ × ℝ) × ℝ, (∀ k, ∀ t ∈ dom k, ∀ hp, v ⟨planeSpot (d k t).1, hp⟩ =
        planeSpot (d k t).2) → (IsUprightBand c ↔ IsBlackboardFraming 𝓘(ℝ, ℝ × ℝ) K v) := by
    rintro _ rfl v hv
    rw [(isCurveSystem_continuation h hd hper hdc).isBlackboardFraming_iff
      (ν := fun k t => planeSpot (d k t).2)
      (fun k => planeSpot.continuous.comp (hd k).snd.continuous)
      (fun i t => by simp only [hper i t]) fun k t ht => hv k t (coreDomain_subset_dom k ht) _]
    constructor
    · intro h1 k t ht
      refine ⟨framing_ne_smul_velocity h hd hdc k (coreDomain_subset_dom k ht), ?_⟩
      obtain ⟨r, hr, h2⟩ := h1 k t (coreDomain_subset_dom k ht)
      rw [hdc k (coreDomain_subset_dom k ht), h2]
      exact ⟨rfl, hr⟩
    · intro h1 k t ht
      obtain ⟨a, ha, hda⟩ := exists_shift hper k ht
      have h2 := (h1 k _ ha).2
      rw [hda, hdc k ht] at h2
      have h3 : (planeSpot (c k t).2).1.1 = 0 := congrArg Prod.fst h2.1
      have h4 : (planeSpot (c k t).2).1.2 = 0 := congrArg Prod.snd h2.1
      exact ⟨(c k t).2.2.2, h2.2, Prod.ext h3 (Prod.ext h4 rfl)⟩
  refine key _ (curveSet_continuation hper hdc) v fun k t ht hp => ?_
  have h1 := hv k t ht
  simp only [hdc k ht]
  exact h1

/-- The derivative of a coordinate along the continued curves, at the times of the band. -/
theorem deriv_coordinate {d : Fin n ⊕ Fin m → ℝ → Spot × Spot} (hd : ∀ k, ContDiff ℝ ∞ (d k))
    (hdc : ∀ k, EqOn (d k) (c k) (dom k)) (k : Fin n ⊕ Fin m) {t : ℝ} (ht : t ∈ dom k)
    (L : Spot →L[ℝ] ℝ) :
    deriv (fun u => L (d k u).1) t = L (derivWithin (fun u => (c k u).1) (dom k) t) := by
  have h1 : HasDerivAt (fun u => (d k u).1) (deriv (fun u => (d k u).1) t) t :=
    (((hd k).fst.differentiable (by simp)) t).hasDerivAt
  have h2 : derivWithin (fun u => (c k u).1) (dom k) t = deriv (fun u => (d k u).1) t := by
    rw [← h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_dom k t ht)]
    exact derivWithin_congr (fun u hu => by rw [hdc k hu]) (by rw [hdc k ht])
  rw [h2]
  exact (L.hasFDerivAt.comp_hasDerivAt t h1).deriv

/-- A function of class `C¹` whose derivative vanishes at none of its zeros in the unit interval has
finitely many zeros there. -/
theorem finite_zeros {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ψ t = 0 → deriv ψ t ≠ 0) :
    {t | t ∈ Icc (0 : ℝ) 1 ∧ ψ t = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    fun t ht => ht.1
  have hfreq : ∃ᶠ z in 𝓝[≠] x, z ∈ Icc (0 : ℝ) 1 ∧ ψ z = 0 :=
    accPt_iff_frequently_nhdsNE.1 hacc
  have hx0 : ψ x = 0 := by
    by_contra hne
    have h1 : ∀ᶠ z in 𝓝 x, ψ z ≠ 0 := hψ.continuous.continuousAt.eventually_ne hne
    obtain ⟨z, hz, hz'⟩ := (hfreq.and_eventually (nhdsWithin_le_nhds h1)).exists
    exact hz' hz.2
  have h2 := (hψ.differentiable (by norm_num) x).hasDerivAt.eventually_ne (c := 0) (h x hx hx0)
  obtain ⟨z, hz, hz'⟩ := (hfreq.and_eventually h2).exists
  exact hz' hz.2

/-- The curves of a band in `ℝ³` with the level as the vertical coordinate. -/
def levelCurves (c : Fin n ⊕ Fin m → ℝ → Spot × Spot) (k : Fin n ⊕ Fin m) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(c k t).1.2.1, (c k t).1.2.2, (c k t).1.1]

/-- **Generic bands.**  A band is generic exactly when it is in Morse position with respect to the
level and, in addition, every critical point of the level has the following properties: neither the
place nor the height is critical there, the framing on all levels nearby is vertical and points
upwards, and the points of the band on the critical level have different heights. -/
theorem isGeneric_iff (h : IsBand b c) :
    IsGeneric c ↔ IsMorseCurveFamily (fun k => interior (dom k)) (levelCurves c) ∧
      ∀ k, ∀ t ∈ interior (dom k), deriv (fun s => (c k s).1.1) t = 0 →
        deriv (fun s => (c k s).1.2.1) t ≠ 0 ∧ deriv (fun s => (c k s).1.2.2) t ≠ 0 ∧
        (∀ᶠ a in 𝓝 (c k t).1.1, ∀ l, ∀ s ∈ dom l, (c l s).1.1 = a →
          IsUpward (I := 𝓘(ℝ, ℝ × ℝ)) (p := planeSpot (c l s).1) (planeSpot (c l s).2)) ∧
        ∀ l, ∀ s ∈ dom l, ∀ l', ∀ s' ∈ dom l', (c l s).1.1 = (c k t).1.1 →
          (c l' s').1.1 = (c k t).1.1 → (c l s).1.2.2 = (c l' s').1.2.2 →
            (c l s).1 = (c l' s').1 := by
  obtain ⟨d, hd, hper, hdc⟩ := exists_continuation h
  have hX : ∀ k, ∀ t ∈ dom k, (derivWithin (fun u => (c k u).1) (dom k) t).1 =
      deriv (fun u => (d k u).1.1) t := fun k t ht =>
    (deriv_coordinate hd hdc k ht (.fst ℝ ℝ (ℝ × ℝ))).symm
  have hY : ∀ k, ∀ t ∈ dom k, (derivWithin (fun u => (c k u).1) (dom k) t).2.1 =
      deriv (fun u => (d k u).1.2.1) t := fun k t ht =>
    (deriv_coordinate hd hdc k ht ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ)))).symm
  have hZ : ∀ k, ∀ t ∈ dom k, (derivWithin (fun u => (c k u).1) (dom k) t).2.2 =
      deriv (fun u => (d k u).1.2.2) t := fun k t ht =>
    (deriv_coordinate hd hdc k ht ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ)))).symm
  have hXX : ∀ k, ∀ t ∈ dom k, derivWithin (fun r => (derivWithin (fun u => (c k u).1) (dom k) r).1)
      (dom k) t = deriv (deriv fun u => (d k u).1.1) t := fun k t ht => by
    rw [derivWithin_congr (hX k) (hX k t ht)]
    have h1 : ContDiff ℝ ∞ (deriv fun u => (d k u).1.1) :=
      (contDiff_infty_iff_deriv.1 (hd k).fst.fst).2
    exact (h1.differentiable (by simp) t).derivWithin (uniqueDiffOn_dom k t ht)
  -- inside its domain the band agrees with its continuation
  have hcd : ∀ k, ∀ t ∈ interior (dom k), c k =ᶠ[𝓝 t] d k := fun k t ht => by
    filter_upwards [mem_interior_iff_mem_nhds.1 ht] with s hs using (hdc k hs).symm
  have hcX : ∀ k, ∀ t ∈ interior (dom k), (fun s => (c k s).1.1) =ᶠ[𝓝 t] fun s => (d k s).1.1 :=
    fun k t ht => (hcd k t ht).fun_comp fun z : Spot × Spot => z.1.1
  have hcY : ∀ k, ∀ t ∈ interior (dom k),
      (fun s => (c k s).1.2.1) =ᶠ[𝓝 t] fun s => (d k s).1.2.1 :=
    fun k t ht => (hcd k t ht).fun_comp fun z : Spot × Spot => z.1.2.1
  have hcZ : ∀ k, ∀ t ∈ interior (dom k),
      (fun s => (c k s).1.2.2) =ᶠ[𝓝 t] fun s => (d k s).1.2.2 :=
    fun k t ht => (hcd k t ht).fun_comp fun z : Spot × Spot => z.1.2.2
  -- the critical times are the critical points of the level inside the domain
  have hcrit : ∀ k t, t ∈ critTimes c k ↔
      t ∈ interior (dom k) ∧ deriv (fun s => (c k s).1.1) t = 0 := by
    intro k t
    constructor
    · rintro ⟨ht, h0⟩
      have h1 : t ∈ interior (dom k) := by
        rcases k with i | j
        · exact mem_interior_iff_mem_nhds.2 univ_mem
        · have h2 : t ∈ Icc (0 : ℝ) 1 := ht
          refine mem_interior_iff_mem_nhds.2 (Icc_mem_nhds (h2.1.lt_of_ne' ?_) (h2.2.lt_of_ne ?_))
          · rintro rfl
            exact h.transverse j false h0
          · rintro rfl
            exact h.transverse j true h0
      exact ⟨h1, by rw [(hcX k t h1).deriv_eq, ← hX k t ht, h0]⟩
    · rintro ⟨ht, h0⟩
      exact ⟨interior_subset ht, by rw [hX k t (interior_subset ht), ← (hcX k t ht).deriv_eq, h0]⟩
  constructor
  · intro h1
    refine ⟨fun k t ht h0 => ?_, fun k t ht h0 => ⟨?_, ?_, ?_, ?_⟩⟩
    · have h2 := h1.nondegenerate k t ((hcrit k t).2 ⟨ht, h0⟩)
      rw [hXX k t (interior_subset ht), ← (hcX k t ht).deriv.deriv_eq] at h2
      exact h2
    · rw [(hcY k t ht).deriv_eq, ← hY k t (interior_subset ht)]
      exact (h1.moving k t ((hcrit k t).2 ⟨ht, h0⟩)).1
    · rw [(hcZ k t ht).deriv_eq, ← hZ k t (interior_subset ht)]
      exact (h1.moving k t ((hcrit k t).2 ⟨ht, h0⟩)).2
    · obtain ⟨δ, hδ, h2⟩ := h1.upright _ (mem_iUnion.2 ⟨k, t, (hcrit k t).2 ⟨ht, h0⟩, rfl⟩)
      filter_upwards [Metric.ball_mem_nhds _ hδ] with a ha l s hs hsa
      obtain ⟨r, hr, h3⟩ := h2 l s hs (by rwa [hsa])
      rw [h3]
      exact ⟨rfl, hr⟩
    · exact h1.heights _ (mem_iUnion.2 ⟨k, t, (hcrit k t).2 ⟨ht, h0⟩, rfl⟩)
  · rintro ⟨h1, h2⟩
    have h3 : ∀ k, ∀ t ∈ critTimes c k, deriv (deriv fun u => (d k u).1.1) t ≠ 0 := by
      intro k t ht
      have h4 := (hcrit k t).1 ht
      rw [← (hcX k t h4.1).deriv.deriv_eq]
      exact h1 k t h4.1 h4.2
    refine ⟨?_, fun k t ht => ?_, fun k t ht => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · -- a closed curve has its critical points in one period
      have h4 : ∀ k : Fin n ⊕ Fin m, Icc 0 1 ⊆ dom k := by
        rintro (i | j)
        · exact subset_univ _
        · exact subset_rfl
      have h5 : ∀ k : Fin n ⊕ Fin m, coreDomain n m k ⊆ Icc 0 1 := by
        rintro (i | j)
        · exact Ico_subset_Icc_self
        · exact subset_rfl
      refine (finite_iUnion fun k => (finite_zeros (ψ := deriv fun u => (d k u).1.1)
        ((contDiff_infty_iff_deriv.1 (hd k).fst.fst).2.of_le (by norm_cast)) fun t ht h0 =>
          h3 k t ⟨h4 k ht, (hX k t (h4 k ht)).trans h0⟩).image fun t => (d k t).1).subset
            fun p hp => ?_
      obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨a, ha, hda⟩ := exists_shift hper k ht.1
      refine mem_iUnion.2 ⟨k, t - a, ⟨h5 k ha, ?_⟩, by simp only [hda, hdc k ht.1]⟩
      have h6 := deriv_comp_sub_const (f := fun u => (d k u).1.1) a t
      simp only [hda] at h6
      exact h6.symm.trans ((hX k t ht.1).symm.trans ht.2)
    · rw [hXX k t ht.1]
      exact h3 k t ht
    · have h4 := (hcrit k t).1 ht
      have h5 := h2 k t h4.1 h4.2
      rw [hY k t ht.1, hZ k t ht.1, ← (hcY k t h4.1).deriv_eq, ← (hcZ k t h4.1).deriv_eq]
      exact ⟨h5.1, h5.2.1⟩
    · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hp
      have h4 := (hcrit k t).1 ht
      obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 (h2 k t h4.1 h4.2).2.2.1
      refine ⟨δ, hδ, fun l s hs hls => ?_⟩
      have h6 := h5 hls l s hs rfl
      have h7 : (planeSpot (c l s).2).1.1 = 0 := congrArg Prod.fst h6.1
      have h8 : (planeSpot (c l s).2).1.2 = 0 := congrArg Prod.snd h6.1
      exact ⟨(c l s).2.2.2, h6.2, Prod.ext h7 (Prod.ext h8 rfl)⟩
    · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hp
      have h4 := (hcrit k t).1 ht
      exact (h2 k t h4.1 h4.2).2.2.2

end Links5
