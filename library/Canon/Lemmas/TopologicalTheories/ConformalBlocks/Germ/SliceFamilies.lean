/-
The functions of the smoothings of a set of curves as families over the slices.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.NodalBounds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SliceFunctions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.PlumbedBound
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.SewnKilling

/-!
# Families of functions over a set of curves

For curves with common bounds at the node the series across the node have one rate of growth, so
those whose first terms have common bounds sum to families over the slices.  These reach the
monomials up to poles of one order, are killed by the series sewn from vacua and have in each
slice all the functions which agree across the node at small parameters as values.

## Main definitions

* `FarTopology.ConformalBlocks.sliceNodalFamilies`: the families.

## Main results

* `FarTopology.ConformalBlocks.exists_seriesFamily_of_nodalSeries`: series as one family.
* `FarTopology.ConformalBlocks.exists_sliceFamilies`: the families and their three properties.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT CFT.Propagation ModularFunctor Metric Set Filter LieAlgebra
  LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FarTopology.ConformalBlocks.parameterCommRing

namespace FarTopology.ConformalBlocks

/-- A function is one of the relabelled points, with the same expansions. -/
theorem exists_markedFunctions_reindex {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {κ κ' : Type*} (P : InsertionData Y κ) (e : κ' ≃ κ)
    (f : markedFunctions P) :
    ∃ f' : markedFunctions (P.reindex e), f'.1 = f.1 ∧
      ∀ k, expansionHom (P.reindex e) f' k = expansionHom P f (e k) := by
  have hrange : Set.range (P.reindex e).point = Set.range P.point :=
    e.surjective.range_comp P.point
  refine ⟨⟨f.1, fun y hy => f.2.1 y (hrange ▸ hy), fun k => f.2.2 (e k)⟩, rfl, fun k => ?_⟩
  exact (isExpansionAtZero_expansionHom (P.reindex e) _ k).eq_series
    (isExpansionAtZero_expansionHom P f (e k))

/-- **Series with common bounds are one family over the slices.** -/
theorem exists_seriesFamily_of_nodalSeries {X : Type*} {Y : X → Type*}
    [∀ x, TopologicalSpace (Y x)] [∀ x, ChartedSpace ℂ (Y x)] [∀ x, RiemannSurface (Y x)]
    {ι : Type*} (Q : ∀ x, InsertionData (Y x) (Option (Option ι))) {r S r₀ : ℝ}
    (hr : ∀ x, IsDiscRadius (Q x) r) (hS : 0 ≤ S) (hr₀ : 0 < r₀) (hr₀S : r₀ * S < 1)
    {u : ∀ x, ℕ → markedFunctions (Q x)}
    (hu : ∀ x, IsNodalSeries (Q x) (some none) none r S (u x)) {B : ℤ}
    (hB : ∀ x k i, ∀ j < B, (expansionHom (Q x) (u x k) (some (some i))).coeff j = 0) {A : ℝ}
    (hA : ∀ x k, ∀ y ∈ discExterior (Q x) r, ‖(u x k).1 y‖ ≤ A * S ^ k) :
    ∃ e : seriesFamilies (sliceFunctions X r₀) ι,
      ∀ x z i, e.1 (x, z) i = expansionSum (Q x) (u x) z (some (some i)) := by
  refine ⟨⟨fun xz i => expansionSum (Q xz.1) (u xz.1) xz.2 (some (some i)),
    ⟨B, fun xz i j hj => ?_⟩, fun i j => ?_⟩, fun _ _ _ => rfl⟩
  · rw [(hu xz.1).coeff_expansionSum _ (by simp) (by simp)]
    exact (tsum_congr fun k => by rw [hB _ k i j hj, mul_zero]).trans tsum_zero
  · obtain ⟨F, hF, -⟩ := exists_sliceFunction hr₀
      (a := fun x k => (expansionHom (Q x) (u x k) (some (some i))).coeff j)
      (A := A * (2 * r) ^ (-j)) hS (fun x k => (norm_coeff_expansionHom_le (hr x) (hA x k)
        (by linarith [(hr x).pos]) le_rfl _ j).trans_eq (by ring)) hr₀S
    refine (congrArg (· ∈ sliceFunctions X r₀) (funext fun xz => ?_)).mp F.2
    rw [(hu xz.1).coeff_expansionSum _ (by simp) (by simp)]
    exact (hF xz.1 xz.2).trans (tsum_congr fun k => mul_comm _ _)

section General

variable {X : Type*} {Y : X → Type*} [∀ x, TopologicalSpace (Y x)] [∀ x, ChartedSpace ℂ (Y x)]
  [∀ x, RiemannSurface (Y x)] {ι : Type*} (Q : ∀ x, InsertionData (Y x) (Option (Option ι)))

/-- The families over the slices which in each slice are the sums of a series across the node. -/
def sliceNodalFamilies (r S r₀ : ℝ) : Set (seriesFamilies (sliceFunctions X r₀) ι) :=
  {e | ∀ x, ∃ u, IsNodalSeries (Q x) (some none) none r S u ∧
    ∀ z i, e.1 (x, z) i = expansionSum (Q x) u z (some (some i))}

variable {Q} {r S r₀ : ℝ}

/-- The zero series is one across any node. -/
theorem isNodalSeries_zero {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z]
    {κ : Type*} (P : InsertionData Z κ) (a b : κ) (r S : ℝ) :
    IsNodalSeries P a b r S (0 : ℕ → markedFunctions P) :=
  ⟨fun _ _ => by simp, fun _ _ _ _ => by simp, ⟨0, fun _ _ _ _ _ _ => by simp⟩,
    0, fun _ _ _ => by simp⟩

/-- The families contain zero. -/
theorem zero_mem_sliceNodalFamilies : 0 ∈ sliceNodalFamilies Q r S r₀ := fun x =>
  ⟨0, isNodalSeries_zero _ _ _ _ _, fun z i => HahnSeries.ext (funext fun d => by
    simp [expansionSum])⟩

/-- Series with poles of bounded order which begin with monomials, up to poles of that order, give
a family which is that monomial up to these poles. -/
theorem exists_mem_sliceNodalFamilies_monomial [DecidableEq ι] (hr : ∀ x, IsDiscRadius (Q x) r)
    (hS : 0 ≤ S) (hr₀ : 0 < r₀) (hr₀S : r₀ * S < 1) {u : ∀ x, ℕ → markedFunctions (Q x)}
    (hu : ∀ x, IsNodalSeries (Q x) (some none) none r S (u x)) {n : ℕ} {A : ℝ}
    (hpol : ∀ x l, 1 ≤ l → ∀ j, ∀ d < -(n : ℤ),
      (expansionHom (Q x) (u x l) (some (some j))).coeff d = 0) {i : ι} {k : ℤ}
    (hk : k < -(n : ℤ))
    (hzero : ∀ x j, ∀ d < -(n : ℤ),
      (expansionHom (Q x) (u x 0) (some (some j))).coeff d = if j = i ∧ d = k then 1 else 0)
    (hA : ∀ x l, ∀ y ∈ discExterior (Q x) r, ‖(u x l).1 y‖ ≤ A * S ^ l) :
    ∃ e ∈ sliceNodalFamilies Q r S r₀, ∀ xz j, ∀ d < -(n : ℤ),
      (monomialAt i k j - e.1 xz j).coeff d = 0 := by
  obtain ⟨e, he⟩ := exists_seriesFamily_of_nodalSeries Q hr hS hr₀ hr₀S hu (B := k)
    (fun x l j d hd => by
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [hzero x j d (by omega), if_neg fun h => hd.ne h.2]
      · exact hpol x l hl j d (by omega)) hA
  refine ⟨e, fun x => ⟨u x, hu x, he x⟩, fun ⟨x, z⟩ j d hd => ?_⟩
  rw [HahnSeries.coeff_sub, he, (hu x).coeff_expansionSum z (by simp) (by simp),
    tsum_eq_single 0 fun l hl => by
      rw [hpol x l (Nat.one_le_iff_ne_zero.2 hl) j d hd, mul_zero],
    hzero x j d hd, pow_zero, one_mul]
  rcases eq_or_ne j i with rfl | hji
  · by_cases hdk : d = k <;> simp [monomialAt, hdk]
  · simp [monomialAt, hji]

/-- A series at one slice gives a family, zero at the others. -/
theorem exists_mem_sliceNodalFamilies_eq (hr : ∀ x, IsDiscRadius (Q x) r) (hS : 0 ≤ S)
    (hr₀ : 0 < r₀) (hr₀S : r₀ * S < 1) (x : X) {u : ℕ → markedFunctions (Q x)}
    (hu : IsNodalSeries (Q x) (some none) none r S u) :
    ∃ e ∈ sliceNodalFamilies Q r S r₀,
      ∀ z i, e.1 (x, z) i = expansionSum (Q x) u z (some (some i)) := by
  classical
  obtain ⟨n', hn'⟩ := hu.poles
  obtain ⟨A, hA⟩ := hu.growth
  let U : ∀ x', ℕ → markedFunctions (Q x') := Function.update (fun _ => 0) x u
  have hU : ∀ x', U x' = 0 ∨ x' = x := fun x' => (eq_or_ne x' x).symm.imp_left
    fun h => Function.update_of_ne h _ _
  have hUx : U x = u := Function.update_self _ _ _
  have hUn : ∀ x', IsNodalSeries (Q x') (some none) none r S (U x') := fun x' => by
    rcases hU x' with h | rfl
    · rw [h]
      exact isNodalSeries_zero _ _ _ _ _
    · rw [hUx]
      exact hu
  obtain ⟨e, he⟩ := exists_seriesFamily_of_nodalSeries Q hr hS hr₀ hr₀S hUn
    (B := -(n' : ℤ)) (A := max A 0)
    (fun x' k i j hj => by
      rcases hU x' with h | rfl
      · simp [h]
      · rw [hUx]
        exact hn' k _ (by simp) (by simp) j hj)
    (fun x' k y hy => by
      rcases hU x' with h | rfl
      · simp only [h, Pi.zero_apply, Submodule.coe_zero, norm_zero]
        positivity
      · rw [hUx]
        exact (hA k y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hS k)))
  exact ⟨e, fun x' => ⟨U x', hUn x', he x'⟩, fun z i => by rw [he, hUx]⟩

/-- A form killed in the slice `x` by the sums of series across its node is killed by the
families. -/
theorem curvePairing_eq_zero_of_mem_sliceNodalFamilies [Fintype ι] [DecidableEq ι] {g : Type*}
    [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g}
    {hκs : κ.IsSymm} {ℓ : ℂ} {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {τ : ∀ i, LevelModule hκ hκs ℓ (H i)} (hτ : ∀ i, IsSmoothModule (τ i))
    (hr : ∀ x, IsDiscRadius (Q x) r) (hS : 0 ≤ S) (hr₀ : 0 < r₀) (hr₀S : r₀ * S < 1) (x : X)
    {F : (⨂[ℂ] i, H i) →ₗ[ℂ] PowerSeries ℂ} {y : g} {v : ⨂[ℂ] i, H i}
    (hF : ∀ f ∈ nodalFamilies (Q x) r S r₀,
      curvePairing (taylorHom hr₀) F (familyAction hτ y f (constCurve _ v)) = 0)
    {e : seriesFamilies (sliceFunctions X r₀) ι} (he : e ∈ sliceNodalFamilies Q r S r₀) :
    curvePairing (slicesHom hr₀ x) F (familyAction hτ y e (constCurve _ v)) = 0 := by
  obtain ⟨u, hu, hue⟩ := he x
  obtain ⟨e₀, he₀, he₀u⟩ := hu.exists_mem_nodalFamilies (hr x) hS hr₀S
  refine (PowerSeries.ext fun D => ?_).trans (hF e₀ he₀)
  rw [coeff_curvePairing_familyAction hτ (slicesHom hr₀ x) F y e
      (e := fun k => otherExpansions (Q x) (u k)) (fun k i j => ?_) v D,
    coeff_curvePairing_familyAction hτ (taylorHom hr₀) F y e₀
      (e := fun k => otherExpansions (Q x) (u k)) (fun k i j => ?_) v D]
  · rw [taylorHom_apply]
    simp only [he₀u]
    rw [(hu.analyticOnNhd_coeff (hr x) hS hr₀S (by simp) (by simp) j).2 hr₀, PowerSeries.coeff_mk]
    rfl
  · rw [slicesHom_apply]
    simp only [hue]
    rw [(hu.analyticOnNhd_coeff (hr x) hS hr₀S (by simp) (by simp) j).2 hr₀, PowerSeries.coeff_mk]
    rfl

end General

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

open scoped Classical in
/-- **The functions of the smoothings of curves with common bounds** are families over the slices:
they reach the monomials up to poles of one order, the series sewn from vacua kill them, and in
each slice their values are all the functions which agree across the node. -/
theorem exists_sliceFamilies (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
    {X : Type} (c : X → PointedCurve S m) {ρ : ℝ} {n : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R)
    (hρ : 0 < ρ) (hb : ∀ x, HasNodalBounds (c x) p q ρ n M R) :
    ∃ (r₀ : ℝ) (hr₀ : 0 < r₀) (n₀ : ℤ)
      (E : Set (seriesFamilies (sliceFunctions X r₀) (PointIndex S' m))), r₀ ≤ ρ * ρ ∧
      (∀ i, ∀ k < (0 : ℤ), ∃ e ∈ E, ∀ xz j, ∀ d < n₀,
        (monomialAt i k j - e.1 xz j).coeff d = 0) ∧
      (∀ l μ x, ∀ Ψ ∈ vacua hN (c x) (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))),
        ∀ F : StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m →ₗ[ℂ] PowerSeries ℂ,
        (∀ w (D : ℕ), PowerSeries.coeff D (F w) = sewnCoeff G γ l μ D Ψ w) →
        ∀ e ∈ E, ∀ y v, curvePairing (slicesHom hr₀ x) F
          (familyAction (ι := PointIndex S' m) (ρ := fun i : PointIndex S' m => slRep hN
              (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i))
            (fun _ => isSmoothModule_slRep hN _) y e (constCurve _ v)) = 0) ∧
      ∀ x, ∀ z ∈ ball (0 : ℂ) r₀, z ≠ 0 → ∀ d : PointIndex S' m → LaurentSeries ℂ,
        (∃ f : (c x).complexStructure.Curve → ℂ,
          IsMatched (c x).insertion (Sum.inl p) (Sum.inl q) ρ z f ∧
          ∀ i, (d i).IsExpansionAtZero
            (f ∘ ((c x).insertion.coord (glueingPointIndex G i)).symm)) →
        ∃ e ∈ E, e.1 (x, z) = d := by
  let Q := fun x => (c x).insertion.reindex (branchPointEquiv (m := m) G)
  have hrQ : ∀ x, IsDiscRadius (Q x) ρ := fun x => (hb x).radius.reindex _
  have hext : ∀ x, discExterior (Q x) ρ = discExterior (c x).insertion ρ := fun x =>
    congrArg compl ((branchPointEquiv (m := m) G).surjective.iUnion_comp
      fun j => ((c x).insertion.coord j).symm '' ball 0 ρ)
  choose f₁ hf₁ using fun x (s : Bool) (k : ℕ) (hk : 1 ≤ k) => (hb x).branch s k hk
  choose tr htr htre using fun x => exists_markedFunctions_reindex (c x).insertion
    (branchPointEquiv (m := m) G)
  let gQ : ∀ x, Bool → ℕ → markedFunctions (Q x) := fun x s k =>
    if hk : 1 ≤ k then tr x (f₁ x s k hk) else 0
  have hp : branchPointEquiv (m := m) G (some none) = Sum.inl p := rfl
  have hq : branchPointEquiv (m := m) G none = Sum.inl q := rfl
  have hg : ∀ x s k, 1 ≤ k →
      (∀ s', ∀ j ≤ (0 : ℤ),
        (expansionHom (Q x) (gQ x s k) (branchPoint (some none) none s')).coeff j =
          if s' = s ∧ j = -(k : ℤ) then 1 else 0) ∧
      (∀ i, i ≠ some none → i ≠ none → ∀ j < -(n : ℤ),
        (expansionHom (Q x) (gQ x s k) i).coeff j = 0) ∧
      ∀ y ∈ discExterior (Q x) ρ, ‖(gQ x s k).1 y‖ ≤ M * R ^ k := by
    intro x s k hk
    obtain ⟨h1, h2, h3⟩ := hf₁ x s k hk
    simp only [gQ, dif_pos hk]
    refine ⟨fun s' j hj => ?_, fun i hia hib j hj => ?_, fun y hy => ?_⟩
    · rw [htre]
      cases s'
      exacts [hp.symm ▸ h1 false j hj, hq.symm ▸ h1 true j hj]
    · rw [htre]
      exact h2 _ (hp ▸ (branchPointEquiv G).injective.ne hia)
        (hq ▸ (branchPointEquiv G).injective.ne hib) j hj
    · rw [htr]
      exact h3 y (hext x ▸ hy)
  -- the rate and the radius
  set rate := ρ⁻¹ * R * (1 + 2 * max M 1)
  have hrate : 0 ≤ rate :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 hρ.le) (zero_le_one.trans hR))
      (by linarith [le_max_right M 1])
  set ρ' := 3 / 2 * ρ
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t < ρ * ρ ∧ t * rate < 1 ∧ t * (R / ρ') < 1 ∧
      2 * M * ((1 - t * (R / ρ'))⁻¹ - 1) < 1 := by
    have hc : ContinuousAt (fun t : ℝ => 2 * M * ((1 - t * (R / ρ'))⁻¹ - 1)) 0 := by
      fun_prop (disch := simp)
    refine (eventually_lt_nhds (mul_pos hρ hρ)).and ?_
    refine (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul rate)).eventually
      (eventually_lt_nhds one_pos)).and ?_
    refine (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul (R / ρ'))).eventually
      (eventually_lt_nhds one_pos)).and ?_
    exact hc.eventually_lt continuousAt_const (by simp)
  obtain ⟨t₀, ht₀, hsub⟩ := Metric.mem_nhds_iff.1 hev
  have hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ / 2 → t < ρ * ρ ∧ t * rate < 1 ∧ t * (R / ρ') < 1 ∧
      2 * M * ((1 - t * (R / ρ'))⁻¹ - 1) < 1 := fun t ht htt =>
    hsub (mem_ball_zero_iff.2 (by rw [Real.norm_of_nonneg ht]; linarith))
  obtain ⟨hr₀ρ, hr₀S, -, -⟩ := hsmall (t₀ / 2) (by linarith) le_rfl
  refine ⟨t₀ / 2, half_pos ht₀, -(n : ℤ), sliceNodalFamilies Q ρ rate (t₀ / 2), hr₀ρ.le,
    fun i k hk => ?_, fun l μ x Ψ hΨ F hF e he y v => ?_, fun x z hz hz0 d ⟨f, hf, hd⟩ => ?_⟩
  · by_cases hkn : k < -(n : ℤ)
    · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = -(k' : ℤ) := ⟨(-k).toNat, by omega⟩
      choose f hf hfi hfo hfb using fun x => (hb x).monomial (glueingPointIndex G i)
        (PointedCurve.glueingPointIndex_ne G i).1 (PointedCurve.glueingPointIndex_ne G i).2 k'
        (by omega)
      have hfQ : ∀ x, tr x (f x) ∈ nodalFunctions (Q x) (some none) none := fun x => by
        obtain ⟨h1, h2⟩ := (mem_nodalFunctions_iff _ _ _).1 (hf x)
        refine (mem_nodalFunctions_iff _ _ _).2 ⟨fun s j hj => ?_, ?_⟩
        · rw [htre]
          cases s
          exacts [hp.symm ▸ h1 false j hj, hq.symm ▸ h1 true j hj]
        · rw [htre, htre, hp, hq]
          exact h2
      choose u hu0 hu hpol hspan hgrow using fun x =>
        exists_isNodalSeries_of_rate (hrQ x) hR (hg x) (hfQ x) (A₀ := M * R ^ k')
          (mul_nonneg hM (pow_nonneg (zero_le_one.trans hR) _))
          (fun y hy => by rw [htr]; exact hfb x y (hext x ▸ hy))
      have hfj : ∀ x j, ∀ d < -(n : ℤ),
          (expansionHom (Q x) (u x 0) (some (some j))).coeff d =
            if j = i ∧ d = -(k' : ℤ) then 1 else 0 := by
        intro x j d hd
        rw [hu0, htre]
        change (expansionHom _ (f x) (glueingPointIndex G j)).coeff d = _
        by_cases hji : j = i
        · subst hji
          simpa using hfi x d hd
        · rw [if_neg fun h => hji h.1]
          refine hfo x _ (fun h => hji ?_) (PointedCurve.glueingPointIndex_ne G j).1
            (PointedCurve.glueingPointIndex_ne G j).2 d hd
          simpa using (branchPointEquiv (m := m) G).injective
            (a₁ := some (some j)) (a₂ := some (some i)) h
      exact exists_mem_sliceNodalFamilies_monomial hrQ hrate (half_pos ht₀) hr₀S hu
        (fun x l hl j => hpol x l hl _ (by simp) (by simp)) hkn hfj hgrow
    · refine ⟨0, zero_mem_sliceNodalFamilies, fun xz j d hd => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · have hdk : d ≠ k := by omega
        simp [monomialAt, hdk]
      · simp [monomialAt, Pi.single_eq_of_ne hji]
  · exact curvePairing_eq_zero_of_mem_sliceNodalFamilies _ hrQ hrate (half_pos ht₀) hr₀S x
      (fun f hf => curvePairing_sewnCoeff_eq_zero G γ hγ l μ (c x) (hrQ x) hrate (half_pos ht₀)
        hr₀S hΨ hF f hf y v) he
  · have hfQ : IsMatched (Q x) (some none) none ρ z f := (isMatched_reindex_iff _ _).2 hf
    obtain ⟨hzr, hzS, hzR, hsm⟩ :=
      hsmall ‖z‖ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le
    obtain ⟨f₀, hf₀, hsum⟩ := hfQ.exists_eq_expansionSum (hg x) hM (zero_le_one.trans hR) (hrQ x)
      (ρ := ρ') (by simp only [ρ']; linarith) (by simp only [ρ']; linarith) hzr hz0 hzR
      (Option.some_ne_none _) hrate hzS hsm
    obtain ⟨A₀, hA₀, hA⟩ := exists_norm_le_discExterior (hrQ x) f₀
    obtain ⟨u, hu0, hu, -, hspan, -⟩ :=
      exists_isNodalSeries_of_rate (hrQ x) hR (hg x) hf₀ hA₀ hA
    obtain ⟨e, hE, he⟩ :=
      exists_mem_sliceNodalFamilies_eq hrQ hrate (half_pos ht₀) hr₀S x hu
    refine ⟨e, hE, funext fun i => ?_⟩
    have hi : branchPointEquiv (m := m) G (some (some i)) = glueingPointIndex G i := rfl
    rw [he, hsum u hu0 hu hspan (some (some i)) (by simp) (by simp) (d i)
      (show (d i).IsExpansionAtZero (f ∘ ((c x).insertion.coord
        (branchPointEquiv (m := m) G (some (some i)))).symm) by rw [hi]; exact hd i)]

end FarTopology.ConformalBlocks

end
