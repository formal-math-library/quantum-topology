/-
Compact spaces with a flow whose orbit maps are local homeomorphisms are closed oriented
one-manifolds.
-/
import Canon.Bordism.Basic
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# One-manifolds from flows

Let `Λ` be a compact Hausdorff space with a flow `φ : ℝ → Λ → Λ` (`φ 0 = id`,
`φ (s + t) = φ s ∘ φ t`) all of whose orbit maps `t ↦ φ t y` are local homeomorphisms.  Then `Λ`
is a closed oriented one-manifold for which the orbit maps are orientation-preserving local
diffeomorphisms of the real line: `Manifold.exists_closedOrientedManifold_of_flow`.  This is how
a level set of a function on a surface becomes a one-manifold once it carries a flow tangent
to it.

The charts are pushed forward along a parametrisation of `Λ` by a disjoint union of open unit
intervals, realised as the complement of the integer points in the line `ℝ¹`: the interval
`(n, n + 1)` is mapped by the orbit map of the `n`-th point of a countable family of points whose
orbit segments cover `Λ`.  The identifications made by this parametrisation are translations.

## Main definitions

* `Manifold.lineCoordSub a`: the diffeomorphism `u ↦ u 0 - a` from `ℝ¹` to `ℝ`.
* `Manifold.unitIntervals`: the complement of the integer points in `ℝ¹`.
* `Manifold.orbitParam φ xs`: the parametrisation of `Λ` by `Manifold.unitIntervals`.

## Main results

* `Manifold.exists_preservesAt_transition_of_eventually`: transition maps of a map which near
  two points factors through local diffeomorphisms into a common manifold.
* `Manifold.exists_closedOrientedManifold_of_flow`: the one-manifold of a flow.
-/

open Set Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Transition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {K : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold K 1 Z]

/-- Transition maps from local coordinates, with orientations.  Let `q : M → X` be a map which
near `x` is `ι ∘ G₁` and near `y` is `ι ∘ G₂`, for maps `G₁`, `G₂` into a manifold `Z` which are
orientation-preserving local diffeomorphisms at `x` and at `y` respectively, with
`G₁ x = G₂ y`.  Then some map `φ : M → M`, smooth at `x` and preserving orientation there, sends
`x` to `y` and satisfies `q ∘ φ = q` near `x`. -/
theorem exists_preservesAt_transition_of_eventually {X : Type*} {q : M → X} {ι : Z → X}
    {G₁ G₂ : M → Z} {x y : M} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hx : IsLocalDiffeomorphAt I K n G₁ x) (hy : IsLocalDiffeomorphAt I K n G₂ y)
    (hxy : G₁ x = G₂ y) (hq₁ : ∀ᶠ z in 𝓝 x, q z = ι (G₁ z))
    (hq₂ : ∀ᶠ z in 𝓝 y, q z = ι (G₂ z))
    {o : Orientation I M} {oZ : Orientation K Z} (hox : o.PreservesAt oZ G₁ x)
    (hoy : o.PreservesAt oZ G₂ y) :
    ∃ φ : M → M, ContMDiffAt I I n φ x ∧ φ x = y ∧ (∀ᶠ z in 𝓝 x, q (φ z) = q z) ∧
      o.PreservesAt o φ x := by
  have h1 : (hy.localInverse ∘ G₁) x = y := by
    rw [comp_apply, hxy]
    exact hy.localInverse_left_inv hy.localInverse_mem_target
  have hφ : ContMDiffAt I I n (hy.localInverse ∘ G₁) x :=
    ContMDiffAt.comp x (by rw [hxy]; exact hy.localInverse_contMDiffAt) hx.contMDiffAt
  have h2 : ∀ᶠ z in 𝓝 x, G₂ (hy.localInverse (G₁ z)) = G₁ z := by
    have h3 : ∀ᶠ w in 𝓝 (G₁ x), G₂ (hy.localInverse w) = w := by
      rw [hxy]
      exact hy.localInverse_eventuallyEq_right
    exact hx.contMDiffAt.continuousAt.eventually h3
  have h4 : ∀ᶠ z in 𝓝 x, q (hy.localInverse (G₁ z)) = ι (G₂ (hy.localInverse (G₁ z))) := by
    have h5 : Tendsto (hy.localInverse ∘ G₁) (𝓝 x) (𝓝 y) := by
      have h6 := hφ.continuousAt
      rw [ContinuousAt, h1] at h6
      exact h6
    exact h5.eventually hq₂
  refine ⟨hy.localInverse ∘ G₁, hφ, h1, ?_, ?_⟩
  · filter_upwards [h2, h4, hq₁] with z hz hz4 hz1
    rw [comp_apply, hz4, hz, hz1]
  · refine Orientation.PreservesAt.of_comp_left (g := G₂) (o' := o) (o'' := oZ) ?_ ?_ ?_
      (hφ.mdifferentiableAt hn)
    · rw [h1]
      exact hoy
    · exact hox.congr_of_eventuallyEq (h2.mono fun z hz => hz.symm)
    · rw [h1]
      exact hy.contMDiffAt.mdifferentiableAt hn

end Transition

/-! ### The disjoint union of unit intervals -/

/-- The coordinate of the line `ℝ¹`, shifted by `a`: the diffeomorphism `u ↦ u 0 - a` onto the
real line. -/
def lineCoordSub (a : ℝ) : EuclideanSpace ℝ (Fin 1) ≃ₘ^∞⟮𝓡 1, 𝓘(ℝ, ℝ)⟯ ℝ where
  toFun u := u 0 - a
  invFun t := EuclideanSpace.single 0 (t + a)
  left_inv u := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  right_inv t := by simp
  contMDiff_toFun :=
    (by fun_prop : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 1) => u 0 - a).contMDiff
  contMDiff_invFun := by
    refine ContDiff.contMDiff ?_
    change ContDiff ℝ ∞ fun t : ℝ => EuclideanSpace.single (0 : Fin 1) (t + a)
    rw [contDiff_euclidean]
    intro i
    rw [Subsingleton.elim i 0]
    simp only [PiLp.single_apply, if_true]
    fun_prop

/-- The complement of the integer points in the line `ℝ¹`: the disjoint union of the open unit
intervals `(n, n + 1)`, `n` an integer. -/
def unitIntervals : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨(fun u : EuclideanSpace ℝ (Fin 1) => u 0) ⁻¹' (range ((↑) : ℤ → ℝ))ᶜ,
    Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.preimage (by fun_prop)⟩

/-- The coordinate of a point of the unit intervals is not an integer. -/
theorem unitIntervals_ne (z : unitIntervals) (n : ℤ) :
    (z : EuclideanSpace ℝ (Fin 1)) 0 ≠ n := fun h => z.2 ⟨n, h.symm⟩

/-- A point of the unit intervals lies in the interval starting at the integer part of its
coordinate. -/
theorem unitIntervals_mem_Ioo (z : unitIntervals) :
    (z : EuclideanSpace ℝ (Fin 1)) 0 ∈
      Ioo ((⌊(z : EuclideanSpace ℝ (Fin 1)) 0⌋ : ℤ) : ℝ)
        (⌊(z : EuclideanSpace ℝ (Fin 1)) 0⌋ + 1) :=
  ⟨lt_of_le_of_ne (Int.floor_le _) (unitIntervals_ne z _).symm, Int.lt_floor_add_one _⟩

/-- The integer part of the coordinate is locally constant on the unit intervals. -/
theorem unitIntervals_eventually_floor_eq (z : unitIntervals) :
    ∀ᶠ w : unitIntervals in 𝓝 z,
      ⌊(w : EuclideanSpace ℝ (Fin 1)) 0⌋ = ⌊(z : EuclideanSpace ℝ (Fin 1)) 0⌋ := by
  have hc : Continuous fun w : unitIntervals => (w : EuclideanSpace ℝ (Fin 1)) 0 := by fun_prop
  filter_upwards [(isOpen_Ioo.preimage hc).mem_nhds (unitIntervals_mem_Ioo z)] with w hw
  exact Int.floor_eq_iff.2 ⟨hw.1.le, hw.2⟩

/-- The coordinate of the unit intervals, shifted by `a`. -/
def unitIntervalsCoord (a : ℝ) (z : unitIntervals) : ℝ :=
  (z : EuclideanSpace ℝ (Fin 1)) 0 - a

/-- The shifted coordinates of the unit intervals are local diffeomorphisms to the line. -/
theorem isLocalDiffeomorph_unitIntervalsCoord (a : ℝ) :
    IsLocalDiffeomorph (𝓡 1) 𝓘(ℝ, ℝ) ∞ (unitIntervalsCoord a) := fun z =>
  IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ) ℝ (isLocalDiffeomorph_subtype_val unitIntervals z)
    ((lineCoordSub a).isLocalDiffeomorph z.1)

/-- The orientation of the unit intervals in the direction of the increasing coordinate. -/
def unitIntervalsOrientation : Orientation (𝓡 1) unitIntervals :=
  lineOrientation.comap (unitIntervalsCoord 0)
    ((isLocalDiffeomorph_unitIntervalsCoord 0).contMDiff.of_le (by simp))
    fun z => (isLocalDiffeomorph_unitIntervalsCoord 0 z).bijective_mfderiv (by simp)

/-- The shifted coordinates of the unit intervals preserve orientation. -/
theorem preservesAt_unitIntervalsCoord (a : ℝ) (z : unitIntervals) :
    unitIntervalsOrientation.PreservesAt lineOrientation (unitIntervalsCoord a) z := by
  have h1 : unitIntervalsOrientation.PreservesAt lineOrientation (unitIntervalsCoord 0) z :=
    Orientation.preserves_comap _ _ _ _ z
  have h2 : lineOrientation.PreservesAt lineOrientation (fun t : ℝ => t - a)
      (unitIntervalsCoord 0 z) :=
    Orientation.preservesAt_ofModel_of_hasDerivAt_pos ((hasDerivAt_id _).sub_const a) one_pos _
  have h3 : unitIntervalsCoord a = (fun t : ℝ => t - a) ∘ unitIntervalsCoord 0 := by
    funext w
    simp [unitIntervalsCoord]
  rw [h3]
  exact h2.comp h1 ((hasDerivAt_id _).sub_const a).differentiableAt.mdifferentiableAt
    (((isLocalDiffeomorph_unitIntervalsCoord 0 z).contMDiffAt).mdifferentiableAt (by simp))

/-! ### The parametrisation by orbit segments -/

section Param

variable {Λ : Type*} (φ : ℝ → Λ → Λ) (xs : ℤ → Λ)

/-- The parametrisation of a space `Λ` with a flow `φ` by the unit intervals: the interval
`(n, n + 1)` is mapped by the orbit map of the point `xs n`. -/
def orbitParam (z : unitIntervals) : Λ :=
  φ ((z : EuclideanSpace ℝ (Fin 1)) 0 - ⌊(z : EuclideanSpace ℝ (Fin 1)) 0⌋)
    (xs ⌊(z : EuclideanSpace ℝ (Fin 1)) 0⌋)

variable {φ}

/-- Near a point `z`, the parametrisation is the orbit map of the image of `z`, in the
coordinate centred at `z`. -/
theorem orbitParam_eventuallyEq (hadd : ∀ s t y, φ (s + t) y = φ s (φ t y))
    (z : unitIntervals) (a : ℝ) :
    ∀ᶠ w in 𝓝 z, orbitParam φ xs w =
      φ (unitIntervalsCoord ((z : EuclideanSpace ℝ (Fin 1)) 0 - a) w - a) (orbitParam φ xs z) := by
  filter_upwards [unitIntervals_eventually_floor_eq z] with w hw
  rw [orbitParam, orbitParam, hw, ← hadd]
  congr 1
  simp only [unitIntervalsCoord]
  ring

/-- The orbit segments of the points `xs n` cover `Λ`, so the parametrisation is surjective. -/
theorem surjective_orbitParam (hcov : ∀ y, ∃ n : ℤ, ∃ t ∈ Ioo (0 : ℝ) 1, φ t (xs n) = y) :
    Surjective (orbitParam φ xs) := by
  intro y
  obtain ⟨n, t, ht, rfl⟩ := hcov y
  have hfl : ⌊(n : ℝ) + t⌋ = n := Int.floor_eq_iff.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem : EuclideanSpace.single (0 : Fin 1) ((n : ℝ) + t) ∈ unitIntervals := by
    rintro ⟨k, hk⟩
    have hk' : (k : ℝ) = n + t := by simpa using hk
    rw [← hk', Int.floor_intCast] at hfl
    rw [hfl] at hk'
    linarith [ht.1]
  refine ⟨⟨_, hmem⟩, ?_⟩
  simp [orbitParam, hfl]

/-- The identifications made by the parametrisation are smooth and preserve orientation. -/
theorem exists_transition_orbitParam (hadd : ∀ s t y, φ (s + t) y = φ s (φ t y))
    {x y : unitIntervals} (h : orbitParam φ xs x = orbitParam φ xs y) :
    ∃ ψ : unitIntervals → unitIntervals, ContMDiffAt (𝓡 1) (𝓡 1) ∞ ψ x ∧ ψ x = y ∧
      (∀ᶠ z in 𝓝 x, orbitParam φ xs (ψ z) = orbitParam φ xs z) ∧
        unitIntervalsOrientation.PreservesAt unitIntervalsOrientation ψ x := by
  have h1 := orbitParam_eventuallyEq xs hadd x 0
  have h2 := orbitParam_eventuallyEq xs hadd y 0
  simp only [sub_zero] at h1 h2
  rw [← h] at h2
  exact exists_preservesAt_transition_of_eventually (ι := fun t => φ t (orbitParam φ xs x))
    (by simp) (isLocalDiffeomorph_unitIntervalsCoord _ x)
    (isLocalDiffeomorph_unitIntervalsCoord _ y) (by simp [unitIntervalsCoord]) h1 h2
    (preservesAt_unitIntervalsCoord _ x) (preservesAt_unitIntervalsCoord _ y)

variable [TopologicalSpace Λ]

/-- The parametrisation is a local homeomorphism when the orbit maps are. -/
theorem isLocalHomeomorph_orbitParam (hadd : ∀ s t y, φ (s + t) y = φ s (φ t y))
    (hloc : ∀ y, IsLocalHomeomorph fun t => φ t y) : IsLocalHomeomorph (orbitParam φ xs) := by
  refine IsLocalHomeomorph.mk _ fun z => ?_
  have hg : IsLocalHomeomorph ((fun t => φ t (orbitParam φ xs z)) ∘
      unitIntervalsCoord ((z : EuclideanSpace ℝ (Fin 1)) 0)) :=
    (hloc _).comp (isLocalDiffeomorph_unitIntervalsCoord _).isLocalHomeomorph
  obtain ⟨e, hze, he⟩ := hg z
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (orbitParam_eventuallyEq xs hadd z 0)
  refine ⟨e.restrOpen U hUo, ⟨hze, hzU⟩, fun w hw => ?_⟩
  have h1 := hU w hw.2
  simp only [sub_zero] at h1
  rw [h1]
  exact congrFun he w

end Param

/-! ### The one-manifold of a flow -/

/-- **The one-manifold of a flow.**  Let `Λ` be a compact Hausdorff space with a flow `φ` all of
whose orbit maps `t ↦ φ t y` are local homeomorphisms.  Then `Λ` is homeomorphic to a closed
oriented one-manifold `L` for which every orbit map is a local diffeomorphism of the real line
into `L` preserving orientation. -/
theorem exists_closedOrientedManifold_of_flow {Λ : Type} [TopologicalSpace Λ] [T2Space Λ]
    [CompactSpace Λ] (φ : ℝ → Λ → Λ) (hzero : ∀ y, φ 0 y = y)
    (hadd : ∀ s t y, φ (s + t) y = φ s (φ t y))
    (hloc : ∀ y, IsLocalHomeomorph fun t => φ t y) :
    ∃ (L : BordismB.ClosedOrientedManifold 1) (e : L.carrier ≃ₜ Λ), ∀ (y : Λ) (t : ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => e.symm (φ t y)) t ∧
        lineOrientation.PreservesAt L.orientation (fun t => e.symm (φ t y)) t := by
  rcases isEmpty_or_nonempty Λ with hΛ | hΛ
  · let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Λ := ChartedSpace.empty _ _
    exact ⟨{ carrier := Λ, orientation := Orientation.ofIsEmpty }, Homeomorph.refl Λ,
      fun y => isEmptyElim y⟩
  · obtain ⟨xs, hcov⟩ : ∃ xs : ℤ → Λ, ∀ y, ∃ n : ℤ, ∃ t ∈ Ioo (0 : ℝ) 1, φ t (xs n) = y := by
      have hopen : ∀ y : Λ, IsOpen ((fun t => φ t y) '' Ioo (0 : ℝ) 1) := fun y =>
        (hloc y).isOpenMap _ isOpen_Ioo
      have hcover : (univ : Set Λ) ⊆ ⋃ y : Λ, (fun t => φ t y) '' Ioo (0 : ℝ) 1 := by
        intro y _
        refine mem_iUnion.2 ⟨φ (-(1 / 2)) y, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        change φ (1 / 2) (φ (-(1 / 2)) y) = y
        rw [← hadd, add_neg_cancel, hzero]
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
      obtain ⟨y₀⟩ := hΛ
      obtain ⟨g, hg⟩ := ((s.finite_toSet.insert y₀).countable).exists_eq_range
        (insert_nonempty _ _)
      refine ⟨fun n => g n.toNat, fun y => ?_⟩
      obtain ⟨x, hx, t, ht, rfl⟩ : ∃ x ∈ s, ∃ t ∈ Ioo (0 : ℝ) 1, φ t x = y := by
        simpa using hs (mem_univ y)
      have hxg : x ∈ range g := hg ▸ mem_insert_of_mem _ hx
      obtain ⟨k, rfl⟩ := hxg
      exact ⟨k, t, ht, by simp⟩
    have hq := isLocalHomeomorph_orbitParam xs hadd hloc
    have hsurj := surjective_orbitParam xs hcov
    have htr : HasContMDiffTransitions (𝓡 1) ∞ (orbitParam φ xs) := fun x y h => by
      obtain ⟨ψ, h1, h2, h3, -⟩ := exists_transition_orbitParam xs hadd h
      exact ⟨ψ, h1, h2, h3⟩
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Λ := hq.chartedSpace hsurj
    have : IsManifold (𝓡 1) ∞ Λ := isManifold_chartedSpace hq hsurj htr
    have hqd : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (orbitParam φ xs) :=
      isLocalDiffeomorph_chartedSpace hq hsurj htr
    obtain ⟨oΛ, hoΛ, -⟩ := Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞)
      (by simp) unitIntervalsOrientation hqd hsurj fun x y h => by
        obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_transition_orbitParam xs hadd h
        exact ⟨ψ, h2, h3, h1.mdifferentiableAt (by simp), h4⟩
    refine ⟨{ carrier := Λ, orientation := oΛ }, Homeomorph.refl Λ, fun y t => ?_⟩
    obtain ⟨u, hu⟩ := hsurj (φ t y)
    have hev : orbitParam φ xs =ᶠ[𝓝 u] (fun t => φ t y) ∘
        unitIntervalsCoord ((u : EuclideanSpace ℝ (Fin 1)) 0 - t) := by
      filter_upwards [orbitParam_eventuallyEq xs hadd u t] with w hw
      rw [hw, hu, ← hadd, comp_apply]
      congr 1
      ring
    have hG : unitIntervalsCoord ((u : EuclideanSpace ℝ (Fin 1)) 0 - t) u = t := by
      simp [unitIntervalsCoord]
    have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => φ t y)
        (unitIntervalsCoord ((u : EuclideanSpace ℝ (Fin 1)) 0 - t) u) :=
      isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_unitIntervalsCoord _ u)
        (isLocalDiffeomorphAt_congr_of_eventuallyEq (hqd u) hev)
    have ho : lineOrientation.PreservesAt oΛ (fun t => φ t y)
        (unitIntervalsCoord ((u : EuclideanSpace ℝ (Fin 1)) 0 - t) u) :=
      Orientation.PreservesAt.of_comp_right (preservesAt_unitIntervalsCoord _ u)
        ((hoΛ u).congr_of_eventuallyEq hev) (hd.contMDiffAt.mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_unitIntervalsCoord _ u).contMDiffAt.mdifferentiableAt (by simp))
    rw [hG] at hd ho
    exact ⟨hd, ho⟩

end Manifold
