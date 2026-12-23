/-
The zeros of a section at late times.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PersistentZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallNormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformZeros

/-!
# Zeros at late times

A section over `ℝ × Y` comes to rest at the ends of the time. Near each point of `Y` we have the
filter of its late zeros. Functions on a strip that move the zeros have limits there.

## Main definitions

* `SeibergWitten.VortexSurface.lateZeros`: the late zeros near a point.
* `SeibergWitten.VortexSurface.LiftEnd`: limits of functions on a strip.

## Main results

* `SeibergWitten.VortexSurface.HasEnd.tendsto_pathDeriv_late`: derivatives at late times.
* `SeibergWitten.VortexSurface.IsCurveSetting.tendsto_foot`: the centres of late normal discs.
* `SeibergWitten.VortexSurface.exists_isClosed_mem_lateZeros`: late zeros over a compact set.
-/

open Filter Manifold Set Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ} {σ : ℝ → Y → ℍ[ℝ]} {ς : ℝ}

/-- The zeros of `σ` at late times near the point `y` of the slice, for the end `ς` of the time. -/
def lateZeros (σ : ℝ → Y → ℍ[ℝ]) (ς : ℝ) (y : Y) : Filter (ℝ × Y) :=
  comap (fun p => ς * p.1) atTop ⊓ comap Prod.snd (𝓝 y) ⊓ 𝓟 {p | σ p.1 p.2 = 0}

theorem tendsto_lateZeros {α : Type*} {f : α → ℝ × Y} {l : Filter α} {y : Y} :
    Tendsto f l (lateZeros σ ς y) ↔ Tendsto (fun a => ς * (f a).1) l atTop ∧
      Tendsto (fun a => (f a).2) l (𝓝 y) ∧ ∀ᶠ a in l, σ (f a).1 (f a).2 = 0 := by
  rw [lateZeros, tendsto_inf, tendsto_inf, tendsto_comap_iff, tendsto_comap_iff, tendsto_principal,
    and_assoc]
  rfl

/-- Late zeros near a point contain all late zeros over a closed neighbourhood. -/
private theorem exists_isClosed_of_mem_lateZeros [RegularSpace Y] {y : Y} {U : Set (ℝ × Y)}
    (hU : U ∈ lateZeros σ ς y) : ∃ N ∈ 𝓝 y, IsClosed N ∧ ∃ T, ∀ p : ℝ × Y, σ p.1 p.2 = 0 →
      p.2 ∈ N → T ≤ ς * p.1 → p ∈ U := by
  have h1 := ((atTop_basis.comap fun p : ℝ × Y => ς * p.1).inf
    ((closed_nhds_basis y).comap Prod.snd)).inf_principal {p : ℝ × Y | σ p.1 p.2 = 0}
  obtain ⟨⟨T, N⟩, ⟨-, hN, hNc⟩, h2⟩ := h1.mem_iff.1 hU
  exact ⟨N, hN, hNc, T, fun p h0 hp hT => h2 ⟨⟨hT, hp⟩, h0⟩⟩

/-- **Late zeros over a compact set**: a closed set of them with a given property. -/
theorem exists_isClosed_mem_lateZeros [RegularSpace Y] (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2)
    {Z : Set Y} (hZ : IsCompact Z) {P : Set (ℝ × Y) → Prop} (h0 : P ∅)
    (hP : ∀ S S', P S → P S' → P (S ∪ S'))
    (h : ∀ y ∈ Z, ∃ U ∈ lateZeros σ ς y, ∀ S ⊆ U, IsClosed S → (∀ p ∈ S, σ p.1 p.2 = 0) → P S) :
    ∃ D, IsClosed D ∧ (∀ p ∈ D, σ p.1 p.2 = 0) ∧ P D ∧ ∀ y ∈ Z, D ∈ lateZeros σ ς y := by
  refine hZ.induction_on (p := fun Z => ∃ D, IsClosed D ∧ (∀ p ∈ D, σ p.1 p.2 = 0) ∧ P D ∧
    ∀ y ∈ Z, D ∈ lateZeros σ ς y) ⟨∅, isClosed_empty, fun p hp => hp.elim, h0, fun y hy => hy.elim⟩
      ?_ ?_ ?_
  · rintro s t hst ⟨D, h1, h2, h3, h4⟩
    exact ⟨D, h1, h2, h3, fun y hy => h4 y (hst hy)⟩
  · rintro s t ⟨D, h1, h2, h3, h4⟩ ⟨D', h1', h2', h3', h4'⟩
    exact ⟨D ∪ D', h1.union h1', fun p hp => hp.elim (h2 p) (h2' p), hP _ _ h3 h3',
      fun y hy => hy.elim (fun hy => mem_of_superset (h4 y hy) subset_union_left)
        fun hy => mem_of_superset (h4' y hy) subset_union_right⟩
  · intro y hy
    obtain ⟨U, hU, hUP⟩ := h y hy
    obtain ⟨N, hN, hNc, T, hT⟩ := exists_isClosed_of_mem_lateZeros hU
    have h1 : IsClosed {p : ℝ × Y | σ p.1 p.2 = 0 ∧ p.2 ∈ N ∧ T ≤ ς * p.1} :=
      (isClosed_eq hσ continuous_const).inter ((hNc.preimage continuous_snd).inter
        (isClosed_le continuous_const (continuous_const.mul continuous_fst)))
    refine ⟨interior N, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hN), _, h1,
      fun p hp => hp.1, hUP _ (fun p hp => hT p hp.1 hp.2.1 hp.2.2) h1 fun p hp => hp.1,
      fun y hy => ?_⟩
    obtain ⟨h2, h3, h4⟩ := tendsto_lateZeros.1 (tendsto_id (x := lateZeros σ ς y))
    filter_upwards [h2.eventually_ge_atTop T, h3.eventually (mem_interior_iff_mem_nhds.1 hy), h4]
      with p h2 h3 h4 using ⟨h4, h3, h2⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The zeros of `σ` at which a function on the strip may have a normal field, if its components `j`
are zero at the places with real parts off `I j`. -/
def stripZeros (σ : ℝ → Y → ℍ[ℝ]) (π : ℝ × Y → ℂ)
    (L L' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]) (I : Fin n → Set ℝ) : Set (ℝ × Y) :=
  {p | σ p.1 p.2 = 0 ∧ ∃ j b, (π p).re ∈ I j ∧
    (L p (EuclideanSpace.single j b) ≠ 0 ∨ L' p (EuclideanSpace.single j b) ≠ 0)}

/-- Limits of functions on a strip at an end of the time: over the points `y` of the set `Z` the
place is `s y`, the motions are `E y` and `E' y`, and the factor is `h y`. -/
structure LiftEnd (Y : Type*) (n : ℕ) where
  /-- The limits of the zeros. -/
  Z : Set Y
  /-- The places in the interval. -/
  s : Y → ℝ
  /-- The motions of the zeros. -/
  E : Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]
  /-- The motions for the values of the linearised equation. -/
  E' : Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]
  /-- The factor of the values. -/
  h : Y → ℍ[ℝ]

/-- All late zeros of `σ` near the point `y` are moved by the motions `X`, `X'` with the factor `H`,
and their places and these maps have the limits `Q`. The strip has the unit of time `c`. -/
structure LiftEnd.HasLimits (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (c ς : ℝ)
    (σ : ℝ → Y → ℍ[ℝ]) (π : ℝ × Y → ℂ) (L L' X X' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ])
    (H : ℝ × Y → ℍ[ℝ]) (Q : LiftEnd Y n) (y : Y) : Prop where
  place : Tendsto (fun p => π p - (p.1 / c : ℝ) * Complex.I) (lateZeros σ ς y) (𝓝 (Q.s y))
  motion : Tendsto X (lateZeros σ ς y) (𝓝 (Q.E y))
  motion' : Tendsto X' (lateZeros σ ς y) (𝓝 (Q.E' y))
  factor : Tendsto H (lateZeros σ ς y) (𝓝 (Q.h y))
  eventually_eq : ∀ᶠ p in lateZeros σ ς y, ∀ b,
    L p b = pathDeriv e σ p.1 p.2 (X p b) ∧ L' p b = H p * pathDeriv e σ p.1 p.2 (X' p b)

/-- The late zeros of `σ` with fields of functions that are zero off `I` are near the set `Z`, and
all late zeros near this set have the limits `Q`. -/
structure LiftEnd.IsEnd (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (c ς : ℝ) (I : Fin n → Set ℝ)
    (σ : ℝ → Y → ℍ[ℝ]) (π : ℝ × Y → ℂ) (L L' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ])
    (Q : LiftEnd Y n) : Prop where
  exists_abs_sub_le : ∃ M, ∀ p ∈ stripZeros σ π L L' I, |c * (π p).im - p.1| ≤ M
  mem {y : Y} (h : ∃ᶠ p in lateZeros σ ς y, p ∈ stripZeros σ π L L' I) : y ∈ Q.Z
  exists_motion : ∃ X X' H, ∀ y ∈ Q.Z, Q.HasLimits e c ς σ π L L' X X' H y

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {x : Y → ℍ[ℝ]} {l : Filter (ℝ × Y)} {y : Y}

section HasEnd

variable (hx : HasEnd e x fun t => σ (ς * t)) (hς : |ς| = 1)
  (hl : Tendsto (fun p => ς * p.1) l atTop) (hy : Tendsto Prod.snd l (𝓝 y))
include hx hς hl hy

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A section at late times. -/
theorem HasEnd.tendsto_late (hxc : Continuous x) : Tendsto (fun p => σ p.1 p.2) l (𝓝 (x y)) := by
  have h2 : ς * ς = 1 := by rw [← abs_mul_abs_self, hς, one_mul]
  have h1 : Tendsto (fun p : ℝ × Y => σ p.1 p.2 - x p.2) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hl.eventually (Metric.tendstoUniformly_iff.1 hx.tendstoUniformly ε hε)]
      with p hp
    have h3 := hp p.2
    rwa [← mul_assoc, h2, one_mul, dist_comm, dist_eq_norm, ← dist_zero_right] at h3
  simpa using h1.add ((hxc.tendsto y).comp hy)

include he in
/-- The derivatives of a section at late times. -/
theorem HasEnd.tendsto_pathDeriv_late
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hxc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x) {b : ℝ × Y → ℍ[ℝ]} {b₀ : ℍ[ℝ]}
    (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun p => pathDeriv e σ p.1 p.2 (b p)) l (𝓝 (pathDeriv e (fun _ => x) 0 y b₀)) := by
  have h2 : ς * ς = 1 := by rw [← abs_mul_abs_self, hς, one_mul]
  have hσ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ (ς * p.1) p.2 :=
    hσ.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
  have h3 (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (h : ℍ[ℝ]) : pathDeriv e f t y h =
      ∑ j, ⟪normalVector e f t y (unit j), h⟫ • unit j := by
    have h4 (j : Fin 4) := inner_normalVector (e := e) (σ := f) (t, y) (unit j) h
    simp only [derivMap_apply] at h4
    simp only [h4, sum_inner_unit_smul]
  have h4 (p : ℝ × Y) : pathDeriv e σ p.1 p.2 (b p) = pathDeriv e (fun t => σ (ς * t)) (ς * p.1) p.2
      (((ς * (b p).re : ℝ) : ℍ[ℝ]) + (b p).im) := by
    rw [pathDeriv, pathDeriv, deriv_comp_mul_left ς (fun t => σ t p.2), ← mul_assoc, h2, one_mul]
    simp [smul_smul, mul_right_comm ς, h2]
  have h5 : Tendsto (fun p => ((ς * (b p).re : ℝ) : ℍ[ℝ]) + (b p).im) l
      (𝓝 (((ς * b₀.re : ℝ) : ℍ[ℝ]) + b₀.im)) :=
    ((Quaternion.continuous_coe.tendsto _).comp
      (((Quaternion.continuous_re.tendsto b₀).comp hb).const_mul ς)).add
        ((Quaternion.continuous_im.tendsto b₀).comp hb)
  have h6 : pathDeriv e (fun _ => x) 0 y b₀ =
      pathDeriv e (fun _ => x) 0 y (((ς * b₀.re : ℝ) : ℍ[ℝ]) + b₀.im) := by
    simp [pathDeriv]
  simp only [h4]
  rw [h6]
  simp only [h3]
  exact tendsto_finsetSum _ fun j _ => ((hx.tendsto_normalVector (he := he) hσ' hxc hl hy
    tendsto_const_nhds).inner h5).smul_const _

end HasEnd

variable [T2Space Y] [CompactSpace Y] {u : (y : Y) → TangentSpace (𝓡 3) y}
  {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The time of the centre of a normal disc. -/
theorem IsCurveSetting.exists_abs_fst_sub_foot_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) :
    ∃ C, ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → |p.1 - (foot p).1| ≤ C * ‖σ p.1 p.2‖ := by
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap h.exists_norm_le
  obtain ⟨c, hc, hσc⟩ := hσ.exists_le
  refine ⟨C, fun p hp => abs_fst_sub_foot_le hσ.contMDiff hσ.imQ_mul
    (contMDiff_direction he u h.contMDiff_field h.field_ne_zero) hn1 h.contMDiff h.dotProduct_self
    h.isRetraction hC0 hC hp ?_⟩
  refine mem_regularSet_of_normalVector (h.dotProduct_self (foot p).1 (foot p).2)
    (hn1 (foot p).2) fun w hw hw0 => ?_
  have h1 := hσc _ _ (by rwa [h.isRetraction.eq_zero p hp, norm_zero]) w hw
  rw [hw0, norm_zero] at h1
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hc)

/-- Near the zeros the centres of the normal discs are near. -/
theorem IsCurveSetting.tendsto_foot (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hl : Tendsto (fun p => ς * p.1) l atTop)
    (hy : Tendsto Prod.snd l (𝓝 y)) (h0 : Tendsto (fun p => σ p.1 p.2) l (𝓝 0)) :
    Tendsto foot l (lateZeros σ ς y) ∧ Tendsto (fun p => p.1 - (foot p).1) l (𝓝 0) := by
  have hd : ∀ᶠ p in l, ‖σ p.1 p.2‖ < d := by
    have h1 := h0.norm
    rw [norm_zero] at h1
    exact h1.eventually_lt_const h.isRetraction.pos
  obtain ⟨C, hC⟩ := h.exists_abs_fst_sub_foot_le hσ
  have h2 (C : ℝ) : Tendsto (fun p : ℝ × Y => C * ‖σ p.1 p.2‖) l (𝓝 0) := by
    simpa using h0.norm.const_mul C
  have h3 : Tendsto (fun p => p.1 - (foot p).1) l (𝓝 0) :=
    squeeze_zero_norm' (hd.mono fun p hp => hC p hp) (h2 C)
  refine ⟨tendsto_lateZeros.2 ⟨?_, ?_, hd.mono fun p hp => h.isRetraction.eq_zero p hp⟩, h3⟩
  · exact (hl.atTop_add (h3.const_mul (-ς))).congr fun p => by ring
  · refine tendsto_nhds.2 fun U hU hyU => ?_
    obtain ⟨f, f0, f1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 3)
      hU.isClosed_compl (isClosed_singleton (x := y))
      (disjoint_singleton_right.2 fun h => h hyU)
    obtain ⟨D, hD⟩ := h.exists_abs_sub_foot_le hσ (hasBoundedDerivs_const he f.contMDiff)
    have h4 : Tendsto (fun p : ℝ × Y => f p.2 - f (foot p).2) l (𝓝 0) :=
      squeeze_zero_norm' (hd.mono fun p hp => hD p.1 p.2 hp) (h2 D)
    have h5 : Tendsto (fun p : ℝ × Y => f (foot p).2) l (𝓝 1) := by
      have h5 := ((f.contMDiff.continuous.tendsto y).comp hy).sub h4
      rw [show f y = 1 from f1 rfl, sub_zero] at h5
      exact h5.congr fun p => sub_sub_cancel _ _
    filter_upwards [h5.eventually_const_lt zero_lt_one] with p hp
    by_contra h6
    exact hp.ne' (f0 h6)

end SeibergWitten.VortexSurface
