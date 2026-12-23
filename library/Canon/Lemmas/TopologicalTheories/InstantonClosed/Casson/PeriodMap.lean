/-
The periods of twisted forms as a linear map.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.CovariantCurl
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistedPeriods

/-!
# The periods of twisted forms

The period of a form along a path is the end of its primitive from `0`.  Periods are linear in the
form and zero along a loop based at a zero of a primitive.  So closed
forms with equal periods along generators of the group differ by the covariant derivative of a
based function.

## Main definitions

* `FarTopology.InstantonClosed.Casson.period`.

## Main results

* `FarTopology.InstantonClosed.Casson.period_add`, `period_smul`.
* `FarTopology.InstantonClosed.Casson.exists_isPrimitiveOn_sub_of_period_eq`: the difference.
-/

open scoped Manifold ContDiff Quaternion Topology unitInterval
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

open Classical in
/-- The period along a path: the end of the primitive from `0`, and `0` if there is none. -/
def period (A b : Form M) {x y : M} (p : Path x y) : ℍ[ℝ] :=
  if h : ∃ v, IsPrimitiveAlong e A b p v ∧ v 0 = 0 then h.choose 1 else 0

variable {e} {A b b' : Form M} {x y : M} {U V : Set M}

/-- The period is read from any primitive from `0`. -/
theorem period_eq (hA : IsConnection A) {p : Path x y} {v : I → ℍ[ℝ]}
    (hv : IsPrimitiveAlong e A b p v) (h0 : v 0 = 0) : period e A b p = v 1 := by
  have h : ∃ v, IsPrimitiveAlong e A b p v ∧ v 0 = 0 := ⟨v, hv, h0⟩
  rw [period, dif_pos h, h.choose_spec.1.eq hA p.continuous hv (z₀ := 0)
    (h.choose_spec.2.trans h0.symm)]

/-- Periods are in the Lie algebra. -/
theorem re_period (p : Path x y) : (period e A b p).re = 0 := by
  unfold period
  split_ifs with h
  · exact h.choose_spec.1.re_eq_zero 1
  · simp

/-- The covariant derivative is additive. -/
theorem covDeriv_add_apply (a : Fin 3) {ψ ψ' : M → ℍ[ℝ]} {z : M}
    (h : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ψ z) (h' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ψ' z) :
    covDeriv e A (ψ + ψ') a z = covDeriv e A ψ a z + covDeriv e A ψ' a z := by
  have hd : e.deriv a (ψ + ψ') z = e.deriv a ψ z + e.deriv a ψ' z := e.deriv_fun_add a h h'
  simp only [covDeriv, hd, Pi.add_apply, Ring.lie_def, mul_add, add_mul]
  abel

/-- The covariant derivative of a multiple. -/
theorem covDeriv_smul_apply (a : Fin 3) (r : ℝ) {ψ : M → ℍ[ℝ]} {z : M}
    (h : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ψ z) :
    covDeriv e A (r • ψ) a z = r • covDeriv e A ψ a z := by
  simp only [covDeriv, e.deriv_const_smul a r h, Pi.smul_apply, Ring.lie_def, mul_smul_comm,
    smul_mul_assoc, smul_add, smul_sub]

/-- Primitives add. -/
theorem IsPrimitiveOn.add {ψ ψ' : M → ℍ[ℝ]} (h : IsPrimitiveOn e A b U ψ)
    (h' : IsPrimitiveOn e A b' V ψ') : IsPrimitiveOn e A (b + b') (U ∩ V) (ψ + ψ') :=
  fun z hz => ⟨(h z hz.1).1.add (h' z hz.2).1, by
    simp [(h z hz.1).2.1, (h' z hz.2).2.1], fun a => by
    rw [covDeriv_add_apply a ((h z hz.1).1.mdifferentiableAt (by simp))
      ((h' z hz.2).1.mdifferentiableAt (by simp)), (h z hz.1).2.2 a, (h' z hz.2).2.2 a]
    rfl⟩

/-- Multiples of primitives. -/
theorem IsPrimitiveOn.smul {ψ : M → ℍ[ℝ]} (h : IsPrimitiveOn e A b U ψ) (r : ℝ) :
    IsPrimitiveOn e A (r • b) U (r • ψ) :=
  fun z hz => ⟨(contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := r)).smul (h z hz).1, by
    simp [(h z hz).2.1], fun a => by
    rw [covDeriv_smul_apply a r ((h z hz).1.mdifferentiableAt (by simp)), (h z hz).2.2 a]
    rfl⟩

variable {Z : Type*} [TopologicalSpace Z] {γ : Z → M} {v v' : Z → ℍ[ℝ]}

/-- Primitives along a map add. -/
theorem IsPrimitiveAlong.add (h : IsPrimitiveAlong e A b γ v)
    (h' : IsPrimitiveAlong e A b' γ v') : IsPrimitiveAlong e A (b + b') γ (v + v') := fun z => by
  obtain ⟨V, ψ, hV, hz, hψ, hev⟩ := h z
  obtain ⟨V', ψ', hV', hz', hψ', hev'⟩ := h' z
  refine ⟨V ∩ V', ψ + ψ', hV.inter hV', ⟨hz, hz'⟩, hψ.add hψ', ?_⟩
  filter_upwards [hev, hev'] with w e1 e2
  simp [e1, e2]

/-- Multiples of primitives along a map. -/
theorem IsPrimitiveAlong.smul (h : IsPrimitiveAlong e A b γ v) (r : ℝ) :
    IsPrimitiveAlong e A (r • b) γ (r • v) := fun z => by
  obtain ⟨V, ψ, hV, hz, hψ, hev⟩ := h z
  exact ⟨V, r • ψ, hV, hz, hψ.smul r, hev.mono fun w e1 => by simp [e1]⟩

/-- A primitive on a set read along a map into it. -/
theorem IsPrimitiveOn.isPrimitiveAlong {ψ : M → ℍ[ℝ]} (hU : IsOpen U)
    (h : IsPrimitiveOn e A b U ψ) (hγ : ∀ z, γ z ∈ U) :
    IsPrimitiveAlong e A b γ (ψ ∘ γ) :=
  fun z => ⟨U, ψ, hU, hγ z, h, Eventually.of_forall fun _ => rfl⟩

/-- The period along a loop based at a zero of a primitive vanishes. -/
theorem period_eq_zero_of_isPrimitiveOn (hA : IsConnection A) (hU : IsOpen U) {ψ : M → ℍ[ℝ]}
    (h : IsPrimitiveOn e A b U ψ) {p : Path x x} (hp : ∀ t, p t ∈ U) (h0 : ψ x = 0) :
    period e A b p = 0 := by
  rw [period_eq hA (h.isPrimitiveAlong hU hp) (by simp [h0])]
  simp [h0]

variable [T2Space M]

/-- Primitives from `0` exist along paths in the open set. -/
theorem exists_isPrimitiveAlong_zero (hA : IsConnection A) (hb : IsConnection b) (hU : IsOpen U)
    (hflat : ∀ z ∈ U, ∀ a, starCurvature e A a z = 0)
    (hcl : ∀ z ∈ U, ∀ a, starCovCurl e A b a z = 0) {p : Path x y} (hp : ∀ t, p t ∈ U) :
    ∃ v, IsPrimitiveAlong e A b p v ∧ v 0 = 0 := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact exists_isPrimitiveAlong hA hb hU hflat hcl p.continuous hp 0 (by simp)

/-- **Periods are additive** on closed forms. -/
theorem period_add (hA : IsConnection A) (hb : IsConnection b) (hb' : IsConnection b')
    (hU : IsOpen U) (hflat : ∀ z ∈ U, ∀ a, starCurvature e A a z = 0)
    (hcl : ∀ z ∈ U, ∀ a, starCovCurl e A b a z = 0)
    (hcl' : ∀ z ∈ U, ∀ a, starCovCurl e A b' a z = 0) {p : Path x y} (hp : ∀ t, p t ∈ U) :
    period e A (b + b') p = period e A b p + period e A b' p := by
  obtain ⟨v, hv, hv0⟩ := exists_isPrimitiveAlong_zero hA hb hU hflat hcl hp
  obtain ⟨w, hw, hw0⟩ := exists_isPrimitiveAlong_zero hA hb' hU hflat hcl' hp
  rw [period_eq hA (hv.add hw) (by simp [hv0, hw0]), period_eq hA hv hv0, period_eq hA hw hw0]
  rfl

/-- **Periods are homogeneous** on closed forms. -/
theorem period_smul (hA : IsConnection A) (hb : IsConnection b) (hU : IsOpen U)
    (hflat : ∀ z ∈ U, ∀ a, starCurvature e A a z = 0)
    (hcl : ∀ z ∈ U, ∀ a, starCovCurl e A b a z = 0) (r : ℝ) {p : Path x y}
    (hp : ∀ t, p t ∈ U) : period e A (r • b) p = r • period e A b p := by
  obtain ⟨v, hv, hv0⟩ := exists_isPrimitiveAlong_zero hA hb hU hflat hcl hp
  rw [period_eq hA (hv.smul r) (by simp [hv0]), period_eq hA hv hv0]
  rfl

/-- Closed forms with equal periods along generators of the group differ by the covariant
derivative of a based function. -/
theorem exists_isPrimitiveOn_sub_of_period_eq (hA : IsConnection A) (hb : IsConnection b)
    (hb' : IsConnection b') (hU : IsOpen U)
    (hflat : ∀ z ∈ U, ∀ a, starCurvature e A a z = 0)
    (hcl : ∀ z ∈ U, ∀ a, starCovCurl e A b a z = 0)
    (hcl' : ∀ z ∈ U, ∀ a, starCovCurl e A b' a z = 0) [PathConnectedSpace U] (x₀ : U)
    {ι : Type*} (p : ι → Path x₀ x₀)
    (hgen : Subgroup.closure (range fun i =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤)
    (hper : ∀ i, period e A b' ((p i).map continuous_subtype_val) =
      period e A b ((p i).map continuous_subtype_val)) :
    ∃ γ, γ (x₀ : M) = 0 ∧ IsPrimitiveOn e A (b + (-1 : ℝ) • b') U γ := by
  refine exists_isPrimitiveOn_of_periods hA (hb.add (hb'.smul (-1))) hU hflat
    (fun z hz a => by
      rw [starCovCurl_add_smul hb hb', hcl z hz a, hcl' z hz a, smul_zero, add_zero])
    x₀ hgen ?_
  rintro g ⟨i, rfl⟩
  refine ⟨p i, rfl, ?_⟩
  have hp : ∀ t, (p i).map continuous_subtype_val t ∈ U := fun t => (p i t).2
  obtain ⟨v, hv, hv0⟩ := exists_isPrimitiveAlong_zero hA hb hU hflat hcl hp
  obtain ⟨w, hw, hw0⟩ := exists_isPrimitiveAlong_zero hA hb' hU hflat hcl' hp
  refine ⟨_, hv.add (hw.smul (-1)), by simp [hv0, hw0], ?_⟩
  have h := hper i
  rw [period_eq hA hw hw0, period_eq hA hv hv0] at h
  simp [h]

end FarTopology.InstantonClosed.Casson

end
