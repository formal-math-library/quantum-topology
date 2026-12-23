import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.Lines

/-!
# Sections of lines on two charts of a curve

A line on a smooth projective connected curve with frames on two affine charts is given by a unit on
the overlap.  Its degree is additive in this unit, it is not negative if there is a section other
than zero, and if it is zero such a section vanishes nowhere.

## Main results

* `CurveField.degree_glueDivisor_mul`: the degree is additive.
* `ClassicalLanglands.CurveBridge.transitionDegree_nonneg`: sections and the degree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicSet AlgebraicGeometry

namespace CurveField

variable {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [IsCurveField k K]
  {A₀ A₁ : Set (Place k K)} (h₀ : IsAffineSet A₀)

omit [IsAlgClosed k] [IsCurveField k K] in
/-- The degree of a glued line is additive in the transition. -/
theorem degree_glueDivisor_mul {t t' : K} (ht : t ≠ 0) (ht' : t' ≠ 0) :
    degree (glueDivisor h₀ (t * t')) =
      degree (glueDivisor h₀ t) + degree (glueDivisor h₀ t') := by
  simp only [degree_glueDivisor, ord_mul _ ht ht', Finset.sum_add_distrib, neg_add]

/-- A line with a section other than zero has degree at least zero, and the section vanishes
nowhere if the degree is zero. -/
theorem degree_glueDivisor_nonneg (hcov : A₀ ∪ A₁ = Set.univ) {s₀ s₁ t : K}
    (hs₀ : s₀ ∈ regularOn (k := k) A₀) (hs₁ : s₁ ∈ regularOn (k := k) A₁) (h : s₀ = t * s₁)
    (h0 : s₀ ≠ 0) (ht : ∀ x ∈ A₀ ∩ A₁, ord x t = 0) :
    0 ≤ degree (glueDivisor h₀ t) ∧ (degree (glueDivisor h₀ t) ≤ 0 →
      s₀⁻¹ ∈ regularOn (k := k) A₀ ∧ s₁⁻¹ ∈ regularOn (k := k) A₁) := by
  have ht0 : t ≠ 0 := fun h' => h0 (by rw [h, h', zero_mul])
  have h1 : s₁ ≠ 0 := fun h' => h0 (by rw [h, h', mul_zero])
  set D := principal (k := k) s₀ + glueDivisor h₀ t
  have hD : degree (glueDivisor h₀ t) = D.sum fun _ n => n := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
    exact (zero_add _).symm.trans (congrArg (· + _) (degree_principal s₀).symm)
  have hin : ∀ x ∈ A₀, D x = ord x s₀ := fun x hx => by
    rw [Finsupp.add_apply, glueDivisor_of_mem h₀ t hx, add_zero, principal_apply]
  have hout : ∀ x ∉ A₀, D x = ord x s₁ := fun x hx => by
    rw [Finsupp.add_apply, glueDivisor_of_notMem h₀ t hx, principal_apply, h, ord_mul _ ht0 h1]
    ring
  have hpos : ∀ x, 0 ≤ D x := fun x => by
    by_cases hx : x ∈ A₀
    · rw [hin x hx]
      exact (mem_ring_iff x h0).1 (hs₀ x hx)
    · rw [hout x hx]
      exact (mem_ring_iff x h1).1 (hs₁ x ((hcov.ge (Set.mem_univ x)).resolve_left hx))
  refine ⟨hD ▸ Finset.sum_nonneg fun x _ => hpos x, fun hle => ?_⟩
  have hzero : ∀ x, D x = 0 := fun x => by
    by_contra hx
    exact hx ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => hpos x).1
      (le_antisymm (hD.symm.trans_le hle) (Finset.sum_nonneg fun x _ => hpos x)) x
        (Finsupp.mem_support_iff.2 hx))
  have h0' : ∀ x ∈ A₀, ord x s₀ = 0 := fun x hx => (hin x hx).symm.trans (hzero x)
  refine ⟨fun x hx => (mem_ring_iff x (inv_ne_zero h0)).2 ?_,
    fun x hx => (mem_ring_iff x (inv_ne_zero h1)).2 ?_⟩
  · rw [ord_inv, h0' x hx, neg_zero]
  · by_cases hx' : x ∈ A₀
    · have := h0' x hx'
      rw [h, ord_mul _ ht0 h1, ht x ⟨hx', hx⟩, zero_add] at this
      rw [ord_inv, this, neg_zero]
    · rw [ord_inv, ← hout x hx', hzero, neg_zero]

end CurveField

namespace ClassicalLanglands.CurveBridge

open CurveField

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] {U₀ U₁ : X.Opens} [Nonempty U₀]
  [Nonempty ↑(U₀ ⊓ U₁)] (h₀ : IsAffineOpen U₀)

/-- The degree of the line with frames on two affine charts that differ by a given unit. -/
def transitionDegree (t : Γ(X, U₀ ⊓ U₁)) : ℤ :=
  letI := functionFieldAlgebra f
  degree (glueDivisor (isAffineSet_placesOn f h₀) (X.germToFunctionField (U₀ ⊓ U₁) t))

/-- The degree is additive. -/
theorem transitionDegree_mul {t t' : Γ(X, U₀ ⊓ U₁)} (ht : IsUnit t) (ht' : IsUnit t') :
    transitionDegree f h₀ (t * t') = transitionDegree f h₀ t + transitionDegree f h₀ t' := by
  let _ := functionFieldAlgebra f
  exact (congrArg (fun z => degree (glueDivisor (isAffineSet_placesOn f h₀) z))
    (map_mul _ t t')).trans (degree_glueDivisor_mul _
      (ht.map (X.germToFunctionField (U₀ ⊓ U₁)).hom).ne_zero
      (ht'.map (X.germToFunctionField (U₀ ⊓ U₁)).hom).ne_zero)

variable [Nonempty U₁] (h₁ : IsAffineOpen U₁)

include h₁ in
/-- **Sections and the degree**: a line with a section other than zero has degree at least zero, and
the section vanishes nowhere if the degree is zero. -/
theorem transitionDegree_nonneg (hcov : U₀ ⊔ U₁ = ⊤) {t : Γ(X, U₀ ⊓ U₁)} (ht : IsUnit t)
    {s₀ : Γ(X, U₀)} {s₁ : Γ(X, U₁)} (h : X.presheaf.map (homOfLE inf_le_left).op s₀ =
      t * X.presheaf.map (homOfLE inf_le_right).op s₁)
    (h0 : X.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op s₀ ≠ 0) :
    0 ≤ transitionDegree f h₀ t ∧ (transitionDegree f h₀ t ≤ 0 → IsUnit s₀ ∧ IsUnit s₁) := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have hsec : ∀ {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) {s : Γ(X, U)}, s ≠ 0 →
      (X.germToFunctionField U s)⁻¹ ∈ regularOn (k := k) (placesOn f U) → IsUnit s := by
    intro U _ hU s hs hmem
    obtain ⟨a, ha⟩ := (range_germToFunctionField_eq_regularOn f hU _).2 hmem
    refine .of_mul_eq_one a (X.germToFunctionField_injective U ?_)
    rw [map_mul, map_one]
    exact (congrArg (_ * ·) ha).trans
      (mul_inv_cancel₀ ((map_ne_zero_iff _ (X.germToFunctionField_injective U)).2 hs))
  have hs₀ : s₀ ≠ 0 := fun h' => h0 (by rw [h', map_zero])
  have hs₁ : s₁ ≠ 0 := fun h' => h0 (by rw [h, h', map_zero, mul_zero])
  obtain ⟨u, rfl⟩ := ht
  obtain ⟨hpos, hunit⟩ := degree_glueDivisor_nonneg (isAffineSet_placesOn f h₀)
    (placesOn_union f hcov) (s₀ := X.germToFunctionField U₀ s₀) (s₁ := X.germToFunctionField U₁ s₁)
    (t := X.germToFunctionField (U₀ ⊓ U₁) u)
    ((range_germToFunctionField_eq_regularOn f h₀ _).1 ⟨s₀, rfl⟩)
    ((range_germToFunctionField_eq_regularOn f h₁ _).1 ⟨s₁, rfl⟩)
    (by
      have := congrArg (X.germToFunctionField (U₀ ⊓ U₁)) h
      rw [map_mul] at this
      exact (Scheme.Modules.germToFunctionField_map inf_le_left s₀).symm.trans (this.trans
        (congrArg (_ * ·) (Scheme.Modules.germToFunctionField_map inf_le_right s₁))))
    ((map_ne_zero_iff _ (X.germToFunctionField_injective U₀)).2 hs₀) (fun x hx => by
      rw [← placesOn_inf] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hord : ∀ v : Γ(X, U₀ ⊓ U₁)ˣ,
          0 ≤ ord (toPlace f y) (X.germToFunctionField (U₀ ⊓ U₁) v) := fun v =>
        (mem_ring_iff _ (v.isUnit.map (X.germToFunctionField (U₀ ⊓ U₁)).hom).ne_zero).1
          ((mem_toPlace_ring_iff f y _).2 ⟨X.presheaf.germ _ _ hy v, algebraMap_stalk_germ hy _⟩)
      refine le_antisymm ?_ (hord u)
      have := hord u⁻¹
      rwa [map_units_inv, ord_inv, neg_nonneg] at this)
  exact ⟨hpos, fun h => ⟨hsec h₀ hs₀ (hunit h).1, hsec h₁ hs₁ (hunit h).2⟩⟩

end ClassicalLanglands.CurveBridge

end
