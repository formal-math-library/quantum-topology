/-
Logarithmic derivatives of a family of points that takes the Kostant slice to an affine space.
-/
import Canon.Lemmas.StatementNotions.SliceForm.Plane

/-!
# Affine spaces that are conjugate to the Kostant slice

Let `g v` be a polynomial family of points of a group that takes the points `e + v` of a Kostant
slice to the points `κ v` of an affine space `S`, and let `A v w` be its logarithmic derivatives.
Then an alternating form in `w` and `w'`, built from `A v w`, `A v w'` and the Killing form, is
zero.  This follows from the equation for planes, as the directions of `S` are the derivatives of
`κ`, and `κ` has a polynomial inverse, given by the invariant functions.

## Main results

* `StatementNotions.valueAt_derive_adjoint`: the derivative of a polynomial map that is moved by a
  polynomial family of points.
* `StatementNotions.exists_forall_adjoint_add_eq`: the values of the invariants as a polynomial map to
  the Kostant slice.
* `StatementNotions.killingForm_logarithmicDerivative`: the alternating form is zero.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module TensorProduct WithConv

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The differential of the composite with an affine map. -/
theorem differential_comp_add {k V W : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {P : W → k} (hP : P ∈ polynomialFunctions k W) (x : W)
    (l : V →ₗ[k] W) (v w : V) :
    differential (fun u ↦ P (x + l u)) v w = differential P (x + l v) (l w) := by
  have h : IsDifferential (fun u ↦ P (x + l u)) fun v ↦ differential P (x + l v) ∘ₗ l := by
    intro v w
    obtain ⟨p, hp, hp1⟩ := isDifferential_differential hP (x + l v) (l w)
    exact ⟨p, fun t ↦ by simp [hp, add_assoc], hp1⟩
  rw [differential_eq h, LinearMap.comp_apply]

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The derivative of a polynomial map that is moved by a polynomial family of points. -/
theorem valueAt_derive_adjoint [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {g : V → WithConv (H →ₐ[k] k)} (hg : IsPolynomialFamily g)
    {A : V → V →ₗ[k] PointDerivation k H}
    (hA : ∀ v w φ, differential (fun u ↦ (g u).ofConv φ) v w =
      PointDerivation.toForm k H (A v w) (rightShift (g v).ofConv φ)) (v w : V)
    {m m' : FunctionRing k V ⊗[k] PointDerivation k H}
    (hm : ∀ v, valueAt v m' = lieAdjointRepresentation k H (g v) (valueAt v m)) :
    valueAt v (derive _ (FunctionRing.derivative k V w) m') =
      ⁅A v w, valueAt v m'⁆ + lieAdjointRepresentation k H (g v)
        (valueAt v (derive _ (FunctionRing.derivative k V w) m)) := by
  obtain ⟨B, hB, hB'⟩ := exists_logarithmicDerivative hg
  obtain rfl := logarithmicDerivative_unique hA hB'
  obtain ⟨a, ha⟩ := exists_valueAt_eq (hB w)
  induction m using TensorProduct.induction_on generalizing m' with
  | zero =>
    obtain rfl : m' = 0 := ext_valueAt fun v ↦ by simp [hm]
    simp
  | add m₁ m₂ h₁ h₂ =>
    obtain ⟨m₁', h₁'⟩ := exists_valueAt_eq (isPolynomialMap_adjoint hg (isPolynomialMap_valueAt m₁))
    obtain ⟨m₂', h₂'⟩ := exists_valueAt_eq (isPolynomialMap_adjoint hg (isPolynomialMap_valueAt m₂))
    obtain rfl : m' = m₁' + m₂' := ext_valueAt fun v ↦ by simp [hm, h₁', h₂']
    simp only [map_add, lie_add, h₁ h₁', h₂ h₂']
    abel
  | tmul p x =>
    obtain ⟨m₁, h₁⟩ := exists_valueAt_eq (isPolynomialMap_adjoint hg (isPolynomialMap_const x))
    obtain rfl : m' = p • m₁ := ext_valueAt fun v ↦ by simp [hm, h₁]
    rw [derive_smul, derive_eq_lie hg hA ha h₁]
    simp [h₁, ha, add_comm]

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
  (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) = rank k (PointDerivation k H))

include t he

/-- The values of the invariants at an element, as a point of the Kostant slice that depends
polynomially on the element. -/
theorem exists_forall_adjoint_add_eq : ∃ π : PointDerivation k H → SliceSpace f,
    IsPolynomialMap k π ∧ ∀ (g : WithConv (H →ₐ[k] k)) (v : SliceSpace f),
      π (lieAdjointRepresentation k H g (e + v)) = v := by
  choose π hπ using fun x ↦ (existsUnique_slice t he x).exists
  refine ⟨fun x ↦ ⟨π x, (hπ x).1⟩, fun l ↦ ?_, fun g v ↦ Subtype.ext
    ((existsUnique_slice t he _).unique (hπ _) ⟨v.2, fun P hP ↦ by rw [hP.2]⟩)⟩
  obtain ⟨l', hl'⟩ := l.exists_extend
  obtain ⟨P, ⟨hP, hPl⟩, -⟩ :=
    existsUnique_invariant t he (q := l') (Algebra.subset_adjoin ⟨l', rfl⟩)
  convert hP.1 using 1
  exact funext fun x ↦ (LinearMap.congr_fun hl' ⟨π x, _⟩).symm.trans
    ((hPl _ (hπ x).1).symm.trans ((hπ x).2 P hP))

/-- **An alternating form in the logarithmic derivatives** of a polynomial family of points that
takes the Kostant slice to an affine space is zero. -/
theorem killingForm_logarithmicDerivative {κ : SliceSpace f → PointDerivation k H}
    {S : AffineSubspace k (PointDerivation k H)} (hS : (S : Set _) = Set.range κ)
    {g : SliceSpace f → WithConv (H →ₐ[k] k)} (hg : IsPolynomialFamily g)
    (hκ : ∀ v : SliceSpace f, lieAdjointRepresentation k H (g v) (e + v) = κ v)
    {A : SliceSpace f → SliceSpace f →ₗ[k] PointDerivation k H}
    (hA : ∀ v w φ, differential (fun u ↦ (g u).ofConv φ) v w =
      PointDerivation.toForm k H (A v w) (rightShift (g v).ofConv φ)) (v w w' : SliceSpace f) :
    killingForm k _ (A v w) (lieAdjointRepresentation k H (g v) w') -
      killingForm k _ (lieAdjointRepresentation k H (g v) w) (A v w') +
      killingForm k _ (κ v) ⁅A v w, A v w'⁆ = 0 := by
  obtain ⟨π, hπp, hπ⟩ := exists_forall_adjoint_add_eq t he
  have hπκ (u) : π (κ u) = u := by rw [← hκ, hπ]
  have hg' : IsPolynomialFamily fun x ↦ g (π x) := fun a ↦ hπp.comp_mem (hg a)
  obtain ⟨A', -, hA'⟩ := exists_logarithmicDerivative hg'
  -- the derivative of `κ`
  have hincl : IsPolynomialMap k fun u : SliceSpace f ↦ e + (u : PointDerivation k H) :=
    (isPolynomialMap_const e).add (isPolynomialMap_linear (Submodule.subtype _))
  obtain ⟨m₀, hm₀⟩ := exists_valueAt_eq hincl
  obtain ⟨m, hm⟩ := exists_valueAt_eq (isPolynomialMap_adjoint hg hincl)
  simp only [hκ] at hm
  let δ (w : SliceSpace f) : PointDerivation k H :=
    valueAt v (derive _ (FunctionRing.derivative k _ w) m)
  have hδ (w) : δ w = ⁅A v w, κ v⁆ + lieAdjointRepresentation k H (g v) w := by
    have h := valueAt_derive_adjoint hg hA v w (m := m₀) (m' := m) fun u ↦ by rw [hm, hm₀, hκ]
    rw [hm] at h
    refine h.trans (congrArg _ (congrArg _ ?_))
    refine sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff k _).1 fun l ↦ ?_)
    rw [map_sub, apply_valueAt_derive, sub_eq_zero]
    simp only [hm₀]
    refine (differential_comp_add (P := l) (Algebra.subset_adjoin ⟨l, rfl⟩) e
      (Submodule.subtype _) v w).trans ?_
    rw [differential_eq (isDifferential_linear l)]
    rfl
  have hδS (w) : δ w ∈ S.direction := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l hl ↦ ?_
    have h (u) : l (κ u) = l (κ v) := by
      rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.mem_dualAnnihilator l).1 hl _
        (S.vsub_mem_direction (hS.ge ⟨u, rfl⟩) (hS.ge ⟨v, rfl⟩))
    rw [apply_valueAt_derive]
    simp only [hm, h]
    rw [differential_eq (isDifferential_const _)]
    rfl
  have hAδ (w) : A v w = A' (κ v) (δ w) := by
    refine eq_of_forall_toForm_rightShift (g v) fun φ ↦ ?_
    obtain ⟨c, hc⟩ : ∃ c : FunctionRing k (SliceSpace f), (c : _ → k) = fun u ↦ (g u).ofConv φ :=
      ⟨⟨_, hg φ⟩, rfl⟩
    have h := evalAt_derivation (hg' φ) (m := m) (c := c) (fun u ↦ by
      simp only [evalAt_apply, hc, hm, hπκ]) (FunctionRing.derivative k _ w) v
    rw [evalAt_derivative, hc, hA, hA', hm, hπκ] at h
    exact h
  -- the plane
  let l : k × k →ₗ[k] PointDerivation k H :=
    (LinearMap.fst k k k).smulRight (δ w) + (LinearMap.snd k k k).smulRight (δ w')
  have hl (q) : l q = q.1 • δ w + q.2 • δ w' := rfl
  have haff : IsPolynomialMap k fun q ↦ κ v + l q :=
    (isPolynomialMap_const _).add (isPolynomialMap_linear l)
  have h := killingForm_eq_of_plane t he (g := fun q ↦ g (π (κ v + l q))) (x := κ v) (y := δ w)
    (z := δ w') (A := fun q ↦ A' (κ v + l q) ∘ₗ l) (fun φ ↦ haff.comp_mem (hg' φ)) (hπp.comp haff)
    (fun q ↦ ?_) (fun q q' φ ↦ (differential_comp_add (hg' φ) (κ v) l q q').trans (hA' _ _ φ)) 0
  · have h1 : killingForm k _ (A v w) ⁅A v w', κ v⁆ = killingForm k _ (κ v) ⁅A v w, A v w'⁆ := by
      rw [← LieModule.traceForm_apply_lie_apply, LieModule.traceForm_comm]
    have h2 : killingForm k _ ⁅A v w, κ v⁆ (A v w') =
        -killingForm k _ (κ v) ⁅A v w, A v w'⁆ := by
      rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply]
    simp only [add_zero, LinearMap.comp_apply, hl, one_smul, zero_smul, zero_add, ← hAδ,
      Prod.fst_zero, Prod.snd_zero] at h
    rw [hδ, hδ, map_add, map_add, LinearMap.add_apply, h1, h2] at h
    linear_combination h
  · obtain ⟨u, hu⟩ := hS.le (S.vadd_mem_of_mem_direction (S.direction.add_mem
      (S.direction.smul_mem q.1 (hδS w)) (S.direction.smul_mem q.2 (hδS w'))) (hS.ge ⟨v, rfl⟩))
    rw [vadd_eq_add, ← hl, add_comm] at hu
    simp only [← hu, hπκ, hκ]
    rw [hu, hl, add_assoc]

end StatementNotions
