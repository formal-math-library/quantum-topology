/-
The determinant line of a surface that consists of two pieces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.AbsoluteLine
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.GluedBases

/-!
# The determinant line of a surface that consists of two pieces

The exact sequence of a glued pair of spaces makes its line the tensor product of the lines of the
two pieces.

## Main results

* `StatementNotions.OpenModuli.IsPairGluing.existsUnique_lineEquiv`
-/

open AlgebraicTopology ChainFactorization DetCohomology Function Module Set TensorProduct

universe u v

namespace StatementNotions.OpenModuli

section Lines

variable {K : Type v} [CommRing K] {d : ℤ} {V W V' W' V'' W'' : Type u} [AddCommGroup V]
  [AddCommGroup W] [AddCommGroup V'] [AddCommGroup W'] [AddCommGroup V''] [AddCommGroup W'']

/-- If the coordinates of elements of three lines multiply at some bases, then also at others for
which the determinants of the changes of bases multiply. -/
theorem linePower.apply_eq_smul_mul {s : linePower K d V W} {s' : linePower K d V' W'}
    {s'' : linePower K d V'' W''} {k l k' l' k'' l'' : ℕ} {x x₁ : Basis (Fin k) ℤ V}
    {y y₁ : Basis (Fin l) ℤ W} {x' x₁' : Basis (Fin k') ℤ V'} {y' y₁' : Basis (Fin l') ℤ W'}
    {x'' x₁'' : Basis (Fin k'') ℤ V''} {y'' y₁'' : Basis (Fin l'') ℤ W''} {u : ℤˣ}
    (hx : (x''.isUnit_det x₁'').unit * (y''.isUnit_det y₁'').unit =
      ((x'.isUnit_det x₁').unit * (y'.isUnit_det y₁').unit) *
        ((x.isUnit_det x₁).unit * (y.isUnit_det y₁).unit))
    (h : s''.1 _ _ x'' y'' = u • (s'.1 _ _ x' y' * s.1 _ _ x y)) :
    s''.1 _ _ x₁'' y₁'' = u • (s'.1 _ _ x₁' y₁' * s.1 _ _ x₁ y₁) := by
  rw [s''.2 _ _ x'' x₁'' y'' y₁'', s'.2 _ _ x' x₁' y' y₁', s.2 _ _ x x₁ y y₁, h, hx, mul_zpow,
    smul_mul_smul_comm, smul_comm]

end Lines

namespace IsPairGluing

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z]
  {A : Set S} {B : Set T} {C : Set Z} {i : C(S, Z)} {j : C(T, Z)} {K : Type v} [CommRing K] {d : ℤ}

/-- The determinants of the changes of adapted bases multiply. -/
theorem unit_det_eq (h : IsPairGluing A B C i j) (a : Res (relCoboundary A))
    (b : Res (relCoboundary B)) (c : Res (relCoboundary C)) {p q r t e : ℕ}
    {x x' y y' z z' x₁ x₁' y₁ y₁' z₁ z₁'}
    (hx : IsAdapted (A := A) (B := B) (C := C) i j p q r t e x x' y y' z z')
    (hx₁ : IsAdapted i j p q r t e x₁ x₁' y₁ y₁' z₁ z₁') :
    (z.isUnit_det z₁).unit * (z'.isUnit_det z₁').unit =
      ((y.isUnit_det y₁).unit * (y'.isUnit_det y₁').unit) *
        ((x.isUnit_det x₁).unit * (x'.isUnit_det x₁').unit) := by
  obtain ⟨o⟩ := Orientation.nonempty_of_res a
  obtain ⟨o'⟩ := Orientation.nonempty_of_res b
  obtain ⟨o'', H⟩ := Orientation.exists_isProduct h.isShortExact o o'
  have H := h.isGlued_toPair_iff.2 H
  have key := h.apply_eq_of_isGlued a b c H hx₁
  rw [o''.toPair.apply_eq z z₁ z' z₁', o.toPair.apply_eq x x₁ x' x₁',
    o'.toPair.apply_eq y y₁ y' y₁', h.apply_eq_of_isGlued a b c H hx] at key
  exact mul_right_cancel (key.trans (by ac_rfl))

/-- For signs `σ` that depend on ranks alone there is a unique isomorphism of the lines of surfaces
that multiplies coordinates up to these signs. -/
theorem existsUnique_lineEquiv (h : IsPairGluing A B C i j) (a : Res (relCoboundary A))
    (b : Res (relCoboundary B)) (c : Res (relCoboundary C)) (σ : ℕ → ℕ → ℕ → ℕ → ℕ → ℤˣ)
    (hu : ∃ e : surfaceLine K d A ≃ₗ[K] pairLine K d A,
      ∀ s t, surfaceLine.IsRelative s t ↔ e s = t)
    (hv : ∃ e : surfaceLine K d B ≃ₗ[K] pairLine K d B,
      ∀ s t, surfaceLine.IsRelative s t ↔ e s = t)
    (hw : ∃ e : surfaceLine K d C ≃ₗ[K] pairLine K d C,
      ∀ s t, surfaceLine.IsRelative s t ↔ e s = t) :
    ∃! φ : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C,
      ∀ p q r t e x x' y y' z z',
        IsAdapted (A := A) (B := B) (C := C) i j p q r t e x x' y y' z z' →
          ∀ s s' a a' a'', surfaceLine.IsRelative s a → surfaceLine.IsRelative s' a' →
            surfaceLine.IsRelative (φ (s' ⊗ₜ s)) a'' →
              a''.1 _ _ z z' = σ p q r t e • (a'.1 _ _ y y' * a.1 _ _ x x') := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  obtain ⟨w, hw⟩ := hw
  obtain ⟨p, q, r, t, e, x, x', y, y', z, z', hx⟩ := h.exists_isAdapted a b c
  obtain ⟨φ, hφ⟩ : ∃ φ : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C,
      ∀ s s', (w (φ (s' ⊗ₜ s))).1 _ _ z z' =
        σ p q r t e • ((v s').1 _ _ y y' * (u s).1 _ _ x x') := by
    obtain ⟨u', hu'⟩ := linePower.exists_coordEquiv K d x x'
    obtain ⟨v', hv'⟩ := linePower.exists_coordEquiv K d y y'
    obtain ⟨w', hw'⟩ := linePower.exists_coordEquiv K d z z'
    refine ⟨TensorProduct.congr (v ≪≫ₗ v') (u ≪≫ₗ u') ≪≫ₗ TensorProduct.lid K K ≪≫ₗ
      DistribMulAction.toLinearEquiv K K (σ p q r t e) ≪≫ₗ (w ≪≫ₗ w').symm, fun s s' => ?_⟩
    rw [← hw', ← hv', ← hu']
    simp
  refine ⟨φ, fun p₁ q₁ r₁ t₁ e₁ x₁ x₁' y₁ y₁' z₁ z₁' hx₁ s s' a₁ a₁' a₁'' h₁ h₁' h₁'' => ?_,
    fun ψ hψ => LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun s' s => ?_)⟩
  · obtain rfl := Fin.equiv_iff_eq.1 ⟨x.indexEquiv x₁⟩
    obtain rfl := Fin.equiv_iff_eq.1 ⟨y'.indexEquiv y₁'⟩
    obtain rfl := Nat.add_left_cancel (Fin.equiv_iff_eq.1 ⟨z.indexEquiv z₁⟩)
    obtain rfl := Nat.add_right_cancel (Fin.equiv_iff_eq.1 ⟨z'.indexEquiv z₁'⟩)
    obtain rfl := Nat.add_right_cancel (Fin.equiv_iff_eq.1 ⟨y.indexEquiv y₁⟩)
    obtain rfl := (hu _ _).1 h₁
    obtain rfl := (hv _ _).1 h₁'
    obtain rfl := (hw _ _).1 h₁''
    exact linePower.apply_eq_smul_mul (h.unit_det_eq a b c hx hx₁) (hφ s s')
  · exact w.injective (linePower.ext_apply z z' ((hψ _ _ _ _ _ _ _ _ _ _ _ hx s s' _ _ _
      ((hu _ _).2 rfl) ((hv _ _).2 rfl) ((hw _ _).2 rfl)).trans (hφ s s').symm))

end IsPairGluing

end StatementNotions.OpenModuli
