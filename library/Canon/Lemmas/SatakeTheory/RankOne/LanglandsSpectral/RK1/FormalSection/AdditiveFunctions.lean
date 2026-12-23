import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.FormalSection.TangentFrame

/-!
# Additive functions of the points close to the unit

A natural additive function of the points of a commutative group scheme close to the unit is
determined by its values at the tangent vectors of a frame, and every family of values is taken
by exactly one: the combination of the linear parts of the coordinates.

## Main definitions

* `LanglandsSpectral.TangentFrame.linearForm`: the combination of linear parts.

## Main results

* `LanglandsSpectral.TangentFrame.linearForm_mul`, `TangentFrame.map_linearForm`: it is additive
  and natural.
* `LanglandsSpectral.TangentFrame.linearForm_point`: its values at the tangent vectors.
* `LanglandsSpectral.TangentFrame.eq_zero_of_tangent`: additive natural functions vanishing at the
  tangent vectors vanish.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory DeRhamCrystal AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry
open scoped MonObj DualNumber TensorProduct

namespace SatakeTheory.RankOne.LanglandsSpectral.TangentFrame

open SatakeTheory.RankOne

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsCommMonObj A]
  {B : Type u} [CommRing B] [Algebra k B] [IsNoetherianRing B] {χ : UnitChart A B} {n : ℕ}
  (F : TangentFrame χ n) {T : Type u} [CommRing T] [Algebra k T] [Algebra ℚ T]

/-- The combination of the linear parts of the coordinates with given coefficients. -/
def linearForm (c : Fin n → T) (t : closeUnit A T) : T :=
  ∑ j, c j * χ.linearPart (F.coordinate j) t

/-- **It is additive.** -/
theorem linearForm_mul (c : Fin n → T) (s t : closeUnit A T) :
    F.linearForm c (s * t) = F.linearForm c s + F.linearForm c t := by
  simp only [linearForm, χ.linearPart_mul (F.unit_coordinate _), mul_add, Finset.sum_add_distrib]

/-- It vanishes at `1`. -/
theorem linearForm_one (c : Fin n → T) : F.linearForm c 1 = 0 := by
  simp only [linearForm, χ.linearPart_one (F.unit_coordinate _), mul_zero, Finset.sum_const_zero]

/-- It is nilpotent. -/
theorem isNilpotent_linearForm (c : Fin n → T) (t : closeUnit A T) :
    IsNilpotent (F.linearForm c t) :=
  mem_nilradical.1 (Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_left _ _
    (mem_nilradical.2 (χ.isNilpotent_linearPart (F.unit_coordinate _) t)))

/-- **It is natural.** -/
theorem map_linearForm {T' : Type u} [CommRing T'] [Algebra k T'] [Algebra ℚ T'] (φ : T →ₐ[k] T')
    (c : Fin n → T) (t : closeUnit A T) :
    φ (F.linearForm c t) = F.linearForm (fun j => φ (c j)) (pullClose φ t) := by
  simp only [linearForm, map_sum, map_mul, χ.map_linearPart φ (F.unit_coordinate _)]

/-- **Its values at the tangent vectors are the coefficients.** -/
theorem linearForm_point [Algebra ℚ T[ε]] (c : Fin n → T) (i : Fin n) :
    F.linearForm (fun j => TrivSqZeroExt.inl (c j)) (F.point T i) = TrivSqZeroExt.inr (c i) := by
  simp only [linearForm, F.linearPart_point, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  exact TrivSqZeroExt.ext (by simp) (by simp)

/-- **An additive natural function that vanishes at the tangent vectors vanishes.** -/
theorem eq_zero_of_tangent
    (d : ∀ (T' : Type u) [CommRing T'] [Algebra k T'], (T →ₐ[k] T') → closeUnit A T' → T')
    (hnat : ∀ {T' T'' : Type u} [CommRing T'] [Algebra k T'] [CommRing T''] [Algebra k T'']
      (ψ : T' →ₐ[k] T'') (φ : T →ₐ[k] T') (t : closeUnit A T'),
      ψ (d T' φ t) = d T'' (ψ.comp φ) (pullClose ψ t))
    (hmul : ∀ {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T') (s t : closeUnit A T'),
      d T' φ (s * t) = d T' φ s + d T' φ t)
    (htan : ∀ i, d T[ε] (TrivSqZeroExt.inlAlgHom k T T) (F.point T i) = 0)
    (t : closeUnit A T) : d T (AlgHom.id k T) t = 0 := by
  classical
  obtain ⟨I, hI, ht, -⟩ := χ.exists_congruenceUnit (isClose_closeUnit t) (isClose_closeUnit t)
  obtain ⟨M, hM⟩ := id hI
  have hIM : I ^ (M + 2) = ⊥ := le_bot_iff.1 ((Ideal.pow_le_pow_right (Nat.le_add_right M 2)).trans
    (hM.trans Ideal.zero_eq_bot).le)
  let C := B ⧸ RingHom.ker χ.unit ^ (M + 2)
  let π : B →ₐ[k] C := Ideal.Quotient.mkₐ k _
  let g₀ : B →ₐ[k] T ⊗[k] C := Algebra.TensorProduct.includeRight.comp π
  have hg₀ : ∀ z, χ.unit z = 0 → g₀ z ∈ nilradical (T ⊗[k] C) := fun z hz =>
    mem_nilradical.2 ((show IsNilpotent (π z) from ⟨M + 2, by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hz _)⟩).map
        (Algebra.TensorProduct.includeRight : C →ₐ[k] T ⊗[k] C))
  let u₀ : closeUnit A (T ⊗[k] C) :=
    ⟨algHomEquivSpec g₀ ≫ χ.map, χ.mem_congruenceUnit_of_coord hg₀⟩
  obtain ⟨S, hS⟩ := _root_.TensorProduct.exists_finset (R := k)
    (d (T ⊗[k] C) Algebra.TensorProduct.includeLeft u₀)
  choose b hb using fun p : T × C => Ideal.Quotient.mk_surjective p.2
  -- the value at any point given in the truncated chart
  have key : ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T') (J : Ideal T'),
      J ^ (M + 2) = ⊥ → ∀ y : closeUnit A T', y.1 ∈ congruenceUnit A J →
      d T' φ y = ∑ p ∈ S, φ p.1 * χ.coord y.1 (isClose_closeUnit y) (b p) := by
    intro T' _ _ φ J hJ y hy
    let f : C →ₐ[k] T' := Ideal.Quotient.liftₐ _ (χ.coord y.1 (isClose_closeUnit y)) fun z hz =>
      χ.coord_eq_zero_of_mem_pow hJ _ hy hz
    let ψ : T ⊗[k] C →ₐ[k] T' := Algebra.TensorProduct.lift φ f fun _ _ => Commute.all _ _
    have hy' : pullClose ψ u₀ = y := by
      refine Subtype.ext ((algHomEquivSpec_comp_assoc _ _ χ.map).symm.trans ?_)
      rw [show ψ.comp g₀ = χ.coord y.1 (isClose_closeUnit y) from AlgHom.ext fun z =>
        (Algebra.TensorProduct.lift_tmul φ f (fun _ _ => Commute.all _ _) (1 : T) (π z)).trans
          (by rw [map_one, one_mul]; rfl)]
      exact χ.coord_map _ _
    have h := hnat ψ Algebra.TensorProduct.includeLeft u₀
    rw [hy', Algebra.TensorProduct.lift_comp_includeLeft, hS, map_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Algebra.TensorProduct.lift_tmul, ← hb p]
    rfl
  have hone : ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T'),
      d T' φ 1 = 0 := fun T' _ _ φ => by
    have h := hmul φ (1 : closeUnit A T') 1
    rw [mul_one] at h
    exact left_eq_add.1 h
  let b' : T × C → B := fun p => b p - algebraMap k B (χ.unit (b p))
  have key' : ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T') (J : Ideal T'),
      J ^ (M + 2) = ⊥ → ∀ y : closeUnit A T', y.1 ∈ congruenceUnit A J →
      d T' φ y = ∑ p ∈ S, φ p.1 * χ.coord y.1 (isClose_closeUnit y) (b' p) := by
    intro T' _ _ φ J hJ y hy
    have h₁ := key T' φ J hJ 1 (one_mem _)
    rw [hone] at h₁
    simp only [b', map_sub, mul_sub, Finset.sum_sub_distrib, AlgHom.commutes, ← key T' φ J hJ y hy]
    symm
    rw [sub_eq_self]
    simpa [χ.coord_one] using h₁.symm
  -- the coefficients of the combination vanish
  have hR : ∀ i, ∑ p ∈ S, p.1 * algebraMap k T (TrivSqZeroExt.snd (F.tangent i (b p))) = 0 := by
    intro i
    have hJ : dualIdeal k T ^ (M + 2) = ⊥ := le_bot_iff.1
      ((Ideal.pow_le_pow_right (Nat.le_add_left 2 M)).trans
        ((sq (dualIdeal k T)).trans dualIdeal_mul_self).le)
    have h := key' T[ε] (TrivSqZeroExt.inlAlgHom k T T) _ hJ (F.point T i) (F.point_mem T i)
    rw [htan, F.coord_point] at h
    have h' := congrArg TrivSqZeroExt.snd h.symm
    simpa [b', TrivSqZeroExt.snd_sum, TrivSqZeroExt.algebraMap_eq_inl', F.fst_hom, F.snd_hom]
      using h'
  -- the function is its linear coefficient along the powers
  have hpow : ∀ m : ℕ, d T (AlgHom.id k T) (t ^ m) = (m : T) * d T (AlgHom.id k T) t := by
    intro m
    induction m with
    | zero => simp [hone]
    | succ m ih => rw [pow_succ, hmul, ih, Nat.cast_succ, add_mul, one_mul]
  have hb'unit : ∀ p, χ.unit (b' p) = 0 := fun p => by simp [b']
  have hpoly := fun p => χ.isPolynomialSequence_coord _ (hb'unit p) t
  have e : (fun m : ℕ => (m : T) * d T (AlgHom.id k T) t) =
      fun m => ∑ p ∈ S, p.1 * χ.coord (t ^ m).1 (isClose_closeUnit _) (b' p) := funext fun m => by
    rw [← hpow]
    exact key' T (AlgHom.id k T) I hIM (t ^ m)
      (by rw [SubmonoidClass.coe_pow]; exact pow_mem ht m)
  have h := congrArg linearCoefficient e
  rw [linearCoefficient_natCast_mul, linearCoefficient_sum S fun p _ => (hpoly p).const_mul _] at h
  rw [h, Finset.sum_congr rfl fun p _ => linearCoefficient_const_mul p.1 (hpoly p)]
  change ∑ p ∈ S, p.1 * χ.linearPart (b' p) t = 0
  simp only [b', F.linearPart_sub_unit, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_mul, hR j, zero_mul]

end SatakeTheory.RankOne.LanglandsSpectral.TangentFrame

end
