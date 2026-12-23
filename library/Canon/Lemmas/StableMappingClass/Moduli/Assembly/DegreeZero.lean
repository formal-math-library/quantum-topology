/-
The degree-zero classes of a semisimple theory.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT

/-!
# Degree-zero classes of semisimple theories

A semisimple theory with flat unit has coordinates in which the product is componentwise and the
pairing diagonal with entries `θ_a`.  If every component of `M(g, n)` meets the boundary and the
classes of degree zero on the smaller spaces are `∑_a θ_a^(1-g) ∏_i v_i(a)`, then the same holds
on `M(g, n)`, as this number is compatible with gluing.

## Main definitions

* `StableMappingClass.Moduli.Frame F`: such coordinates.
* `StableMappingClass.Moduli.Frame.tqftValue`: the number `∑_a θ_a^(1-g) ∏_i v_i(a)`.

## Main results

* `StableMappingClass.Moduli.exists_frame`: a semisimple theory has a frame.
* `StableMappingClass.Moduli.Frame.hasTQFTValues_of_boundary`: the induction step.
-/

open DirectSum AlgebraicTopology Finset

noncomputable section

namespace StableMappingClass.Moduli

universe u

section ValueAt

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The value of the unit at a point is one. -/
theorem valueAt_unit (x : X) : ComplexCohomology.valueAt x (1 : ComplexCohomology X) = 1 := by
  show singularCohomologyZeroEquiv ℂ X ℂ
    (DirectSum.component ℂ ℕ (singularCohomologyB ℂ X ℂ) 0 (1 : ComplexCohomology X))
      (ZerothHomotopy.mk x) = 1
  erw [DirectSum.component.lof_self]
  rfl

/-- The value at a point of a class pulled back. -/
theorem valueAt_pullback (f : C(X, Y)) (x : X) (c : ComplexCohomology Y) :
    ComplexCohomology.valueAt x (ComplexCohomology.pullback f c) =
      ComplexCohomology.valueAt (f x) c := by
  induction c using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | of k a =>
    rw [ComplexCohomology.pullback, singularCohomologyRingMap_of]
    simp only [ComplexCohomology.valueAt, LinearMap.comp_apply, LinearEquiv.coe_coe,
      DirectSum.component.of, LinearMap.proj_apply, ← DirectSum.lof_eq_of ℂ]
    by_cases hk : k = 0
    · subst hk
      rw [dif_pos rfl, dif_pos rfl]
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      rfl
    · rw [dif_neg hk, dif_neg hk]
      erw [LinearEquiv.map_zero, LinearEquiv.map_zero]
      rfl

/-- The value is the same at points joined by a path. -/
theorem valueAt_congr {x y : X} (h : Joined x y) (c : ComplexCohomology X) :
    ComplexCohomology.valueAt x c = ComplexCohomology.valueAt y c := by
  have e : ZerothHomotopy.mk x = ZerothHomotopy.mk y := Quotient.sound h
  simp only [ComplexCohomology.valueAt, e]

/-- A class of degree zero is determined by its values at the points. -/
theorem eq_of_valueAt_eq {a b : ComplexCohomology X}
    (ha : ComplexCohomology.degreeZero X a = a) (hb : ComplexCohomology.degreeZero X b = b)
    (h : ∀ x, ComplexCohomology.valueAt x a = ComplexCohomology.valueAt x b) : a = b := by
  rw [← ha, ← hb]
  refine congrArg (ComplexCohomology.of 0) ?_
  apply (singularCohomologyZeroEquiv ℂ X ℂ).injective
  funext c
  induction c with
  | mk x => exact h x

end ValueAt

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- Coordinates in which the product is componentwise and the pairing diagonal. -/
structure Frame (F : UnitalCohFT M V) where
  /-- The number of coordinates. -/
  rank : ℕ
  /-- The coordinates. -/
  coord : V ≃ₗ[ℂ] (Fin rank → ℂ)
  /-- The values of the pairing on the idempotents. -/
  theta : Fin rank → ℂ
  theta_ne_zero : ∀ a, theta a ≠ 0
  pairing_eq : ∀ u w, F.pairing u w = ∑ a, theta a * coord u a * coord w a
  threePoint_eq : ∀ u w x,
    F.threePoint ![u, w, x] = ∑ a, theta a * coord u a * coord w a * coord x a
  coord_unit : ∀ a, coord F.unit a = 1

/-- **A semisimple theory has a frame.** -/
theorem exists_frame (h3 : PathConnectedSpace (M.space 0 3)) (hF : F.IsSemisimple) :
    Nonempty (Frame F) := by
  obtain ⟨ε, hε⟩ := hF
  let θ : Fin (Module.finrank ℂ V) → ℂ := fun a => F.pairing (ε.symm (Pi.single a 1)) F.unit
  have hmul : ∀ u w x, F.pairing (F.mul u w) x = F.threePoint ![u, w, x] := fun u w x => by
    rw [UnitalCohFT.mul, LinearMap.BilinForm.apply_toDual_symm_apply,
      MultilinearMap.toLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> simp [Function.update]
  have hunit : ∀ u w, F.threePoint ![u, w, F.unit] = F.pairing u w := fun u w => by
    rw [UnitalCohFT.threePoint, dif_pos h3, LinearMap.compMultilinearMap_apply, F.omega_three,
      map_smul, valueAt_unit, smul_eq_mul, mul_one]
  have hφ : ∀ x, F.pairing x F.unit = ∑ a, θ a * ε x a := fun x => by
    have hx : ε (∑ a, ε x a • ε.symm (Pi.single a 1)) = ε x := by
      rw [map_sum]
      funext b
      simp [Pi.single_apply, Finset.sum_apply]
    conv_lhs => rw [← ε.injective hx]
    simp [θ, mul_comm]
  have hη : ∀ u w, F.pairing u w = ∑ a, θ a * ε u a * ε w a := fun u w => by
    rw [← hunit, ← hmul, hφ]
    simp [hε, mul_assoc]
  have hθ : ∀ a, θ a ≠ 0 := fun a ha => by
    have h0 : ∀ w, F.pairing (ε.symm (Pi.single a 1)) w = 0 := fun w => by
      rw [hη, Finset.sum_eq_single a]
      · simp [ha]
      · intro b _ hb
        simp [hb]
      · simp
    have hz : ε.symm (Pi.single a (1 : ℂ)) = 0 := F.pairing_nondegenerate.1 _ h0
    simpa using congrArg (fun v => ε v a) hz
  refine ⟨⟨Module.finrank ℂ V, ε, θ, hθ, hη, fun u w x => ?_, fun a => ?_⟩⟩
  · rw [← hmul, hη]
    simp only [hε, Pi.mul_apply, mul_assoc]
  · have h := hφ (ε.symm (Pi.single a 1))
    rw [hη, Finset.sum_eq_single a, Finset.sum_eq_single a] at h
    · have h' : θ a * (1 : ℂ) * ε F.unit a = θ a * 1 := by simpa using h
      rw [mul_one] at h'
      exact (mul_right_eq_self₀.1 h').resolve_right (hθ a)
    all_goals intros; simp_all

namespace Frame

variable (f : Frame F)

/-- The idempotent basis. -/
def basis : Module.Basis (Fin f.rank) ℂ V := Module.Basis.ofEquivFun f.coord

/-- The coordinates of an idempotent. -/
theorem coord_basis (i a : Fin f.rank) : f.coord (f.basis i) a = if a = i then 1 else 0 := by
  simp [basis, Pi.single_apply]

/-- The dual basis of the idempotents. -/
theorem coord_dualBasis (i a : Fin f.rank) :
    f.coord (F.pairing.dualBasis F.pairing_nondegenerate f.basis i) a =
      if a = i then (f.theta i)⁻¹ else 0 := by
  have h := LinearMap.BilinForm.apply_dualBasis_left F.pairing_nondegenerate f.basis i a
  rw [f.pairing_eq, Finset.sum_eq_single a] at h
  · rw [coord_basis, if_pos rfl, mul_one] at h
    split_ifs with hai
    · subst hai
      rw [if_pos rfl] at h
      rw [← mul_eq_one_iff_eq_inv₀ (f.theta_ne_zero a), mul_comm]
      exact h
    · rw [if_neg hai] at h
      exact (mul_eq_zero.1 h).resolve_left (f.theta_ne_zero a)
  · intro b _ hb
    rw [coord_basis, if_neg hb, mul_zero]
  · simp

/-- The number `∑_a θ_a^(1-g) ∏_i v_i(a)`. -/
def tqftValue (g : ℕ) {n : ℕ} (v : Fin n → V) : ℂ :=
  ∑ a, f.theta a ^ (1 - (g : ℤ)) * ∏ i, f.coord (v i) a

/-- The class of degree zero on `M(g, n)` is this number. -/
def HasTQFTValues (g n : ℕ) : Prop :=
  ∀ v : Fin n → V, F.degreeZero.omega g n v = f.tqftValue g v • 1

/-- The one-point space of three points. -/
theorem hasTQFTValues_zero_three [Nonempty (M.space 0 3)] [Subsingleton (M.space 0 3)] :
    f.HasTQFTValues 0 3 := fun v => by
  refine eq_of_valueAt_eq ?_ ?_ fun x => ?_
  · exact ComplexCohomology.degreeZero_of 0 _ |>.trans (if_pos rfl)
  · rw [map_smul, ComplexCohomology.degreeZero_one]
  · have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    rw [map_smul, valueAt_unit, smul_eq_mul, mul_one, tqftValue]
    have hz : ComplexCohomology.valueAt x (F.degreeZero.omega 0 3 v) = F.threePoint v := by
      have hp : PathConnectedSpace (M.space 0 3) :=
        ⟨inferInstance, fun a b => Subsingleton.elim a b ▸ Joined.refl a⟩
      rw [UnitalCohFT.threePoint, dif_pos hp, Subsingleton.elim hp.nonempty.some x]
      show ComplexCohomology.valueAt x (ComplexCohomology.degreeZero _ _) = _
      simp only [ComplexCohomology.valueAt, LinearMap.comp_apply,
        LinearMap.compMultilinearMap_apply]
      exact congrArg (fun c => singularCohomologyZeroEquiv ℂ _ ℂ c (ZerothHomotopy.mk x))
        (DirectSum.component.lof_self ℂ 0 _)
    rw [hz, hv, f.threePoint_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Fin.prod_univ_three, mul_assoc]

/-- The value does not depend on the order. -/
theorem tqftValue_comp (g : ℕ) {n : ℕ} (v : Fin n → V) (σ : Equiv.Perm (Fin n)) :
    f.tqftValue g (v ∘ σ) = f.tqftValue g v :=
  Finset.sum_congr rfl fun a _ =>
    congrArg (f.theta a ^ (1 - (g : ℤ)) * ·) (Fintype.prod_equiv σ _ _ fun _ => rfl)

/-- The value is compatible with separating gluing. -/
theorem sum_tqftValue_sep {g g₁ g₂ n n₁ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (v : Fin n → V) :
    ∑ i, f.tqftValue g₁ (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (f.basis i)) *
      f.tqftValue g₂ (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
        (F.pairing.dualBasis F.pairing_nondegenerate f.basis i)) = f.tqftValue g v := by
  subst h h'
  simp only [tqftValue, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, coord_basis,
    coord_dualBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Fin.prod_univ_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.cast_refl, id_eq]
  have h1 : f.theta a ^ (1 - (g₁ : ℤ)) * (f.theta a ^ (1 - (g₂ : ℤ)) * (f.theta a)⁻¹) =
      f.theta a ^ (1 - ((g₁ + g₂ : ℕ) : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ (f.theta_ne_zero a), ← zpow_add₀ (f.theta_ne_zero a)]
    congr 1
    push_cast
    ring
  linear_combination ((∏ i, f.coord (v (Fin.castAdd n₂ i)) a) *
    ∏ i, f.coord (v (Fin.natAdd n₁ i)) a) * h1

/-- The value is compatible with non-separating gluing. -/
theorem sum_tqftValue_nonsep {g g' n : ℕ} (h : g' + 1 = g) (v : Fin n → V) :
    ∑ i, f.tqftValue g' (Fin.snoc (Fin.snoc v (f.basis i))
      (F.pairing.dualBasis F.pairing_nondegenerate f.basis i)) = f.tqftValue g v := by
  subst h
  simp only [tqftValue, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, coord_basis,
    coord_dualBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : f.theta a ^ (1 - (g' : ℤ)) * (f.theta a)⁻¹ =
      f.theta a ^ (1 - ((g' + 1 : ℕ) : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ (f.theta_ne_zero a)]
    congr 1
    push_cast
    ring
  linear_combination (∏ i, f.coord (v i) a) * h1

/-- **The induction step**: if every component of `M(g, n)` meets the boundary and the smaller
spaces have these values, so has `M(g, n)`. -/
theorem hasTQFTValues_of_boundary {g n : ℕ}
    (hstable : ∀ g n, Nonempty (M.space g n) → 2 < 2 * g + n)
    (hboundary : ∀ x : M.space g n, ∃ y ∈ M.toModularGluingData.boundary g n, Joined y x)
    (hsmall : ∀ g' n', 2 < 2 * g' + n' → g' ≤ g → 3 * g' + n' < 3 * g + n →
      f.HasTQFTValues g' n') :
    f.HasTQFTValues g n := fun v => by
  refine eq_of_valueAt_eq ?_ ?_ fun x => ?_
  · exact ComplexCohomology.degreeZero_of 0 _ |>.trans (if_pos rfl)
  · rw [map_smul, ComplexCohomology.degreeZero_one]
  obtain ⟨y, hy, hyx⟩ := hboundary x
  rw [map_smul, valueAt_unit, smul_eq_mul, mul_one, ← valueAt_congr hyx]
  have hn : 2 < 2 * g + n := hstable g n ⟨x⟩
  simp only [ModularGluingData.boundary, Set.mem_union, Set.mem_iUnion, Set.mem_range] at hy
  rcases hy with ⟨g₁, n₁, g₂, n₂, h, h', σ, p, rfl⟩ | ⟨g', h, σ, p, rfl⟩
  · have hs₁ : 2 < 2 * g₁ + (n₁ + 1) := hstable g₁ (n₁ + 1) ⟨p.1⟩
    have hs₂ : 2 < 2 * g₂ + (n₂ + 1) := hstable g₂ (n₂ + 1) ⟨p.2⟩
    show ComplexCohomology.valueAt ((M.relabel σ).hom ((M.glueSep h h').hom p)) _ = _
    rw [← valueAt_pullback (M.relabel σ).hom, F.degreeZero.omega_relabel hn,
      ← valueAt_pullback (M.glueSep h h').hom,
      F.degreeZero.omega_glueSep h h' hs₁ hs₂ f.basis, map_sum, ← f.tqftValue_comp g v σ,
      ← f.sum_tqftValue_sep h h' (v ∘ σ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsmall g₁ (n₁ + 1) hs₁ (by omega) (by omega), hsmall g₂ (n₂ + 1) hs₂ (by omega) (by omega),
      map_smul, map_smul, map_one, map_one, smul_mul_smul_comm, one_mul, map_smul, valueAt_unit,
      smul_eq_mul, mul_one]
    rfl
  · have hs : 2 < 2 * g' + (n + 2) := hstable g' (n + 2) ⟨p⟩
    show ComplexCohomology.valueAt ((M.relabel σ).hom ((M.glueNonsep h).hom p)) _ = _
    rw [← valueAt_pullback (M.relabel σ).hom, F.degreeZero.omega_relabel hn,
      ← valueAt_pullback (M.glueNonsep h).hom,
      F.degreeZero.omega_glueNonsep h hs f.basis, map_sum, ← f.tqftValue_comp g v σ,
      ← f.sum_tqftValue_nonsep h (v ∘ σ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsmall g' (n + 2) hs (by omega) (by omega), map_smul, valueAt_unit, smul_eq_mul, mul_one]
    rfl

end Frame

end StableMappingClass.Moduli
