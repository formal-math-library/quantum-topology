/-
Commuting semisimple pairs of a reductive group are near pairs with a member of finite order.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrder
import Canon.Lemmas.StatementNotions.CommutingPairs.RegularPoint
import Canon.Lemmas.StatementNotions.CommutingPairs.TorusExponential
import Canon.Lemmas.StatementNotions.CommutingPairs.WeylElement

/-!
# Density of points of finite order

Let `s`, `t` be commuting semisimple points of a connected reductive group, and `S` a maximal torus
that both fix.  A point of the coset of `S` through `t` is regular, so it is conjugate to a point of
a given maximal torus `T`.  The conjugate of `s` acts on `T` as an element of the Weyl group, of
finite order `N`.  So the average over its powers moves the regular point in its coset to a point
whose conjugate in `T` has order dividing `N`, and then the translates by the points of finite order
of `S` have finite order too.

## Main results

* `StatementNotions.CommutingPairs.exists_forall_exists_conj`: the density of points of finite order.
-/

noncomputable section

open AffineGroup
open HopfAlgebra hiding Points

namespace StatementNotions.CommutingPairs

section Torus

variable {X : Type} [AddCommGroup X]

/-- The exponential of an additive map is a point of the torus. -/
theorem exists_characterValue_eq_exp (l : X →+ ℂ) :
    ∃ τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ, ∀ χ, characterValue χ τ = Complex.exp (l χ) :=
  ⟨.of (AddMonoidAlgebra.lift ℂ ℂ X (Complex.expMonoidHom.comp l.toMultiplicative)), fun _ ↦
    (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul ℂ _)⟩

/-- A point of a torus as a homomorphism of the characters. -/
def torusCharacter (τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) : Multiplicative X →* ℂˣ :=
  ((τ.hom : AddMonoidAlgebra ℂ X →* ℂ).comp (AddMonoidAlgebra.of ℂ X)).toHomUnits

/-- Every point of a torus is an exponential. -/
theorem exists_exp_eq_characterValue [Module.Free ℤ X] (τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) :
    ∃ l : X →+ ℂ, ∀ χ, characterValue χ τ = Complex.exp (l χ) := by
  let e : ℂ →+ Additive ℂˣ := MonoidHom.toAdditiveRight Complex.expMonoidHom.toHomUnits
  obtain ⟨l, hl⟩ := Module.projective_lifting_property e.toIntLinearMap
    (MonoidHom.toAdditiveRight (torusCharacter τ)).toIntLinearMap fun z ↦
      ⟨Complex.log z.toMul, congrArg Additive.ofMul (Units.ext (Complex.exp_log z.toMul.ne_zero))⟩
  exact ⟨l.toAddMonoidHom, fun χ ↦
    (congrArg (fun z : Additive ℂˣ ↦ (z.toMul : ℂ)) (LinearMap.congr_fun hl χ)).symm⟩

end Torus

section Action

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {X : Type} [AddCommGroup X]
  {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X}

/-- The points of a closed torus are points of the group. -/
theorem torusPoints_injective (hφ : Function.Surjective φ) :
    Function.Injective (torusPoints φ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ →* Points ℂ H ℂ) :=
  fun τ τ' h ↦ Points.ext fun f ↦ by
    obtain ⟨f, rfl⟩ := hφ f
    exact DFunLike.congr_fun (congrArg Points.hom h) f

end Action

section Conjugates

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {g y z : Points ℂ H ℂ}

/-- A point fixes the vectors that come from vectors fixed by a conjugate. -/
theorem adjoint_inv_of_conj (hz : g * y * g⁻¹ = z) {ξ : PointDerivation ℂ H}
    (hξ : PointDerivation.adjoint z.hom ξ = ξ) :
    PointDerivation.adjoint y.hom (PointDerivation.adjoint (g⁻¹).hom ξ) =
      PointDerivation.adjoint (g⁻¹).hom ξ := by
  let ρ : Representation ℂ (Points ℂ H ℂ) (PointDerivation ℂ H) := lieAdjointRepresentation ℂ H
  have h : ρ (g * y * g⁻¹) ξ = ξ := hz ▸ hξ
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply] at h
  exact (Representation.inv_self_apply ρ g _).symm.trans (congrArg (ρ g⁻¹) h)

/-- If the vectors that a point fixes commute, then those that a conjugate fixes commute. -/
theorem lie_eq_zero_of_conj (hy : IsLieAbelian (fixedLie y y)) (hz : g * y * g⁻¹ = z)
    {ξ η : PointDerivation ℂ H} (hξ : PointDerivation.adjoint z.hom ξ = ξ)
    (hη : PointDerivation.adjoint z.hom η = η) : ⁅ξ, η⁆ = 0 := by
  let ρ : Representation ℂ (Points ℂ H ℂ) (PointDerivation ℂ H) := lieAdjointRepresentation ℂ H
  have hξ' := adjoint_inv_of_conj hz hξ
  have hη' := adjoint_inv_of_conj hz hη
  rw [← Representation.self_inv_apply ρ g ξ, ← Representation.self_inv_apply ρ g η]
  exact (PointDerivation.adjoint_bracket g.hom _ _).symm.trans ((congrArg (ρ g) (congrArg
    Subtype.val (hy.trivial ⟨_, hξ', hξ'⟩ ⟨_, hη', hη'⟩))).trans (map_zero _))

end Conjugates

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι] {R : RootDatum ι Λ Y} [R.IsReduced]
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X}

omit [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ Λ] [Finite ι] [R.IsReduced] in
/-- **Regular points** of a torus: if the vectors that a point fixes commute, then no root has the
value one. -/
theorem characterValue_root_ne_one (F : RootDecomposition φ₀ R)
    {σ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ}
    (h : ∀ {ξ η}, PointDerivation.adjoint (torusPoints φ₀ σ).hom ξ = ξ →
      PointDerivation.adjoint (torusPoints φ₀ σ).hom η = η → ⁅ξ, η⁆ = 0) (i : ι) :
    characterValue (R.root i) σ ≠ 1 := fun hi ↦ by
  have h1 := (adjoint_torusPoints_eq_smul (F.rootVec_mem_weightSpace i) σ).trans
    ((congrArg (· • _) hi).trans (one_smul ℂ _))
  have h2 := h (adjoint_comp_map_eq_self σ.hom (torusVector ℂ Λ (corootMap ℂ R i))) h1
  rw [F.lie_map_rootVec, characterDifferential_root_coroot] at h2
  exact F.rootVec_ne_zero i ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The translates of a semisimple point by the points of a torus that it fixes are semisimple. -/
theorem isSemisimple_adjoint_mul_torusPoints {s t : Points ℂ H ℂ}
    (ht : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) t.hom))
    (hφ : IsFixedTorus s t φ) (τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) :
    Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) (t * torusPoints φ τ).hom) := by
  let ρ : Representation ℂ (Points ℂ H ℂ) (PointDerivation ℂ H) := lieAdjointRepresentation ℂ H
  change Module.End.IsSemisimple (ρ _)
  rw [map_mul]
  exact Module.End.IsSemisimple.mul_of_commute ((hφ.commute τ).2.symm.map ρ) ht
    (isSemisimple_adjoint_torusPoints τ)

/-- **Points of finite order near a commuting semisimple pair.** -/
theorem exists_forall_exists_conj (F : RootDecomposition φ₀ R) (hH : IsReductive ℂ H) {ℓ N : ℕ}
    (hN : 0 < N) (hℓ : N.Coprime ℓ)
    (hW : ∀ w ∈ Subgroup.closure (Set.range R.reflection), ∀ y : Multiplicative Λ →* ℂˣ,
      (∀ x, y (.ofAdd (w x)) = y (.ofAdd x)) → (∀ i, y (.ofAdd (R.root i)) ≠ 1) → w ^ N = 1)
    {s t : Points ℂ H ℂ} (hst : Commute s t)
    (ht : Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) t.hom))
    (hφ : IsFixedTorus s t φ) :
    ∃ τ₁, ∀ τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ, (∃ m, 0 < m ∧ m.Coprime ℓ ∧ τ ^ m = 1) →
      ∃ g τ₀, (∃ m, 0 < m ∧ m.Coprime ℓ ∧ τ₀ ^ m = 1) ∧
        t * torusPoints φ τ₁ * torusPoints φ τ = g * torusPoints φ₀ τ₀ * g⁻¹ := by
  let ρ : Representation ℂ (Points ℂ H ℂ) (PointDerivation ℂ H) := lieAdjointRepresentation ℂ H
  have hφρ (τ x) : ρ (torusPoints φ τ) (PointDerivation.map φ x) = PointDerivation.map φ x :=
    adjoint_comp_map_eq_self τ.hom x
  -- a regular point of the coset, conjugate into the torus of the root decomposition
  obtain ⟨τ', hτ'⟩ := exists_isLieAbelian_fixedLie hH hst ht hφ
  set y := t * torusPoints φ τ'
  have hyφ (x) : ρ y (PointDerivation.map φ x) = PointDerivation.map φ x := by
    rw [map_mul, Module.End.mul_apply, hφρ]
    exact (hφ.map_mem x).2
  obtain ⟨g, σ, hσ⟩ :=
    exists_conj_eq_torusPoints F hH (isSemisimple_adjoint_mul_torusPoints ht hφ τ')
  -- the vectors that the conjugate fixes are those of the torus
  have hσρ (x) : ρ (torusPoints φ₀ σ) (PointDerivation.map φ₀ x) = PointDerivation.map φ₀ x :=
    adjoint_comp_map_eq_self σ.hom x
  have hab {ξ η} (hξ : ρ y ξ = ξ) (hη : ρ y η = η) : ⁅ξ, η⁆ = 0 := congrArg Subtype.val
    (LieModule.IsTrivial.trivial (⟨ξ, hξ, hξ⟩ : fixedLie y y) (⟨η, hη, hη⟩ : fixedLie y y))
  have habσ {ξ η} (hξ : ρ (torusPoints φ₀ σ) ξ = ξ) (hη : ρ (torusPoints φ₀ σ) η = η) :
      ⁅ξ, η⁆ = 0 := lie_eq_zero_of_conj hτ' hσ hξ hη
  have hmem {ξ} (hξ : ρ (torusPoints φ₀ σ) ξ = ξ) : ξ ∈ (PointDerivation.map φ₀).range := by
    obtain ⟨⟨_, x, rfl⟩, hx⟩ := F.isRootSpanned.exists_regular
    exact F.isRootSpanned.mem_of_lie_eq_zero hx (habσ (hσρ x) hξ)
  have hreg := characterValue_root_ne_one F habσ
  -- the other point acts on the torus as an element of the Weyl group, which has finite order
  have hsσ : Commute (g * s * g⁻¹) (torusPoints φ₀ σ) :=
    hσ ▸ (Commute.conj_iff g).2 (hst.mul_right (hφ.commute τ').1.symm)
  obtain ⟨w, hw, hwl⟩ := exists_weylGroup_adjoint F (z := g * s * g⁻¹) fun x ↦ hmem (by
    change ρ _ (ρ (g * s * g⁻¹) _) = ρ (g * s * g⁻¹) _
    rw [← Module.End.mul_apply, ← map_mul, ← hsσ.eq, map_mul, Module.End.mul_apply, hσρ])
  obtain ⟨l, hl⟩ := exists_exp_eq_characterValue σ
  obtain ⟨σ', hσ'⟩ := exists_characterValue_eq_exp (l.comp (w : Λ →+ Λ))
  have hσσ' : σ = σ' := torusPoints_injective F.surjective (by
    rw [← conj_torusPoints_eq (hwl l) hl hσ', hsσ.eq, mul_inv_cancel_right])
  have hwσ (χ) : characterValue (w χ) σ = characterValue χ σ :=
    (hl (w χ)).trans (by rw [hσσ', hσ']; rfl)
  have hwN : w ^ N = 1 := hW w hw (torusCharacter σ) (fun χ ↦ Units.ext (hwσ χ)) fun i hi ↦
    hreg i (congrArg Units.val hi)
  -- the average of the logarithm over the powers of this element is fixed
  let c : Λ →+ ℂ := AddMonoidHom.mk' (fun χ ↦ -((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, l ((w ^ j) χ)))
    fun χ χ' ↦ by simp only [map_add, Finset.sum_add_distrib, mul_add, neg_add]
  have hcw : c.comp (w : Λ →+ Λ) = c := by
    ext χ
    change -((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, l ((w ^ (j + 1)) χ)) =
      -((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, l ((w ^ j) χ))
    have h := (Finset.sum_range_succ' (fun j ↦ l ((w ^ j) χ)) N).symm.trans
      (Finset.sum_range_succ (fun j ↦ l ((w ^ j) χ)) N)
    rw [hwN, pow_zero, add_left_inj] at h
    rw [h]
  obtain ⟨e₀, he₀⟩ := exists_characterValue_eq_exp c
  have hN' : (σ * e₀) ^ N = 1 := ext_characterValue fun χ ↦ by
    have h (j : ℕ) : characterValue ((w ^ j) χ) σ = characterValue χ σ := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', LinearEquiv.mul_apply, hwσ, ih]
    have h1 : (N : ℂ) * (l χ + c χ) = ∑ j ∈ Finset.range N, (l χ - l ((w ^ j) χ)) := by
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      simp [c, mul_add, hN0, sub_eq_add_neg, Finset.sum_add_distrib]
    rw [map_pow, map_mul, hl, he₀, ← Complex.exp_add, ← Complex.exp_nat_mul, map_one, h1,
      Complex.exp_sum]
    exact Finset.prod_eq_one fun j _ ↦ by
      rw [Complex.exp_sub, ← hl, ← hl, h, hl, div_self (Complex.exp_ne_zero _)]
  -- so it comes from a tangent vector of the fixed torus
  have hξy : ρ y (ρ g⁻¹ (torusLie φ₀ c)) = ρ g⁻¹ (torusLie φ₀ c) :=
    adjoint_inv_of_conj hσ (map_torusVector φ₀ c ▸ hσρ _)
  have hξφ (x) : ⁅PointDerivation.map φ x, ρ g⁻¹ (torusLie φ₀ c)⁆ = 0 := hab (hyφ x) hξy
  have hξt : ρ t (ρ g⁻¹ (torusLie φ₀ c)) = ρ g⁻¹ (torusLie φ₀ c) := by
    have h : ρ (torusPoints φ τ') (ρ g⁻¹ (torusLie φ₀ c)) = ρ g⁻¹ (torusLie φ₀ c) :=
      adjoint_torusPoints_of_mem_zero (mem_weightSpace_adjointComodule_iff.2 fun l ↦ by
        rw [← map_torusVector, map_zero, zero_smul]
        exact hξφ _) τ'
    rw [map_mul, Module.End.mul_apply, h] at hξy
    exact hξy
  obtain ⟨x, hx⟩ := hφ.mem_range _ ⟨adjoint_inv_of_conj rfl ((hwl c).trans
    (congrArg _ hcw)), hξt⟩ hξφ
  obtain ⟨c', rfl⟩ := exists_torusVector_eq x
  obtain ⟨e, he⟩ := exists_characterValue_eq_exp c'
  have hge : g * torusPoints φ e * g⁻¹ = torusPoints φ₀ e₀ := conj_torusPoints_eq
    ((congrArg (ρ g) ((map_torusVector φ c').symm.trans hx)).trans
      (Representation.self_inv_apply ρ g _)) he he₀
  refine ⟨τ' * e, fun τ ⟨m, hm, hmℓ, hτ⟩ ↦ ?_⟩
  obtain ⟨τ'', hτ''⟩ := exists_conj_torusPoints_eq F.surjective (φ := φ) (g := g) (fun x ↦ hmem (by
    change ρ _ (ρ g _) = ρ g _
    rw [← hσ, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
      Module.End.mul_apply, hyφ])) τ
  have hτm : τ'' ^ m = 1 := torusPoints_injective F.surjective (by
    rw [map_pow, ← hτ'', conj_pow, ← map_pow, hτ, map_one, mul_one, mul_inv_cancel, map_one])
  refine ⟨g⁻¹, σ * e₀ * τ'', ⟨N * m, Nat.mul_pos hN hm, hℓ.mul_left hmℓ, ?_⟩, ?_⟩
  · rw [(commute_torus _ _).mul_pow, pow_mul, hN', one_pow, mul_comm, pow_mul, hτm, one_pow,
      mul_one]
  · rw [map_mul, map_mul, map_mul, ← hσ, ← hge, ← hτ'']
    simp [mul_assoc]

end StatementNotions.CommutingPairs

end
