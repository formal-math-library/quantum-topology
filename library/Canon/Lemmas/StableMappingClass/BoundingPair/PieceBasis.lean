/-
The group of a surface of type `(k, 3, 0)` at a point of one of its circles.
-/
import Canon.Lemmas.StableMappingClass.SeparatingCurve.BorderPiece

/-!
# The piece between a bounding pair and the boundary

The group of a space of type `(k, 3, 0)` at a point of one of its circles is free on `2 k` handle
generators and `p₀`, `p₁` so that this circle is exactly the surface relator times `p₀ p₁`, and the
other two circles are, in one of the two orders, `p₀` and `p₁` up to inversion and conjugation.

## Main results

* `StableMappingClass.exists_mulEquiv_three_circles`: this basis.
-/

open Set Function Topology

noncomputable section

namespace StableMappingClass

open Surface FundamentalGroup

/-- The automorphism turning the surface relator times the two further generators round. -/
private theorem exists_turn (k : ℕ) :
    ∃ T : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2) ≃* FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2),
      (∀ l, T (FreeGroup.of (Sum.inr l)) = FreeGroup.map Sum.inl (surfaceRelator k) *
        (FreeGroup.of (Sum.inr (Fin.rev l)))⁻¹ *
          (FreeGroup.map Sum.inl (surfaceRelator k))⁻¹) ∧
      T (FreeGroup.map Sum.inl (surfaceRelator k)) =
        (FreeGroup.map Sum.inl (surfaceRelator k))⁻¹ := by
  obtain ⟨r, hr⟩ := Surface.FiniteOrderSimple.exists_mulEquiv_map_surfaceRelator_inv k
  have hr' : r.symm (surfaceRelator k) = (surfaceRelator k)⁻¹ := by
    rw [MulEquiv.symm_apply_eq, map_inv, hr, inv_inv]
  set R : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2) := FreeGroup.map Sum.inl (surfaceRelator k) with hR
  let turn : (FreeGroup (Fin k ⊕ Fin k) ≃* FreeGroup (Fin k ⊕ Fin k)) →
      FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2) →* FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2) := fun r' =>
    FreeGroup.lift (Sum.elim (fun x => FreeGroup.map Sum.inl (r' (FreeGroup.of x)))
      fun l => R * (FreeGroup.of (Sum.inr (Fin.rev l)))⁻¹ * R⁻¹)
  have hl : ∀ r' u, turn r' (FreeGroup.map Sum.inl u) = FreeGroup.map Sum.inl (r' u) :=
    fun r' u => DFunLike.congr_fun (show (turn r').comp (FreeGroup.map Sum.inl) =
      (FreeGroup.map Sum.inl).comp r'.toMonoidHom by ext x; simp [turn]) u
  have hp : ∀ r' l, turn r' (FreeGroup.of (Sum.inr l)) =
      R * (FreeGroup.of (Sum.inr (Fin.rev l)))⁻¹ * R⁻¹ := fun r' l => by simp [turn]
  have h1 : ∀ r' : FreeGroup (Fin k ⊕ Fin k) ≃* FreeGroup (Fin k ⊕ Fin k),
      r'.symm (surfaceRelator k) = (surfaceRelator k)⁻¹ →
      (turn r'.symm).comp (turn r') = MonoidHom.id _ := fun r' h => by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rcases x with x | l
    · rw [MonoidHom.comp_apply,
        show FreeGroup.of (Sum.inl x) = FreeGroup.map Sum.inl (FreeGroup.of x) by simp, hl, hl,
        MulEquiv.symm_apply_apply]
      simp
    · have hTR : turn r'.symm R = R⁻¹ := by rw [hR, hl, h, map_inv]
      rw [MonoidHom.comp_apply, hp, map_mul, map_mul, map_inv, map_inv, hTR, hp, Fin.rev_rev,
        MonoidHom.id_apply]
      group
  refine ⟨MonoidHom.toMulEquiv (turn r) (turn r.symm) (h1 r hr') (by simpa using h1 r.symm hr),
    fun l => hp r l, ?_⟩
  show turn r R = R⁻¹
  rw [hR, hl, hr, map_inv]

/-- **The basis of a piece with three boundary circles.**  In a space of type `(k, 3, 0)` let
`δ`, `γ false` and `γ true` be disjoint circles of boundary points.  The group at `δ 1` has a free
basis in which the circle `δ` is the surface relator times the two last generators, and these are
representatives of `γ i` and `γ !i` up to inversion, for some `i`. -/
theorem exists_mulEquiv_three_circles {B : Type*} [TopologicalSpace B] {k : ℕ}
    (hB : IsOfType B k 3 0) (γ : Bool → C(Circle, B)) (δ : C(Circle, B))
    (hγi : ∀ i, Injective (γ i)) (hδi : Injective δ) (hγb : ∀ i z, ¬ IsPlanarAt (γ i z))
    (hδb : ∀ z, ¬ IsPlanarAt (δ z)) (hγd : Disjoint (range (γ false)) (range (γ true)))
    (hd : ∀ i, Disjoint (range (γ i)) (range δ)) :
    ∃ (ψ : FundamentalGroup B (δ 1) ≃* FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2)) (i : Bool),
      ψ (circleClass δ) = FreeGroup.map Sum.inl (surfaceRelator k) *
        (FreeGroup.of (Sum.inr 0) * FreeGroup.of (Sum.inr 1)) ∧
      (∃ (ε : ℤˣ) (y : FundamentalGroup B (δ 1)), RepresentsLoop y (γ i) ∧
        ψ y = FreeGroup.of (Sum.inr 0) ^ (ε : ℤ)) ∧
      ∃ (ε : ℤˣ) (y : FundamentalGroup B (δ 1)), RepresentsLoop y (γ !i) ∧
        ψ y = FreeGroup.of (Sum.inr 1) ^ (ε : ℤ) := by
  obtain ⟨Φ, hΦ⟩ := exists_mulEquiv_circles hB ![γ false, γ true, δ]
    (fun j => by fin_cases j <;> first | exact hγi _ | exact hδi)
    (fun j => by fin_cases j <;> first | exact hγb _ | exact hδb)
    (fun j l hjl => by
      fin_cases j <;> fin_cases l <;> first
        | exact absurd rfl hjl
        | exact hγd
        | exact hγd.symm
        | exact hd _
        | exact (hd _).symm) (δ 1)
  obtain ⟨d, y, hy, hΦy⟩ := hΦ (Fin.last 2)
  obtain ⟨c, hc⟩ := isConj_iff.1 ((representsLoop_circleClass δ).isConj (hy : RepresentsLoop y δ))
  let ψ := (MulAut.conj c).trans Φ
  set R : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2) := FreeGroup.map Sum.inl (surfaceRelator k) with hR
  set Q : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2) :=
    R * (FreeGroup.of (Sum.inr 0) * FreeGroup.of (Sum.inr 1)) with hQ
  have hψ : ψ (circleClass δ) = Q ^ (-(d : ℤ)) := by
    rw [MulEquiv.trans_apply, MulAut.conj_apply, hc, hΦy, peripheralWord_last, zpow_neg, inv_zpow]
    simp [hQ, hR]
  have hy' : ∀ l : Fin 2, ∃ (ε : ℤˣ) (y : FundamentalGroup B (δ 1)),
      RepresentsLoop y (![γ false, γ true] l) ∧
        ψ y = FreeGroup.of (Sum.inr l) ^ (ε : ℤ) := fun l => by
    obtain ⟨ε, z, hz, hΦz⟩ := hΦ l.castSucc
    have hz' : RepresentsLoop z (![γ false, γ true] l) := by fin_cases l <;> exact hz
    refine ⟨ε, c⁻¹ * z * c⁻¹⁻¹, hz'.conj c⁻¹, ?_⟩
    rw [MulEquiv.trans_apply, MulAut.conj_apply,
      show c * (c⁻¹ * z * c⁻¹⁻¹) * c⁻¹ = z by group, hΦz, peripheralWord_castSucc]
  rcases Int.units_eq_one_or d with rfl | rfl
  · -- turn everything round
    obtain ⟨T, hTp, hTR⟩ := exists_turn k
    have hTQ : T Q = Q⁻¹ := by
      rw [hQ, map_mul, map_mul, hTp, hTp, hTR]
      simp only [Fin.rev_zero, show Fin.rev (1 : Fin 2) = 0 from rfl,
        show Fin.last 1 = (1 : Fin 2) from rfl, ← hR]
      group
    have hconj : ∀ (Ψ : FundamentalGroup B (δ 1) ≃* FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2)) z w,
        Ψ (Ψ.symm z * w * (Ψ.symm z)⁻¹) = z * Ψ w * z⁻¹ := fun Ψ z w => by
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    refine ⟨ψ.trans T, true, ?_, ?_, ?_⟩
    · rw [MulEquiv.trans_apply, hψ, map_zpow, hTQ, Units.val_one]
      group
    · obtain ⟨ε, z, hz, hψz⟩ := hy' 1
      refine ⟨-ε, (ψ.trans T).symm R⁻¹ * z * ((ψ.trans T).symm R⁻¹)⁻¹, hz.conj _, ?_⟩
      rw [hconj, MulEquiv.trans_apply, hψz,
        map_zpow, hTp, show Fin.rev (1 : Fin 2) = 0 from rfl, conj_zpow, inv_zpow', Units.val_neg,
        ← hR]
      group
    · obtain ⟨ε, z, hz, hψz⟩ := hy' 0
      refine ⟨-ε, (ψ.trans T).symm R⁻¹ * z * ((ψ.trans T).symm R⁻¹)⁻¹, hz.conj _, ?_⟩
      rw [hconj, MulEquiv.trans_apply, hψz,
        map_zpow, hTp, show Fin.rev (0 : Fin 2) = 1 from rfl, conj_zpow, inv_zpow', Units.val_neg,
        ← hR]
      group
  · exact ⟨ψ, false, by simpa [hQ] using hψ, hy' 0, hy' 1⟩

end StableMappingClass
