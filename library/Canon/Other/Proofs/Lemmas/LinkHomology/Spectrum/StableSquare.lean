import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SuspensionShift
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.WedgeCohomology

/-!
# Stable invariance of the second Steenrod square

Shifts of the classes relative to base points are shifts of reduced cohomology modulo two in all
integer degrees. Based homotopy equivalences and suspensions are such shifts, so stably equivalent
formal desuspensions of well-pointed spaces have isomorphic cohomology modulo two, compatibly with
the second Steenrod square.
-/

noncomputable section

open scoped unitInterval

namespace Canon.ModTwoCochain

open Canon.LinkHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y} {k : ℕ}

/-- A based homotopy equivalence preserves classes and non-zero squares. -/
theorem isShift_of_basedEquivalence (h : AreBasedHomotopyEquivalent x₀ y₀) :
    IsShift ({{x₀}} : Set (Set X)) ({{y₀}} : Set (Set Y)) 0 := by
  obtain ⟨f, g, hf, hg, ⟨H⟩, ⟨K⟩⟩ := h
  -- a homotopy relative to the point, with the time clamped to the interval
  let reparam : ∀ (Z : Type) [TopologicalSpace Z], C(Z × ℝ, I × Z) := fun Z _ =>
    ⟨fun w => (Set.projIcc 0 1 zero_le_one (1 - w.2), w.1), by fun_prop⟩
  let H' : C(X × ℝ, X) := H.toContinuousMap.comp (reparam X)
  let K' : C(Y × ℝ, Y) := K.toContinuousMap.comp (reparam Y)
  have h0 : ∀ w : X, H' (w, 0) = w := fun w => by simp [H', reparam]
  have h1 : ∀ w : X, H' (w, 1) = g (f w) := fun w => by simp [H', reparam]
  have k0 : ∀ w : Y, K' (w, 0) = w := fun w => by simp [K', reparam]
  have k1 : ∀ w : Y, K' (w, 1) = f (g w) := fun w => by simp [K', reparam]
  refine (isClassIso_of_homotopyInverse (φ := f) (ψ := g)
    (mapsFamily_singleton (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 hf)))
    (mapsFamily_singleton (Set.mapsTo_singleton.2 (Set.mem_singleton_iff.2 hg)))
    H' h0 h1 (fun A hA => ⟨A, hA, ?_⟩) K' k0 k1 (fun B hB => ⟨B, hB, ?_⟩)).isShift
  · obtain rfl : A = {x₀} := hA
    rintro ⟨x, t⟩ ⟨hx, -⟩
    obtain rfl : x = x₀ := hx
    show H (Set.projIcc 0 1 zero_le_one (1 - t), x) ∈ ({x} : Set X)
    rw [H.eq_fst _ rfl]
    exact Set.mem_singleton_iff.2 ((congrArg g hf).trans hg)
  · obtain rfl : B = {y₀} := hB
    rintro ⟨y, t⟩ ⟨hy, -⟩
    obtain rfl : y = y₀ := hy
    show K (Set.projIcc 0 1 zero_le_one (1 - t), y) ∈ ({y} : Set Y)
    rw [K.eq_fst _ rfl]
    exact Set.mem_singleton_iff.2 ((congrArg f hg).trans hf)

theorem relCocycles_point (n : ℕ) : relCocycles {{x₀}} n = modTwoCocycles X x₀ n :=
  SetLike.ext fun _ => isRelCocycle_point

variable (X x₀) in
/-- The classes relative to the base point are the reduced cohomology classes. -/
def pointClasses (n : ℕ) : Classes {{x₀}} n ≃ₗ[ZMod 2] reducedCohomologyModTwo X x₀ n :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (relCocycles_point n)) (by
    ext f
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    exact ⟨fun ⟨g, hg, hgf⟩ => hgf ▸ isRelCoboundary_point.1 hg,
      fun hf => ⟨⟨f.1, isRelCocycle_point.2 f.2⟩, isRelCoboundary_point.2 hf, rfl⟩⟩)

theorem steenrodSqTwo_natCast {a : ℕ} (h : ((a + 2 : ℕ) : ℤ) = (a : ℤ) + 2) :
    steenrodSqTwo X x₀ h = steenrodSqTwoNat X x₀ a :=
  rfl

theorem pointClasses_squareClass {a b : ℕ} (hb : b = a + 2) (hb' : (b : ℤ) = (a : ℤ) + 2)
    (x : Classes ({{x₀}} : Set (Set X)) a) :
    Eq (α := reducedCohomologyModTwo X x₀ (b : ℤ)) (pointClasses X x₀ b (squareClass _ hb x))
      (steenrodSqTwo X x₀ hb' (pointClasses X x₀ a x)) := by
  subst hb
  rw [steenrodSqTwo_natCast]
  obtain ⟨f, hf, rfl⟩ := classMk_surjective x
  rw [squareClass_classMk]
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact (cupProductModTwo_eq_cupOmitting (i := (a : ℤ) - 2) (k := 4) (by push_cast; ring) ..).symm

theorem subsingleton_of_neg {a : ℤ} (h : a < 0) : Subsingleton (reducedCohomologyModTwo X x₀ a) :=
    by
  obtain ⟨n⟩ | n := a
  · exact absurd h (not_lt.2 (Int.natCast_nonneg n))
  · exact (inferInstance : Subsingleton PUnit.{1})

/-- A shift of classes relative to base points is a shift of reduced cohomology modulo two in all
integer degrees that commutes with the second Steenrod squares. -/
theorem IsShift.exists_cohomology_equiv (h : IsShift {{x₀}} ({{y₀}} : Set (Set Y)) k) :
    ∃ e : ∀ a b : ℤ, a = b + k →
      (reducedCohomologyModTwo X x₀ a ≃ₗ[ZMod 2] reducedCohomologyModTwo Y y₀ b),
      ∀ (a b a' b' : ℤ) (ha : a' = a + 2) (hb : b' = b + 2) (hab : a = b + k)
        (hab' : a' = b' + k) (x : reducedCohomologyModTwo X x₀ a),
        e a' b' hab' (steenrodSqTwo X x₀ ha x) = steenrodSqTwo Y y₀ hb (e a b hab x) := by
  obtain ⟨e, he⟩ := h.exists_equiv
  have hlow : ∀ a : ℤ, a < k → Subsingleton (reducedCohomologyModTwo X x₀ a) := fun a ha => by
    obtain ⟨n⟩ | n := a
    · exact isAcyclic_point_iff.1 (h.below n (Int.ofNat_lt.1 ha))
    · exact subsingleton_of_neg (Int.negSucc_lt_zero n)
  have hpos : ∀ (b : ℤ), 0 ≤ b → ∀ a : ℤ, a = b + k → a = ((b.toNat + k : ℕ) : ℤ) := by
    intros; omega
  let E : ∀ a b : ℤ, a = b + k →
      (reducedCohomologyModTwo X x₀ a ≃ₗ[ZMod 2] reducedCohomologyModTwo Y y₀ b) := fun a b hab =>
    match b with
    | .ofNat n => (LinearEquiv.cast (R := ZMod 2)
        (M := fun j => reducedCohomologyModTwo X x₀ j)
            (by simpa using hab : a = ((n + k : ℕ) : ℤ))).trans
        (((pointClasses X x₀ (n + k)).symm.trans (e (n + k) n rfl)).trans (pointClasses Y y₀ n))
    | .negSucc n =>
      haveI := subsingleton_of_neg (x₀ := y₀) (Int.negSucc_lt_zero n)
      haveI := hlow a (by omega)
      LinearEquiv.ofSubsingleton _ _
  refine ⟨E, fun a b a' b' ha hb hab hab' x => ?_⟩
  obtain ⟨n⟩ | n := b
  · obtain rfl : b' = ((n + 2 : ℕ) : ℤ) := by simpa using hb
    obtain rfl : a = ((n + k : ℕ) : ℤ) := by simpa using hab
    obtain rfl : a' = ((n + 2 + k : ℕ) : ℤ) := by simpa using hab'
    obtain ⟨z, rfl⟩ := (pointClasses X x₀ (n + k)).surjective x
    simp only [E, LinearEquiv.trans_apply]
    show pointClasses Y y₀ (n + 2) (e _ _ rfl ((pointClasses X x₀ (n + 2 + k)).symm
      (steenrodSqTwo X x₀ ha (pointClasses X x₀ (n + k) z)))) =
      steenrodSqTwo Y y₀ hb (pointClasses Y y₀ n (e _ _ rfl
        ((pointClasses X x₀ (n + k)).symm (pointClasses X x₀ (n + k) z))))
    rw [← pointClasses_squareClass (by omega) ha, LinearEquiv.symm_apply_apply,
      he (n + k) n (n + 2 + k) (n + 2) (by omega) rfl rfl rfl, LinearEquiv.symm_apply_apply,
      pointClasses_squareClass rfl hb]
  · have := hlow a (by omega)
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]

/-- Stably equivalent formal desuspensions of well-pointed spaces have isomorphic cohomology
modulo two, compatibly with the second Steenrod square. -/
theorem exists_equiv_of_areStablyEquivalent {P Q : DesuspendedSpace}
    (hP : IsWellPointed P.space P.base) (hQ : IsWellPointed Q.space Q.base)
    (h : AreStablyEquivalent P Q) :
    ∃ e : ∀ i : ℤ, P.cohomologyModTwo i ≃ₗ[ZMod 2] Q.cohomologyModTwo i,
      ∀ i x, e (i + 2) (P.steenrodSqTwo i x) = Q.steenrodSqTwo i (e i x) := by
  obtain ⟨m, N, M, hN, hM, hPQ⟩ := h
  obtain ⟨eP, heP⟩ := (suspension_shift hP N).1.exists_cohomology_equiv
  obtain ⟨eQ, heQ⟩ := (suspension_shift hQ M).1.exists_cohomology_equiv
  obtain ⟨e, he⟩ := (isShift_of_basedEquivalence hPQ).exists_cohomology_equiv
  refine ⟨fun i => ((eP (i + m) (i + P.shift) (by omega)).symm.trans
    (e (i + m) (i + m) (by simp))).trans (eQ (i + m) (i + Q.shift) (by omega)), fun i x => ?_⟩
  obtain ⟨y, rfl⟩ := (eP (i + m) (i + P.shift) (by omega)).surjective x
  show eQ (i + 2 + m) (i + 2 + Q.shift) (by omega) (e (i + 2 + m) (i + 2 + m) (by simp)
      ((eP (i + 2 + m) (i + 2 + P.shift) (by omega)).symm (LinkHomology.steenrodSqTwo P.space P.base
        (add_right_comm i 2 P.shift) (eP (i + m) (i + P.shift) (by omega) y)))) =
    LinkHomology.steenrodSqTwo Q.space Q.base (add_right_comm i 2 Q.shift)
      (eQ (i + m) (i + Q.shift) (by omega) (e (i + m) (i + m) (by simp)
        ((eP (i + m) (i + P.shift) (by omega)).symm (eP (i + m) (i + P.shift) (by omega) y))))
  rw [← heP (i + m) (i + P.shift) (i + 2 + m) (i + 2 + P.shift) (add_right_comm i 2 m)
    (add_right_comm i 2 P.shift) (by omega) (by omega) y,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    he (i + m) (i + m) (i + 2 + m) (i + 2 + m) (add_right_comm i 2 m) (add_right_comm i 2 m)
      (by simp) (by simp)]
  exact heQ (i + m) (i + Q.shift) (i + 2 + m) (i + 2 + Q.shift) _ _ (by omega) (by omega) _

end Canon.ModTwoCochain

end
