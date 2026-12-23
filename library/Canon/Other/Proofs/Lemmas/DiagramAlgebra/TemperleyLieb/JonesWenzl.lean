import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.JonesWenzl
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.CapKill
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Wenzl
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Properties of internal clasps and Jones–Wenzl idempotents

Internal clasps and Jones–Wenzl idempotents are the same elements, there is at most one, and
Wenzl's recursion produces it when the Chebyshev values that it inverts are units.
-/

noncomputable section

namespace Canon.TL

open CategoryTheory Polynomial

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- An element of the algebra is determined by a linear map on diagrams. -/
theorem linearMap_ext_diagram {M : Type*} [AddCommMonoid M] [Module R M]
    {φ ψ : TemperleyLieb δ n →ₗ[R] M}
    (h : ∀ D : PlanarMatching n n, φ (End.of (diagram δ D)) = ψ (End.of (diagram δ D))) : φ = ψ :=
  (basis δ n n).ext fun D => by rw [basis_apply]; exact h D

/-- Reflection in a horizontal line, as a linear map. -/
def reflectLin (δ : R) (n : ℕ) : TemperleyLieb δ n →ₗ[R] TemperleyLieb δ n :=
  (basis δ n n).constr R fun D => End.of (diagram δ D.reflect)

/-- The reflection map sends a diagram to its reflection. -/
theorem reflectLin_diagram (D : PlanarMatching n n) :
    reflectLin δ n (End.of (diagram δ D)) = End.of (diagram δ D.reflect) := by
  show (basis δ n n).constr R _ (diagram δ D) = _
  rw [← basis_apply, Module.Basis.constr_basis]

/-- The reflection map is an involution. -/
theorem reflectLin_reflectLin (x : TemperleyLieb δ n) : reflectLin δ n (reflectLin δ n x) = x := by
  refine LinearMap.congr_fun (f := (reflectLin δ n).comp (reflectLin δ n)) (g := LinearMap.id)
    (linearMap_ext_diagram fun D => ?_) x
  simp [reflectLin_diagram]

/-- The reflection map reverses products. -/
theorem reflectLin_mul (x y : TemperleyLieb δ n) :
    reflectLin δ n (x * y) = reflectLin δ n y * reflectLin δ n x := by
  have h : ∀ D E : PlanarMatching n n,
      reflectLin δ n (End.of (diagram δ D) * End.of (diagram δ E)) =
        End.of (diagram δ E.reflect) * End.of (diagram δ D.reflect) := by
    intro D E
    rw [End.mul_def, End.mul_def]
    show reflectLin δ n (diagram δ E ≫ diagram δ D) = diagram δ D.reflect ≫ diagram δ E.reflect
    rw [diagram_comp, diagram_comp, PlanarMatching.loopCount_reflect, ← PlanarMatching.reflect_comp,
      map_smul]
    exact congrArg _ (reflectLin_diagram _)
  have h1 : ∀ D : PlanarMatching n n, ∀ y,
      reflectLin δ n (End.of (diagram δ D) * y) =
        reflectLin δ n y * End.of (diagram δ D.reflect) := fun D y =>
    LinearMap.congr_fun
      (f := (reflectLin δ n).comp
        (LinearMap.mulLeft R (End.of (diagram δ D) : TemperleyLieb δ n)))
      (g := (LinearMap.mulRight R (End.of (diagram δ D.reflect) : TemperleyLieb δ n)).comp
        (reflectLin δ n))
      (linearMap_ext_diagram fun E => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, h,
          reflectLin_diagram]) y
  exact LinearMap.congr_fun
    (f := (reflectLin δ n).comp (LinearMap.mulRight R y))
    (g := (LinearMap.mulLeft R (reflectLin δ n y)).comp (reflectLin δ n))
    (linearMap_ext_diagram fun D => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, h1,
        reflectLin_diagram]) x

/-- A matching reflects to the identity exactly when it is the identity. -/
theorem reflect_eq_id_iff {D : PlanarMatching n n} :
    D.reflect = PlanarMatching.id n ↔ D = PlanarMatching.id n := by
  constructor <;> intro h
  · rw [← D.reflect_reflect, h, PlanarMatching.reflect_id]
  · rw [h, PlanarMatching.reflect_id]

/-- Reflection preserves the coefficient of the identity. -/
theorem idCoeff_reflectLin (x : TemperleyLieb δ n) : idCoeff (reflectLin δ n x) = idCoeff x := by
  classical
  refine LinearMap.congr_fun (f := idCoeff.comp (reflectLin δ n)) (g := idCoeff)
    (linearMap_ext_diagram fun D => ?_) x
  rw [LinearMap.comp_apply, reflectLin_diagram]
  show idCoeff (diagram δ D.reflect) = idCoeff (diagram δ D)
  simp only [idCoeff_diagram, reflect_eq_id_iff]

/-- Elements of the ideal of the generators have no identity component. -/
theorem idCoeff_eq_zero_of_mem_span {x : TemperleyLieb δ n}
    (hx : x ∈ TwoSidedIdeal.span (Set.range (e δ (n := n)))) : idCoeff x = 0 := by
  let K : TwoSidedIdeal (TemperleyLieb δ n) :=
    TwoSidedIdeal.mk' {x | idCoeff x = 0} (map_zero _)
      (fun {a b} ha hb => show idCoeff (a + b) = 0 by
        rw [map_add, ha.out, hb.out, add_zero])
      (fun {a} ha => show idCoeff (-a) = 0 by rw [map_neg, ha.out, neg_zero])
      (fun {a b} hb => show idCoeff (a * b) = 0 by rw [idCoeff_mul, hb.out, mul_zero])
      (fun {a b} ha => show idCoeff (a * b) = 0 by rw [idCoeff_mul, ha.out, zero_mul])
  have : x ∈ K := TwoSidedIdeal.span_le.2 ?_ hx
  · simpa [K] using this
  · rintro _ ⟨i, rfl⟩
    simpa [K] using idCoeff_e i

/-- Every diagram other than the identity lies in the ideal of the generators. -/
theorem diagram_mem_span {D : PlanarMatching n n} (hD : D ≠ PlanarMatching.id n) :
    End.of (diagram δ D) ∈ TwoSidedIdeal.span (Set.range (e δ (n := n))) := by
  classical
  have hmem : End.of (diagram δ D) ∈ TwoSidedIdeal.span (Set.range (e δ (n := n))) ∨
      End.of (diagram δ D) = 1 := by
    refine Submonoid.closure_induction
      (motive := fun x _ => x ∈ TwoSidedIdeal.span (Set.range (e δ (n := n))) ∨ x = 1)
      (fun x hx => Or.inl (TwoSidedIdeal.subset_span hx)) (Or.inr rfl) (fun x y _ _ hx hy => ?_)
      (diagram_mem_closure_range_e δ D)
    rcases hx with hx | rfl
    · exact Or.inl (TwoSidedIdeal.mul_mem_right _ _ _ hx)
    · rwa [one_mul]
  refine hmem.elim id fun h1 => ?_
  have h := congrArg idCoeff h1
  rw [idCoeff_one] at h
  change idCoeff (diagram δ D) = 1 at h
  rw [idCoeff_diagram, if_neg hD] at h
  have : Subsingleton R := subsingleton_of_zero_eq_one h
  have : Subsingleton (TemperleyLieb δ n) := Module.subsingleton R _
  rw [Subsingleton.elim (End.of (diagram δ D)) 0]
  exact TwoSidedIdeal.zero_mem _

namespace IsInternalClasp

variable {P : TemperleyLieb δ n}

/-- An internal clasp absorbs every element from the right. -/
theorem mul_eq (hP : IsInternalClasp P) (x : TemperleyLieb δ n) : P * x = idCoeff x • P := by
  classical
  refine LinearMap.congr_fun (f := LinearMap.mulLeft R P) (g := idCoeff.smulRight P)
    (linearMap_ext_diagram fun D => ?_) x
  show P * End.of (diagram δ D) = idCoeff (diagram δ D) • P
  rw [idCoeff_diagram]
  split_ifs with h
  · rw [h, one_smul]
    exact mul_one P
  · rw [hP.mul_diagram D h, zero_smul]

/-- The reflection of an internal clasp absorbs every element from the left. -/
theorem mul_reflectLin (hP : IsInternalClasp P) (x : TemperleyLieb δ n) :
    x * reflectLin δ n P = idCoeff x • reflectLin δ n P := by
  have h := congrArg (reflectLin δ n) (hP.mul_eq (reflectLin δ n x))
  rwa [reflectLin_mul, reflectLin_reflectLin, map_smul, idCoeff_reflectLin] at h

/-- An internal clasp is equal to every element of coefficient one that absorbs from the left. -/
theorem eq_of_mul (hP : IsInternalClasp P) {Q : TemperleyLieb δ n} (h1 : idCoeff Q = 1)
    (hQ : ∀ x, x * Q = idCoeff x • Q) : P = Q := by
  rw [← one_smul R P, ← h1, ← hP.mul_eq Q, hQ P, hP.idCoeff_eq_one, one_smul]

/-- An internal clasp is fixed by reflection. -/
theorem reflectLin_eq (hP : IsInternalClasp P) : reflectLin δ n P = P :=
  (hP.eq_of_mul (by rw [idCoeff_reflectLin, hP.idCoeff_eq_one]) hP.mul_reflectLin).symm

/-- An internal clasp absorbs every element from the left. -/
theorem mul_eq' (hP : IsInternalClasp P) (x : TemperleyLieb δ n) : x * P = idCoeff x • P := by
  simpa [hP.reflectLin_eq] using hP.mul_reflectLin x

/-- An internal clasp kills the other diagrams from both sides. -/
theorem diagram_mul (hP : IsInternalClasp P) {D : PlanarMatching n n}
    (hD : D ≠ PlanarMatching.id n) : End.of (diagram δ D) * P = 0 := by
  classical
  rw [hP.mul_eq']
  show idCoeff (diagram δ D) • P = 0
  rw [idCoeff_diagram, if_neg hD, zero_smul]

/-- Internal clasps are unique. -/
theorem unique (hP : IsInternalClasp P) {Q : TemperleyLieb δ n} (hQ : IsInternalClasp Q) : P = Q :=
  hP.eq_of_mul hQ.idCoeff_eq_one hQ.mul_eq'

/-- An internal clasp is idempotent. -/
theorem mul_self (hP : IsInternalClasp P) : P * P = P := by
  rw [hP.mul_eq, hP.idCoeff_eq_one, one_smul]

/-- An internal clasp is a Jones–Wenzl idempotent. -/
theorem isJonesWenzl (hP : IsInternalClasp P) : IsJonesWenzl P where
  isIdempotentElem := hP.mul_self
  e_mul i := by rw [hP.mul_eq', idCoeff_e, zero_smul]
  mul_e i := by rw [hP.mul_eq, idCoeff_e, zero_smul]
  one_sub_mem := by
    classical
    have key : ∀ x : TemperleyLieb δ n,
        x - idCoeff x • (1 : TemperleyLieb δ n) ∈ TwoSidedIdeal.span
            (Set.range (e δ (n := n))) := by
      intro x
      induction (basis δ n n).mem_span x using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨D, rfl⟩ := h
        rw [basis_apply]
        show End.of (diagram δ D) - idCoeff (diagram δ D) • (1 : TemperleyLieb δ n) ∈ _
        rw [idCoeff_diagram]
        split_ifs with hD
        · rw [hD, one_smul]
          exact (sub_self (1 : TemperleyLieb δ n)).symm ▸ TwoSidedIdeal.zero_mem _
        · rw [zero_smul, sub_zero]
          exact diagram_mem_span hD
      | zero =>
        rw [map_zero, zero_smul, sub_zero]
        exact TwoSidedIdeal.zero_mem _
      | add x y _ _ hx hy =>
        rw [map_add, add_smul, add_sub_add_comm]
        exact TwoSidedIdeal.add_mem _ hx hy
      | smul r x _ hx =>
        rw [map_smul, smul_assoc, ← smul_sub]
        have e : r • (x - idCoeff x • (1 : TemperleyLieb δ n)) =
            r • (1 : TemperleyLieb δ n) * (x - idCoeff x • (1 : TemperleyLieb δ n)) := by
          rw [smul_mul_assoc, one_mul]
        rw [e]
        exact TwoSidedIdeal.mul_mem_left _ _ _ hx
    have h := TwoSidedIdeal.neg_mem _ (key P)
    rwa [hP.idCoeff_eq_one, one_smul, neg_sub] at h

end IsInternalClasp

namespace IsJonesWenzl

variable {f : TemperleyLieb δ n}

/-- A Jones–Wenzl idempotent has identity coefficient one. -/
theorem idCoeff_eq_one (hf : IsJonesWenzl f) : idCoeff f = 1 := by
  have h := idCoeff_eq_zero_of_mem_span hf.one_sub_mem
  rw [map_sub, idCoeff_one, sub_eq_zero] at h
  exact h.symm

/-- A Jones–Wenzl idempotent is an internal clasp. -/
theorem isInternalClasp (hf : IsJonesWenzl f) : IsInternalClasp f where
  idCoeff_eq_one := hf.idCoeff_eq_one
  mul_diagram D hD := by
    obtain ⟨a, b, _, h⟩ := PlanarMatching.exists_adjacent_top_of_ne_id D hD
    exact diagram_comp_eq_zero (fun i => hf.mul_e i) D h

/-- There is at most one Jones–Wenzl idempotent. -/
theorem unique (hf : IsJonesWenzl f) {g : TemperleyLieb δ n} (hg : IsJonesWenzl g) : f = g :=
  hf.isInternalClasp.unique hg.isInternalClasp

end IsJonesWenzl

/-- Inside the range, the generator indexed by a natural number is the cap-cup generator. -/
theorem eNat_of_lt {k : ℕ} (h : k < n - 1) : eNat δ n k = e δ ⟨k, h⟩ :=
  dif_pos h

/-- The padded generators satisfy the Temperley–Lieb relations. -/
theorem isTLFamily_eNat : TemperleyLieb.IsTLFamily δ (n - 1) (eNat δ n) where
  sq i hi := by rw [eNat_of_lt hi, e_mul_self]
  up i hi := by rw [eNat_of_lt (by omega), eNat_of_lt hi, e_mul_e_mul_e (Or.inl rfl)]
  down i hi := by rw [eNat_of_lt hi, eNat_of_lt (by omega), e_mul_e_mul_e (Or.inr rfl)]
  comm i j h hj := by rw [eNat_of_lt (by omega), eNat_of_lt hj, e_comm (Or.inl h)]

/-- Wenzl's recursion gives the Jones–Wenzl idempotent where the inverted values are units. -/
theorem isJonesWenzl_jonesWenzl
    (hu : ∀ k : ℕ, 1 ≤ k → k < n → IsUnit ((Chebyshev.S R k).eval δ)) :
    IsJonesWenzl (jonesWenzl δ n) := by
  cases n with
  | zero =>
    exact
      { isIdempotentElem := one_mul 1
        one_sub_mem := by
          rw [show jonesWenzl δ 0 = 1 from rfl, sub_self]
          exact TwoSidedIdeal.zero_mem _
        e_mul := fun i => absurd i.isLt (by omega)
        mul_e := fun i => absurd i.isLt (by omega) }
  | succ n =>
    have hstep := TemperleyLieb.wenzlStep (δ := δ) (N := n) (e := eNat δ (n + 1))
      (Δ := fun k => (Chebyshev.S R k).eval δ) (f := wenzlSeq δ (n + 1)) isTLFamily_eNat
      (by simp) (by simp)
      (fun k => by
        rw [Nat.cast_add, Nat.cast_ofNat, Chebyshev.S_add_two, eval_sub, eval_mul, eval_X]
        norm_cast)
      rfl rfl (fun k _ => rfl) n le_rfl (fun k h1 h2 => hu k h1 (by omega))
    refine ⟨hstep.idem, ?_, fun i => ?_, fun i => ?_⟩
    · exact TemperleyLieb.one_sub_mem_of_recursion
        (fun i hi => by
          rw [eNat_of_lt hi]
          exact TwoSidedIdeal.subset_span ⟨_, rfl⟩)
        rfl (fun k => (Chebyshev.S R k).eval δ * Ring.inverse ((Chebyshev.S R (k + 1 : ℕ)).eval δ))
        (fun k _ => rfl) n le_rfl
    · have h := hstep.left i i.isLt
      rwa [eNat_of_lt i.isLt] at h
    · have h := hstep.right i i.isLt
      rwa [eNat_of_lt i.isLt] at h

end Canon.TL
