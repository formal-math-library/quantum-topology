/-
Maps of chains and the morphisms of the category `K_w` that they give.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Classes
import Canon.Lemmas.FurtherTheorems.TangleCobordism.StepMap
import Canon.Lemmas.FurtherTheorems.TangleMovieMap.Shifts

/-!
# The classes of maps of chains

A map of the chains of two marked diagrams has at most one class in each degree, the class of the
zero map is zero, and the identity of a complex has a class in the degree zero only.

## Main results

* `FurtherTheorems.TangleMovieMap.smul_eq_smul_of_smul_eq_smul`: proportional maps have proportional
  classes.
* `FurtherTheorems.TangleMovieMap.isClass_zero_iff`: the class of the zero map.
* `FurtherTheorems.TangleMovieMap.eq_zero_of_isClass_id`: the degree of the identity.
-/

open CategoryTheory MatrixFactorization FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleMovieMap

section Degree

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The identity is a homomorphism to a shift of a factorization only for the shift zero. -/
theorem eq_zero_of_shiftFactorization {M : GradedFactorization ι n w} (g : M.Gen) {s : ZMod 2 × ℤ}
    (u : M ⟶ Kw.shiftFactorization s M) (h : ∀ x, u.1 x = x) : s = 0 := by
  have h₁ : M.basis.repr (u.1 (M.basis g)) g = 1 := by
    rw [h, M.basis.repr_self, Finsupp.single_eq_same]
  have h₂ : HasDegree (M.basis.repr (u.1 (M.basis g)) g) (M.deg g + 0 - (M.deg g + s.2)) :=
    (u.2.1 g g).2
  refine Prod.ext (by_contra fun hs =>
    one_ne_zero (h₁.symm.trans ((u.2.1 g g).1 fun e => hs ?_))) ?_
  · exact add_left_cancel (show M.parity g + s.1 = M.parity g + 0 from e)
  · simpa using (hasDegree_iff _ _).1 h₂ 0 (by simp [h₁])

end Degree

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {M N : MarkedCode ε} {s : ZMod 2 × ℤ}

/-- Only in the degree zero the identity of the complex of a frame has a class. -/
theorem eq_zero_of_isClass_id {F : Frame ε}
    {φ : ShiftedHom (F.diagram.complex n) (F.diagram.complex n) s}
    (h : IsClass φ LinearMap.id) : s = 0 := by
  obtain ⟨γ, -⟩ := TangleCobordism.exists_isBase_tangle (n := n)
    (TangleCobordism.ends_ne_nil F.isPlaced.2.2.1)
  let x := F.diagram.indexEquiv n γ
  let g : ((TangleCobordism.crossedComplex F.diagram n).X x.1).Gen := (x.2, 0)
  have e := TangleCobordism.elementMap_ofElement F.diagram n x.1
  obtain ⟨ψ, -, h⟩ := h
  obtain ⟨u, -, h⟩ := h x.1
  exact eq_zero_of_shiftFactorization g u fun y =>
    (congrArg u.1 (e y)).symm.trans ((h _).trans (e y))

variable {φ φ' : ShiftedHom (M.complex n) (N.complex n) s} {f f' : M.Chain n →ₗ[ℚ] N.Chain n}

/-- Proportional maps have proportional classes. -/
theorem smul_eq_smul_of_smul_eq_smul (h : IsClass φ f) (h' : IsClass φ' f') {k l : ℤ}
    (e : k • f = l • f') : k • φ = l • φ' := by
  have h₀ : ∀ p h q, IsHomogeneous (M := M) (N := N) n p h q 0 :=
    fun _ _ _ _ _ _ _ _ _ _ hu => absurd hu (by simp)
  exact TangleCobordism.smul_eq_smul_of_isClass h h' ⟨0, 0, by simp [TangleCobordism.IsEndLinear],
    h₀ _ _ _, by simp, by simp [TangleCobordism.IsEndLinear], h₀ _ _ _, by simp [e]⟩

/-- The class of the zero map is zero. -/
theorem isClass_zero_iff : IsClass φ 0 ↔ φ = 0 := by
  have h : IsClass (M := M) (N := N) (s := s) (0 : ShiftedHom (M.complex n) (N.complex n) s) 0 := by
    have e : ∀ i, N.element n i 0 = 0 := fun i => by
      rw [MarkedCode.element, LinearEquiv.map_eq_zero_iff]
      exact Finsupp.ext fun _ => rfl
    exact ⟨0, ((HomotopyCategory.quotient _ _).map_zero _ _).symm, fun i =>
      ⟨0, ((toHmfAll _ _ _).map_zero _ _).symm, fun _ => (e i).symm⟩⟩
  refine ⟨fun h' => ?_, fun e => e ▸ h⟩
  exact (one_smul ℤ φ).symm.trans ((smul_eq_smul_of_smul_eq_smul h' h (k := 1) (l := 1) rfl).trans
    (one_smul ℤ 0))

/-- The rational multiples of the identity have classes. -/
theorem exists_isClass_smul_id (M : MarkedCode ε) (c : ℚ) (hs : s = 0) :
    ∃ φ : ShiftedHom (M.complex n) (M.complex n) s, IsClass φ (c • LinearMap.id) := by
  subst hs
  have h₀ : TangleCobordism.chainParity M M 0 = 0 := by
    rw [TangleCobordism.chainParity, add_assoc, CharTwo.add_self_eq_zero]
    rfl
  refine TangleCobordism.IsMorphism.exists_isClass (s := 0) ?_
  rw [h₀]
  refine ⟨fun i v => smul_comm c (MvPolynomial.X _ : MvPolynomial M.Mark ℚ) v,
    fun e i j v hv γ u hu => ?_, fun v => ?_, 0, by simp [TangleCobordism.IsEndLinear],
      fun _ _ _ _ _ _ _ hu => absurd hu (by simp), fun v => ?_⟩
  · simpa using hv γ u (Finsupp.support_smul hu)
  · simp [paritySign]
  · simp

end FurtherTheorems.TangleMovieMap
