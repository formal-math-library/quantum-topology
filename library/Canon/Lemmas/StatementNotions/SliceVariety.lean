/-
Symplectic subvarieties as restrictions of the cotangent bundle.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Functions
import Canon.Lemmas.InvariantTheory.Comodule.Reduction
import Canon.Lemmas.StatementNotions.CotangentNormalForm
import Canon.StatementNotions.SymplecticSubvariety

/-!
# Symplectic subvarieties of `T*G`

The functions on `T*G` whose Hamiltonian fields are tangent to `Y` give the bracket of their
restrictions, so one condition on brackets describes the restricted symplectic form.  The
restriction of `T*G` to `Y` is unique up to isomorphism.

## Main results

* `StatementNotions.map_bracket_of_tangent`: functions with tangent Hamiltonian fields.
* `StatementNotions.SymplecticSubvariety.isCotangentRestriction`,
  `StatementNotions.IsCotangentRestriction.exists_symplecticSubvariety`: symplectic subvarieties.
* `StatementNotions.isSliceBundle_iff`: the variety of a Kostant slice, with one condition.
* `StatementNotions.exists_prod_eq`: the sets `G × S` are closed, for affine subspaces `S`.
* `StatementNotions.IsCotangentRestriction.isomorphic`: uniqueness.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra FurtherTheory.GinzburgKazhdan

namespace StatementNotions

/-- A function with a tangent Hamiltonian field has the bracket of its restriction. -/
theorem map_bracket_of_tangent {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} {π : A →ₐ[ℂ] B}
    (hext : ∀ z, ∃ a, π a = z ∧ ∀ b, π (P.bracket a b) = Q.bracket z (π b)) {a : A}
    (ha : ∀ b, π b = 0 → π (P.bracket a b) = 0) (b : A) :
    π (P.bracket a b) = Q.bracket (π a) (π b) := by
  obtain ⟨c, hc, h⟩ := hext (π b)
  have h0 := ha (b - c) (by rw [map_sub, hc, sub_self])
  rw [map_sub, map_sub, sub_eq_zero] at h0
  rw [h0, P.bracket_swap, map_neg, h, ← Q.bracket_swap]

variable {G : ComplexAlgebraicGroup} {Y : Set (G.Point × Module.Dual ℂ G.LieAlg)}
  {Z Z' : HamiltonianAlgebra fun _ : Unit ↦ G}

/-- The Hamiltonian algebra `Z` is the restriction of `T*G` to `Y`: each function on `Y` has an
extension to `T*G` whose Hamiltonian field restricts to that of the function. -/
def IsCotangentRestriction (Y : Set (G.Point × Module.Dual ℂ G.LieAlg))
    (Z : HamiltonianAlgebra fun _ : Unit ↦ G) : Prop :=
  ∃ (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G)))
    (e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier) (π : T.carrier →ₐ[ℂ] Z.carrier),
    T.IsCotangentTrivialization e ∧
    (∀ x, π (e x) = 0 ↔ ∀ y ∈ Y, cotangentEval y.1 y.2 x = 0) ∧
    (∀ z, ∃ a, π a = z ∧ ∀ b, π (T.poisson.bracket a b) = Z.poisson.bracket z (π b)) ∧
    (∀ g a, π ((T.action (.inl ())).act g a) = (Z.action ()).act g (π a)) ∧
    ∀ ξ, π ((T.action (.inl ())).comoment ξ) = (Z.action ()).comoment ξ

/-- The restriction of `T*G` in terms of functions with tangent Hamiltonian fields. -/
theorem isCotangentRestriction_iff : IsCotangentRestriction Y Z ↔
    ∃ (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G)))
      (e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier) (π : T.carrier →ₐ[ℂ] Z.carrier),
      T.IsCotangentTrivialization e ∧ Function.Surjective π ∧
      (∀ x, π (e x) = 0 ↔ ∀ y ∈ Y, cotangentEval y.1 y.2 x = 0) ∧
      (∀ z, ∃ a, π a = z ∧ ∀ b, π b = 0 → π (T.poisson.bracket a b) = 0) ∧
      (∀ a, (∀ b, π b = 0 → π (T.poisson.bracket a b) = 0) →
        ∀ b, π (T.poisson.bracket a b) = Z.poisson.bracket (π a) (π b)) ∧
      (∀ g a, π ((T.action (.inl ())).act g a) = (Z.action ()).act g (π a)) ∧
      ∀ ξ, π ((T.action (.inl ())).comoment ξ) = (Z.action ()).comoment ξ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, e, π, hT, hker, hext, hact, hμ⟩
    refine ⟨T, e, π, hT, fun z ↦ (hext z).imp fun _ h ↦ h.1, hker, fun z ↦ ?_,
      fun _ ↦ map_bracket_of_tangent hext, hact, hμ⟩
    obtain ⟨a, ha, h⟩ := hext z
    exact ⟨a, ha, fun b hb ↦ by rw [h, hb, map_zero]⟩
  · rintro ⟨T, e, π, hT, -, hker, hext, hbr, hact, hμ⟩
    refine ⟨T, e, π, hT, hker, fun z ↦ ?_, hact, hμ⟩
    obtain ⟨a, rfl, ha⟩ := hext z
    exact ⟨a, rfl, hbr a ha⟩

/-- A symplectic subvariety is the restriction of `T*G` to its points. -/
theorem SymplecticSubvariety.isCotangentRestriction (X : SymplecticSubvariety G) :
    IsCotangentRestriction X.points X.functions :=
  ⟨X.cotangent, X.trivialization, X.restrict, X.isCotangentTrivialization, X.restrict_eq_zero_iff,
    X.exists_extension, X.restrict_act, X.restrict_comoment⟩

/-- The restriction of `T*G` to a closed set is a symplectic subvariety. -/
theorem IsCotangentRestriction.exists_symplecticSubvariety (h : IsCotangentRestriction Y Z)
    (hY : ∃ I : Set G.CotangentFunctions, Y = {y | ∀ x ∈ I, cotangentEval y.1 y.2 x = 0}) :
    ∃ X : SymplecticSubvariety G, X.points = Y ∧ X.functions = Z := by
  obtain ⟨T, e, π, hT, hker, hext, hact, hμ⟩ := h
  exact ⟨⟨Y, hY, Z, T, e, hT, π, hker, hext, hact, hμ⟩, rfl, rfl⟩

/-- The variety of a Kostant slice is the restriction of `T*G`. -/
theorem isSliceBundle_iff {S : Set (Module.Dual ℂ G.LieAlg)} :
    IsSliceBundle S Z ↔ IsKostantSlice S ∧ IsCotangentRestriction (Set.univ ×ˢ S) Z := by
  rw [isCotangentRestriction_iff]
  simp only [Set.mem_prod, Set.mem_univ, true_and, Prod.forall]
  exact Iff.rfl

/-- The set `G × S` is closed for an affine subspace `S`. -/
theorem exists_prod_eq (S : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg)) :
    ∃ I : Set G.CotangentFunctions, Set.univ ×ˢ (S : Set (Module.Dual ℂ G.LieAlg)) =
      {y | ∀ x ∈ I, cotangentEval y.1 y.2 x = 0} := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  refine ⟨{x | ∀ g, ∀ ν ∈ S, cotangentEval g ν x = 0}, Set.Subset.antisymm
    (fun y hy x hx ↦ hx _ _ hy.2) fun ⟨g, ν⟩ h ↦ ⟨trivial, ?_⟩⟩
  by_contra hν
  rcases (S : Set (Module.Dual ℂ G.LieAlg)).eq_empty_or_nonempty with hS | ⟨σ, hσ⟩
  · exact one_ne_zero ((map_one _).symm.trans
      (h 1 fun _ ν' hν' ↦ absurd hν' (Set.eq_empty_iff_forall_notMem.1 hS ν')))
  · obtain ⟨L, hL, hLS⟩ := Submodule.exists_le_ker_of_notMem (p := S.direction) (v := ν - σ)
      fun h ↦ hν (by simpa using AffineSubspace.vadd_mem_of_mem_direction h hσ)
    obtain ⟨η, rfl⟩ := (Module.evalEquiv ℂ G.LieAlg).surjective L
    have h1 := h (fibreFunction η - algebraMap ℂ _ (σ η)) fun q ν' hν' ↦ by
      have h2 : (ν' - σ) η = 0 := hLS (AffineSubspace.vsub_mem_direction hν' hσ)
      rwa [map_sub, cotangentEval_fibreFunction, AlgHom.commutes]
    rw [map_sub, cotangentEval_fibreFunction, AlgHom.commutes] at h1
    exact hL h1

/-- **The restriction of `T*G` is unique up to isomorphism.** -/
theorem IsCotangentRestriction.isomorphic (h : IsCotangentRestriction Y Z)
    (h' : IsCotangentRestriction Y Z') : Z.Isomorphic Z' := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  obtain ⟨T, e, π, hT, hker, hext, hact, hμ⟩ := h
  obtain ⟨T', e', π', hT', hker', hext', hact', hμ'⟩ := h'
  obtain ⟨hbr, hl, -, hlc, -⟩ := isomorphic_of_isCotangentTrivialization hT hT'
  let f : T.carrier ≃ₐ[ℂ] T'.carrier := e.symm.trans e'
  have hf : ∀ a b, f (T.poisson.bracket a b) = T'.poisson.bracket (f a) (f b) := hbr
  have hπ : Function.Surjective π := fun z ↦ (hext z).imp fun _ h ↦ h.1
  have hπ' : Function.Surjective π' := fun z ↦ (hext' z).imp fun _ h ↦ h.1
  have hk : ∀ a, π a = 0 ↔ π' (f a) = 0 := fun a ↦ by
    rw [← e.apply_symm_apply a, hker]
    exact (hker' _).symm.trans (by rw [← e.apply_symm_apply a]; simp [f])
  have hle : RingHom.ker π = RingHom.ker (π'.comp f.toAlgHom) := Ideal.ext hk
  let φ : Z.carrier ≃ₐ[ℂ] Z'.carrier :=
    ((Ideal.quotientKerAlgEquivOfSurjective hπ).symm.trans (Ideal.quotientEquivAlgOfEq ℂ hle)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := π'.comp f.toAlgHom) (hπ'.comp f.surjective))
  have hφ : ∀ a, φ (π a) = π' (f a) := fun a ↦ by
    have : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π a) = Ideal.Quotient.mk _ a :=
      (AlgEquiv.symm_apply_eq _).2 rfl
    simp only [φ, AlgEquiv.trans_apply, this]
    rfl
  refine isomorphic_iff.2 ⟨φ, fun z w ↦ ?_, fun _ g z ↦ ?_, fun _ ξ ↦ ?_⟩
  · obtain ⟨a, rfl, ha⟩ := hext z
    obtain ⟨b, rfl⟩ := hπ w
    have ht : ∀ c, π' c = 0 → π' (T'.poisson.bracket (f a) c) = 0 := fun c hc ↦ by
      obtain ⟨d, rfl⟩ := f.surjective c
      rw [← hf, ← hφ, ha, (hk d).2 hc, map_zero, map_zero]
    rw [← ha, hφ, hφ, hφ, hf, map_bracket_of_tangent hext' ht]
  · obtain ⟨a, rfl⟩ := hπ z
    exact (congrArg φ (hact g a).symm).trans ((hφ _).trans ((congrArg π' (hl g a)).trans
      ((hact' g _).trans (congrArg _ (hφ a).symm))))
  · exact (congrArg φ (hμ ξ).symm).trans ((hφ _).trans ((congrArg π' (hlc ξ)).trans (hμ' ξ)))

end StatementNotions
