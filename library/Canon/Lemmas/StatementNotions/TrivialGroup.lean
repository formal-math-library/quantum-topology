/-
The construction of Ginzburg and Kazhdan for the trivial group.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Construction
import Canon.Lemmas.Hamiltonian.Point
import Canon.Lemmas.StatementNotions.SliceVariety
import Canon.StatementNotions.CotangentExchange
import Canon.StatementNotions.RegularSlice

/-!
# The construction of Ginzburg and Kazhdan for the trivial group

A connected complex algebraic group whose Lie algebra is zero is the trivial group.  Its Hamiltonian
algebras with the carrier `ℂ` are all isomorphic, and they have the properties of the algebras of
Ginzburg and Kazhdan.

## Main results

* `StatementNotions.eq_algebraMap_counit`: the functions on such a group are constant.
* `StatementNotions.isRegularSlice_top`, `StatementNotions.isChevalleyInvolution_id`: a slice of the
  regular orbits and a Chevalley involution.
* `StatementNotions.exists_ginzburgKazhdan_of_subsingleton`: **the construction for the trivial
  group.**

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open CategoryTheory TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianWitness
open GarsideBaxter.MooreTachikawa FurtherTheory.GinzburgKazhdan BordismB
open HamiltonianAlgebra (isomorphic_iff)

namespace StatementNotions

variable {G : ComplexAlgebraicGroup} [ConnectedSpace (PrimeSpectrum G.functions)]
  [Subsingleton G.LieAlg]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The functions on a connected group without tangent vectors are constant.** -/
theorem eq_algebraMap_counit (f : G.functions) :
    f = algebraMap ℂ G.functions (Coalgebra.counit f) := by
  refine sub_eq_zero.1 (eq_zero_of_forall_distribution_eq_zero (k := ℂ) fun u ↦ ?_)
  have h : distribution ℂ G.functions =
      (Algebra.ofId ℂ _).comp (UniversalEnvelopingAlgebra.lift ℂ (0 : G.LieAlg →ₗ⁅ℂ⁆ ℂ)) :=
    UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun ξ ↦ by
      rw [Subsingleton.elim ξ 0, map_zero, map_zero])
  rw [h, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  simp [LinearMap.convOne_def]

/-- So they have one map to each algebra at most. -/
theorem algHom_functions_eq {A : Type} [Semiring A] [Algebra ℂ A] (φ ψ : G.functions →ₐ[ℂ] A) :
    φ = ψ :=
  AlgHom.ext fun f ↦ by rw [eq_algebraMap_counit f, AlgHom.commutes, AlgHom.commutes]

/-- The functions on the cotangent bundle of such a group are constant. -/
def cotangentConstants : G.CotangentFunctions ≃ₐ[ℂ] ℂ :=
  AlgEquiv.ofAlgHom (cotangentEval (Bialgebra.counitAlgHom ℂ G.functions) 0) (Algebra.ofId ℂ _)
    (Subsingleton.elim _ _)
    (Algebra.TensorProduct.ext (algHom_functions_eq _ _)
      (SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ by
        rw [Subsingleton.elim ξ 0, map_zero, map_zero])))

omit [ConnectedSpace (PrimeSpectrum G.functions)] [Subsingleton G.LieAlg] in
/-- Brackets of constants vanish. -/
theorem bracket_eq_zero_of_algEquiv {A : Type} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A)
    (e : ℂ ≃ₐ[ℂ] A) (a b : A) : P.bracket a b = 0 := by
  obtain ⟨c, rfl⟩ := e.surjective a
  rw [← mul_one c, ← smul_eq_mul, map_smul, map_one, map_smul, LinearMap.smul_apply,
    (HamiltonianAction.bracket_one P b).1, smul_zero]

omit [ConnectedSpace (PrimeSpectrum G.functions)] [Subsingleton G.LieAlg] in
/-- Points fix constants. -/
theorem algHom_eq_of_algEquiv {A : Type} [CommRing A] [Algebra ℂ A] (e : ℂ ≃ₐ[ℂ] A)
    (φ : A →ₐ[ℂ] A) (a : A) : φ a = a := by
  obtain ⟨c, rfl⟩ := e.surjective a
  exact DFunLike.congr_fun (Subsingleton.elim (φ.comp e.toAlgHom) e.toAlgHom) c

omit [ConnectedSpace (PrimeSpectrum G.functions)] in
/-- Hamiltonian algebras of constants are isomorphic. -/
theorem isomorphic_of_algEquiv {α : Type} {X Y : HamiltonianAlgebra fun _ : α ↦ G}
    (e : ℂ ≃ₐ[ℂ] X.carrier) (e' : ℂ ≃ₐ[ℂ] Y.carrier) : X.Isomorphic Y :=
  isomorphic_iff.2 ⟨e.symm.trans e', fun a b ↦ by
    rw [bracket_eq_zero_of_algEquiv _ e, bracket_eq_zero_of_algEquiv _ e', map_zero],
    fun i g a ↦ by rw [algHom_eq_of_algEquiv e, algHom_eq_of_algEquiv e'],
    fun i ξ ↦ by rw [Subsingleton.elim ξ 0, map_zero, map_zero, map_zero]⟩

/-- A Hamiltonian algebra of constants is that of the cotangent bundle. -/
theorem isCotangentTrivialization_of_subsingleton
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    (e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier) : T.IsCotangentTrivialization e := by
  have hb := bracket_eq_zero_of_algEquiv T.poisson (cotangentConstants.symm.trans e)
  have ha := algHom_eq_of_algEquiv (cotangentConstants.symm.trans e)
  have h0 : fibreFunction (0 : G.LieAlg) = 0 := by simp [fibreFunction]
  refine ⟨fun f f' ↦ hb _ _, fun η f ↦ ?_, fun η η' ↦ ?_, fun g f ↦ ?_, fun g η ↦ ha _ _,
    fun g f ↦ ?_, fun g η ↦ ?_, fun g ξ ↦ ?_, fun η ↦ ?_⟩
  · rw [hb, Subsingleton.elim η 0]
    simp [baseFunction]
  · rw [hb, Subsingleton.elim ⁅η, η'⁆ 0, h0, map_zero, neg_zero]
  · rw [ha, algHom_functions_eq (leftShift (pointInv g)) (AlgHom.id ℂ G.functions)]
    rfl
  · rw [ha, algHom_functions_eq (rightShift g) (AlgHom.id ℂ G.functions)]
    rfl
  · rw [ha, Subsingleton.elim (PointDerivation.adjoint g η) η]
  · rw [Subsingleton.elim (PointDerivation.adjoint (pointInv g) ξ) 0, Subsingleton.elim ξ 0]
    exact (congrArg (fun a ↦ restrictFibre g (e.symm a))
      (map_zero (T.action (.inl ())).comoment)).trans (by simp)
  · rw [Subsingleton.elim η 0, h0]
    exact (map_zero (T.action (.inr ())).comoment).trans (by simp)

/-- The functions on the cotangent bundle have one value. -/
theorem cotangentEval_eq (g : G.Point) (ν : Module.Dual ℂ G.LieAlg) (x : G.CotangentFunctions) :
    cotangentEval g ν x = cotangentConstants x := by
  obtain ⟨c, rfl⟩ := cotangentConstants.symm.surjective x
  exact DFunLike.congr_fun (Subsingleton.elim
    ((cotangentEval g ν).comp cotangentConstants.symm.toAlgHom)
    (cotangentConstants.toAlgHom.comp cotangentConstants.symm.toAlgHom)) c

/-- The point is the variety `G × S` for each slice `S`. -/
theorem exists_symplecticSubvariety_point {S : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg)}
    (hS : IsRegularSlice S) :
    ∃ X : SymplecticSubvariety G, X.points = Set.univ ×ˢ (S : Set (Module.Dual ℂ G.LieAlg)) ∧
      X.functions = point' G Unit := by
  obtain ⟨σ, hσ, -⟩ := hS 0 fun ν ↦ by rw [Subsingleton.elim ν 0]
  exact IsCotangentRestriction.exists_symplecticSubvariety ⟨(point' G (Unit ⊕ Unit)).split,
    cotangentConstants, AlgHom.id ℂ ℂ, isCotangentTrivialization_of_subsingleton _,
    fun x ↦ ⟨fun hx y _ ↦ (cotangentEval_eq y.1 y.2 x).trans hx, fun hx ↦
      (cotangentEval_eq unitPoint σ x).symm.trans (hx (_, σ) ⟨trivial, (hσ.ge rfl).1⟩)⟩,
    fun z ↦ ⟨z, rfl, fun b ↦ rfl⟩, fun g a ↦ rfl, fun ξ ↦ rfl⟩ (exists_prod_eq S)

omit [ConnectedSpace (PrimeSpectrum G.functions)] [Subsingleton G.LieAlg] in
/-- Hamiltonian algebras with the same data for equal families of groups agree. -/
theorem underlying_cast {ι : Type} {K K' : ι → ComplexAlgebraicGroup} (h : K = K')
    (X : HamiltonianAlgebra K) (Y : HamiltonianAlgebra K') (hc : X.carrier = Y.carrier)
    (hr : HEq X.commRing Y.commRing) (hA : HEq X.algebra Y.algebra)
    (hP : HEq X.poisson Y.poisson) (ha : HEq X.action Y.action) :
    (h ▸ X : HamiltonianAlgebra K').underlying = Y.underlying := by
  subst h
  cases X
  cases Y
  dsimp only at hc hr hA hP ha
  subst hc
  cases hr
  cases hA
  cases hP
  cases ha
  rfl

omit [ConnectedSpace (PrimeSpectrum G.functions)] [Subsingleton G.LieAlg] in
/-- Splitting the factors is a transport along an equality of families. -/
theorem underlying_cast_split {α β : Type} (X : HamiltonianAlgebra fun _ : α ⊕ β ↦ G)
    (h : (fun _ : α ⊕ β ↦ G) = Sum.elim (fun _ : α ↦ G) (fun _ : β ↦ G)) :
    (h ▸ X : HamiltonianAlgebra (Sum.elim (fun _ : α ↦ G) (fun _ : β ↦ G))).underlying =
      X.split.underlying :=
  underlying_cast h X X.split rfl HEq.rfl HEq.rfl HEq.rfl
    (Function.hfunext rfl fun i i' hi ↦ by
      cases hi
      cases i <;> exact HEq.rfl)

omit [ConnectedSpace (PrimeSpectrum G.functions)] [Subsingleton G.LieAlg] in
/-- Composites of split algebras are composites of the transported ones. -/
theorem isComposite_cast {α β γ : Type} {X : HamiltonianAlgebra fun _ : α ⊕ β ↦ G}
    {Y : HamiltonianAlgebra fun _ : β ⊕ γ ↦ G} {Z : HamiltonianAlgebra fun _ : α ⊕ γ ↦ G}
    (hX : (fun _ : α ⊕ β ↦ G) = Sum.elim (fun _ : α ↦ G) (fun _ : β ↦ G))
    (hY : (fun _ : β ⊕ γ ↦ G) = Sum.elim (fun _ : β ↦ G) (fun _ : γ ↦ G))
    (hZ : (fun _ : α ⊕ γ ↦ G) = Sum.elim (fun _ : α ↦ G) (fun _ : γ ↦ G))
    (h : HamiltonianAlgebra.IsComposite X.split Y.split Z.split) :
    HamiltonianAlgebra.IsComposite
      (hX ▸ X : HamiltonianAlgebra (Sum.elim (fun _ : α ↦ G) (fun _ : β ↦ G))).underlying
      (hY ▸ Y : HamiltonianAlgebra (Sum.elim (fun _ : β ↦ G) (fun _ : γ ↦ G))).underlying
      (hZ ▸ Z : HamiltonianAlgebra (Sum.elim (fun _ : α ↦ G) (fun _ : γ ↦ G))).underlying := by
  rw [underlying_cast_split X hX, underlying_cast_split Y hY, underlying_cast_split Z hZ]
  exact h

omit [ConnectedSpace (PrimeSpectrum G.functions)] [Subsingleton G.LieAlg] in
/-- The point glues with itself to the point. -/
theorem isGluingAlong_point {α β γ : Type} (i : α) (j : β)
    (u : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ) :
    HamiltonianAlgebra.IsGluingAlong (point' G α) (point' G β) (point' G γ) i j u := by
  refine ⟨fun _ ↦ G, G, fun _ ↦ G, funext fun x ↦ by cases x <;> rfl,
    funext fun x ↦ by cases x <;> rfl, funext fun x ↦ by cases x <;> rfl,
    fun h ↦ h.elim, fun _ ↦ ?_⟩
  exact isComposite_cast _ _ _ (isComposite_point G)

/-- The point is a normal variety, symplectic everywhere. -/
theorem isGenericallySymplecticNormalVariety_point :
    (PoissonPlane.zeroBracket ℂ ℂ).IsGenericallySymplecticNormalVariety := by
  refine ⟨inferInstance, inferInstance, fun m _ ↦ inferInstance, fun m _ ↦
    isIntegrallyClosed_of_isLocalization (R := ℂ) _ m.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors m), Set.univ,
    isOpen_univ, dense_univ, fun m hm _ ↦ ⟨inferInstance, fun a ha _ ↦ ?_⟩⟩
  obtain rfl : a = 0 := by
    simpa [(Ideal.eq_bot_or_top m).resolve_right hm.ne_top] using ha
  exact Ideal.zero_mem _

omit [ConnectedSpace (PrimeSpectrum G.functions)] in
/-- The whole of the dual Lie algebra is a slice of the regular coadjoint orbits. -/
theorem isRegularSlice_top : IsRegularSlice (⊤ : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg)) :=
  fun ν _ ↦ ⟨ν ∘ₗ PointDerivation.adjoint (Bialgebra.counitAlgHom ℂ G.functions),
    Set.Subsingleton.eq_singleton_of_mem (fun _ _ _ _ ↦ Subsingleton.elim _ _)
      ⟨trivial, Set.mem_range_self _⟩, by
        rw [AffineSubspace.direction_top]
        exact codisjoint_top_left⟩

omit [ConnectedSpace (PrimeSpectrum G.functions)] in
/-- The identity is a Chevalley involution. -/
theorem isChevalleyInvolution_id : IsChevalleyInvolution (BialgHom.id ℂ G.functions) :=
  ⟨fun _ ↦ rfl, ⊤, inferInstance, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- The counit is an invariant integral. -/
theorem isNormalizedIntegral_counit :
    RightComodule.IsNormalizedIntegral (Coalgebra.counit (R := ℂ) (A := G.functions)) :=
  ⟨Bialgebra.counit_one, fun h ↦ by
    rw [← Algebra.algebraMap_eq_smul_one, ← eq_algebraMap_counit]
    simp⟩

/-- **The construction of Ginzburg and Kazhdan for the trivial group**: the point in all degrees. -/
theorem exists_ginzburgKazhdan_of_subsingleton
    (S : AffineSubspace ℂ (Module.Dual ℂ (PointDerivation ℂ G.functions)))
    (θ : G.functions →ₐc[ℂ] G.functions) (hS : IsRegularSlice S) :
    ∃ (A : ∀ n : ℕ, HamiltonianAlgebra fun _ : Fin n ↦ G)
      (σ : ∀ n : ℕ, Equiv.Perm (Fin n) →* ((A n).carrier ≃ₐ[ℂ] (A n).carrier)),
      (∀ n, 1 ≤ n → IsSymmetry (A n) (σ n)) ∧
      (∃ X : SymplecticSubvariety G, X.points = Set.univ ×ˢ (S : Set _) ∧
        ∃ u, X.functions.IsIsomorphicAlong (A 1) u) ∧
      IsCotangentThrough θ (A 2) (σ 2) ∧
      (∀ m n, 1 ≤ m → 1 ≤ n → 3 ≤ m + n → ∀ (i : Fin m) (j : Fin n),
        ∃ u, HamiltonianAlgebra.IsGluingAlong (A m) (actThrough θ (A n) j)
          (A (m + n - 2)) i j u) ∧
      ((∀ n, 1 ≤ n → Algebra.FiniteType ℂ (A n).carrier) →
        (∀ n, 1 ≤ n → (A n).poisson.IsGenericallySymplecticNormalVariety ∧
          ringKrullDim (A n).carrier +
              ((n * LieAlgebra.rank ℂ (PointDerivation ℂ G.functions) : ℕ) : ℕ∞) =
            ((n * Module.finrank ℂ (PointDerivation ℂ G.functions) +
              2 * LieAlgebra.rank ℂ (PointDerivation ℂ G.functions) : ℕ) : ℕ∞)) ∧
        ∃ Z : ∀ {M N : BordismB.ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
            fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G,
          HamiltonianAlgebra.IsFieldTheory Z False ∧
          (∀ {M N : BordismB.ClosedOrientedManifold 1} (W : M ⟶ N),
            Algebra.FiniteType ℂ (Z W).carrier) ∧
          (∃ X u, HamiltonianAlgebra.IsCapValue Z X ∧ X.IsIsomorphicAlong (A 1) u) ∧
          (∃ u, (actThrough θ (A 2) 1).IsIsomorphicAlong (Z (𝟙 BordismB.circle)) u) ∧
          HamiltonianAlgebra.IsPantsValue Z (A 3)) := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  have hμ := isNormalizedIntegral_counit (G := G)
  have hglue : ∀ m n, 1 ≤ m → 1 ≤ n → 3 ≤ m + n → ∀ (i : Fin m) (j : Fin n)
      (Y : HamiltonianAlgebra fun _ : Fin n ↦ G) (_ : ℂ ≃ₐ[ℂ] Y.carrier),
      ∃ u, HamiltonianAlgebra.IsGluingAlong (point' G (Fin m)) Y
        (point' G (Fin (m + n - 2))) i j u := fun m n hm hn hmn i j Y e ↦ by
    have u : {x // x ≠ i} ⊕ {y // y ≠ j} ≃ Fin (m + n - 2) := Fintype.equivFinOfCardEq (by
      simp only [ne_eq, Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_subtype_eq]
      omega)
    exact ⟨u, (isGluingAlong_congr hμ (isomorphic_of_algEquiv (X := point' G (Fin n))
      (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ) e)).1 (isGluingAlong_point i j u)⟩
  let u : Unit ⊕ Unit ≃ Fin 2 := (finOneEquiv.symm.sumCongr finOneEquiv.symm).trans finSumFinEquiv
  obtain ⟨Z, hZ, hfin, hcap, hcyl, -, hpants⟩ := exists_isFieldTheory_of_gluing hμ
    (GroupInvolution.refl (G := G)) (fun n ↦ point' G (Fin n)) (fun n _ σ ↦ isomorphic_point G σ)
    (fun m n hm hn hmn i j ↦ (exists_isGluingAlong_twist_iff hμ).1
      (hglue m n hm hn hmn i j _ (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ)))
    (u := u) ⟨_, isCotangentTrivialization_of_subsingleton cotangentConstants⟩
  obtain ⟨e, -⟩ := isomorphic_iff.1 hcyl
  obtain ⟨X, hXS, hX⟩ := exists_symplecticSubvariety_point hS
  refine ⟨fun n ↦ point' G (Fin n), fun _ ↦ 1,
    fun n _ ↦ ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
    ⟨X, hXS, finOneEquiv.symm, hX ▸ isomorphic_point G _⟩,
    ⟨fun f ↦ AlgHom.congr_fun (algHom_functions_eq ((θ : G.functions →ₐ[ℂ] G.functions).comp
        (θ : G.functions →ₐ[ℂ] G.functions)) (AlgHom.id ℂ _)) f,
      1, u, cotangentConstants, isCotangentTrivialization_of_subsingleton _, fun g ν x ↦ ?_⟩,
    fun m n hm hn hmn i j ↦ hglue m n hm hn hmn i j _ (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ),
    fun _ ↦ ⟨fun n _ ↦ ⟨isGenericallySymplecticNormalVariety_point, ?_⟩, Z, hZ,
      hfin fun n _ ↦ inferInstanceAs (Algebra.FiniteType ℂ ℂ),
      ⟨_, finOneEquiv.symm, hcap, isomorphic_refl _⟩, ⟨u.symm.trans cylinderEnds,
        isomorphic_of_algEquiv (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ) e⟩, hpants⟩⟩
  · rw [cotangentEval_eq, cotangentEval_eq]
    exact congrArg cotangentConstants (cotangentConstants.symm_apply_apply x)
  · have hr : LieAlgebra.rank ℂ G.LieAlg = 0 := Nat.le_zero.1
      ((LieAlgebra.rank_le_finrank ℂ G.LieAlg).trans_eq Module.finrank_zero_of_subsingleton)
    have hd : ringKrullDim (point' G (Fin n)).carrier = 0 := ringKrullDim_eq_zero_of_field ℂ
    rw [hr, Module.finrank_zero_of_subsingleton, hd]
    simp

end StatementNotions
