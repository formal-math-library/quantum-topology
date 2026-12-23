/-
Change of coefficients of a quantum trace family along a homomorphism of commutative rings.
-/
import Canon.Lemmas.QuantumTrace.BaseChange.ChekhovFock
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.Lemmas.Skein.GluingFinite
import Canon.Lemmas.Skein.TangleAlgebra

/-!
# The change of coefficients of a quantum trace

Let `f : R → R'` be a homomorphism of commutative rings which sends the unit `w` to the unit
`w'`.  A quantum trace family over `R` at `w`, in the sense of `Skein.IsQuantumTrace`, induces a
quantum trace family over `R'` at `w'`: the value on the class of a stated tangle `K` is the
image, under the change of coefficients of the balanced Chekhov–Fock algebra, of the value of
the given family on the class of `K`.  Since a quantum trace family is unique, the quantum trace
at `w'` is computed from the quantum trace at `w` by applying `f` to the coefficients.

## Main statements

* `Skein.CoarseStatedSkein.exists_algHom_mk_eq`: an algebra map on the opposite of the skein
  algebra of stated tangles over `R` descends, along a semilinear ring homomorphism of the
  targets, to an algebra map on the opposite of the skein algebra over `R'`.
* `Skein.IsQuantumTrace.exists_isQuantumTrace_baseChange`: the induced quantum trace family.
* `Skein.IsQuantumTrace.apply_mk_eq_balancedBaseChange`: every quantum trace family at `w'`
  is computed from every quantum trace family at `w`.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite

universe u v t

noncomputable section

namespace Skein

section Descent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {R R' : Type*} [CommRing R] [CommRing R'] {A : Rˣ} {A' : R'ˣ}

/-- **Descent of an algebra map of the skein algebra of stated tangles along a change of
coefficients.**  Let `f : R → R'` be a ring homomorphism with `f A = A'`, let `β : B → B'` be a
ring homomorphism from an `R`-algebra to an `R'`-algebra which is semilinear over `f`, and let
`φ` be an algebra map from the opposite of the skein algebra of stated tangles over `R` at `A`
to `B`.  Then there is an algebra map from the opposite of the skein algebra over `R'` at `A'`
to `B'` whose value on the class of every stated tangle `K` is `β (φ [K])`. -/
theorem CoarseStatedSkein.exists_algHom_mk_eq (f : R →+* R') (hA : f (A : R) = (A' : R'))
    {B : Type*} [Ring B] [Algebra R B] {B' : Type*} [Ring B'] [Algebra R' B'] (β : B →+* B')
    (hβ : ∀ (r : R) (x : B), β (r • x) = f r • β x)
    (φ : (CoarseStatedSkein o R A)ᵐᵒᵖ →ₐ[R] B) :
    ∃ φ' : (CoarseStatedSkein o R' A')ᵐᵒᵖ →ₐ[R'] B',
      ∀ K : StatedSurfaceTangle I S,
        φ' (op (CoarseStatedSkein.mk o R' A' K)) = β (φ (op (CoarseStatedSkein.mk o R A K))) := by
  classical
  have hAinv : f ((A⁻¹ : Rˣ) : R) = ((A'⁻¹ : R'ˣ) : R') := by
    have h := QuantumTorus.map_units_zpow f hA (-1)
    rwa [zpow_neg_one, zpow_neg_one] at h
  -- the class of a basis vector over `R`
  let cls : StatedTangle.Class I (I.boundary S) ℤˣ → CoarseStatedSkein o R A := fun c =>
    Submodule.Quotient.mk (Finsupp.single c 1)
  let v : StatedTangle.Class I (I.boundary S) ℤˣ → B' := fun c => β (φ (op (cls c)))
  let L : (StatedTangle.Class I (I.boundary S) ℤˣ →₀ R') →ₗ[R'] B' :=
    Finsupp.linearCombination R' v
  -- the basis vector over `R'` of the class of a stated tangle
  let mkc : StatedTangle I (I.boundary S) ℤˣ → StatedTangle.Class I (I.boundary S) ℤˣ :=
    fun T => Quot.mk _ T
  let sg : StatedTangle.Class I (I.boundary S) ℤˣ →
      (StatedTangle.Class I (I.boundary S) ℤˣ →₀ R') := fun c => Finsupp.single c 1
  have hsg : ∀ c, L (sg c) = v c := fun c => by
    change Finsupp.linearCombination R' v (Finsupp.single c 1) = v c
    rw [Finsupp.linearCombination_single, one_smul]
  have hL : TangleSkein.relSubmodule o (I.boundary S) ℤˣ R' A' ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨Tp, TA, TB, h, rfl⟩ | ⟨T, T', h, rfl⟩)
    · have hrel : cls (mkc Tp) - (A : R) • cls (mkc TA) - ((A⁻¹ : Rˣ) : R) • cls (mkc TB) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2
          (Submodule.subset_span (Or.inl ⟨Tp, TA, TB, h, rfl⟩))
      have h1 := congrArg (fun x => β (φ (op x))) hrel
      simp only [op_sub, op_smul, map_sub, map_smul, hβ, op_zero, map_zero, hA, hAinv] at h1
      have e : L (sg (mkc Tp) - (A' : R') • sg (mkc TA) - ((A'⁻¹ : R'ˣ) : R') • sg (mkc TB)) =
          v (mkc Tp) - (A' : R') • v (mkc TA) - ((A'⁻¹ : R'ˣ) : R') • v (mkc TB) := by
        rw [map_sub, map_sub, LinearMap.map_smul, LinearMap.map_smul, hsg, hsg, hsg]
      exact LinearMap.mem_ker.2 (e.trans h1)
    · have hrel : cls (mkc T') +
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • cls (mkc T) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2
          (Submodule.subset_span (Or.inr ⟨T, T', h, rfl⟩))
      have h1 := congrArg (fun x => β (φ (op x))) hrel
      simp only [op_add, op_smul, map_add, map_smul, hβ, op_zero, map_zero, map_mul, hA,
        hAinv] at h1
      have e : L (sg (mkc T') +
          ((A' : R') * (A' : R') + ((A'⁻¹ : R'ˣ) : R') * ((A'⁻¹ : R'ˣ) : R')) • sg (mkc T)) =
          v (mkc T') +
            ((A' : R') * (A' : R') + ((A'⁻¹ : R'ˣ) : R') * ((A'⁻¹ : R'ˣ) : R')) • v (mkc T) := by
        rw [map_add, LinearMap.map_smul, hsg, hsg]
      exact LinearMap.mem_ker.2 (e.trans h1)
  let L' : CoarseStatedSkein o R' A' →ₗ[R'] B' :=
    (TangleSkein.relSubmodule o (I.boundary S) ℤˣ R' A').liftQ L hL
  have hL' : ∀ K : StatedSurfaceTangle I S,
      L' (CoarseStatedSkein.mk o R' A' K) = β (φ (op (CoarseStatedSkein.mk o R A K))) :=
    fun K => hsg (mkc K)
  have hmul : ∀ a b : CoarseStatedSkein o R' A', L' (b * a) = L' a * L' b := by
    intro a b
    refine TangleSkein.induction_on o (I.boundary S) ℤˣ R' A'
      (p := fun a => L' (b * a) = L' a * L' b) a ?_ ?_ ?_ ?_
    · intro K₁
      refine TangleSkein.induction_on o (I.boundary S) ℤˣ R' A'
        (p := fun b => L' (b * CoarseStatedSkein.mk o R' A' K₁) =
          L' (CoarseStatedSkein.mk o R' A' K₁) * L' b) b ?_ ?_ ?_ ?_
      · intro K₂
        have e1 : CoarseStatedSkein.mk o R' A' K₂ * CoarseStatedSkein.mk o R' A' K₁ =
            CoarseStatedSkein.mk o R' A' (K₂.stack K₁) :=
          TangleSkein.mk_mul_mk o (I.boundary S) ℤˣ R' A' K₂ K₁
        have e2 : CoarseStatedSkein.mk o R A K₂ * CoarseStatedSkein.mk o R A K₁ =
            CoarseStatedSkein.mk o R A (K₂.stack K₁) :=
          TangleSkein.mk_mul_mk o (I.boundary S) ℤˣ R A K₂ K₁
        change L' (CoarseStatedSkein.mk o R' A' K₂ * CoarseStatedSkein.mk o R' A' K₁) =
          L' (CoarseStatedSkein.mk o R' A' K₁) * L' (CoarseStatedSkein.mk o R' A' K₂)
        rw [e1, hL', hL', hL', ← e2, op_mul, map_mul, map_mul]
      · rw [zero_mul, map_zero, mul_zero]
      · intro x y hx hy
        rw [add_mul, map_add, map_add, mul_add, hx, hy]
      · intro r x hx
        rw [smul_mul_assoc, map_smul, map_smul, mul_smul_comm, hx]
    · rw [mul_zero, map_zero, zero_mul]
    · intro x y hx hy
      rw [mul_add, map_add, map_add, add_mul, hx, hy]
    · intro r x hx
      rw [mul_smul_comm, map_smul, map_smul, smul_mul_assoc, hx]
  have hone : L' (1 : CoarseStatedSkein o R' A') = 1 := by
    have e1 : (1 : CoarseStatedSkein o R' A') =
        CoarseStatedSkein.mk o R' A' (StatedTangle.empty I (I.boundary S) ℤˣ) := rfl
    have e2 : (1 : CoarseStatedSkein o R A) =
        CoarseStatedSkein.mk o R A (StatedTangle.empty I (I.boundary S) ℤˣ) := rfl
    rw [e1, hL', ← e2, op_one, map_one, map_one]
  let ψ : (CoarseStatedSkein o R' A')ᵐᵒᵖ →ₗ[R'] B' :=
    L'.comp (MulOpposite.opLinearEquiv R').symm.toLinearMap
  have hψ : ∀ x : (CoarseStatedSkein o R' A')ᵐᵒᵖ, ψ x = L' (unop x) := fun x => rfl
  refine ⟨AlgHom.ofLinearMap ψ ?_ ?_, fun K => ?_⟩
  · rw [hψ, unop_one, hone]
  · intro x y
    rw [hψ, hψ, hψ, unop_mul, hmul]
  · change ψ (op (CoarseStatedSkein.mk o R' A' K)) = _
    rw [hψ, unop_op, hL']

end Descent

namespace IsQuantumTrace

variable {R R' : Type*} [CommRing R] [CommRing R'] {w : Rˣ} {w' : R'ˣ}

/-- **Change of coefficients of a quantum trace.**  Let `f : R → R'` be a homomorphism of
commutative rings with `f w = w'` and let `Tr` be a quantum trace family over `R` at `w`.  Then
there is a quantum trace family over `R'` at `w'` whose value on the class of every stated
tangle is the image, under the change of coefficients of the balanced Chekhov–Fock algebra, of
the value of `Tr` on the class of the same stated tangle. -/
theorem exists_isQuantumTrace_baseChange (f : R →+* R') (hw : f (w : R) = (w' : R'))
    {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
    (hTr : IsQuantumTrace w Tr) :
    ∃ Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o R' (w'⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R']
            ↥(ChekhovFock.balanced w' lam.side)),
      IsQuantumTrace w' Tr' ∧
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
        (h : lam.IsSmooth (𝓡∂ 2) o) (K : StatedSurfaceTangle (𝓡∂ 2) S),
        Tr' S o F E lam h (op (CoarseStatedSkein.mk o R' _ K)) =
          ChekhovFock.balancedBaseChange f hw lam.side
            (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K))) := by
  have hA : f ((w⁻¹ ^ 2 : Rˣ) : R) = ((w'⁻¹ ^ 2 : R'ˣ) : R') := by
    have h1 : f ((w⁻¹ : Rˣ) : R) = ((w'⁻¹ : R'ˣ) : R') := by
      have h := QuantumTorus.map_units_zpow f hw (-1)
      rwa [zpow_neg_one, zpow_neg_one] at h
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, h1]
  have key : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
      (h : lam.IsSmooth (𝓡∂ 2) o),
      ∃ φ' : (CoarseStatedSkein o R' (w'⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R'] ↥(ChekhovFock.balanced w' lam.side),
        ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
          φ' (op (CoarseStatedSkein.mk o R' _ K)) =
            ChekhovFock.balancedBaseChange f hw lam.side
              (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K))) :=
    fun S _ _ _ o F E _ lam h =>
      CoarseStatedSkein.exists_algHom_mk_eq o f hA
        (ChekhovFock.balancedBaseChange f hw lam.side)
        (ChekhovFock.balancedBaseChange_smul f hw lam.side) (Tr S o F E lam h)
  let Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o R' (w'⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R'] ↥(ChekhovFock.balanced w' lam.side)) :=
    fun S _ _ _ o F E _ lam h => Classical.choose (key S o F E lam h)
  have hTr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
      (h : lam.IsSmooth (𝓡∂ 2) o) (K : StatedSurfaceTangle (𝓡∂ 2) S),
      Tr' S o F E lam h (op (CoarseStatedSkein.mk o R' _ K)) =
        ChekhovFock.balancedBaseChange f hw lam.side
          (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K))) :=
    fun S _ _ _ o F E _ lam h => Classical.choose_spec (key S o F E lam h)
  have hcoe : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
      (h : lam.IsSmooth (𝓡∂ 2) o) (K : StatedSurfaceTangle (𝓡∂ 2) S),
      (Tr' S o F E lam h (op (CoarseStatedSkein.mk o R' _ K)) : ChekhovFock R' w' lam.side) =
        ChekhovFock.baseChange f hw lam.side
          (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) :=
    fun S _ _ _ o F E _ lam h K => by rw [hTr' S o F E lam h K]; rfl
  refine ⟨Tr', ⟨?_, ?_, ?_⟩, hTr'⟩
  · -- the State Sum Property for a gluing of two surfaces
    intro S₁ S₂ S _ _ _ _ _ _ _ _ _ o₁ o₂ o F₁ F₂ F E₁ E₂ E _ _ _ lam₁ lam₂ lam h₁ h₂ h G
      hG₁ hp₁ hG₂ hp₂ K K₁ K₂ hK
    have h0 := hTr.1 S₁ S₂ S o₁ o₂ o F₁ F₂ F E₁ E₂ E lam₁ lam₂ lam h₁ h₂ h G hG₁ hp₁ hG₂ hp₂
      K K₁ K₂ hK
    rw [hcoe S o F E lam h K, ← G.tensorBaseChange_chekhovFockHom f hw, h0]
    unfold stateSum
    have hfin := StatedTangle.finite_setOf_isGluing (L := ℤˣ) G.map₁ G.map₂ K
    refine (AddMonoidHom.map_finsum_mem _
      (QuantumTorus.tensorBaseChange f w w' (Surface.edgeForm lam₁.side)
        (Surface.edgeForm lam₂.side)).toAddMonoidHom hfin).trans ?_
    refine finsum_congr fun q => finsum_congr fun hq => ?_
    beta_reduce
    rw [hcoe S₁ o₁ F₁ E₁ lam₁ h₁ q.1, hcoe S₂ o₂ F₂ E₂ lam₂ h₂ q.2]
    exact QuantumTorus.tensorBaseChange_tmul f w w' _ _
  · -- the State Sum Property for a self-gluing
    intro S₁ S _ _ _ _ _ _ o₁ o F₁ F E₁ E _ _ lam₁ lam h₁ h G hG hp K K₁ hK
    have h0 := hTr.2.1 S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hG hp K K₁ hK
    rw [hTr' S o F E lam h K, ← G.balancedBaseChange_balancedHom f hw, h0]
    unfold selfStateSum
    have hfin := StatedTangle.finite_setOf_isSelfGluing (L := ℤˣ) G.map K
    refine (AddMonoidHom.map_finsum_mem _
      (ChekhovFock.balancedBaseChange f hw lam₁.side).toAddMonoidHom hfin).trans ?_
    refine finsum_congr fun q => finsum_congr fun hq => ?_
    exact (hTr' S₁ o₁ F₁ E₁ lam₁ h₁ q).symm
  · -- the Elementary Cases
    intro S _ _ _ o F E _ _ lam h f₀ hinj K x hx
    obtain ⟨p₁, p₂, ε₁, ε₂, k, hK, hcase⟩ := hx
    rw [hcoe S o F E lam h K]
    rcases hcase with ⟨hp₁, hp₂, rfl⟩ | ⟨hlt, hside, rfl⟩
    · rw [hTr.2.2 S o F E lam h f₀ hinj K (cornerValue w lam.side f₀ k ε₁ ε₂)
        ⟨p₁, p₂, ε₁, ε₂, k, hK, Or.inl ⟨hp₁, hp₂, rfl⟩⟩]
      exact baseChange_cornerValue f hw lam.side f₀ k ε₁ ε₂
    · rw [hTr.2.2 S o F E lam h f₀ hinj K
        (algebraMap R (ChekhovFock R w lam.side) (returnValue w ε₁ ε₂))
        ⟨p₁, p₂, ε₁, ε₂, k, hK, Or.inr ⟨hlt, hside, rfl⟩⟩,
        ChekhovFock.baseChange_algebraMap, map_returnValue f hw]

/-- **The quantum trace commutes with the change of coefficients.**  Let `f : R → R'` be a
homomorphism of commutative rings with `f w = w'`.  For a quantum trace family `Tr` over `R` at
`w` and a quantum trace family `Tr'` over `R'` at `w'`, the value of `Tr'` on the class of every
stated tangle is the image, under the change of coefficients of the balanced Chekhov–Fock
algebra, of the value of `Tr` on the class of the same stated tangle. -/
theorem apply_mk_eq_balancedBaseChange (f : R →+* R') (hw : f (w : R) = (w' : R'))
    {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
    {Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o R' (w'⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R'] ↥(ChekhovFock.balanced w' lam.side))}
    (hTr : IsQuantumTrace w Tr) (hTr' : IsQuantumTrace w' Tr')
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    {F : Type v} {E : Type t} [Fintype F] (lam : Surface.IdealTriangulation S F E)
    (h : lam.IsSmooth (𝓡∂ 2) o) (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    Tr' S o F E lam h (op (CoarseStatedSkein.mk o R' _ K)) =
      ChekhovFock.balancedBaseChange f hw lam.side
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K))) := by
  obtain ⟨Tr'', h1, h2⟩ := exists_isQuantumTrace_baseChange f hw hTr
  rw [eq_of_isQuantumTrace hTr' h1]
  exact h2 S o F E lam h K

end IsQuantumTrace

end Skein
