import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeightPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantStrata
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FibreSums

/-!
# Sums of constant sheaves on closed strata are perverse and pure

The closed strata of the space of a closed braid are smooth. So the constant sheaves on them are
perverse up to a shift, and pure if the Frobenius automorphism acts by a Weil number.

## Main results

* `WebsterWilliamson.isLE_stratumPart_of_sum`, `isGE_stratumPart_of_sum`: the conditions for
  perverse sheaves.
* `WebsterWilliamson.hasStratumWeights_of_sum`: the weights.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts DerivedCategory QuotientStack

section TStructure

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (t : Triangulated.TStructure D)
  {ι : Type*} {X : ι → D} [HasBiproduct X] {a : ℤ}

theorem isLE_biproduct (h : ∀ i, t.IsLE (X i) a) : t.IsLE (⨁ X) a :=
  (t.isLE_iff_orthogonal a _ rfl _).2 fun Y _ hY ↦ biproduct.hom_ext' _ _ fun i ↦
    ((t.isLE_iff_orthogonal a _ rfl _).1 (h i) Y _ hY).trans comp_zero.symm

theorem isGE_biproduct (h : ∀ i, t.IsGE (X i) a) : t.IsGE (⨁ X) a :=
  (t.isGE_iff_orthogonal (a - 1) a (by lia) _).2 fun Y f hY ↦ biproduct.hom_ext _ _ fun i ↦
    ((t.isGE_iff_orthogonal (a - 1) a (by lia) _).1 (h i) Y _ hY).trans zero_comp.symm

end TStructure

section Sums

variable {O : Type} [CommRing O] (K : Type*) [Field K] [Algebra O K] {r : ℕ}
  {V : Fin r → ModuleCat.{0} O} {φ : ∀ i, Aut (V i)}

/-- An eigenvalue of a direct sum is an eigenvalue of a summand. -/
theorem exists_hasEigenvalue_of_sumAut {α : K}
    (h : Module.End.HasEigenvalue (LinearMap.baseChange K (sumAut φ).hom.hom) α) :
    ∃ i, Module.End.HasEigenvalue (LinearMap.baseChange K (φ i).hom.hom) α := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have key (i : Fin r) : LinearMap.baseChange K (φ i).hom.hom
      (LinearMap.baseChange K (biproduct.π V i).hom x) =
        α • LinearMap.baseChange K (biproduct.π V i).hom x := by
    rw [← map_smul, ← hx.apply_eq_smul, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp,
      ← ModuleCat.hom_comp]
    exact congr(LinearMap.baseChange K ($(biproduct.map_π (fun i ↦ (φ i).hom) i)).hom x).symm
  by_contra! h'
  have h₀ (i : Fin r) : LinearMap.baseChange K (biproduct.π V i).hom x = 0 := by
    by_contra h₀
    exact h' i (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (key i), h₀⟩)
  have h₁ : LinearMap.baseChangeHom O K _ _ (𝟙 (⨁ V) : ⨁ V ⟶ ⨁ V).hom x = x := by simp
  rw [← biproduct.total, ModuleCat.hom_sum, map_sum, LinearMap.sum_apply] at h₁
  refine hx.2 (h₁.symm.trans (Finset.sum_eq_zero fun i _ ↦ ?_))
  rw [ModuleCat.hom_comp, LinearMap.baseChangeHom_apply, LinearMap.baseChange_comp,
    LinearMap.comp_apply, h₀, map_zero]

end Sums

section Strata

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {O : Type} [CommRing O] {ℓ : ℕ}
  {J : Finset (Fin w.length)} {b : Bool} {j : ℤ}

/-- The fibres depend on the cohomology sheaves on the stratum. -/
theorem Charts.HasFibre.of_iso {b' : Bool} {i : ℤ}
    {K L : DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)} {V : ModuleCat.{0} O} {φ : Aut V}
    (h : HasFibre ℓ J b K j φ) (e : Nonempty ((Plus.homologyFunctor _ i).obj (stratumPart J b' L) ≅
      (Plus.homologyFunctor _ j).obj (stratumPart J b K))) : HasFibre ℓ J b' L i φ := by
  obtain ⟨h₁, h₂, f, hf⟩ := h
  obtain ⟨e⟩ := e
  exact ⟨h₁, h₂, _, isogenies_comp (isogenies_hom ℓ e) hf⟩

/-- The fibre of a constant sheaf. -/
theorem hasFibre_constant {V : ModuleCat.{0} O} [Module.Finite O V] [Module.Free O V] (φ : Aut V) :
    HasFibre ℓ J false ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf (S := braidStack w k) F
      ((adicSystem O ℓ).obj V) ((adicSystem O ℓ).mapIso φ) ∅)) 0 φ :=
  ⟨inferInstance, inferInstance, _, isogenies_hom ℓ (Iso.refl _)⟩

variable [IsDomain O] [CharZero O] {U : Set ℤ}

theorem Charts.HasStratumWeights.biproduct {r : ℕ}
    {K : Fin r → DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)}
    (h : ∀ i, HasStratumWeights ℓ J b (K i) j U) : HasStratumWeights ℓ J b (⨁ K) j U := by
  choose V φ h h' using h
  exact ⟨_, _, .biproduct h, fun α hα ↦ (exists_hasEigenvalue_of_sumAut _ hα).elim fun i hi ↦
    h' i α hi⟩

/-- There are no weights where the cohomology sheaf vanishes. -/
theorem hasStratumWeights_of_isZero_homology
    {K : DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)}
    (h : IsZero ((Plus.homologyFunctor _ j).obj (stratumPart J b K))) :
    HasStratumWeights ℓ J b K j U := by
  let L (i : Fin 0) : DerivedCategory.Plus (WeilSheaf (braidStack w k) F O) := i.elim0
  obtain ⟨V, φ, h₁, h₂⟩ := HasStratumWeights.biproduct (ℓ := ℓ) (J := J) (b := b) (j := j) (U := U)
    (K := L) fun i ↦ i.elim0
  obtain ⟨G, _, _, hG⟩ := exists_isTriangulated_stratumPart (k := k) (F := F) (O := O) J b
  have h₃ : IsZero ((Plus.homologyFunctor _ j).obj (stratumPart J b (⨁ L))) := by
    rw [← hG]
    exact (G ⋙ Plus.homologyFunctor _ j).map_isZero ((IsZero.iff_id_eq_zero _).2
      (biproduct.hom_ext _ _ fun i ↦ i.elim0))
  exact ⟨V, φ, h₁.of_iso ⟨h.iso h₃⟩, h₂⟩

variable {v : ℤ} {u : Oˣ} {S : Finset (Fin w.length)} {d : ℤ}
  {K : DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)}

omit [CharZero O] in
/-- An eigenvalue of the multiplication by a number. -/
theorem eq_of_hasEigenvalue_scalarAut {α : AlgebraicClosure (FractionRing O)}
    (h : Module.End.HasEigenvalue (LinearMap.baseChange (AlgebraicClosure (FractionRing O))
      (scalarAut (ModuleCat.of O O) u).hom.hom) α) : algebraMap O _ u = α := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have h₁ : (scalarAut (ModuleCat.of O O) u).hom.hom = (u : O) • LinearMap.id := rfl
  have h₂ := hx.apply_eq_smul
  rw [h₁, LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply,
    LinearMap.id_apply, ← algebraMap_smul (AlgebraicClosure (FractionRing O)) (u : O) x] at h₂
  exact smul_left_injective _ hx.2 h₂

/-- The weights of a constant sheaf in one degree. -/
theorem hasStratumWeights_of_iso (hu : IsWeilNumber (Nat.card k) (v - d)
      (algebraMap O (AlgebraicClosure (FractionRing O)) u))
    (e : Nonempty (stratumPart J b K ≅ ((Plus.singleFunctor _ 0).obj (openCells J
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
        (braidStack.letter w k '' (S ∪ J : Finset _)))))⟦d⟧)) :
    HasStratumWeights ℓ J b K j {v + j} := by
  by_cases hj : j = -d
  · obtain ⟨e₁⟩ := nonempty_homology_iso e hj
    by_cases hS : S ⊆ J
    · obtain ⟨e₂⟩ := nonempty_homology_iso (nonempty_stratumPart_false_iso (k := k) (F := F) J ∅
        (adicQuotients ℓ O) (scalarAut _ u) 0) neg_zero.symm
      obtain ⟨e₃⟩ := nonempty_fibre_scalarSheaf (F := F) (ℓ := ℓ)
        (∅ : Set (SemiInvariant (braidStack w k))) u
      rw [Finset.empty_union, Finset.coe_empty, Set.image_empty] at e₂
      rw [Finset.union_eq_right.2 hS] at e₁
      have e₄ := (shiftFunctorZero _ ℤ).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso e₃.symm
      refine ⟨_, scalarAut (ModuleCat.of O O) u, ((hasFibre_constant _).of_isogenies
        (isogenies_hom ℓ e₄)).of_iso ⟨e₁ ≪≫ e₂.symm⟩, fun α hα ↦ ⟨_, rfl, ?_⟩⟩
      rwa [← eq_of_hasEigenvalue_scalarAut hα, hj, ← sub_eq_add_neg]
    · exact hasStratumWeights_of_isZero_homology ((isZero_openCells _ _ fun h ↦ hS
        (Finset.subset_union_left.trans h)).of_iso e₁)
  · exact hasStratumWeights_of_isZero_homology (isZero_homology e hj)

omit [IsDomain O] [CharZero O] in
theorem isLE_stratumPart_of_iso {a : ℤ} (ha : S ⊆ J → -d ≤ a)
    (e : Nonempty (stratumPart J b K ≅ ((Plus.singleFunctor _ 0).obj (openCells J
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
        (braidStack.letter w k '' (S ∪ J : Finset _)))))⟦d⟧)) : (stratumPart J b K).IsLE a := by
  obtain ⟨e⟩ := e
  have e := e ≪≫ singleShiftIso _ _
  by_cases h : S ⊆ J
  · have := Plus.TStructure.t.isLE_of_iso e.symm (-d)
    exact Plus.TStructure.t.isLE_of_le _ _ _ (ha h)
  · exact Plus.TStructure.t.isLE_of_isZero (((Plus.singleFunctor _ _).map_isZero
      (isZero_openCells _ _ fun h' ↦ h (Finset.subset_union_left.trans h'))).of_iso e) _

omit [IsDomain O] [CharZero O] in
theorem isGE_stratumPart_of_iso {a : ℤ} (ha : S ⊆ J → a ≤ -d)
    (e : Nonempty (stratumPart J b K ≅ ((Plus.singleFunctor _ 0).obj (openCells J
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
        (braidStack.letter w k '' (S ∪ J : Finset _)))))⟦d⟧)) : (stratumPart J b K).IsGE a := by
  obtain ⟨e⟩ := e
  have e := e ≪≫ singleShiftIso _ _
  by_cases h : S ⊆ J
  · have := Plus.TStructure.t.isGE_of_iso e.symm (-d)
    exact Plus.TStructure.t.isGE_of_ge _ _ _ (ha h)
  · exact Plus.TStructure.t.isGE_of_isZero (((Plus.singleFunctor _ _).map_isZero
      (isZero_openCells _ _ fun h' ↦ h (Finset.subset_union_left.trans h'))).of_iso e) _

section

variable {r : ℕ} {X : Fin r → DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)}
  (e : Nonempty (K ≅ ⨁ X)) {a : ℤ}

include e

omit [IsDomain O] [CharZero O] in
theorem isLE_stratumPart_of_biproduct (h : ∀ i, (stratumPart J b (X i)).IsLE a) :
    (stratumPart J b K).IsLE a := by
  obtain ⟨e⟩ := e
  obtain ⟨G, _, _, hG⟩ := exists_isTriangulated_stratumPart (k := k) (F := F) (O := O) J b
  simp only [← hG] at h ⊢
  have := isLE_biproduct Plus.TStructure.t (X := G.obj ∘ X) h
  exact Plus.TStructure.t.isLE_of_iso (G.mapIso e ≪≫ G.mapBiproduct X).symm a

omit [IsDomain O] [CharZero O] in
theorem isGE_stratumPart_of_biproduct (h : ∀ i, (stratumPart J b (X i)).IsGE a) :
    (stratumPart J b K).IsGE a := by
  obtain ⟨e⟩ := e
  obtain ⟨G, _, _, hG⟩ := exists_isTriangulated_stratumPart (k := k) (F := F) (O := O) J b
  simp only [← hG] at h ⊢
  have := isGE_biproduct Plus.TStructure.t (X := G.obj ∘ X) h
  exact Plus.TStructure.t.isGE_of_iso (G.mapIso e ≪≫ G.mapBiproduct X).symm a

theorem hasStratumWeights_of_biproduct (h : ∀ i, HasStratumWeights ℓ J b (X i) j U) :
    HasStratumWeights ℓ J b K j U := by
  obtain ⟨e⟩ := e
  exact .of_isogenies (isogenies_hom ℓ e) (.biproduct h)

end

end Strata

theorem neg_sub_card_le {m : ℕ} {S J : Finset (Fin m)} (h : S ⊆ J) :
    -(m - S.card : ℤ) ≤ J.card - m := by
  have := Finset.card_le_card h
  lia

theorem card_sub_le {m : ℕ} {S J : Finset (Fin m)} (h : S ⊆ J) :
    (J.card - m : ℤ) ≤ -(m - S.card - 2 * (J \ S).card) := by
  have := Finset.card_sdiff_add_card_eq_card h
  lia

/-- A Weil number times a power of `q`. -/
theorem isWeilNumber_pow_mul {K : Type} [Field K] [CharZero K] {q : ℕ} {v : ℤ} {α : K}
    [IsAlgClosed K] (hq : 0 < q) (h : IsWeilNumber q v α) (m : ℕ) :
    IsWeilNumber q (v + 2 * m) ((q : K) ^ m * α) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (q : K) two_pos
  rw [← hr, ← pow_mul]
  exact_mod_cast isWeilNumber_zpow_mul hq hr h (2 * m)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {O : Type} [CommRing O] {ℓ : ℕ}
  (J : Finset (Fin w.length)) {r : ℕ} {K : DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)}
  {S : Fin r → Finset (Fin w.length)} {u : Fin r → Oˣ}
  (hK : Nonempty (K ≅ ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
    (adicQuotients ℓ O) (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦(w.length -
      (S i).card : ℤ)⟧))

include hK

/-- The first condition for perverse sheaves. -/
theorem isLE_stratumPart_of_sum : (stratumPart J false K).IsLE (J.card - w.length) :=
  isLE_stratumPart_of_biproduct hK fun _ ↦ isLE_stratumPart_of_iso neg_sub_card_le
    (nonempty_stratumPart_false_iso J _ _ _ _)

variable [IsAlgClosed F] [Fact ℓ.Prime] [NeZero (ℓ : k)] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- The second condition for perverse sheaves. -/
theorem isGE_stratumPart_of_sum : (stratumPart J true K).IsGE (J.card - w.length) := by
  have hq : ((Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit : Oˣ) : O) =
    Nat.card k := by simp
  exact isGE_stratumPart_of_biproduct hK fun _ ↦ isGE_stratumPart_of_iso card_sub_le
    (nonempty_stratumPart_true_iso J _ _ _ hq)

omit hK in
/-- The weights of a sum of shifted constant sheaves on closed strata. -/
theorem hasStratumWeights_of_sum [IsDomain O] [CharZero O] {v : ℤ} {d : Fin r → ℤ}
    (hu : ∀ i, IsWeilNumber (Nat.card k) (v - d i)
      (algebraMap O (AlgebraicClosure (FractionRing O)) (u i)))
    (hK : Nonempty (K ≅ ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ O) (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦d i⟧))
    (b : Bool) (j : ℤ) : HasStratumWeights ℓ J b K j {v + j} := by
  have hq : ((Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit : Oˣ) : O) =
    Nat.card k := by simp
  refine hasStratumWeights_of_biproduct hK fun i ↦ ?_
  cases b
  · exact hasStratumWeights_of_iso (hu i) (nonempty_stratumPart_false_iso J _ _ _ _)
  · refine hasStratumWeights_of_iso ?_ (nonempty_stratumPart_true_iso J _ _ _ hq)
    rw [← sub_add, Units.val_mul, Units.val_pow_eq_pow_val, hq, map_mul, map_pow, map_natCast]
    exact isWeilNumber_pow_mul Nat.card_pos (hu i) _

end WebsterWilliamson
