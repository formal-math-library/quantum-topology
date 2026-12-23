import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.RegularTwist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ScalarWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightTheory

/-!
# The weights of the cohomology of twisted constant sheaves

A twist by a power of `q` shifts the weights of the cohomology. So the generalised eigenspaces of
the Frobenius automorphism on the extensions of the regular sheaf by the twists of the constant
sheaf are the parts of some weight of the hypercohomology of the constant sheaf.

## Main definitions

* `WebsterWilliamson.extFrobenius`: the Frobenius automorphism on the extensions of the regular
  sheaf.

## Main results

* `WebsterWilliamson.nonempty_weightCohomology_equiv_eigenvaluePart`: the parts of some weight.
-/

open CategoryTheory Abelian TensorProduct DerivedCategory

universe w

noncomputable section

namespace WebsterWilliamson

section Scaled

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {φ : Module.End K V} {ψ : Module.End K W} {A B : Set K}

theorem apply_mem_eigenvaluePart_of_smul {f : V →ₗ[K] W} {c : K}
    (h : ∀ x, ψ (f x) = c • f (φ x)) (hA : ∀ α ∈ A, c * α ∈ B) {x : V}
    (hx : x ∈ eigenvaluePart φ A) : f x ∈ eigenvaluePart ψ B := by
  suffices eigenvaluePart φ A ≤ (eigenvaluePart ψ B).comap f from this hx
  refine iSup₂_le fun α hα x hx ↦
    Submodule.mem_iSup_of_mem (c * α) (Submodule.mem_iSup_of_mem (hA α hα) ?_)
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  have key := Module.End.commute_pow_left_of_commute (f := f) (g := c • (φ - α • 1))
    (g₂ := ψ - (c * α) • 1) (LinearMap.ext fun x ↦ by simp [h, smul_sub, mul_smul]) n
  refine ⟨n, congr($key x).trans ?_⟩
  rw [smul_pow, LinearMap.comp_apply, LinearMap.smul_apply, hn, smul_zero, map_zero]

/-- The sums of generalised eigenspaces of endomorphisms that are equal up to a factor. -/
theorem map_eigenvaluePart (e : V ≃ₗ[K] W) {c : K} (hc : c ≠ 0) (h : ∀ x, ψ (e x) = c • e (φ x))
    (hA : ∀ α, c * α ∈ B ↔ α ∈ A) :
    (eigenvaluePart φ A).map e.toLinearMap = eigenvaluePart ψ B := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x ↦
    apply_mem_eigenvaluePart_of_smul h fun α ↦ (hA α).2) fun y hy ↦ ⟨e.symm y, ?_, by simp⟩
  refine apply_mem_eigenvaluePart_of_smul (f := e.symm.toLinearMap) (c := c⁻¹) (fun y ↦ ?_)
    (fun β hβ ↦ (hA _).1 (by rwa [mul_inv_cancel_left₀ hc])) hy
  have := h (e.symm y)
  rw [e.apply_symm_apply] at this
  exact e.injective (by simp [this, hc])

end Scaled

open Charts QuotientStack StatementNotions.WebsterWilliamson Edge

/-- The maps to a shift of an object are the extensions by another object, up to the action of an
endomorphism. -/
theorem exists_maps_equiv {A : Type*} [Category* A] [Abelian A] [HasExt.{w} A]
    [HasDerivedCategory A] {R : Type} [CommRing R] [Linear R A] {X Y Z : A} {n : ℕ}
    (K : Type) [CommRing K] [Algebra R K] {f : X ⟶ X} {c : R} (e : Ext X Z n ≃ₗ[R] Ext X Y n)
    (he : ∀ x, (Ext.mk₀ f).comp (e x) (zero_add n) = c • e ((Ext.mk₀ f).comp x (zero_add n))) :
    ∃ e' : K ⊗[R] Ext X Z n ≃ₗ[K] Maps R K X ((singleFunctor A 0).obj Y) n, ∀ x,
      Maps.map f (𝟙 _) n (e' x) = algebraMap R K c •
        e' (((Ext.mk₀ f).precompOfLinear R Z (zero_add n)).baseChange K x) := by
  refine ⟨(e.trans Ext.homLinearEquiv).baseChange R K _ _, fun x ↦ ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul a x => simp [Maps.map, Ext.singleFunctor_map_comp_hom, he]

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {ℓ : ℕ} [Fact ℓ.Prime]

section

variable [Algebra.IsAlgebraic k F] (K : Type) [Field K] [Algebra ℤ_[ℓ] K]
  [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- The Frobenius automorphism on the extensions of the regular sheaf by a sheaf. -/
def extFrobenius (X : WeilSheaf S F ℤ_[ℓ]) (n : ℕ) : Module.End ℤ_[ℓ]
    (Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ) X n) :=
  (Ext.mk₀ (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
    (regularEnd F ℓ S)).precompOfLinear ℤ_[ℓ] X (zero_add n)

/-- The maps from the regular sheaf to the shifts of the constant sheaf are the extensions by its
twists, up to the action of the Frobenius automorphism. -/
theorem exists_regularCohomology_equiv [NeZero (ℓ : k)] (b : ℤ) (n : ℕ) :
    ∃ e : K ⊗[ℤ_[ℓ]] Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
        (regularSheaf S F ℓ) (constantSheaf F ℓ ∅ b) n ≃ₗ[K]
      RegularCohomology K ((Plus.singleFunctor _ 0).obj (constantSheaf (S := S) F ℓ ∅ 0)) n,
      ∀ x, cohomologyFrobenius K _ n (e x) = (Nat.card k : K) ^ b •
        e ((extFrobenius (constantSheaf F ℓ ∅ b) n).baseChange K x) := by
  obtain ⟨e, he⟩ := exists_ext_constantSheaf_equiv (S := S) F ∅ (ℓ := ℓ) (add_neg_cancel b) n
  obtain ⟨e', he'⟩ := exists_maps_equiv K e he
  refine ⟨e', fun x ↦ (frobenius_eq_map K _ _ _).trans ((he' x).trans ?_)⟩
  rw [algebraMap_twistUnit, neg_neg]
  rfl

end

variable [IsAlgClosure k F] [NeZero (ℓ : k)] [S.IsAlgebraic]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- The products of the Weil numbers of one weight with a power of `q`. -/
theorem isWeilNumber_zpow_mul_iff (K : Type) [Field K] [CharZero K] [IsAlgClosed K] {b v : ℤ}
    {α : K} :
    IsWeilNumber (Nat.card k) (v + 2 * b) ((Nat.card k : K) ^ b * α) ↔
      IsWeilNumber (Nat.card k) v α := by
  have key {b v : ℤ} {α : K} (h : IsWeilNumber (Nat.card k) v α) :
      IsWeilNumber (Nat.card k) (v + 2 * b) ((Nat.card k : K) ^ b * α) := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card k : K) two_pos
    simpa only [zpow_mul, zpow_ofNat, hr] using isWeilNumber_zpow_mul Nat.card_pos hr h (2 * b)
  refine ⟨fun h ↦ ?_, key⟩
  have hq : (Nat.card k : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h' := key (b := -b) h
  rwa [mul_neg, add_neg_cancel_right, ← mul_assoc, ← zpow_add₀ hq, neg_add_cancel, zpow_zero,
    one_mul] at h'

variable (S F E) in
/-- The part of some weight of the hypercohomology of the constant sheaf consists of generalised
eigenspaces of the Frobenius automorphism on the extensions of the regular sheaf by a twist. -/
theorem nonempty_weightCohomology_equiv_eigenvaluePart (b v : ℤ) (n : ℕ) : Nonempty
    ((Weil.RationalComplex.weightCohomology S F E n (v + 2 * b)).obj (Weil.rankOneSheaf S F 1)
      ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        eigenvaluePart ((extFrobenius (constantSheaf (S := S) F ℓ ∅ b) n).baseChange
          (AlgebraicClosure ℚ_[ℓ])) {α | IsWeilNumber (Nat.card k) v α}) := by
  obtain ⟨e⟩ := nonempty_weightCohomology_equiv S F E n (v + 2 * b)
  obtain ⟨t, ht⟩ := exists_regularCohomology_equiv (S := S) (F := F) (ℓ := ℓ)
    (AlgebraicClosure ℚ_[ℓ]) b n
  have hq : (Nat.card k : AlgebraicClosure ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  exact ⟨e.trans (t.ofSubmodules _ _ (map_eigenvaluePart t (zpow_ne_zero b hq) ht
    fun α ↦ isWeilNumber_zpow_mul_iff _)).symm⟩

end WebsterWilliamson
