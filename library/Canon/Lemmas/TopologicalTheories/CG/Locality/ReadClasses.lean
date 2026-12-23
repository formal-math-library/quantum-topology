/-
Classes of the middle cocycles of a nerve.
-/
import Canon.Lemmas.CassonGordon.Signature.ClassRepresentation
import Canon.Lemmas.CassonGordon.Signature.Weighted
import Canon.Lemmas.TopologicalTheories.CG.Locality.NerveSignature
import Canon.Lemmas.TopologicalTheories.Rho.Duality.DualMatrix

/-!
# Classes of the cocycles of a nerve

A cochain of a nerve, read on the nearest tuples of a simplex, is a singular cochain.  This sends
the cocycles of the nerve onto rational cohomology, carries the matrix of a translation to the
action on cohomology, and in the middle degree of a closed oriented four-manifold the block of the
translated cup product to the intersection form twisted by the action.

## Main definitions

* `FarTopology.CG.readAlong`: a cochain read along an operator.
* `FarTopology.CG.nerveCocycles`, `FarTopology.CG.classMap`.

## Main results

* `FarTopology.CG.classMap_surjective`, `FarTopology.CG.classMap_transport`.
* `FarTopology.CG.dotProduct_translatedForm`.
-/

open Matrix Finsupp SingularSubdivision AlgebraicTopology TopologicalFour.LTwo
open TopologicalFour.Twisted FarTopology.Rho.Duality
open CategoryTheory Simplicial Opposite

noncomputable section

namespace FarTopology.CG

variable {X : Type} [MetricSpace X] {ε : ℝ} {N : Nerve X ε}

/-- A cochain of the nerve read along an operator. -/
def readAlong {k l : ℕ} (D : SChain X l →ₗ[ℤ] (N.Tuple k →₀ ℤ)) :
    (N.Tuple k → ℚ) →ₗ[ℚ] singularCochain X ℚ l :=
  Fintype.linearCombination ℚ (entryAlong N D)

/-- The value of a read cochain. -/
theorem readAlong_apply {k l : ℕ} (D : SChain X l →ₗ[ℤ] (N.Tuple k →₀ ℤ)) (u : N.Tuple k → ℚ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋l⦌) :
    readAlong D u σ = ∑ v, (D (single (SingularSimplex.toMap σ) 1) v : ℚ) * u v := by
  simp only [readAlong, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, entryAlong]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- An operator after a reading acts on the cochain. -/
theorem readAlong_comp {j k l : ℕ} (E : (N.Tuple k →₀ ℤ) →ₗ[ℤ] (N.Tuple j →₀ ℤ))
    (D : SChain X l →ₗ[ℤ] (N.Tuple k →₀ ℤ)) (u : N.Tuple j → ℚ) :
    readAlong (E ∘ₗ D) u = readAlong D (opBlock E *ᵥ u) := by
  funext σ
  simp only [readAlong_apply, mulVec, dotProduct, LinearMap.comp_apply, Finset.mul_sum,
    opBlock, Matrix.of_apply]
  rw [Finset.sum_congr rfl fun v _ => by rw [linearMap_apply_apply_eq_sum E], Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- The coboundary of a read cochain. -/
theorem singularCoboundary_readAlong {k l : ℕ} (D : SChain X l →ₗ[ℤ] (N.Tuple k →₀ ℤ))
    (u : N.Tuple k → ℚ) :
    singularCoboundary ℚ X ℚ l (readAlong D u) = readAlong (D ∘ₗ sbdry X l) u := by
  simp [readAlong, Fintype.linearCombination_apply, map_sum, singularCoboundary_entryAlong]

/-- Readings add up. -/
theorem readAlong_add {k l : ℕ} (D E : SChain X l →ₗ[ℤ] (N.Tuple k →₀ ℤ)) (u : N.Tuple k → ℚ) :
    readAlong (D + E) u = readAlong D u + readAlong E u := by
  funext σ
  simp [readAlong_apply, add_mul, Finset.sum_add_distrib]

/-- Pulling back along a map is reading after pushing forward. -/
theorem singularCochainMap_readAlong {k l : ℕ} (f : C(X, X))
    (D : SChain X l →ₗ[ℤ] (N.Tuple k →₀ ℤ)) (u : N.Tuple k → ℚ) :
    singularCochainMap ℚ ℚ l f (readAlong D u) = readAlong (D ∘ₗ push f l) u := by
  funext σ
  rw [singularCochainMap_apply, readAlong_apply, readAlong_apply]
  simp only [LinearMap.comp_apply, push_single]
  rfl

variable (N)

/-- The cocycles of the nerve. -/
def nerveCocycles (k : ℕ) : Submodule ℚ (N.Tuple k → ℚ) :=
  LinearMap.ker (opBlock (N.tupleBdry k)).mulVecLin

variable {N}

/-- Membership in the cocycles. -/
theorem mem_nerveCocycles {k : ℕ} {u : N.Tuple k → ℚ} :
    u ∈ nerveCocycles N k ↔ opBlock (N.tupleBdry k) *ᵥ u = 0 := Iff.rfl

/-- A read cocycle of the nerve is a cocycle. -/
theorem readAlong_mem_cocycles {k : ℕ} {u : N.Tuple k → ℚ} (hu : u ∈ nerveCocycles N k) :
    readAlong (N.toTuples k) u ∈ singularCocyclesB ℚ X ℚ k := by
  show singularCoboundary ℚ X ℚ k _ = 0
  rw [singularCoboundary_readAlong,
    show N.toTuples k ∘ₗ sbdry X k = N.tupleBdry k ∘ₗ N.toTuples (k + 1) from
      LinearMap.ext fun c => (N.tupleBdry_toTuples c).symm,
    readAlong_comp, mem_nerveCocycles.1 hu, map_zero]

variable (N)

/-- The class of a cocycle of the nerve. -/
def classMap (k : ℕ) : nerveCocycles N k →ₗ[ℚ] singularCohomologyB ℚ X ℚ k :=
  ((singularCoboundariesB ℚ X ℚ k).submoduleOf (singularCocyclesB ℚ X ℚ k)).mkQ ∘ₗ
    ((readAlong (N.toTuples k)).comp (nerveCocycles N k).subtype).codRestrict _
      fun u => readAlong_mem_cocycles u.2

variable {N}

/-- The class map is the class of the read cochain. -/
theorem classMap_apply {k : ℕ} (u : nerveCocycles N k) :
    classMap N k u = cocycleClass (readAlong_mem_cocycles u.2) := rfl

/-- **Every class is read from the nerve.** -/
theorem classMap_surjective (j : ℕ) : Function.Surjective (classMap N (j + 1)) := fun x => by
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  have hδ : ∀ c, valueOn φ (sbdry X (j + 1) c) = 0 := fun c => by
    rw [valueOn_sbdry, show singularCoboundary ℚ X ℚ (j + 1) φ = 0 from hφ]
    simp [valueOn, linearCombination_apply]
  set u : N.Tuple (j + 1) → ℚ := fun w => valueOn φ (N.ofTuples (j + 1) (single w 1)) with hu
  have hlin : ∀ c, ∑ w, (c w : ℚ) * u w = valueOn φ (N.ofTuples (j + 1) c) := fun c => by
    conv_rhs => rw [← Finsupp.univ_sum_single c]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← smul_single_one w (c w), map_smul, map_smul, zsmul_eq_mul]
  have hcoc : u ∈ nerveCocycles N (j + 1) := mem_nerveCocycles.2 (funext fun w => by
    simp only [mulVec, dotProduct, opBlock, Matrix.of_apply, hlin, ← N.sbdry_ofTuples, hδ]
    rfl)
  refine ⟨⟨u, hcoc⟩, (Submodule.Quotient.eq _).2 ?_⟩
  show readAlong (N.toTuples (j + 1)) u - φ ∈ singularCoboundariesB ℚ X ℚ (j + 1)
  refine ⟨fun τ => valueOn φ (N.retractionHomotopy j (single (SingularSimplex.toMap τ) 1)),
    funext fun σ => ?_⟩
  rw [Pi.sub_apply, readAlong_apply, hlin, N.ofTuples_toTuples, map_add, map_add, hδ, zero_add,
    singularCoboundary_apply, sbdry_single, map_sum, map_sum]
  have hσ : valueOn φ (single (SingularSimplex.toMap σ) 1) = φ σ := by
    simp [valueOn, SingularSimplex.ofMap_toMap]
  rw [hσ, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul]
  rfl

variable {G : Type} [CommGroup G] [MulAction G X] [IsIsometricSMul G X] [ContinuousConstSMul G X]

/-- The matrix of a translation keeps the cocycles. -/
theorem transport_mem_nerveCocycles (f : C(X, X)) {k : ℕ} {u : N.Tuple k → ℚ}
    (hu : u ∈ nerveCocycles N k) :
    opBlock (N.toTuples k ∘ₗ push f k ∘ₗ N.ofTuples k) *ᵥ u ∈ nerveCocycles N k := by
  refine mem_nerveCocycles.2 ?_
  rw [mulVec_mulVec, ← opBlock_comp,
    show (N.toTuples k ∘ₗ push f k ∘ₗ N.ofTuples k) ∘ₗ N.tupleBdry k =
      N.tupleBdry k ∘ₗ (N.toTuples (k + 1) ∘ₗ push f (k + 1) ∘ₗ N.ofTuples (k + 1)) from
        LinearMap.ext fun c => by simp [N.tupleBdry_toTuples, ← push_sbdry, N.sbdry_ofTuples],
    opBlock_comp, ← mulVec_mulVec, mem_nerveCocycles.1 hu, mulVec_zero]

/-- **Translations act on classes as the group does.** -/
theorem classMap_transport (g : G) (j : ℕ) (u : nerveCocycles N (j + 1)) :
    classMap N (j + 1) ⟨_, transport_mem_nerveCocycles (translation g⁻¹) u.2⟩ =
      cohomologyRep G X (j + 1) g (classMap N (j + 1) u) := by
  rw [classMap_apply, classMap_apply, cohomologyRep_cocycleClass]
  refine (Submodule.Quotient.eq _).2 ?_
  show readAlong (N.toTuples (j + 1)) _ - singularCochainMap ℚ ℚ (j + 1)
      ((Homeomorph.smul g⁻¹ : X ≃ₜ X) : C(X, X)) (readAlong (N.toTuples (j + 1)) u.1) ∈
    singularCoboundariesB ℚ X ℚ (j + 1)
  rw [show ((Homeomorph.smul g⁻¹ : X ≃ₜ X) : C(X, X)) = translation g⁻¹ from rfl,
    singularCochainMap_readAlong, ← readAlong_comp, translated_roundTrip_succ, readAlong_add,
    add_sub_cancel_left, readAlong_add, readAlong_comp (N.tupleBdry (j + 1)),
    mem_nerveCocycles.1 u.2, map_zero, zero_add]
  exact ⟨_, singularCoboundary_readAlong _ _⟩

variable {O : singularChain X 4 → X → Prop} {z : singularChain X 4}

/-- The small cycle of a fundamental chain is fundamental. -/
theorem isOrientedFundamentalChain_smallCycle (hO : IsOrientation O)
    (hz : IsOrientedFundamentalChain O Set.univ z) :
    IsOrientedFundamentalChain O Set.univ (smallCycle N z) := by
  refine hz.of_homologousRel hO ⟨(chainEquiv (TopCat.of X) 5).symm
    (-hop N.cover 4 (chainEquiv (TopCat.of X) 4 z)), 0, Submodule.zero_mem _, ?_⟩
  have h0 : sbdry X 3 (chainEquiv (TopCat.of X) 4 z) = 0 := by
    refine (chainEquiv_intBoundary _ 3 z).symm.trans ?_
    rw [← singularChainBoundary_succ_eq_intBoundary, boundary_eq_zero_of_fundamental (m := 3) hz,
      map_zero]
  rw [singularChainBoundary_succ_eq_intBoundary, sub_zero]
  apply (chainEquiv (TopCat.of X) 4).injective
  rw [chainEquiv_intBoundary, LinearEquiv.apply_symm_apply, map_sub, smallCycle,
    LinearEquiv.apply_symm_apply, map_neg]
  simp [toSmall, h0]

/-- The cup block gives the intersection form. -/
theorem dotProduct_cupBlock [CompactSpace X] (hO : IsOrientation O)
    (hz : IsOrientedFundamentalChain O Set.univ z)
    (u v : nerveCocycles N 2) :
    u.1 ⬝ᵥ (cupBlock N (smallCycle N z) (N.toTuples 2) (N.toTuples 2) *ᵥ v.1) =
      Oriented.selfPairing hO (k := 2) rfl (classMap N 2 u) (classMap N 2 v) := by
  rw [classMap_apply, classMap_apply, Oriented.selfPairing_mk_eq hO rfl (readAlong_mem_cocycles u.2)
    (readAlong_mem_cocycles v.2) isCompact_univ ?_
    (isOrientedFundamentalChain_smallCycle (N := N) hO hz)]
  · simp [readAlong, Fintype.linearCombination_apply, map_sum, dotProduct, mulVec, cupBlock,
      Finset.mul_sum, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      LinearMap.sum_apply, Finset.sum_mul]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun w _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun w _ =>
        Finset.sum_congr rfl fun x _ => ?_)))
    ring
  · rw [Set.compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim

/-- **The middle block of a translated cup product gives the intersection form at the element.** -/
theorem dotProduct_translatedForm [CompactSpace X] (hO : IsOrientation O)
    (hgO : ∀ g : G, MapsOrientation (translation (X := X) g) O O)
    (hz : IsOrientedFundamentalChain O Set.univ z) (g : G) (u v : nerveCocycles N 2) :
    u.1 ⬝ᵥ (((translatedForm (symmetrise (cupMatrix N z)) (translations N) g).submatrix
        (fun a => (⟨2, a⟩ : Idx N 4)) fun a => (⟨2, a⟩ : Idx N 4)) *ᵥ v.1) =
      Oriented.selfPairing hO (k := 2) rfl (classMap N 2 u)
        (cohomologyRep G X 2 g (classMap N 2 v)) := by
  set B := Oriented.selfPairing hO (k := 2) rfl
  have hBs : B.IsSymm := Oriented.selfPairing_isSymm hO rfl even_two
  have hρ : ∀ g x y, B (cohomologyRep G X 2 g x) (cohomologyRep G X 2 g y) = B x y :=
    fun g => Oriented.selfPairing_cohomologyRep hO hgO rfl g
  let S : ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ := fun k l =>
    (1 / 2 : ℚ) • (cupFam N z k l + (cupFam N z l k)ᵀ)
  let R : G → ∀ l, Matrix (N.Tuple l) (N.Tuple l) ℚ := fun g l =>
    opBlock (N.toTuples l ∘ₗ push (translation g⁻¹) l ∘ₗ N.ofTuples l)
  have hmat : translatedForm (symmetrise (cupMatrix N z)) (translations N) g =
      assemble N 4 fun k l => (1 / 2 : ℚ) • (S k l * R g l + (R g⁻¹ k)ᵀ * S k l) := by
    rw [translatedForm, show symmetrise (cupMatrix N z) = assemble N 4 S from rfl,
      translations, translations, transport, transport, mul_diagFam, diagFam_transpose_mul]
    rfl
  have hS : ∀ x y : nerveCocycles N 2,
      x.1 ⬝ᵥ (S 2 2 *ᵥ y.1) = B (classMap N 2 x) (classMap N 2 y) := fun x y => by
    simp only [S, cupFam, if_true, Nat.reduceAdd, cupSign_two_four.1, one_smul,
      smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, mulVec_transpose]
    rw [dotProduct_comm x.1 (y.1 ᵥ* _), ← dotProduct_mulVec, dotProduct_cupBlock hO hz,
      dotProduct_cupBlock hO hz, hBs.eq (classMap N 2 y) (classMap N 2 x), smul_eq_mul]
    ring
  rw [hmat]
  show u.1 ⬝ᵥ (((1 / 2 : ℚ) • (S 2 2 * R g 2 + (R g⁻¹ 2)ᵀ * S 2 2)) *ᵥ v.1) = _
  simp only [smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, ← mulVec_mulVec]
  have h1 := hS u ⟨R g 2 *ᵥ v.1, transport_mem_nerveCocycles (translation g⁻¹) v.2⟩
  have h2 := hS ⟨R g⁻¹ 2 *ᵥ u.1, transport_mem_nerveCocycles (translation g⁻¹⁻¹) u.2⟩ v
  rw [classMap_transport g 1] at h1
  rw [classMap_transport g⁻¹ 1, ← LinearMap.BilinForm.apply_rep_eq_inv hρ] at h2
  simp only at h1 h2
  rw [h1, dotProduct_mulVec u.1 (R g⁻¹ 2)ᵀ, vecMul_transpose, h2, smul_eq_mul]
  ring

end FarTopology.CG

end
