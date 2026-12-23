/-
The halves of the R-matrix on pull-backs by the quantum Frobenius.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.MapExists
import Canon.Lemmas.LinearAlgebra.TriangularFactors
import Canon.Lemmas.StatementNotions.GenusOne.LegMatrix
import Canon.Lemmas.StatementNotions.GenusOne.TriangularRigidity

/-!
# The triangular factors of a classical point

On the pull-back of a representation of the classical group by the quantum Frobenius the two halves
of the R-matrix are triangular. Where the matrices of `R₂₁ R` are those of a point of the group over
a commutative ring, the two halves are its triangular factors.

## Main results

* `StatementNotions.GenusOne.exists_point_of_family`: natural families over a commutative ring are
  points of the classical group.
* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_isTriangular`: the two triangular factors.
-/

open AffineGroup CategoryTheory MonoidalCategory TensorProduct
open QuantumGroup ChainFactorization ClassicalCharacterVariety
open ShortProofs.GoodLocus ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

open ReductiveDatum.envelopingAlgebra

section Pull

variable (hq : G.IsFrobeniusOrder q) {ι : Type} {deg : ι → I →₀ ℕ}
  {u : ι → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q}
  (b : ι → Uq.latticeSpecialization ℂ G.weightDatum q)
  {X : I → ℕ → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q}
  (hu : ∀ ν, Submodule.span ℂ (u '' {n | deg n = ν}) = Submodule.span ℂ
    {a | ∃ w : List (I × ℕ), (w.map fun p => Finsupp.single p.1 p.2).sum = ν ∧
      (w.map fun p => X p.1 p.2).prod = a})
  (hX0 : ∀ i, X i 0 = 1) {ε : ℤ} (hε : ε ≠ 0)
  (hX : ∀ (V : LusztigRep G ℂ q) i r x, ∀ v ∈ V.weight x,
    V.ρ (RestrictedUq.ofRootLattice _ ℂ q (X i r)) v ∈ V.weight (x + ε • r • G.root i))
  (hdeg : ∀ ν, {n | deg n = ν}.Finite)
  {N : AddSubmonoid Λ} (hN : ∀ M (hM : isGroupRep G M) i r x, ∀ v ∈ weightSpace G ℂ M.ρ x,
    (pullObj hq M hM).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (X i r)) v ∈
      ⨆ y ∈ {y | y - x ∈ N}, weightSpace G ℂ M.ρ y)

include hu hX0 hε hX hdeg hN in
/-- **The coefficients on a pull-back** of a matrix with two homogeneous legs. -/
theorem coef_legMatrix_pullObj (h1 : legMatrix u b (𝟙_ _) = 1) (M) (hM : isGroupRep G M)
    (x y : Λ) (v) (hv : v ∈ weightSpace G ℂ M.ρ x) (φ : Module.Dual ℂ M.V)
    (hφ : ∀ z ≠ y, ∀ w ∈ weightSpace G ℂ M.ρ z, φ w = 0) :
    (x = y → coef (legMatrix u b (pullObj hq M hM)) v φ =
      φ v • Uq.latticeSpecialization.K ℂ G.weightDatum q (orderOf q • -x)) ∧
    (y - x ∉ N → coef (legMatrix u b (pullObj hq M hM)) v φ = 0) := by
  have hv' : v ∈ (pullObj hq M hM).obj.weight (orderOf q • x) :=
    ReductiveDatum.IsQuantumFrobenius.weightSpace_le_pullbackWeight M.ρ x hv
  refine ⟨?_, fun hy => ?_⟩
  · rintro rfl
    rw [smul_neg]
    refine coef_legMatrix_eq_smul b hu hX0 hε hX hdeg h1 hv' fun z hz w hw => ?_
    refine ReductiveDatum.IsQuantumFrobenius.pullbackWeight_induction M.ρ (P := LinearMap.ker φ) hw
      fun y hy w hw => hφ y (fun h => hz (by rw [← hy, h])) w hw
  · refine (coef_legMatrix b (finite_setOf_rho_mul_proj_ne_zero hu (hX _) hε hdeg) hv' φ).trans
      (finsum_eq_zero_of_forall_eq_zero fun n => ?_)
    let W : Submodule ℂ M.V := ⨆ y ∈ {y | y - x ∈ N}, weightSpace G ℂ M.ρ y
    have hW : ∀ w ∈ W, φ w = 0 := fun w hw => (iSup₂_le fun z hz w hw =>
      hφ z (fun h => hy (h ▸ hz)) w hw : W ≤ LinearMap.ker φ) hw
    have hvW : v ∈ W := le_iSup₂ (f := fun y (_ : y ∈ {y | y - x ∈ N}) => weightSpace G ℂ M.ρ y) x
      (by simp) hv
    have hWX : ∀ i r, ∀ w ∈ W,
        (pullObj hq M hM).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (X i r)) w ∈ W :=
      fun i r w hw => (iSup₂_le fun z hz w hw => SetLike.le_def.1 (biSup_mono fun y hy => by
        have h2 := add_mem (show y - z ∈ N from hy) (show z - x ∈ N from hz)
        rwa [sub_add_sub_cancel] at h2) (hN M hM i r z w hw) :
        W ≤ W.comap ((pullObj hq M hM).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (X i r)))) hw
    have h3 := hW _ (rho_mem_of_forall_mem hu (V := (pullObj hq M hM).obj) (W := W) hWX n hvW)
    exact (congrArg (· • _) h3).trans (zero_smul _ _)

end Pull

/-- The divided powers of the `F_i` on a pull-back. -/
theorem rho_F_pullObj_mem (hq : G.IsFrobeniusOrder q) (M) (hM : isGroupRep G M) (i : I) (r : ℕ)
    (x : Λ) (v) (hv : v ∈ weightSpace G ℂ M.ρ x) :
    (pullObj hq M hM).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (RestrictedUq.F _ ℂ q i r)) v ∈
      ⨆ y ∈ {y | y - x ∈ AddSubmonoid.closure (Set.range fun i => -G.root i)},
        weightSpace G ℂ M.ρ y := by
  have hFr := ReductiveDatum.isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  rw [RestrictedUq.ofRootLattice_F]
  change M.ρ (G.quantumFrobenius q _) v ∈ _
  by_cases hr : orderOf q ∣ r
  · obtain ⟨m, rfl⟩ := hr
    rw [mul_comm, hFr.map_F_mul hq]
    refine le_iSup₂ (f := fun y
      (_ : y ∈ {y | y - x ∈ AddSubmonoid.closure (Set.range fun i => -G.root i)}) =>
      weightSpace G ℂ M.ρ y) (x - m • G.root i) ?_
      (ReductiveDatum.IsQuantumFrobenius.ι_f_pow_mem_weightSpace M.ρ i m hv)
    change x - m • G.root i - x ∈ AddSubmonoid.closure (Set.range fun i => -G.root i)
    rw [sub_sub_cancel_left, ← smul_neg]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) m
  · rw [hFr.map_F_of_not_dvd i hr, map_zero]
    exact zero_mem _

/-- The divided powers of the `E_i` on a pull-back. -/
theorem rho_E_pullObj_mem (hq : G.IsFrobeniusOrder q) (M) (hM : isGroupRep G M) (i : I) (r : ℕ)
    (x : Λ) (v) (hv : v ∈ weightSpace G ℂ M.ρ x) :
    (pullObj hq M hM).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (RestrictedUq.E _ ℂ q i r)) v ∈
      ⨆ y ∈ {y | y - x ∈ AddSubmonoid.closure (Set.range G.root)}, weightSpace G ℂ M.ρ y := by
  have hFr := ReductiveDatum.isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  rw [RestrictedUq.ofRootLattice_E]
  change M.ρ (G.quantumFrobenius q _) v ∈ _
  by_cases hr : orderOf q ∣ r
  · obtain ⟨m, rfl⟩ := hr
    rw [mul_comm, hFr.map_E_mul hq]
    refine le_iSup₂ (f := fun y (_ : y ∈ {y | y - x ∈ AddSubmonoid.closure (Set.range G.root)}) =>
      weightSpace G ℂ M.ρ y) (x + m • G.root i) ?_
      (ReductiveDatum.IsQuantumFrobenius.ι_e_pow_mem_weightSpace M.ρ i m hv)
    change x + m • G.root i - x ∈ AddSubmonoid.closure (Set.range G.root)
    rw [add_sub_cancel_left]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) m
  · rw [hFr.map_E_of_not_dvd i hr, map_zero]
    exact zero_mem _

/-- **A natural family over a commutative ring, multiplicative for tensor products, is a point.** -/
theorem exists_point_of_family (hq : G.IsFrobeniusOrder q) {S B U : Type*} [CommRing S]
    [Algebra ℂ S] [Ring B] [Algebra ℂ B] [Algebra S B] [IsScalarTower ℂ S B] [Ring U] [Algebra ℂ U]
    (hinj : Function.Injective (algebraMap S B)) (m : U →ₐ[ℂ] B)
    (X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] U)
    (hnat : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W), EndIntertwines f.hom.1 (X V) (X W))
    (hone : m (coef (X (pullObj hq (𝟙_ (Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)))
      (isGroupRep G).prop_unit)) (1 : ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = 1)
    (hmul : ∀ M N (hM : isGroupRep G M) (hN : isGroupRep G N) (v : M.V)
      (φ : Module.Dual ℂ M.V) (w : N.V) (ψ : Module.Dual ℂ N.V),
      m (coef (tensorValue X (pullObj hq M hM) (pullObj hq N hN)) (v ⊗ₜ[ℂ] w)
        (TensorProduct.dualDistrib ℂ M.V N.V (φ ⊗ₜ[ℂ] ψ))) =
          m (coef (X (pullObj hq M hM)) v φ) * m (coef (X (pullObj hq N hN)) w ψ))
    (hmem : ∀ M (hM : isGroupRep G M) v φ,
      m (coef (X (pullObj hq M hM)) v φ) ∈ (algebraMap S B).range) :
    ∃ u : Points ℂ (ClassicalFunctions G) S, ∀ M (hM : isGroupRep G M) v φ,
      m (coef (X (pullObj hq M hM)) v φ) = algebraMap S B (u.hom (coeffAt hM φ v)) := by
  obtain ⟨L, hL⟩ := exists_algHom_classicalFunctions G
    (fun M hM => (coefLin (X (pullObj hq M hM))).compr₂ m.toLinearMap)
    (fun M N hM hN f v φ => congrArg m ((hnat (pullHom hq hM hN f)).coef_eq v φ)) hone
    fun M N hM hN v φ w ψ => by
      refine Eq.trans ?_ (hmul M N hM hN v φ w ψ)
      exact congrArg m ((hnat (pullTensorHom hq hM hN)).coef_eq (v ⊗ₜ[ℂ] w) _)
  let j : S →ₐ[ℂ] B := IsScalarTower.toAlgHom ℂ S B
  have hj (f : ClassicalFunctions G) : L f ∈ j.range :=
    span_coeffAt ((Subalgebra.toSubmodule j.range).comap L.toLinearMap)
      (fun M hM φ v => by
        obtain ⟨s, hs⟩ := hmem M hM v φ
        exact ⟨s, hs.trans (hL M hM v φ).symm⟩) f
  refine ⟨.of ((AlgEquiv.ofInjective j hinj).symm.toAlgHom.comp (L.codRestrict j.range hj)),
    fun M hM v φ => ?_⟩
  refine (hL M hM v φ).symm.trans ?_
  exact (congrArg Subtype.val ((AlgEquiv.ofInjective j hinj).apply_symm_apply ⟨_, hj _⟩)).symm

omit [Fintype I] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- On the sums of elements where an additive function is positive it vanishes at `0` only. -/
theorem eq_zero_of_mem_closure_of_nonpos {r : I → Λ} {f : Λ →+ ℤ} (hf : ∀ i, 0 < f (r i)) {z : Λ}
    (hz : z ∈ AddSubmonoid.closure (Set.range r)) : 0 ≤ f z ∧ (f z ≤ 0 → z = 0) := by
  induction hz using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨(hf i).le, fun h => absurd (hf i) h.not_gt⟩
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact ⟨add_nonneg ha.1 hb.1, fun h => by
      rw [ha.2 (by linarith [hb.1]), hb.2 (by linarith [ha.1]), add_zero]⟩

variable {P : HalfRMatrix G q}

/-- **The two halves of the R-matrix on pull-backs by the quantum Frobenius** are triangular points
of the classical group over `S`, if their product is a point over `S`. -/
theorem HalfRMatrix.IsRMatrix.exists_isTriangular (hP : P.IsRMatrix) (hq : G.IsFrobeniusOrder q)
    {S B : Type*} [CommRing S] [Algebra ℂ S] [Ring B] [Algebra ℂ B] [Algebra S B]
    [IsScalarTower ℂ S B] (hinj : Function.Injective (algebraMap S B))
    {m : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B} {χ : Multiplicative Λ →* S}
    (hχ : ∀ y, m (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) = algebraMap S B (χ (.ofAdd y)))
    {w : Points ℂ (ClassicalFunctions G) S}
    (hw : ∀ M (hM : isGroupRep G M) v φ, coef (Algebra.TensorProduct.map (.id ℂ _) m
      (P.matrix (pullObj hq M hM))) v φ = algebraMap S B (w.hom (coeffAt hM φ v))) :
    ∃ u p : Points ℂ (ClassicalFunctions G) S, p * u = w ∧
      IsTriangular (.closure (Set.range fun i => -G.root i)) (fun x => χ (.ofAdd (-x))) u ∧
      IsTriangular (.closure (Set.range G.root)) (fun x => χ (.ofAdd (-x))) p ∧
      ∀ M (hM : isGroupRep G M) v φ, coef (Algebra.TensorProduct.map (.id ℂ _) m
        (P.lowerMatrix (pullObj hq M hM))) v φ = algebraMap S B (u.hom (coeffAt hM φ v)) := by
  have hl := coef_legMatrix_pullObj hq P.e P.span_lower (fun i => RestrictedUq.F_zero _ _ _ i)
    (ε := -1) (neg_ne_zero.2 one_ne_zero) (fun V i r x v hv => by
      rw [RestrictedUq.ofRootLattice_F, neg_one_smul, ← sub_eq_add_neg]
      exact V.F_mem i r x v hv) P.finite_deg (rho_F_pullObj_mem hq) hP.lower_unit
  have hu := coef_legMatrix_pullObj hq P.f P.span_raise (fun i => RestrictedUq.E_zero _ _ _ i)
    (ε := 1) one_ne_zero (fun V i r x v hv => by
      rw [RestrictedUq.ofRootLattice_E, one_smul]
      exact V.E_mem i r x v hv) P.finite_deg (rho_E_pullObj_mem hq) hP.upper_unit
  have hK (c : ℂ) (x : Λ) : m (c • Uq.latticeSpecialization.K ℂ G.weightDatum q (orderOf q • -x)) =
      algebraMap S B (c • χ (.ofAdd (-x))) := by
    rw [map_smul, hχ, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  have hpos (i : I) : 0 < G.twoRhoCoweight (G.root i) := by
    rw [ReductiveDatum.twoRhoCoweight_root]
    exact mul_pos two_pos (Int.natCast_pos.2 (G.cartan.d_pos i))
  -- the product
  have hm (M) (hM : isGroupRep G M) (n : ℕ) (e : Module.Basis (Fin n) ℂ M.V) (v : M.V)
      (φ : Module.Dual ℂ M.V) : ∑ k, m (coef (P.upperMatrix (pullObj hq M hM)) (e k) φ) *
        m (coef (P.lowerMatrix (pullObj hq M hM)) v (e.coord k)) =
          algebraMap S B (w.hom (coeffAt hM φ v)) := by
    refine Eq.trans ?_ (((congrArg m (coef_mul_eq_sum e (P.upperMatrix (pullObj hq M hM))
      (P.lowerMatrix (pullObj hq M hM)) v φ)).symm.trans (entriesOf_map m _ _).symm).trans
        (hw M hM v φ))
    refine ((map_sum m _ _).trans (Finset.sum_congr rfl fun k _ => ?_)).symm
    exact map_mul m _ _
  have hmem (M) (hM : isGroupRep G M) (v : M.V) (φ : Module.Dual ℂ M.V) :
      m (coef (P.lowerMatrix (pullObj hq M hM)) v φ) ∈ (algebraMap S B).range ∧
        m (coef (P.upperMatrix (pullObj hq M hM)) v φ) ∈ (algebraMap S B).range := by
    obtain ⟨n, e, y, he, he'⟩ := exists_weightBasis hM
    let X (i j : Fin n) : B := m (coef (P.lowerMatrix (pullObj hq M hM)) (e j) (e.coord i))
    let X' (i j : Fin n) : B := m (coef (P.upperMatrix (pullObj hq M hM)) (e j) (e.coord i))
    have hX (i j) := hl M hM (y j) (y i) (e j) (he j) (e.coord i) (he' i)
    have hX' (i j) := hu M hM (y j) (y i) (e j) (he j) (e.coord i) (he' i)
    have h1 (i j : Fin n) (hij : i ≠ j) (x : Λ) : m (e.coord i (e j) •
        Uq.latticeSpecialization.K ℂ G.weightDatum q (orderOf q • -x)) = 0 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij, zero_smul,
        map_zero]
    have h2 (i : Fin n) : m (e.coord i (e i) •
        Uq.latticeSpecialization.K ℂ G.weightDatum q (orderOf q • -y i)) =
          algebraMap S B (χ (.ofAdd (-y i))) := by
      rw [hK, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
    have h3 (i j : Fin n) : X i j ∈ (algebraMap S B).range ∧ X' i j ∈ (algebraMap S B).range := by
      refine Matrix.mem_of_mul_mem_of_triangular (h := fun i => G.twoRhoCoweight (y i)) (L := X)
        (L' := X') (fun i j hij hne => ?_) (fun i j hij hne => ?_) (fun i => ?_) (fun i => ?_)
        (fun i j => ?_) i j
      · by_cases hN : y i - y j ∈ AddSubmonoid.closure (Set.range fun i => -G.root i)
        · have h4 := (eq_zero_of_mem_closure_of_nonpos (f := -G.twoRhoCoweight) (fun i => by
            rw [AddMonoidHom.neg_apply, map_neg, neg_neg]
            exact hpos i) hN).2 (by
              rw [AddMonoidHom.neg_apply, map_sub]
              linarith)
          exact (congrArg m ((hX i j).1 (sub_eq_zero.1 h4).symm)).trans (h1 i j hne _)
        · exact (congrArg m ((hX i j).2 hN)).trans (map_zero m)
      · by_cases hN : y i - y j ∈ AddSubmonoid.closure (Set.range G.root)
        · have h4 := (eq_zero_of_mem_closure_of_nonpos (f := G.twoRhoCoweight) hpos hN).2 (by
            rw [map_sub]
            linarith)
          exact (congrArg m ((hX' i j).1 (sub_eq_zero.1 h4).symm)).trans (h1 i j hne _)
        · exact (congrArg m ((hX' i j).2 hN)).trans (map_zero m)
      · refine ⟨algebraMap S B (χ (.ofAdd (y i))), ⟨_, rfl⟩, ?_⟩
        rw [show X i i = _ from (congrArg m ((hX i i).1 rfl)).trans (h2 i), ← map_mul, ← map_mul,
          ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one χ, map_one]
      · refine ⟨algebraMap S B (χ (.ofAdd (y i))), ⟨_, rfl⟩, ?_⟩
        rw [show X' i i = _ from (congrArg m ((hX' i i).1 rfl)).trans (h2 i), ← map_mul, ← map_mul,
          ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one χ, map_one]
      · exact ⟨_, (hm M hM n e (e j) (e.coord i)).symm⟩
    have h4 (T : M.V →ₗ[ℂ] Module.Dual ℂ M.V →ₗ[ℂ] B)
        (hT : ∀ i j, T (e j) (e.coord i) ∈ (IsScalarTower.toAlgHom ℂ S B).range) :
        T v φ ∈ (IsScalarTower.toAlgHom ℂ S B).range := by
      rw [← e.sum_repr v, ← e.sum_dual_apply_smul_coord φ]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      exact sum_mem fun i _ => Subalgebra.smul_mem _ (sum_mem fun j _ =>
        Subalgebra.smul_mem _ (hT _ _) _) _
    exact ⟨h4 ((coefLin (P.lowerMatrix (pullObj hq M hM))).compr₂ m.toLinearMap)
        fun i j => (h3 i j).1,
      h4 ((coefLin (P.upperMatrix (pullObj hq M hM))).compr₂ m.toLinearMap) fun i j => (h3 i j).2⟩
  have h0 (c : ℂ) : c ∈ weightSpace G ℂ (𝟙_ (Hopf.FDRep ℂ (G.envelopingAlgebra ℂ))).ρ (0 : Λ) :=
    mem_weightSpace.2 fun μ => by
      refine (Hopf.trivialRep_apply ..).trans ?_
      rw [counit_ι, zero_mul, map_zero, Int.cast_zero]
      exact (zero_smul ℂ c).symm
  have h0' : ∀ z ≠ 0, ∀ c ∈ weightSpace G ℂ (𝟙_ (Hopf.FDRep ℂ (G.envelopingAlgebra ℂ))).ρ z,
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ) c = 0 := fun z hz c hc =>
    Submodule.disjoint_def.1
      ((ReductiveDatum.envelopingAlgebra.iSupIndep_weightSpace _).pairwiseDisjoint hz) c hc (h0 c)
  have h1 : m ((LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1 •
      Uq.latticeSpecialization.K ℂ G.weightDatum q (orderOf q • -0)) = 1 := by
    rw [hK, neg_zero, ofAdd_zero, map_one χ]
    exact (congrArg _ (one_smul ℂ (1 : S))).trans (map_one _)
  have hcomm : ∀ a ∈ (algebraMap S B).range, ∀ b ∈ (algebraMap S B).range, a * b = b * a := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  obtain ⟨u, hu'⟩ := exists_point_of_family hq hinj m P.lowerMatrix P.endIntertwines_lowerMatrix
    ((congrArg m
      ((hl _ (isGroupRep G).prop_unit 0 0 (1 : ℂ) (h0 1) LinearMap.id h0').1 rfl)).trans h1)
    (fun M N hM hN v φ w ψ => by
      refine (congrArg (fun Y => m (coef Y _ _)) (hP.lower_tensor _ _)).trans ?_
      exact (congrArg m (coef_leftFactor_mul_rightFactor _ _ v w φ ψ)).trans (map_mul m _ _))
    fun M hM v φ => (hmem M hM v φ).1
  obtain ⟨p, hp'⟩ := exists_point_of_family hq hinj m P.upperMatrix P.endIntertwines_upperMatrix
    ((congrArg m
      ((hu _ (isGroupRep G).prop_unit 0 0 (1 : ℂ) (h0 1) LinearMap.id h0').1 rfl)).trans h1)
    (fun M N hM hN v φ w ψ => by
      refine (congrArg (fun Y => m (coef Y _ _)) (hP.upper_tensor _ _)).trans ?_
      exact ((congrArg m (coef_rightFactor_mul_leftFactor _ _ v w φ ψ)).trans (map_mul m _ _)).trans
        (hcomm _ (hmem N hN w ψ).2 _ (hmem M hM v φ).2))
    fun M hM v φ => (hmem M hM v φ).2
  refine ⟨u, p, ?_, fun M hM x y v hv ψ hψ => ⟨fun h => hinj ?_, fun h => hinj ?_⟩,
    fun M hM x y v hv ψ hψ => ⟨fun h => hinj ?_, fun h => hinj ?_⟩, fun M hM v φ => ?_⟩
  · refine eq_of_forall_weightBasis fun M hM n e y he he' i j => hinj ?_
    refine Eq.trans ?_ (hm M hM n e (e j) (e.coord i))
    rw [Points.mul_hom, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      (isComatrix_coeffAt hM e).1 i j]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun k _ => (map_mul (algebraMap S B) _ _).trans ?_
    exact congrArg₂ (· * ·) (hp' M hM (e k) (e.coord i)).symm (hu' M hM (e j) (e.coord k)).symm
  · exact (hu' M hM v ψ).symm.trans ((congrArg m ((hl M hM x y v hv ψ hψ).1 h)).trans (hK _ _))
  · exact (hu' M hM v ψ).symm.trans ((congrArg m ((hl M hM x y v hv ψ hψ).2 h)).trans
      ((map_zero m).trans (map_zero _).symm))
  · exact (hp' M hM v ψ).symm.trans ((congrArg m ((hu M hM x y v hv ψ hψ).1 h)).trans (hK _ _))
  · exact (hp' M hM v ψ).symm.trans ((congrArg m ((hu M hM x y v hv ψ hψ).2 h)).trans
      ((map_zero m).trans (map_zero _).symm))
  · exact (entriesOf_map m _ _).trans (hu' M hM v φ)

end StatementNotions.GenusOne
