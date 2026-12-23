import Canon.Topology.Knot.TriplyGraded.Homology
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Flat.Basic


namespace OneStrandHHH

open CategoryTheory CategoryTheory.Limits TriplyGraded TensorProduct

open scoped GradedBimodule

theorem exteriorPower_subsingleton {n p : ℕ} (h : n < p) :
    Subsingleton (⋀[ℚ]^p (Fin n → ℚ)) := by
  have : IsEmpty (Set.powersetCard (Fin n) p) := ⟨fun s => by
    have h1 := Set.powersetCard.card_eq s
    have h2 := Finset.card_le_univ (s : Finset (Fin n))
    rw [Fintype.card_fin] at h2
    omega⟩
  exact ((Pi.basisFun ℚ (Fin n)).exteriorPower p).repr.toEquiv.subsingleton

theorem isZero_koszulGraded_X {n p : ℕ} (h : n < p) (M : Bim n) (e : ℤ) :
    IsZero ((koszulGraded M e).X p) := by
  have := exteriorPower_subsingleton h
  have h0 : ∀ x : TensorProduct ℚ (⋀[ℚ]^p (Fin n → ℚ)) M.bimod, x = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul ω m => rw [Subsingleton.elim ω 0, TensorProduct.zero_tmul]
    | add x z hx hz => rw [hx, hz, add_zero]
  have hs : Subsingleton (TensorProduct ℚ (⋀[ℚ]^p (Fin n → ℚ)) M.bimod) :=
    ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  have hp : Subsingleton (koszulPiece M p e) :=
    ⟨fun x y => Subtype.ext (hs.elim x.1 y.1)⟩
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ (koszulPiece M p e))

abbrev R1 := SymmetricAlgebra ℚ (Fin 1 → ℚ)

noncomputable def act : R1 ⊗[ℚ] R1ᵐᵒᵖ →ₐ[ℚ] R1 :=
  (Algebra.TensorProduct.lmul' ℚ).comp
    (Algebra.TensorProduct.map (AlgHom.id ℚ R1) (AlgEquiv.toOpposite ℚ R1).symm.toAlgHom)

theorem act_tmul (a : R1) (b : R1ᵐᵒᵖ) : act (a ⊗ₜ b) = a * b.unop := by
  simp [act]

noncomputable abbrev actModule : Module (R1 ⊗[ℚ] R1ᵐᵒᵖ) R1 := Module.compHom R1 act.toRingHom

attribute [local instance] actModule

noncomputable def reg : Bim 1 where
  bimod := ModuleCat.of (R1 ⊗[ℚ] R1ᵐᵒᵖ) R1
  grading i := (SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) i).toAddSubgroup
  isGrading :=
    { isInternal :=
        DirectSum.Decomposition.isInternal (SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ))
      left_mem := fun {i j r m} hr hm => by
        have hm' : m ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) j := hm
        change act (r ⊗ₜ 1) * m ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (i + j)
        rw [act_tmul]
        simpa using SetLike.mul_mem_graded hr hm'
      right_mem := fun {i j r m} hr hm => by
        have hm' : m ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) j := hm
        change act (1 ⊗ₜ MulOpposite.op r) * m ∈
          SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (j + i)
        rw [act_tmul]
        simpa [mul_comm] using SetLike.mul_mem_graded hm' hr }

theorem grading_neg : SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (-2) = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun n hn => by omega)

noncomputable def eps : reg.bimod →ₗ[ℚ] ℚ where
  toFun r := SymmetricAlgebra.algebraMapInv (R := ℚ) (M := Fin 1 → ℚ) (show R1 from r)
  map_add' x y := map_add _ (show R1 from x) (show R1 from y)
  map_smul' c x := by
    change SymmetricAlgebra.algebraMapInv
      (act (algebraMap ℚ (R1 ⊗[ℚ] R1ᵐᵒᵖ) c) * (show R1 from x)) = _
    have key : ∀ y : R1, SymmetricAlgebra.algebraMapInv (algebraMap ℚ R1 c * y) =
        c * SymmetricAlgebra.algebraMapInv (R := ℚ) (M := Fin 1 → ℚ) y := fun y => by
      rw [map_mul, AlgHom.commutes]
      rfl
    simp only [Algebra.TensorProduct.algebraMap_apply, act_tmul, MulOpposite.unop_one, mul_one]
    exact key (show R1 from x)

noncomputable def bas : Module.Basis (Set.powersetCard (Fin 1) 1) ℚ (⋀[ℚ]^1 (Fin 1 → ℚ)) :=
  (Pi.basisFun ℚ (Fin 1)).exteriorPower 1

def s0 : Set.powersetCard (Fin 1) 1 := ⟨{0}, Finset.card_singleton 0⟩

noncomputable def phi : ⋀[ℚ]^1 (Fin 1 → ℚ) ⊗[ℚ] reg.bimod →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map (bas.coord s0) eps

theorem phi_gen : phi (bas s0 ⊗ₜ (show reg.bimod from (1 : R1))) = 1 := by
  change (TensorProduct.lid ℚ ℚ) (bas.coord s0 (bas s0) ⊗ₜ eps (show reg.bimod from (1 : R1))) = 1
  rw [TensorProduct.lid_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, one_smul]
  exact map_one (SymmetricAlgebra.algebraMapInv (R := ℚ) (M := Fin 1 → ℚ))

theorem hh1_ne_zero : ¬ IsZero ((koszulGraded reg (-2)).homology 1) := by
  intro hz
  have hex : (koszulGraded reg (-2)).ExactAt 1 :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ 1).2 hz
  have h0 : IsZero ((koszulGraded reg (-2)).X 0) := by
    have hs : Subsingleton (koszulPiece reg 0 (-2)) := by
      refine ⟨fun x y => ?_⟩
      have hle : koszulPiece reg 0 (-2) ≤ ⊥ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨ω, m, hm, rfl⟩
        have hm' : m ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (-2) := by
          have h := hm
          simp only [CharP.cast_eq_zero, mul_zero, add_zero] at h
          exact h
        rw [grading_neg] at hm'
        have hm0 : m = 0 := (Submodule.mem_bot (R := ℚ) (M := R1) (x := show R1 from m)).1 hm'
        rw [hm0, TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      exact Subtype.ext (((Submodule.mem_bot ℚ).1 (hle x.2)).trans
        ((Submodule.mem_bot ℚ).1 (hle y.2)).symm)
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ (koszulPiece reg 0 (-2)))
  have h2 : IsZero ((koszulGraded reg (-2)).X 2) := isZero_koszulGraded_X (by norm_num) reg (-2)
  have hf : ((koszulGraded reg (-2)).sc 1).f = 0 := by
    change (koszulGraded reg (-2)).d ((ComplexShape.up ℕ).prev 1) 1 = 0
    rw [show (ComplexShape.up ℕ).prev 1 = 0 from CochainComplex.prev_nat_succ 0]
    exact h0.eq_of_src _ _
  have hg : ((koszulGraded reg (-2)).sc 1).g = 0 := by
    change (koszulGraded reg (-2)).d 1 ((ComplexShape.up ℕ).next 1) = 0
    rw [show (ComplexShape.up ℕ).next 1 = 2 from CochainComplex.next ℕ 1]
    exact h2.eq_of_tgt _ _
  have hX1 := hex.isZero_X₂ hf hg
  have hsub : Subsingleton (koszulPiece reg 1 (-2)) :=
    (ModuleCat.isZero_iff_subsingleton.1 hX1)
  have hmem : bas s0 ⊗ₜ (show reg.bimod from (1 : R1)) ∈ koszulPiece reg 1 (-2) :=
    Submodule.subset_span ⟨_, _, by
      change (1 : R1) ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (-2 + 2 * ((1 : ℕ) : ℤ))
      exact (SetLike.GradedOne.one_mem :
        (1 : R1) ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) 0), rfl⟩
  have hz' := congrArg Subtype.val (hsub.elim ⟨_, hmem⟩ 0)
  have h1 := phi_gen
  rw [show bas s0 ⊗ₜ (show reg.bimod from (1 : R1)) = 0 from hz', map_zero] at h1
  exact zero_ne_one h1

noncomputable abbrev zeroBim : Bim 1 where
  bimod := ModuleCat.of (R1 ⊗[ℚ] R1ᵐᵒᵖ) PUnit
  grading _ := ⊥
  isGrading :=
    { isInternal := ⟨fun _ _ _ => DFinsupp.ext fun _ => Subsingleton.elim _ _,
        fun _ => ⟨DFinsupp.mk ∅ fun _ => ⟨0, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩⟩
      left_mem := fun _ _ => (AddSubgroup.mem_bot).2 (Subsingleton.elim _ _)
      right_mem := fun _ _ => (AddSubgroup.mem_bot).2 (Subsingleton.elim _ _) }

theorem isZero_zeroBim : IsZero zeroBim := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
  · exact GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]))
  · exact GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ =>
      Subsingleton.elim (α := PUnit) _ _))

theorem hasZeroObject : Limits.HasZeroObject (Bim 1) := ⟨⟨zeroBim, isZero_zeroBim⟩⟩

attribute [local instance] hasZeroObject

theorem subsingleton_of_isZero {n : ℕ} {M : Bim n} (hM : IsZero M) : Subsingleton M.bimod :=
  ⟨fun x y => by
    have h := congrArg (fun f : M ⟶ M => f.hom.hom) (hM.eq_of_src (𝟙 M) 0)
    have hx : x = 0 := LinearMap.congr_fun h x
    have hy : y = 0 := LinearMap.congr_fun h y
    rw [hx, hy]⟩

theorem isZero_koszulGraded_X_of_isZero {n : ℕ} {M : Bim n} (hM : IsZero M) (e : ℤ) (p : ℕ) :
    IsZero ((koszulGraded M e).X p) := by
  have := subsingleton_of_isZero hM
  have h0 : ∀ x : TensorProduct ℚ (⋀[ℚ]^p (Fin n → ℚ)) M.bimod, x = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul ω m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x z hx hz => rw [hx, hz, add_zero]
  have hp : Subsingleton (koszulPiece M p e) :=
    ⟨fun x y => Subtype.ext ((h0 x.1).trans (h0 y.1).symm)⟩
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ (koszulPiece M p e))

noncomputable abbrev singleR1 : CochainComplex (Bim 1) ℤ :=
  (CochainComplex.singleFunctor (Bim 1) 0).obj reg

theorem isZero_HH_singleR1_X {j : ℤ} (hj : j ≠ 0) (k : ℕ) (e : ℤ) :
    IsZero ((HH 1 singleR1 0 0 k e).X j) :=
  ShortComplex.isZero_homology_of_isZero_X₂ ((koszulGraded (singleR1.X j) e).sc k)
    (isZero_koszulGraded_X_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 reg j hj) e k)


theorem grading_of_neg {i : ℤ} (hi : i < 0) :
    SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun n hn => by omega)

theorem finiteDimensional_grading (i : ℤ) :
    FiniteDimensional ℚ (SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) i) := by
  have hfg : (LinearMap.range (SymmetricAlgebra.ι ℚ (Fin 1 → ℚ)) ^ (i / 2).toNat).FG := by
    refine Submodule.FG.pow ?_ _
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  have : FiniteDimensional ℚ
      ↥(LinearMap.range (SymmetricAlgebra.ι ℚ (Fin 1 → ℚ)) ^ (i / 2).toNat : Submodule ℚ R1) :=
    Module.Finite.iff_fg.2 hfg
  refine Submodule.finiteDimensional_of_le
    (S₂ := LinearMap.range (SymmetricAlgebra.ι ℚ (Fin 1 → ℚ)) ^ (i / 2).toNat)
    (iSup₂_le fun n hn => ?_)
  rw [show (i / 2).toNat = n by omega]

noncomputable def toReg : R1 →ₗ[ℚ] reg.bimod where
  toFun r := show reg.bimod from r
  map_add' _ _ := rfl
  map_smul' c x := by
    show c • x = act (algebraMap ℚ (R1 ⊗[ℚ] R1ᵐᵒᵖ) c) * x
    rw [Algebra.TensorProduct.algebraMap_apply, act_tmul, MulOpposite.unop_one, mul_one,
      Algebra.smul_def]

theorem finiteDimensional_koszulPiece_reg (p : ℕ) (e : ℤ) :
    FiniteDimensional ℚ (koszulPiece reg p e) := by
  have := finiteDimensional_grading (e + 2 * p)
  have : Module.Finite ℚ (⋀[ℚ]^p (Fin 1 → ℚ)) :=
    Module.Finite.of_basis ((Pi.basisFun ℚ (Fin 1)).exteriorPower p)
  let f := (toReg ∘ₗ (SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (e + 2 * p)).subtype).lTensor
    (⋀[ℚ]^p (Fin 1 → ℚ))
  have : Module.Finite ℚ (LinearMap.range f) := Module.Finite.range f
  refine Submodule.finiteDimensional_of_le (K := ℚ)
    (V := ⋀[ℚ]^p (Fin 1 → ℚ) ⊗[ℚ] reg.bimod) (S₂ := LinearMap.range f)
    (Submodule.span_le.2 ?_)
  rintro _ ⟨ω, m, hm, rfl⟩
  exact ⟨ω ⊗ₜ ⟨show R1 from m, hm⟩, by simp only [f, LinearMap.lTensor_tmul]; rfl⟩

theorem subsingleton_koszulPiece_reg {p : ℕ} {e : ℤ} (h : e + 2 * p < 0) :
    Subsingleton (koszulPiece reg p e) := by
  refine ⟨fun x y => ?_⟩
  have hle : koszulPiece reg p e ≤ ⊥ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ω, m, hm, rfl⟩
    have hm' : (show R1 from m) ∈ SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (e + 2 * p) :=
      hm
    rw [grading_of_neg h] at hm'
    have hm0 : m = 0 := (Submodule.mem_bot (R := ℚ) (M := R1) (x := show R1 from m)).1 hm'
    rw [hm0, TensorProduct.tmul_zero]
    exact Submodule.zero_mem _
  exact Subtype.ext (((Submodule.mem_bot ℚ).1 (hle x.2)).trans
    ((Submodule.mem_bot ℚ).1 (hle y.2)).symm)

theorem finiteDimensional_koszulPiece_singleR1 (j : ℤ) (p : ℕ) (e : ℤ) :
    FiniteDimensional ℚ (koszulPiece (singleR1.X j) p e) := by
  by_cases hj : j = 0
  · subst hj
    rw [show singleR1.X 0 = reg from HomologicalComplex.single_obj_X_self _ _ _]
    exact finiteDimensional_koszulPiece_reg p e
  · have : Subsingleton (koszulPiece (singleR1.X j) p e) :=
      ModuleCat.isZero_iff_subsingleton.1 (isZero_koszulGraded_X_of_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 reg j hj) e p)
    infer_instance

theorem finiteDimensional_homology (S : ShortComplex (ModuleCat.{0} ℚ))
    (hS : FiniteDimensional ℚ S.X₂) : FiniteDimensional ℚ S.homology := by
  have h1 : Function.Injective S.iCycles.hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  have : FiniteDimensional ℚ S.cycles := Module.Finite.of_injective S.iCycles.hom h1
  exact Module.Finite.of_surjective S.homologyπ.hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)


theorem gen_pow_ne_zero (m : ℕ) : (gen (0 : Fin 1) : R1) ^ m ≠ 0 := by
  intro h
  have h' := congrArg (SymmetricAlgebra.lift
    ((LinearMap.proj 0 : (Fin 1 → ℚ) →ₗ[ℚ] ℚ).smulRight (Polynomial.X : Polynomial ℚ))) h
  rw [map_pow, map_zero, gen, SymmetricAlgebra.lift_ι_apply] at h'
  simp at h'

theorem range_ι : LinearMap.range (SymmetricAlgebra.ι ℚ (Fin 1 → ℚ)) = ℚ ∙ gen (0 : Fin 1) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hv : v = v 0 • Pi.single 0 1 := by
      ext i
      fin_cases i
      simp
    rw [hv, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨_, rfl⟩

theorem range_ι_pow (m : ℕ) :
    LinearMap.range (SymmetricAlgebra.ι ℚ (Fin 1 → ℚ)) ^ m = ℚ ∙ (gen (0 : Fin 1) : R1) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ m ih =>
    rw [pow_succ, ih, range_ι, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem finrank_grading (i : ℤ) :
    Module.finrank ℚ (SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) i) =
      if 0 ≤ i ∧ i % 2 = 0 then 1 else 0 := by
  split_ifs with h
  · have hi : SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) i =
        ℚ ∙ (gen (0 : Fin 1) : R1) ^ (i / 2).toNat := by
      rw [← range_ι_pow]
      unfold SymmetricAlgebra.doubledIntGrading
      apply le_antisymm
      · exact iSup₂_le fun n hn => by rw [show (i / 2).toNat = n by omega]
      · exact le_iSup₂_of_le (i / 2).toNat (by omega) le_rfl
    rw [hi]
    exact finrank_span_singleton (gen_pow_ne_zero _)
  · have hb : SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) i = ⊥ :=
      le_bot_iff.1 (iSup₂_le fun n hn => by omega)
    rw [hb]
    simp

theorem koszulEnd_reg (i : Fin 1) : koszulEnd reg i = 0 := by
  refine LinearMap.ext fun m => ?_
  change act (gen i ⊗ₜ 1 - 1 ⊗ₜ MulOpposite.op (gen i)) * (show R1 from m) = 0
  rw [map_sub, act_tmul, act_tmul]
  simp only [MulOpposite.unop_one, MulOpposite.unop_op, mul_one, one_mul, sub_self]
  exact zero_mul (show R1 from m)

theorem koszulGraded_reg_d (e : ℤ) (i j : ℕ) : (koszulGraded reg e).d i j = 0 := by
  by_cases h : i + 1 = j
  · subst h
    simp only [koszulGraded, CochainComplex.of_d]
    ext x
    change Module.End.koszulDifferential (koszulEnd reg) i x.1 = 0
    simp [Module.End.koszulDifferential, koszulEnd_reg]
  · exact (koszulGraded reg e).shape i j h

theorem finrank_homology_eq (S : ShortComplex (ModuleCat.{0} ℚ)) (hf : S.f = 0) (hg : S.g = 0) :
    Module.finrank ℚ S.homology = Module.finrank ℚ S.X₂ := by
  have := S.isIso_iCycles hg
  have := S.isIso_homologyπ hf
  exact ((asIso S.homologyπ).symm ≪≫ asIso S.iCycles).toLinearEquiv.finrank_eq

theorem finrank_koszulPiece_reg (p : ℕ) (e : ℤ) :
    Module.finrank ℚ (koszulPiece reg p e) = Nat.choose 1 p *
      Module.finrank ℚ (SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (e + 2 * p)) := by
  let f := (toReg ∘ₗ (SymmetricAlgebra.doubledIntGrading ℚ (Fin 1 → ℚ) (e + 2 * p)).subtype).lTensor
    (⋀[ℚ]^p (Fin 1 → ℚ))
  have hinj : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap _ fun _ _ h => Subtype.ext h
  have heq : koszulPiece reg p e = LinearMap.range f := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨ω, m, hm, rfl⟩
      exact ⟨ω ⊗ₜ ⟨show R1 from m, hm⟩, by simp only [f, LinearMap.lTensor_tmul]; rfl⟩
    · rintro _ ⟨y, rfl⟩
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | tmul ω g =>
        exact Submodule.subset_span ⟨ω, toReg g.1, g.2, by
          simp only [f, LinearMap.lTensor_tmul, LinearMap.comp_apply, Submodule.subtype_apply]⟩
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  rw [heq, LinearMap.finrank_range_of_inj hinj, Module.finrank_tensorProduct,
    exteriorPower.finrank_eq, Module.finrank_fin_fun]

end OneStrandHHH
