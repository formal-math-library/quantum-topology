/-
The self-duality of the vector module of type C.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.CrossingData
import Canon.Lemmas.Tilting.TypeA.DeterminantLine
import Canon.Lemmas.Tilting.TypeC.VectorBraiding

/-!
# The self-duality of the vector module of `𝔰𝔭_(2n)`

The cup and the cap of a braiding datum are a polynomial in the braiding when one follows the
other.  So they are homomorphisms of representations as soon as the braiding is one and the cup
has weight zero, and make the module its own dual.

* `QuantumGroup.TypeCVector.exists_exactPairing`: a module with a basis on which the braiding of a
  datum is a homomorphism is its own dual, with the cup and the cap of the datum.
* `QuantumGroup.TypeCVector.coordinate_rev`: opposite basis vectors have opposite weights.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup.TypeCVector

open ClassicalSeries Matrix FurtherTheory.ClassicalRMatrix

section Pairing

variable {I : Type v} {D : CartanDatum I} {k : Type u} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice D) k ζ)} {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- A module with a basis on which the braiding of a datum is a homomorphism is its own dual, with
the cup and the cap of the datum, if the cup has weight zero. -/
theorem exists_exactPairing [Nonempty ι] (f : Module.Basis ι k M.V) (d : BMW.Datum k k ι)
    (b : M ⊗ M ⟶ M ⊗ M) (hb : b.1 = Matrix.toLin (f.tensorProduct f) (f.tensorProduct f)
      (Matrix.of fun p r => d.X p.1 p.2 r.1 r.2))
    (hC : (∑ i, ∑ j, d.C i j • f i ⊗ₜ[k] f j) ∈
      RestrictedUq.weightSpace (Hopf.tensorRep M.ρ M.ρ) 0) :
    ∃ p : ExactPairing M M,
      p.coevaluation' ≫ p.evaluation' = (1 + (d.a - d.a⁻¹) / (d.q - d.q⁻¹)) • 𝟙 (𝟙_ _) ∧
      p.coevaluation' ≫ b = d.a⁻¹ • p.coevaluation' ∧
      b ≫ p.evaluation' = d.a⁻¹ • p.evaluation' ∧
      b ≫ b = (d.q - d.q⁻¹) • b + 𝟙 (M ⊗ M) -
        ((d.q - d.q⁻¹) * d.a⁻¹) • (p.evaluation' ≫ p.coevaluation') := by
  let ω : M.V ⊗[k] M.V := ∑ i, ∑ j, d.C i j • f i ⊗ₜ[k] f j
  let δ : M.V ⊗[k] M.V →ₗ[k] k := (f.tensorProduct f).constr k fun p => d.D p.1 p.2
  let X : Matrix (ι × ι) (ι × ι) k := Matrix.of fun p r => d.X p.1 p.2 r.1 r.2
  have hδ : ∀ i j, δ (f i ⊗ₜ f j) = d.D i j := fun i j => by
    rw [← Module.Basis.tensorProduct_apply]
    exact Module.Basis.constr_basis ..
  have hω : ω = ∑ p : ι × ι, d.C p.1 p.2 • f.tensorProduct f p := by
    rw [Fintype.sum_prod_type]
    simp only [Module.Basis.tensorProduct_apply, ω]
  have hz : d.q - d.q⁻¹ ≠ 0 := fun h => d.hz (by
    have h1 := mul_inv_cancel₀ d.hq
    linear_combination d.q * h + h1)
  have ha := d.ha
  -- the cup after the cap is a polynomial in the braiding
  have hpoly : δ.smulRight ω = Matrix.toLin (f.tensorProduct f) (f.tensorProduct f)
      ((d.a * (d.q - d.q⁻¹)⁻¹) • (1 + (d.q - d.q⁻¹) • X - X * X)) := by
    have e : (d.a * (d.q - d.q⁻¹)⁻¹) • (1 + (d.q - d.q⁻¹) • X - X * X) =
        Matrix.of fun p r => d.C p.1 p.2 * d.D r.1 r.2 := by
      ext ⟨x, y⟩ ⟨u, v⟩
      have h := d.quad x y u v
      simp only [smul_eq_mul] at h
      rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
      simp only [X, Matrix.of_apply, Prod.mk.injEq, smul_eq_mul]
      rw [h]
      generalize d.q - d.q⁻¹ = z at hz
      field_simp
      ring
    rw [e]
    refine (f.tensorProduct f).ext fun r => ?_
    rw [Matrix.toLin_self, LinearMap.smulRight_apply, Module.Basis.tensorProduct_apply, hδ,
      Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.of_apply, Module.Basis.tensorProduct_apply, smul_smul, mul_comm]
  have hcomm : Hopf.IsRepHom (Hopf.tensorRep M.ρ M.ρ) (Hopf.tensorRep M.ρ M.ρ)
      (δ.smulRight ω) := by
    intro a
    have h : Matrix.toLin (f.tensorProduct f) (f.tensorProduct f) X ∘ₗ Hopf.tensorRep M.ρ M.ρ a =
        Hopf.tensorRep M.ρ M.ρ a ∘ₗ Matrix.toLin (f.tensorProduct f) (f.tensorProduct f) X := by
      rw [← hb]
      exact b.2 a
    rw [hpoly, map_smul, map_sub, map_add, map_smul, Matrix.toLin_one,
      Matrix.toLin_mul (f.tensorProduct f) (f.tensorProduct f) (f.tensorProduct f)]
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.sub_comp, LinearMap.comp_sub,
      LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp, LinearMap.comp_id]
    rw [h, LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, h, LinearMap.comp_assoc]
  -- the cup spans an invariant line
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hω0 : ω ≠ 0 := fun h => by
    have h2 := Fintype.linearIndependent_iff.1 (f.tensorProduct f).linearIndependent _
      (hω.symm.trans h)
    have := d.snake_DC i₀ i₀
    simp [fun i j => h2 (i, j)] at this
  obtain ⟨j₀, hj₀⟩ : ∃ j, d.D i₀ j ≠ 0 := by
    by_contra! h
    have := d.snake_DC i₀ i₀
    simp [h] at this
  have hinv := TypeAVector.rep_eq_counit_smul hC fun a => ⟨(d.D i₀ j₀)⁻¹ *
    δ (Hopf.tensorRep M.ρ M.ρ a (f i₀ ⊗ₜ f j₀)), by
      have h := LinearMap.congr_fun (hcomm a) (f i₀ ⊗ₜ f j₀)
      simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, hδ, map_smul] at h
      rw [mul_smul, h, smul_smul, inv_mul_cancel₀ hj₀, one_smul]⟩
  have hin : Hopf.IsRepHom (Hopf.trivialRep k _) (Hopf.tensorRep M.ρ M.ρ)
      ((LinearMap.id : k →ₗ[k] k).smulRight ω) := fun a => by
    ext
    simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      Hopf.trivialRep_apply, mul_one, one_smul]
    exact (hinv a).symm
  have hout : Hopf.IsRepHom (Hopf.tensorRep M.ρ M.ρ) (Hopf.trivialRep k _) δ := fun a => by
    refine LinearMap.ext fun v => smul_left_injective k hω0 ?_
    have h := LinearMap.congr_fun (hcomm a) v
    simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul] at h
    simp only [LinearMap.comp_apply, Hopf.trivialRep_apply]
    rw [h, hinv, smul_smul, mul_comm]
  -- the zigzag identities
  have hleft : δ.rTensor M.V ∘ₗ (TensorProduct.assoc k M.V M.V M.V).symm.toLinearMap ∘ₗ
      (TensorProduct.mk k M.V (M.V ⊗[k] M.V)).flip ω = TensorProduct.mk k k M.V 1 := by
    refine f.ext fun a => ?_
    change δ.rTensor M.V ((TensorProduct.assoc k M.V M.V M.V).symm (f a ⊗ₜ ω)) = 1 ⊗ₜ f a
    simp only [ω, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, hδ]
    rw [Finset.sum_comm]
    simp only [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, smul_eq_mul, d.snake_DC',
      TensorProduct.ite_tmul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hright : δ.lTensor M.V ∘ₗ (TensorProduct.assoc k M.V M.V M.V).toLinearMap ∘ₗ
      TensorProduct.mk k (M.V ⊗[k] M.V) M.V ω = (TensorProduct.mk k M.V k).flip 1 := by
    refine f.ext fun a => ?_
    change δ.lTensor M.V (TensorProduct.assoc k M.V M.V M.V (ω ⊗ₜ f a)) = f a ⊗ₜ 1
    simp only [ω, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, hδ]
    simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, smul_eq_mul, d.snake_CD,
      TensorProduct.tmul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨{ coevaluation' := ⟨_, hin⟩, evaluation' := ⟨δ, hout⟩,
            coevaluation_evaluation' := Hopf.FDRep.hom_ext (TensorProduct.ext' fun v c => ?_),
            evaluation_coevaluation' := Hopf.FDRep.hom_ext (TensorProduct.ext' fun c v => ?_) },
    Hopf.FDRep.hom_ext (LinearMap.ext_ring ?_), Hopf.FDRep.hom_ext (LinearMap.ext_ring ?_),
    Hopf.FDRep.hom_ext ((f.tensorProduct f).ext fun r => ?_), Hopf.FDRep.hom_ext ?_⟩
  · have h := congrArg (c • ·) (LinearMap.congr_fun hleft v)
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, ← map_smul,
      ← TensorProduct.tmul_smul] at h
    exact h
  · have h := congrArg (c • ·) (LinearMap.congr_fun hright v)
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, ← map_smul,
      TensorProduct.smul_tmul'] at h
    exact h
  · change δ ((1 : k) • ω) = (1 + (d.a - d.a⁻¹) / (d.q - d.q⁻¹)) • (1 : k)
    rw [one_smul, ← d.loop']
    simp only [ω, map_sum, map_smul, hδ, smul_eq_mul]
  · change b.1 ((1 : k) • ω) = d.a⁻¹ • (1 : k) • ω
    rw [one_smul, hb, hω, map_sum, Finset.smul_sum]
    simp only [map_smul, Matrix.toLin_self, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_smul, Fintype.sum_prod_type]
    congr 1
    exact d.twist_cup' p.1 p.2
  · change δ (b.1 (f.tensorProduct f r)) = d.a⁻¹ • δ (f.tensorProduct f r)
    rw [hb, Matrix.toLin_self, map_sum, Fintype.sum_prod_type, Module.Basis.tensorProduct_apply, hδ]
    simp only [map_smul, Module.Basis.tensorProduct_apply, hδ]
    exact d.twist_cap' r.1 r.2
  · change b.1 ∘ₗ b.1 = (d.q - d.q⁻¹) • b.1 + LinearMap.id -
      ((d.q - d.q⁻¹) * d.a⁻¹) • δ.smulRight ω
    rw [hpoly, map_smul, smul_smul, map_sub, map_add, map_smul, Matrix.toLin_one,
      Matrix.toLin_mul (f.tensorProduct f) (f.tensorProduct f) (f.tensorProduct f), hb,
      show (d.q - d.q⁻¹) * d.a⁻¹ * (d.a * (d.q - d.q⁻¹)⁻¹) = 1 by
        generalize d.q - d.q⁻¹ = z at hz
        field_simp, one_smul]
    abel

omit [Algebra ℚ k] in
/-- Two forms of the quadratic relation. -/
theorem quadratic_eq {V : Type*} [AddCommGroup V] [Module k V] {q a : k} (hq : q ≠ 0)
    (x y z : V) : (q - q⁻¹) • x + y - ((q - q⁻¹) * a⁻¹) • z =
      (q + -q⁻¹) • x - (q * -q⁻¹) • y + (a⁻¹ * (q * -q⁻¹) * (q + -q⁻¹)) • z := by
  rw [mul_neg, mul_inv_cancel₀ hq]
  module

/-- **The relations of the crossing in a quotient.**  Suppose that the braiding of an object of a
quotient of the tensor category with itself is the class of the braiding of a datum, and that the
cup has weight zero.  Then the object is its own dual and satisfies the relations of the datum. -/
theorem exists_crossingData [Nonempty ι]
    {P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice D) k ζ))}
    [P.IsMonoidal] {J : TensorIdeal k P.FullSubcategory}
    [BraidedCategory (CategoryTheory.Quotient J.homRel)] {T : P.FullSubcategory}
    (f : Module.Basis ι k T.obj.V) (d : BMW.Datum k k ι) (b : T ⊗ T ⟶ T ⊗ T)
    (hb : b.hom.1 = Matrix.toLin (f.tensorProduct f) (f.tensorProduct f)
      (Matrix.of fun p r => d.X p.1 p.2 r.1 r.2))
    (hβ : J.proj.map b = (β_ (J.proj.obj T) (J.proj.obj T)).hom)
    (hC : (∑ i, ∑ j, d.C i j • f i ⊗ₜ[k] f j) ∈
      RestrictedUq.weightSpace (Hopf.tensorRep T.obj.ρ T.obj.ρ) 0) :
    ∃ _ : ExactPairing (J.proj.obj T) (J.proj.obj T),
      KazhdanWenzl.SelfDual.CrossingData (J.proj.obj T) d.q (-d.q⁻¹) d.a⁻¹
        (1 + (d.a - d.a⁻¹) / (d.q - d.q⁻¹)) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := exists_exactPairing f d b.hom hb hC
  let c : 𝟙_ P.FullSubcategory ⟶ T ⊗ T := ObjectProperty.homMk p.coevaluation'
  let e : T ⊗ T ⟶ 𝟙_ P.FullSubcategory := ObjectProperty.homMk p.evaluation'
  have hz : d.q - d.q⁻¹ ≠ 0 := fun h => d.hz (by
    have h1 := mul_inv_cancel₀ d.hq
    linear_combination d.q * h + h1)
  let pair : ExactPairing (J.proj.obj T) (J.proj.obj T) :=
    { coevaluation' := J.proj.map c
      evaluation' := J.proj.map e
      coevaluation_evaluation' := by
        change J.proj.map (T ◁ c) ≫ J.proj.map (α_ T T T).inv ≫ J.proj.map (e ▷ T) =
          J.proj.map (ρ_ T).hom ≫ J.proj.map (λ_ T).inv
        simp only [← Functor.map_comp]
        exact congrArg J.proj.map (ObjectProperty.hom_ext _ p.coevaluation_evaluation')
      evaluation_coevaluation' := by
        change J.proj.map (c ▷ T) ≫ J.proj.map (α_ T T T).hom ≫ J.proj.map (T ◁ e) =
          J.proj.map (λ_ T).hom ≫ J.proj.map (ρ_ T).inv
        simp only [← Functor.map_comp]
        exact congrArg J.proj.map (ObjectProperty.hom_ext _ p.evaluation_coevaluation') }
  refine ⟨pair,
    { mu_ne_zero := inv_ne_zero d.ha
      mul_sq_eq_one := by
        rw [mul_neg, mul_inv_cancel₀ d.hq]
        norm_num
      loop := ?_
      loop_relation := ?_
      coev_braiding := ?_
      braiding_ev := ?_
      quadratic := ?_ }⟩
  · change J.proj.map c ≫ J.proj.map e = _ • 𝟙 (J.proj.obj (𝟙_ P.FullSubcategory))
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id, ← J.proj.map_smul]
    exact congrArg J.proj.map (ObjectProperty.hom_ext _ h1)
  · have e1 : (d.q - d.q⁻¹) * (1 + (d.a - d.a⁻¹) / (d.q - d.q⁻¹)) =
        d.q - d.q⁻¹ + (d.a - d.a⁻¹) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hz]
    linear_combination (-d.a⁻¹ * (d.q * d.q⁻¹)) * e1 +
      (-d.a⁻¹ * (d.q - d.q⁻¹ + (d.a - d.a⁻¹)) + 1) * mul_inv_cancel₀ d.hq -
        mul_inv_cancel₀ d.ha
  · change J.proj.map c ≫ _ = _ • J.proj.map c
    rw [← hβ, ← J.proj.map_smul]
    exact (J.proj.map_comp _ _).symm.trans (congrArg J.proj.map (ObjectProperty.hom_ext _ h2))
  · change _ ≫ J.proj.map e = _ • J.proj.map e
    rw [← hβ, ← J.proj.map_smul]
    exact (J.proj.map_comp _ _).symm.trans (congrArg J.proj.map (ObjectProperty.hom_ext _ h3))
  · change _ = _ • _ - _ • _ + _ • (J.proj.map e ≫ J.proj.map c)
    have h5 : b ≫ b = (d.q - d.q⁻¹) • b + 𝟙 (T ⊗ T) - ((d.q - d.q⁻¹) * d.a⁻¹) • (e ≫ c) :=
      ObjectProperty.hom_ext _ h4
    have h6 := congrArg J.proj.map h5
    rw [J.proj.map_comp, J.proj.map_sub, J.proj.map_add, J.proj.map_smul, J.proj.map_smul,
      CategoryTheory.Functor.map_id, J.proj.map_comp, hβ] at h6
    exact h6.trans (quadratic_eq d.hq _ _ _)

end Pairing

variable {n : ℕ}

/-- Opposite basis vectors have opposite weights. -/
theorem coordinate_rev (hn : 1 ≤ n) (a : Fin (C.dim n)) :
    coordinate C n a.rev = -coordinate C n a := by
  funext i
  have hd : ((C.cartanDatum n).d i : ℤ) ≠ 0 := by exact_mod_cast ((C.cartanDatum n).d_pos i).ne'
  refine mul_left_cancel₀ hd ?_
  have h : C.vectorWeight n a.rev = -C.vectorWeight n a := funext fun l => by
    simp [ClassicalSeries.vectorWeight, Fin.rev_rev]
  rw [Pi.neg_apply, mul_neg, d_mul_coordinate hn, d_mul_coordinate hn, rootWeightPairing,
    rootWeightPairing, h, dotProduct_neg, mul_neg]

end QuantumGroup.TypeCVector
