import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.Induced
import Canon.Lemmas.Subfactor.CentralVectors
import Canon.Lemmas.Subfactor.BimoduleInduction
import Canon.Lemmas.Subfactor.TensorPowerIterate

/-!
# Central vectors over a subalgebra and over an intermediate algebra

Let `N` be a subalgebra of an algebra `R` with a map `E : R → N` of bimodules over `N` and a
finite dual basis `c`, `cs`. For a bimodule `Y` over `R` the maps from the unit bimodule to
`(R ⊗_N R) ⊗_R Y` correspond to the vectors of `Y` on which the two actions of `N` agree: a
vector `v` gives `∑ j, [c j ⊗ 1] ⊗ v cs j`.

Let moreover `f : R → A` be a map of algebras that carries `N` onto a subalgebra `Q` of `A`.
Then `A ⊗_R ((R ⊗_N R) ⊗_R X) ≅ A ⊗_Q X` for the tensor powers `X` of `A` over `Q`, seen as
bimodules over `R`. Hence the central vectors of `A ⊗_Q ⋯ ⊗_Q A` are the maps from the unit
bimodule to the alternating product of `R ⊗_N R` and `A` over `R`.

## Main results

* `FarTopology.Subfactor.inducedBimod.unitHomEquiv`
* `FarTopology.Subfactor.powerOver.nonempty_iterate_iso`
* `FarTopology.Subfactor.finrank_central_eq_finrank_unit_hom`
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite Subfactor Module ModuleCat.Algebra

universe u

namespace FarTopology.Subfactor

variable {R : Type u} [Ring R] [Algebra ℂ R] {N : Subalgebra ℂ R}

variable (N) in
/-- The vectors of a bimodule over `R` on which the two actions of `N` agree. -/
noncomputable def centralSubmodule (Y : ModuleCat.{u} (R ⊗[ℂ] Rᵐᵒᵖ)) : Submodule ℂ Y where
  carrier := {v | ∀ n ∈ N, ((n : R) ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • v = ((1 : R) ⊗ₜ[ℂ] op n) • v}
  add_mem' := fun hs ht n hn => by rw [smul_add, smul_add, hs n hn, ht n hn]
  zero_mem' := fun n _ => by rw [smul_zero, smul_zero]
  smul_mem' := fun c v hv n hn => by
    rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply, ← mul_smul, ← mul_smul]
    have h1 : ∀ x : R ⊗[ℂ] Rᵐᵒᵖ, x * (algebraMap ℂ R c ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) =
        (algebraMap ℂ R c ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) * x := fun x => by
      rw [← Algebra.TensorProduct.algebraMap_apply]
      exact (Algebra.commutes c x).symm
    rw [h1, h1, mul_smul, mul_smul, hv n hn]

namespace inducedBimod

variable {E : R →ₗ[ℂ] R} (hEN : ∀ x, E x ∈ N) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
  (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) {ι : Type*} [Fintype ι] (c cs : ι → R)
  (hb : ∀ x, ∑ j, c j * E (cs j * x) = x) (hbs : ∀ x, ∑ j, E (x * c j) * cs j = x)

section Retraction

variable (Y : ModuleCat.{u} (R ⊗[ℂ] Rᵐᵒᵖ))

/-- The map `[x ⊗ y] ⊗ w ↦ E (x) y w` of `(R ⊗_N R) ⊗_R Y` to `Y`. -/
noncomputable def retract : (bimodTensor (inducedModule N) Y) →+ Y :=
  bimodTensor.liftAddHom
    (AddMonoidHom.mk' (fun t => DistribSMul.toAddMonoidHom Y (coord hEr 1 t ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)))
      fun t t' => AddMonoidHom.ext fun w => by simp [TensorProduct.add_tmul, add_smul])
    (bimodTensor.base_smul_balanced _ fun t a w => by
      simp [coord_smul_right, ← mul_smul])
    (fun t a w => by simp [coord_smul_right, ← mul_smul])

/-- The retraction on a pure tensor. -/
theorem retract_tmul (t : inducedModule N) (w : Y) :
    retract hEr Y (bimodTensor.tmul t w) = (coord hEr 1 t ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • w :=
  bimodTensor.liftAddHom_tmul _ _ _ t w

/-- The retraction commutes with the right action of `R`. -/
theorem retract_smul_right (a : R) (z : bimodTensor (inducedModule N) Y) :
    retract hEr Y (((1 : R) ⊗ₜ[ℂ] op a) • z) = ((1 : R) ⊗ₜ[ℂ] op a) • retract hEr Y z := by
  induction z using bimodTensor.induction with
  | h t w =>
    rw [bimodTensor.right_smul_tmul, retract_tmul, retract_tmul, ← mul_smul, ← mul_smul]
    simp
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

include hEl in
/-- The retraction commutes with the left action of `N`. -/
theorem retract_smul_mem {n : R} (hn : n ∈ N) (z : bimodTensor (inducedModule N) Y) :
    retract hEr Y ((n ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • z) = (n ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • retract hEr Y z := by
  induction z using bimodTensor.induction with
  | h t w =>
    have h1 : coord hEr (1 * n) t = n * coord hEr 1 t := by
      induction t using induction with
      | h x y => rw [coord_tmul, coord_tmul, one_mul, one_mul, hEl n hn, mul_assoc]
      | hadd s t hs ht => simp only [map_add, mul_add, hs, ht]
    rw [bimodTensor.left_smul_tmul, retract_tmul, retract_tmul, coord_smul_left, h1, ← mul_smul]
    simp
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

include hEN hb in
/-- An element of `(R ⊗_N R) ⊗_R Y` is recovered from the retractions of its left multiples. -/
theorem sum_tmul_retract (z : bimodTensor (inducedModule N) Y) :
    ∑ j, bimodTensor.tmul (tmul N (c j) 1) (retract hEr Y ((cs j ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • z)) = z := by
  induction z using bimodTensor.induction with
  | h t w =>
    conv_rhs => rw [← sum_coord hEN hEr c cs hb t, bimodTensor.sum_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bimodTensor.left_smul_tmul, retract_tmul, coord_smul_left, one_mul,
      ← bimodTensor.tmul_balanced]
  | hadd s t hs ht =>
    simp only [smul_add, map_add, bimodTensor.tmul_add, Finset.sum_add_distrib, hs, ht]

/-- For a vector `v` on which the two actions of `N` agree, `[x ⊗ y] ↦ [x ⊗ 1] ⊗ v y`. -/
noncomputable def expand (v : centralSubmodule N Y) :
    inducedModule N →+ bimodTensor (inducedModule N) Y :=
  lift N (AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => bimodTensor.tmul (tmul N x 1) (((1 : R) ⊗ₜ[ℂ] op y) • (v : Y)))
      fun y y' => by
        rw [MulOpposite.op_add, TensorProduct.tmul_add, add_smul, bimodTensor.tmul_add])
    fun x x' => AddMonoidHom.ext fun y => by simp [add_tmul, bimodTensor.add_tmul])
    fun x n hn y => by
      simp only [AddMonoidHom.mk'_apply]
      rw [tmul_mul_mem N x 1 hn, mul_one,
        show tmul N x n = ((1 : R) ⊗ₜ[ℂ] op n) • tmul N x 1 by rw [smul_tmul]; simp,
        bimodTensor.tmul_balanced, ← mul_smul,
        show (n ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) * ((1 : R) ⊗ₜ[ℂ] op y) =
          ((1 : R) ⊗ₜ[ℂ] op y) * (n ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) by simp,
        mul_smul, v.2 n hn, ← mul_smul]
      simp

/-- The expansion of `v` on a pure tensor. -/
theorem expand_tmul (v : centralSubmodule N Y) (x y : R) :
    expand Y v (tmul N x y) = bimodTensor.tmul (tmul N x 1) (((1 : R) ⊗ₜ[ℂ] op y) • (v : Y)) :=
  lift_tmul N _ _ x y

include hEN hb hbs in
/-- The image of the Casimir element is central. -/
theorem expand_omega_central (v : centralSubmodule N Y) (a : R) :
    (a ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • expand Y v (omega (N := N) c cs) =
      ((1 : R) ⊗ₜ[ℂ] op a) • expand Y v (omega (N := N) c cs) := by
  have hl : ∀ t, (a ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • expand Y v t = expand Y v ((a ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • t) :=
    fun t => by
      induction t using induction with
      | h x y =>
        rw [smul_tmul, expand_tmul, expand_tmul, bimodTensor.left_smul_tmul, smul_tmul]
        simp
      | hadd s t hs ht => rw [map_add, smul_add, hs, ht, ← map_add, ← smul_add]
  have hr : ∀ t, ((1 : R) ⊗ₜ[ℂ] op a) • expand Y v t = expand Y v (((1 : R) ⊗ₜ[ℂ] op a) • t) :=
    fun t => by
      induction t using induction with
      | h x y =>
        rw [smul_tmul, expand_tmul, expand_tmul, bimodTensor.right_smul_tmul, ← mul_smul]
        simp
      | hadd s t hs ht => rw [map_add, smul_add, hs, ht, ← map_add, ← smul_add]
  rw [hl, hr, omega_central hEN c cs hb hbs]

end Retraction

include hEN hEl hEr hb hbs in
/-- **The maps from the unit bimodule to `(R ⊗_N R) ⊗_R Y`** are the vectors of `Y` on which the
two actions of `N` agree. -/
noncomputable def unitHomEquiv (Y : BimodCatB ℂ R) :
    (𝟙_ (BimodCatB ℂ R) ⟶ inducedBimod N ⊗ Y) ≃ₗ[ℂ] centralSubmodule N Y.toModuleCat where
  toFun φ := ⟨retract hEr Y.toModuleCat (φ.hom (regularBimod.equiv ℂ R 1)), fun n hn => by
    rw [← retract_smul_mem hEl hEr _ hn, ← retract_smul_right]
    erw [← map_smul φ.hom, ← map_smul φ.hom]
    rw [regularBimod.smul_equiv, regularBimod.smul_equiv]
    simp⟩
  map_add' φ ψ := Subtype.ext (map_add (retract hEr Y.toModuleCat) _ _)
  map_smul' z φ := Subtype.ext (by
    simp only [RingHom.id_apply, SetLike.val_smul]
    rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply,
      ← retract_smul_mem hEl hEr _ (N.algebraMap_mem z)]
    rfl)
  invFun v := centralHom (expand Y.toModuleCat v (omega (N := N) c cs))
    (expand_omega_central hEN c cs hb hbs Y.toModuleCat v)
  left_inv φ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    obtain ⟨z, rfl⟩ := (regularBimod.equiv ℂ R).surjective z
    have hz : regularBimod.equiv ℂ R z =
        (z ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • regularBimod.equiv ℂ R 1 := by
      rw [regularBimod.smul_equiv]; simp
    rw [hz]
    refine (map_smul _ _ _).trans ((congrArg (_ • ·) ?_).trans (map_smul _ _ _).symm)
    show (centralHom _ _).hom (regularBimod.equiv ℂ R 1) = _
    erw [centralHom_one]
    have hφ : ∀ a : R, (a ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • φ.hom (regularBimod.equiv ℂ R 1) =
        ((1 : R) ⊗ₜ[ℂ] op a) • φ.hom (regularBimod.equiv ℂ R 1) := fun a => by
      erw [← map_smul φ.hom, ← map_smul φ.hom]
      rw [regularBimod.smul_equiv, regularBimod.smul_equiv]
      simp
    conv_rhs => rw [← sum_tmul_retract hEN hEr c cs hb Y.toModuleCat
      (φ.hom (regularBimod.equiv ℂ R 1))]
    rw [omega, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [expand_tmul, hφ (cs j), retract_smul_right]
  right_inv v := by
    refine Subtype.ext ?_
    show retract hEr Y.toModuleCat ((centralHom _ _).hom (regularBimod.equiv ℂ R 1)) = (v : Y)
    rw [centralHom_one, omega, map_sum, map_sum]
    have h1 : ∀ j, retract hEr Y.toModuleCat (expand Y.toModuleCat v (tmul N (c j) (cs j))) =
        ((1 : R) ⊗ₜ[ℂ] op (E (1 * c j) * cs j)) • (v : Y) := fun j => by
      rw [expand_tmul, retract_tmul, coord_tmul, mul_one, ← mul_smul,
        show (E (1 * c j) ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) * ((1 : R) ⊗ₜ[ℂ] op (cs j)) =
          ((1 : R) ⊗ₜ[ℂ] op (cs j)) * (E (1 * c j) ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) by simp,
        mul_smul, v.2 _ (hEN _), ← mul_smul]
      simp
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_smul, ← TensorProduct.tmul_sum,
      ← Finset.op_sum, hbs, op_one, ← Algebra.TensorProduct.one_def, one_smul]

end inducedBimod

/-! ### The tensor powers over the image of the subalgebra -/

variable {A : Type u} [Ring A] [Algebra ℂ A] (Q : Subalgebra ℂ A) (f : R →ₐ[ℂ] A)

/-- The algebra `A` as a bimodule over `R` along `f`. -/
noncomputable abbrev algObject : BimodCatB ℂ R :=
  algBimod f f

/-- The tensor power of `A` over `Q` with `k + 1` factors, as a bimodule over `R`. -/
noncomputable def powerOver (k : ℕ) : BimodCatB ℂ R :=
  (restrictBimod f f).obj (ModuleCat.of (A ⊗[ℂ] Aᵐᵒᵖ) (TensorPowerSucc Q k))

namespace powerOver

/-- The underlying additive group of the tensor power. -/
noncomputable def equiv (k : ℕ) : TensorPowerSucc Q k ≃+ (powerOver Q f k).toModuleCat :=
  AddEquiv.refl _

/-- The actions of `R` on the tensor power are those of `A` along `f`. -/
theorem smul_equiv (k : ℕ) (a : R) (b : Rᵐᵒᵖ) (x : TensorPowerSucc Q k) :
    (a ⊗ₜ[ℂ] b) • equiv Q f k x = equiv Q f k ((f a ⊗ₜ[ℂ] op (f b.unop)) • x) := rfl

/-- The underlying additive group has the same scalar multiplication by `ℂ`. -/
theorem equiv_base_smul (k : ℕ) (c : ℂ) (x : TensorPowerSucc Q k) :
    equiv Q f k (c • x) = c • equiv Q f k x := by
  rw [bimodTensor.base_smul_def (c := c) (x := equiv Q f k x),
    Algebra.TensorProduct.algebraMap_apply, smul_equiv, AlgHom.commutes, unop_one, map_one,
    op_one, ← Algebra.TensorProduct.algebraMap_apply]
  exact congrArg (equiv Q f k) (algebraMap_smul (A ⊗[ℂ] Aᵐᵒᵖ) c x).symm

variable {Q f} (hfN : N.map f = Q)

include hfN in
/-- The central vectors of a tensor power are those of the bimodule over `R`. -/
theorem finrank_central (k : ℕ) :
    finrank ℂ (TensorPowerSucc.central Q k) =
      finrank ℂ (centralSubmodule N (powerOver Q f k).toModuleCat) := by
  let e : TensorPowerSucc Q k ≃ₗ[ℂ] (powerOver Q f k).toModuleCat :=
    { equiv Q f k with map_smul' := fun c x => equiv_base_smul Q f k c x }
  have h : (TensorPowerSucc.central Q k).map (e : _ →ₗ[ℂ] _) =
      centralSubmodule N (powerOver Q f k).toModuleCat := by
    ext z
    obtain ⟨x, rfl⟩ := (equiv Q f k).surjective z
    rw [show equiv Q f k x = e x from rfl, Submodule.mem_map_equiv, e.symm_apply_apply]
    refine ⟨fun hx n hn => ?_, fun hx n => ?_⟩
    · show (n ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • equiv Q f k x = _ • equiv Q f k x
      rw [smul_equiv, smul_equiv, unop_one, map_one, op_one, unop_op]
      exact congrArg (equiv Q f k) (hx ⟨f n, hfN ▸ Subalgebra.mem_map.2 ⟨n, hn, rfl⟩⟩)
    · obtain ⟨m, hm, hmn⟩ := Subalgebra.mem_map.1 (hfN ▸ n.2 : (n : A) ∈ N.map f)
      have := hx m hm
      rw [show e x = equiv Q f k x from rfl, smul_equiv, smul_equiv, unop_one, map_one, op_one,
        unop_op, hmn] at this
      exact (equiv Q f k).injective this
  rw [← h]
  exact (e.submoduleMap _).finrank_eq

/-- The tensor power with one factor is `A`. -/
theorem nonempty_zero_iso : Nonempty (algObject f ≅ powerOver Q f 0) := by
  let g : algBimod f f →+ (powerOver Q f 0).toModuleCat :=
    (equiv Q f 0).toAddMonoidHom.comp ((TensorPowerSucc.zeroEquiv Q).symm.toAddEquiv.toAddMonoidHom
      |>.comp (algBimod.equiv f f).symm.toAddMonoidHom)
  let φ : algBimod f f ⟶ (powerOver Q f 0).toModuleCat :=
    bimodTensor.homOfPure g fun a b x => by
      show equiv Q f 0 ((TensorPowerSucc.zeroEquiv Q).symm ((algBimod.equiv f f).symm _)) =
        (a ⊗ₜ[ℂ] b) • equiv Q f 0 ((TensorPowerSucc.zeroEquiv Q).symm ((algBimod.equiv f f).symm x))
      rw [algBimod.equiv_symm_smul]
      rw [smul_equiv]
      congr 1
      apply (TensorPowerSucc.zeroEquiv Q).injective
      rw [LinearEquiv.apply_symm_apply, TensorPowerSucc.zeroEquiv_tmul_smul]
      simp
  exact ⟨(LinearEquiv.ofBijective φ.hom
    ((equiv Q f 0).bijective.comp ((TensorPowerSucc.zeroEquiv Q).symm.bijective.comp
      (algBimod.equiv f f).symm.bijective))).toModuleIso⟩

section Step

variable (k : ℕ)

/-- The actions on the new first factor and on the last one. -/
theorem cons_tmul_smul (a b m : A) (x : TensorPowerSucc Q k) :
    TensorPowerSucc.cons Q k (a * m) (((1 : A) ⊗ₜ[ℂ] op b) • x) =
      (a ⊗ₜ[ℂ] op b) • TensorPowerSucc.cons Q k m x := by
  induction x using TensorPowerSucc.induction_on with
  | tprod w =>
    rw [TensorPowerSucc.one_tmul_smul_mk_tprod, TensorPowerSucc.cons_mk_tprod,
      TensorPowerSucc.cons_mk_tprod, TensorPowerSucc.tmul_smul_mk_tprod, Fin.update_cons_zero,
      Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, ← Fin.cons_update]
  | add s t hs ht => simp only [smul_add, map_add, hs, ht]

/-- The map `(m, p, q, x) ↦ [m f p ⊗ f q x]`. -/
noncomputable def consSmul (m : A) : R →+ R →+ (powerOver Q f k).toModuleCat →+
    TensorPowerSucc Q (k + 1) :=
  AddMonoidHom.mk' (fun p => AddMonoidHom.mk'
      (fun q => AddMonoidHom.mk'
        (fun x => TensorPowerSucc.cons Q k (m * f p)
          ((equiv Q f k).symm ((q ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • x)))
        fun x y => by rw [smul_add, map_add, map_add])
      fun q q' => AddMonoidHom.ext fun x => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
        rw [TensorProduct.add_tmul, add_smul, map_add, map_add])
    fun p p' => AddMonoidHom.ext fun q => AddMonoidHom.ext fun x => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [map_add, mul_add, TensorPowerSucc.cons_add]

/-- The value of the prepending map on an element of the tensor power. -/
theorem consSmul_apply (m : A) (p q : R) (x : TensorPowerSucc Q k) :
    consSmul k m p q (equiv Q f k x) =
      TensorPowerSucc.cons Q k (m * f p) ((f q ⊗ₜ[ℂ] op (1 : A)) • x) := by
  simp only [consSmul, AddMonoidHom.mk'_apply, smul_equiv, AddEquiv.symm_apply_apply, unop_one,
    map_one]

include hfN in
/-- The prepending map is balanced over `N`. -/
theorem consSmul_mul_mem (m : A) (p n : R) (hn : n ∈ N) (q : R) :
    consSmul (Q := Q) (f := f) k m (p * n) q = consSmul k m p (n * q) :=
  AddMonoidHom.ext fun x => by
    obtain ⟨x, rfl⟩ := (equiv Q f k).surjective x
    rw [consSmul_apply, consSmul_apply, map_mul, ← mul_assoc,
      TensorPowerSucc.cons_mul Q k (m * f p) ⟨f n, hfN ▸ Subalgebra.mem_map.2 ⟨n, hn, rfl⟩⟩,
      ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, map_mul, ← op_mul, one_mul]

/-- The map `[p ⊗ q] ⊗ x ↦ [m f p ⊗ f q x]` for a fixed `m`. -/
noncomputable def stepAux (hfN : N.map f = Q) (m : A) :
    bimodTensor (inducedModule N) (powerOver Q f k).toModuleCat →+ TensorPowerSucc Q (k + 1) :=
  have hbal : ∀ (t : inducedModule N) (r : R) (x : (powerOver Q f k).toModuleCat),
      inducedBimod.lift N (consSmul k m) (consSmul_mul_mem hfN k m)
          (((1 : R) ⊗ₜ[ℂ] op r) • t) x =
        inducedBimod.lift N (consSmul k m) (consSmul_mul_mem hfN k m) t
          ((r ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • x) := fun t r x => by
    obtain ⟨x, rfl⟩ := (equiv Q f k).surjective x
    induction t using inducedBimod.induction with
    | h p q =>
      rw [inducedBimod.smul_tmul, inducedBimod.lift_tmul, inducedBimod.lift_tmul, smul_equiv,
        consSmul_apply, consSmul_apply, ← mul_smul]
      simp
    | hadd s t hs ht => simp only [smul_add, map_add, AddMonoidHom.add_apply, hs, ht]
  bimodTensor.liftAddHom _ (bimodTensor.base_smul_balanced _ hbal) hbal

/-- The step at `m` on a pure tensor. -/
theorem stepAux_tmul (m : A) (p q : R) (x : TensorPowerSucc Q k) :
    stepAux k hfN m (bimodTensor.tmul (inducedBimod.tmul N p q) (equiv Q f k x)) =
      TensorPowerSucc.cons Q k (m * f p) ((f q ⊗ₜ[ℂ] op (1 : A)) • x) := by
  unfold stepAux
  erw [bimodTensor.liftAddHom_tmul, inducedBimod.lift_tmul, consSmul_apply]

/-- The step is additive in `m`. -/
theorem stepAux_add (m m' : A) :
    stepAux (Q := Q) (f := f) k hfN (m + m') = stepAux k hfN m + stepAux k hfN m' := by
  refine AddMonoidHom.ext fun z => ?_
  induction z using bimodTensor.induction with
  | h t x =>
    obtain ⟨x, rfl⟩ := (equiv Q f k).surjective x
    induction t using inducedBimod.induction with
    | h p q =>
      rw [AddMonoidHom.add_apply, stepAux_tmul, stepAux_tmul, stepAux_tmul, add_mul,
        TensorPowerSucc.cons_add]
    | hadd s t hs ht =>
      rw [bimodTensor.add_tmul, map_add, hs, ht, ← map_add]
  | hadd s t hs ht => rw [map_add, hs, ht, ← map_add]

include hfN in
/-- **`A ⊗_R ((R ⊗_N R) ⊗_R X) ≅ A ⊗_Q X`.** -/
theorem nonempty_step_iso : Nonempty
    (algObject f ⊗ (inducedBimod N ⊗ powerOver Q f k) ≅
      powerOver Q f (k + 1)) := by
  let T : ModuleCat.{u} (R ⊗[ℂ] Rᵐᵒᵖ) :=
    bimodTensor (inducedModule N) (powerOver Q f k).toModuleCat
  let F : algBimod f f →+ T →+ (powerOver Q f (k + 1)).toModuleCat := AddMonoidHom.mk'
    (fun m => (equiv Q f (k + 1)).toAddMonoidHom.comp
      (stepAux k hfN ((algBimod.equiv f f).symm m)))
    fun m m' => AddMonoidHom.ext fun z => by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply]
      rw [map_add (algBimod.equiv f f).symm, stepAux_add, AddMonoidHom.add_apply, map_add]
  have hF : ∀ (m : A) (p q : R) (x : TensorPowerSucc Q k),
      F (algBimod.equiv f f m) (bimodTensor.tmul (inducedBimod.tmul N p q) (equiv Q f k x)) =
        equiv Q f (k + 1) (TensorPowerSucc.cons Q k (m * f p) ((f q ⊗ₜ[ℂ] op (1 : A)) • x)) :=
    fun m p q x => by
      show equiv Q f (k + 1) (stepAux k hfN _ _) = _
      rw [AddEquiv.symm_apply_apply, stepAux_tmul]
  let φ : bimodTensor (algBimod f f) T ⟶ (powerOver Q f (k + 1)).toModuleCat :=
    bimodTensor.homOfBalanced F
      (fun m r z => by
        obtain ⟨m, rfl⟩ := (algBimod.equiv f f).surjective m
        rw [algBimod.smul_equiv]
        induction z using bimodTensor.induction with
        | h t x =>
          obtain ⟨x, rfl⟩ := (equiv Q f k).surjective x
          induction t using inducedBimod.induction with
          | h p q =>
            rw [bimodTensor.left_smul_tmul, inducedBimod.smul_tmul, hF, hF]
            simp [mul_assoc]
          | hadd s t hs ht =>
            rw [bimodTensor.add_tmul, map_add, hs, ht, ← map_add, ← smul_add]
        | hadd s t hs ht => rw [map_add, hs, ht, ← map_add, ← smul_add])
      (fun a b m z => by
        obtain ⟨m, rfl⟩ := (algBimod.equiv f f).surjective m
        rw [algBimod.smul_equiv]
        induction z using bimodTensor.induction with
        | h t x =>
          obtain ⟨x, rfl⟩ := (equiv Q f k).surjective x
          induction t using inducedBimod.induction with
          | h p q =>
            rw [bimodTensor.right_smul_tmul, smul_equiv, hF, hF, smul_equiv]
            congr 1
            rw [← cons_tmul_smul, ← mul_smul, ← mul_smul]
            simp [mul_assoc]
          | hadd s t hs ht =>
            rw [bimodTensor.add_tmul, smul_add, map_add, hs, ht, map_add, smul_add]
        | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add])
  have hφ : ∀ m p q x, φ.hom (bimodTensor.tmul (algBimod.equiv f f m)
      (bimodTensor.tmul (inducedBimod.tmul N p q) (equiv Q f k x))) =
      equiv Q f (k + 1) (TensorPowerSucc.cons Q k (m * f p) ((f q ⊗ₜ[ℂ] op (1 : A)) • x)) :=
    fun m p q x => (bimodTensor.homOfBalanced_tmul F _ _ _ _).trans (hF m p q x)
  let o : inducedModule N := inducedBimod.tmul N 1 1
  let G : algBimod Q.val Q.val →+ (powerBimod Q k).toModuleCat →+ bimodTensor (algBimod f f) T :=
    AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
        (fun x => bimodTensor.tmul (algBimod.equiv f f ((algBimod.equiv Q.val Q.val).symm m))
          (bimodTensor.tmul o (equiv Q f k ((powerBimod.equiv Q k).symm x))))
        fun x x' => by rw [map_add, map_add, bimodTensor.tmul_add, bimodTensor.tmul_add])
      fun m m' => AddMonoidHom.ext fun x => by simp [map_add, bimodTensor.add_tmul]
  have hG : ∀ (m : algBimod Q.val Q.val) (n : Q) (x : (powerBimod Q k).toModuleCat),
      G (((1 : Q) ⊗ₜ[ℂ] op n) • m) x = G m ((n ⊗ₜ[ℂ] (1 : (↥Q)ᵐᵒᵖ)) • x) := fun m n x => by
    obtain ⟨m, rfl⟩ := (algBimod.equiv Q.val Q.val).surjective m
    obtain ⟨x, rfl⟩ := (powerBimod.equiv Q k).surjective x
    obtain ⟨n₀, hn₀, hn⟩ := Subalgebra.mem_map.1 (hfN ▸ n.2 : (n : A) ∈ N.map f)
    simp only [G, AddMonoidHom.mk'_apply, algBimod.smul_equiv, powerBimod.smul_equiv,
      AddEquiv.symm_apply_apply]
    have h1 : algBimod.equiv f f ((1 : A) * m * n) =
        ((1 : R) ⊗ₜ[ℂ] op n₀) • algBimod.equiv f f m := by
      rw [algBimod.smul_equiv, ← hn]; simp
    have h2 : inducedBimod.tmul N n₀ 1 = ((1 : R) ⊗ₜ[ℂ] op n₀) • o := by
      rw [inducedBimod.smul_tmul, show n₀ = 1 * n₀ from (one_mul n₀).symm,
        inducedBimod.tmul_mul_mem N 1 1 hn₀]
      simp
    have h3 : (n₀ ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • o = inducedBimod.tmul N n₀ 1 := by
      rw [inducedBimod.smul_tmul]; simp
    simp only [Subalgebra.coe_val, OneMemClass.coe_one, unop_op]
    rw [h1, bimodTensor.tmul_balanced, bimodTensor.left_smul_tmul, h3, h2,
      bimodTensor.tmul_balanced, smul_equiv, hn]
    simp only [unop_one, map_one]
    rfl
  let ψ : TensorPowerSucc Q (k + 1) →+ bimodTensor (algBimod f f) T :=
    (bimodTensor.liftAddHom G (bimodTensor.base_smul_balanced G hG) hG).comp
      (bimodTensor.consEquiv Q k).symm.toLinearMap.toAddMonoidHom
  have hψ : ∀ (m : A) (x : TensorPowerSucc Q k), ψ (TensorPowerSucc.cons Q k m x) =
      bimodTensor.tmul (algBimod.equiv f f m) (bimodTensor.tmul o (equiv Q f k x)) := fun m x => by
    have h : TensorPowerSucc.cons Q k m x = bimodTensor.consEquiv Q k
        (bimodTensor.tmul (algBimod.equiv Q.val Q.val m) (powerBimod.equiv Q k x)) :=
      (bimodTensor.consK_tmul Q k m x).symm
    rw [h]
    simp only [ψ, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rw [bimodTensor.liftAddHom_tmul]
    simp [G]
  have hleft : Function.LeftInverse (fun z => ψ ((equiv Q f (k + 1)).symm z)) φ.hom := fun z => by
    induction z using bimodTensor.induction with
    | h m t =>
      obtain ⟨m, rfl⟩ := (algBimod.equiv f f).surjective m
      induction t using bimodTensor.induction with
      | h t x =>
        obtain ⟨x, rfl⟩ := (equiv Q f k).surjective x
        induction t using inducedBimod.induction with
        | h p q =>
          show ψ ((equiv Q f (k + 1)).symm (φ.hom _)) = _
          rw [hφ, AddEquiv.symm_apply_apply, hψ,
            show algBimod.equiv f f (m * f p) =
              ((1 : R) ⊗ₜ[ℂ] op p) • algBimod.equiv f f m by
                rw [algBimod.smul_equiv]; simp,
            bimodTensor.tmul_balanced, bimodTensor.left_smul_tmul, inducedBimod.smul_tmul,
            show equiv Q f k ((f q ⊗ₜ[ℂ] op (1 : A)) • x) =
              (q ⊗ₜ[ℂ] (1 : Rᵐᵒᵖ)) • equiv Q f k x by rw [smul_equiv]; simp,
            ← bimodTensor.tmul_balanced, inducedBimod.smul_tmul]
          simp
        | hadd s t hs ht =>
          simp only [bimodTensor.add_tmul, bimodTensor.tmul_add, map_add] at hs ht ⊢
          rw [hs, ht]
      | hadd s t hs ht =>
        simp only [bimodTensor.tmul_add, map_add] at hs ht ⊢
        rw [hs, ht]
    | hadd s t hs ht =>
      simp only [map_add] at hs ht ⊢
      rw [hs, ht]
  have hsurj : Function.Surjective φ.hom := fun z => by
    obtain ⟨z, rfl⟩ := (equiv Q f (k + 1)).surjective z
    induction z using TensorPowerSucc.induction_on with
    | tprod w =>
      refine ⟨bimodTensor.tmul (algBimod.equiv f f (w 0)) (bimodTensor.tmul o (equiv Q f k
        (TensorPowerSucc.mk Q k (FreePower.tprod k (Fin.tail w))))), ?_⟩
      rw [hφ, map_one, mul_one, TensorPowerSucc.tmul_smul_mk_tprod, TensorPowerSucc.cons_mk_tprod]
      simp [Fin.cons_self_tail]
    | add s t hs ht =>
      obtain ⟨a, ha⟩ := hs
      obtain ⟨b, hb⟩ := ht
      exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  exact ⟨(LinearEquiv.ofBijective φ.hom ⟨hleft.injective, hsurj⟩).toModuleIso⟩

end Step

include hfN in
/-- The alternating product of `R ⊗_N R` and `A` is `R ⊗_N R` times a tensor power over `Q`. -/
theorem nonempty_iterate_iso (k : ℕ) : Nonempty
    ((fun Y : BimodCatB ℂ R => inducedBimod N ⊗ (algObject f ⊗ Y))^[k + 1]
        (𝟙_ (BimodCatB ℂ R)) ≅ inducedBimod N ⊗ powerOver Q f k) := by
  induction k with
  | zero =>
    obtain ⟨e⟩ := nonempty_zero_iso (Q := Q) (f := f)
    exact ⟨whiskerLeftIso (inducedBimod N) (ρ_ (algObject f) ≪≫ e)⟩
  | succ k ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := nonempty_step_iso (Q := Q) (f := f) hfN k
    rw [Function.iterate_succ_apply']
    exact ⟨whiskerLeftIso (inducedBimod N)
      (whiskerLeftIso (algObject f) e ≪≫ e')⟩

end powerOver

/-- **The central vectors of the tensor power over `Q` with `k + 1` factors** are the maps from
the unit to the alternating product with `k + 1` factors `R ⊗_N R` and as many factors `A`. -/
theorem finrank_central_eq_finrank_unit_hom {Q : Subalgebra ℂ A} {f : R →ₐ[ℂ] A}
    (hfN : N.map f = Q) {E : R →ₗ[ℂ] R} (hEN : ∀ x, E x ∈ N)
    (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x) (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
    {ι : Type*} [Fintype ι] (c cs : ι → R) (hb : ∀ x, ∑ j, c j * E (cs j * x) = x)
    (hbs : ∀ x, ∑ j, E (x * c j) * cs j = x) (k : ℕ) :
    finrank ℂ (TensorPowerSucc.central Q k) = finrank ℂ (𝟙_ (BimodCatB ℂ R) ⟶
      (fun Y : BimodCatB ℂ R => inducedBimod N ⊗ (algObject f ⊗ Y))^[k + 1]
        (𝟙_ (BimodCatB ℂ R))) := by
  obtain ⟨e⟩ := powerOver.nonempty_iterate_iso (Q := Q) (f := f) hfN k
  rw [powerOver.finrank_central hfN,
    ← (inducedBimod.unitHomEquiv hEN hEl hEr c cs hb hbs _).finrank_eq]
  exact (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq.symm

end FarTopology.Subfactor
