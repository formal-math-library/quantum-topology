import Canon.NumberTheory.PAdicHodge.Period.Envelope

universe u v

open CategoryTheory AlgebraicGeometry MonoidalCategory TensorProduct

namespace Module

variable (k : Type u) [CommRing k]

/-- Non-instance: over `R ≠ 0` there is no isomorphism `R ⊗ k ≅ R ⊗ 0`.
Catalogue: nt-con-universal-gl-v-torsor-t-b. -/
theorem isEmpty_isomPoint_of_subsingleton_right (N R : Type u) [AddCommGroup N] [Module k N]
    [Subsingleton N] [CommRing R] [Algebra k R] [Nontrivial R] : IsEmpty (IsomPoint k k N R) := by
  refine ⟨fun x => ?_⟩
  have h0 (y : R ⊗[k] N) : y = 0 := by
    induction y using TensorProduct.induction_on with
    | zero => rfl
    | tmul r n => rw [Subsingleton.elim n 0, tmul_zero]
    | add y z hy hz => rw [hy, hz, add_zero]
  have h := x.inv_hom 1
  rw [h0 (x.hom 1), map_zero] at h
  have h1 := congrArg (TensorProduct.rid k R) h
  rw [map_zero, TensorProduct.rid_tmul, one_smul] at h1
  exact zero_ne_one h1

/-- Non-instance: over `R ≠ 0` there is no isomorphism `R ⊗ 0 ≅ R ⊗ k`.
Catalogue: nt-con-universal-gl-v-torsor-t-b. -/
theorem isEmpty_isomPoint_of_subsingleton_left (M R : Type u) [AddCommGroup M] [Module k M]
    [Subsingleton M] [CommRing R] [Algebra k R] [Nontrivial R] : IsEmpty (IsomPoint k M k R) := by
  refine ⟨fun x => ?_⟩
  have h0 (y : R ⊗[k] M) : y = 0 := by
    induction y using TensorProduct.induction_on with
    | zero => rfl
    | tmul r n => rw [Subsingleton.elim n 0, tmul_zero]
    | add y z hy hz => rw [hy, hz, add_zero]
  have h := x.hom_inv 1
  rw [h0 (x.inv 1), map_zero] at h
  have h1 := congrArg (TensorProduct.rid k R) h
  rw [map_zero, TensorProduct.rid_tmul, one_smul] at h1
  exact zero_ne_one h1

/-- The identity point of `Isom(M, M)` over `R`. -/
noncomputable def idPoint (M R : Type u) [AddCommGroup M] [Module k M] [CommRing R] [Algebra k R] :
    IsomPoint k M M R where
  hom := TensorProduct.mk k R M 1
  inv := TensorProduct.mk k R M 1
  hom_inv n := by simp
  inv_hom m := by simp

/-- Agreement: `Isom(M, N)(R)` is Mathlib's `(R ⊗_k M) ≃ₗ[R] (R ⊗_k N)`, a point `x` going to the
equivalence whose underlying map is `x.hom.liftBaseChange R`.
Catalogue: nt-con-universal-gl-v-torsor-t-b. -/
theorem IsomPoint.exists_equiv_linearEquiv (M N R : Type u) [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [CommRing R] [Algebra k R] :
    ∃ e : IsomPoint k M N R ≃ ((R ⊗[k] M) ≃ₗ[R] (R ⊗[k] N)),
      ∀ x, (e x : R ⊗[k] M →ₗ[R] R ⊗[k] N) = x.hom.liftBaseChange R := by
  have e {P Q : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
      (f : R ⊗[k] P →ₗ[R] R ⊗[k] Q) :
      ((LinearMap.liftBaseChangeEquiv R).symm f).liftBaseChange R = f :=
    (LinearMap.liftBaseChangeEquiv R).apply_symm_apply f
  have comp {P Q : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
      (f : P →ₗ[k] R ⊗[k] Q) (g : Q →ₗ[k] R ⊗[k] P) (h : ∀ q, f.liftBaseChange R (g q) = 1 ⊗ₜ q) :
      f.liftBaseChange R ∘ₗ g.liftBaseChange R = LinearMap.id :=
    (LinearMap.liftBaseChangeEquiv R).symm.injective <| LinearMap.ext fun q => by
      rw [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.liftBaseChangeEquiv_symm_apply,
        LinearMap.comp_apply, LinearMap.liftBaseChange_one_tmul, h, LinearMap.id_apply]
  refine ⟨{ toFun := fun x => LinearEquiv.ofLinearMap (x.hom.liftBaseChange R)
                (x.inv.liftBaseChange R) (comp _ _ x.hom_inv) (comp _ _ x.inv_hom)
            invFun := fun f => ⟨(LinearMap.liftBaseChangeEquiv R).symm f.toLinearMap,
              (LinearMap.liftBaseChangeEquiv R).symm f.symm.toLinearMap, fun n => ?_, fun m => ?_⟩
            left_inv := fun x => IsomPoint.ext
              ((LinearMap.liftBaseChangeEquiv R).symm_apply_apply x.hom)
              ((LinearMap.liftBaseChangeEquiv R).symm_apply_apply x.inv)
            right_inv := fun f => LinearEquiv.toLinearMap_injective (e f.toLinearMap) },
    fun _ => rfl⟩
  · rw [e, LinearMap.liftBaseChangeEquiv_symm_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  · rw [e, LinearMap.liftBaseChangeEquiv_symm_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]

/-- Characterisation: `g ∈ GL_M(R)` moves the identity point to `g⁻¹` (`g • x = x ∘ g⁻¹`).
Catalogue: nt-con-universal-gl-v-torsor-t-b. -/
theorem isomFunctorAction_smul_idPoint (M : Type u) [AddCommGroup M] [Module k M]
    (R : CommAlgCat.{u} k) (g : LinearMap.GeneralLinearGroup R (R ⊗[k] M)) (m : M) :
    IsomPoint.hom ((isomFunctorAction k M M).smul R g (idPoint k M R)) m =
      (↑g⁻¹ : Module.End R (R ⊗[k] M)) (1 ⊗ₜ m) := by
  change ((LinearMap.liftBaseChangeEquiv R).symm ((TensorProduct.mk k R M 1).liftBaseChange R ∘ₗ
    (↑g⁻¹ : Module.End R (R ⊗[k] M)))) m = _
  rw [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply]
  generalize (↑g⁻¹ : Module.End R (R ⊗[k] M)) (1 ⊗ₜ m) = y
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r m' => rw [LinearMap.liftBaseChange_tmul, TensorProduct.mk_apply, smul_tmul', smul_eq_mul,
      mul_one]
  | add y z hy hz => rw [map_add, hy, hz]

end Module

namespace FDRep

open Representation

variable {E : Type u} [Field E] {G : Type v} [Group G] (B : Type u) [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B]

local notation "𝔽" => FixedPoints.subalgebra E B G

/-- Non-instance: the unit condition is not vacuous, `u_𝟙(1) ≠ 0` (over `R = F`, `B ≠ 0`).
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
theorem TensorHom.app_unit_ne_zero [Nontrivial B] (V : FDRep E G) (u : TensorHom B V 𝔽) :
    u.app (𝟙_ _) (1 ⊗ₜ[E] (1 : E)) ≠ 0 := by
  intro h0
  have h := u.map_unit.symm.trans h0
  have h1 : (TensorProduct.lid 𝔽 (periodModule B (𝟙_ (FDRep E G)).ρ)
      ((1 : 𝔽) ⊗ₜ[𝔽] unitPeriod B)).1 = 0 := by
    rw [h, map_zero]
    rfl
  rw [TensorProduct.lid_tmul, one_smul] at h1
  change (1 : B) ⊗ₜ[E] (1 : E) = 0 at h1
  have h2 := congrArg (TensorProduct.rid E B) h1
  rw [TensorProduct.rid_tmul, one_smul, map_zero] at h2
  exact one_ne_zero h2

/-- Characterisation (easiest instance of `u_{W₁ ⊗ W₂} = u_{W₁} ⊗ u_{W₂}`): if `u_{W₁}(w₁) = 0`
then `u_{W₃}(t(w₁ ⊗ w₂)) = 0` for every `G`-map `t : W₁ ⊗ W₂ → W₃`.
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
theorem TensorHom.app_tensor_eq_zero (V : FDRep E G) {R : Type u} [CommRing R] [Algebra 𝔽 R]
    (u : TensorHom B V R) (W₁ W₂ W₃ : (ObjectProperty.tannakianClosure V).FullSubcategory)
    (t : Representation.IntertwiningMap (Representation.tprod W₁.obj.ρ W₂.obj.ρ) W₃.obj.ρ)
    (w₁ : W₁.obj) (w₂ : W₂.obj) (h : u.app W₁ (1 ⊗ₜ w₁) = 0) :
    u.app W₃ (1 ⊗ₜ t (w₁ ⊗ₜ w₂)) = 0 := by
  refine (u.map_tensor W₁ W₂ W₃ t w₁ w₂).trans ?_
  simp only [h, zero_tmul, map_zero]

/-- Characterisation: each component of a point of `Isom^⊗` is an isomorphism
`ω(W) ⊗_E R ≅ η(W) ⊗_F R`.
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
theorem TensorHom.bijective_of_isIso (V : FDRep E G) {R : Type u} [CommRing R] [Algebra 𝔽 R]
    (u : TensorHom B V R) (hu : u.IsIso) (W : (ObjectProperty.tannakianClosure V).FullSubcategory) :
    Function.Bijective ((u.app W).liftBaseChange R) := by
  obtain ⟨p, hp⟩ := hu W
  rw [← hp]
  refine Function.bijective_iff_has_inverse.2 ⟨p.inv.liftBaseChange R, fun y => ?_, fun y => ?_⟩
  · induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r m => rw [LinearMap.liftBaseChange_tmul, LinearMap.map_smul, p.inv_hom, smul_tmul',
        smul_eq_mul, mul_one]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  · induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r n => rw [LinearMap.liftBaseChange_tmul, LinearMap.map_smul, p.hom_inv, smul_tmul',
        smul_eq_mul, mul_one]
    | add y z hy hz => rw [map_add, map_add, hy, hz]

/-- Characterisation: base change along `φ : R → S` preserves `⊗`-isomorphisms, so `Isom^⊗` is a
subfunctor of `Hom^⊗` (the component `(φ ⊗ 1) ∘ u_W` underlies the base change of the point).
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
theorem TensorHom.IsIso.map (V : FDRep E G) {R S : Type u} [CommRing R] [Algebra 𝔽 R]
    [CommRing S] [Algebra 𝔽 S] (φ : R →ₐ[𝔽] S) {u : TensorHom B V R} (hu : u.IsIso) :
    (u.map φ).IsIso := fun W =>
  let ⟨p, hp⟩ := hu W
  ⟨(Module.isomFunctor 𝔽 _ _).map (CommAlgCat.ofHom φ) p,
    congrArg (φ.toLinearMap.rTensor _ ∘ₗ ·) hp⟩

/-- Degenerate: over a zero `F`-algebra `R` every `⊗`-homomorphism is a `⊗`-isomorphism,
`Hom^⊗(ω, η)(0) = Isom^⊗(ω, η)(0)`.
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
theorem TensorHom.isIso_of_subsingleton (V : FDRep E G) {R : Type u} [CommRing R] [Algebra 𝔽 R]
    [Subsingleton R] (u : TensorHom B V R) : u.IsIso := fun W =>
  have := Module.subsingleton R (R ⊗[𝔽] periodModule B W.obj.ρ)
  have := Module.subsingleton R (R ⊗[𝔽] (𝔽 ⊗[E] W.obj))
  ⟨⟨u.app W, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩, rfl⟩

/-- Agreement: `g ∈ G` acts on `B_V` as on `B`.
Catalogue: nt-con-d-b-and-d-b-as-functors-on-rep-g-v. -/
theorem coe_smul_periodAlgebra (V : FDRep E G) (g : G) (x : periodAlgebra B V) :
    ((g • x : periodAlgebra B V) : B) = g • (x : B) :=
  rfl

/-- The inclusion `B_V ⊆ B`, as an `E`-linear map. -/
def periodAlgebraIncl (V : FDRep E G) : periodAlgebra B V →ₗ[E] B where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Agreement: `D_{B_V}(W) = (B_V ⊗ W)^G` lands in `D_B(W) = (B ⊗ W)^G` under `B_V ⊆ B`.
Catalogue: nt-con-d-b-and-d-b-as-functors-on-rep-g-v. -/
theorem rTensor_incl_mem_periodModule (V W : FDRep E G) (x : periodAlgebra B V ⊗[E] W)
    (hx : x ∈ periodModule (periodAlgebra B V) W.ρ) :
    (periodAlgebraIncl B V).rTensor W x ∈ periodModule B W.ρ := by
  intro g
  have key (y : periodAlgebra B V ⊗[E] W) :
      (ofDistribMulAction E G B).tprod W.ρ g ((periodAlgebraIncl B V).rTensor W y) =
        (periodAlgebraIncl B V).rTensor W
          ((ofDistribMulAction E G (periodAlgebra B V)).tprod W.ρ g y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b w => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  rw [key, hx g]

/-- Characterisation: for `W ∈ Rep_V(G)` every `d ∈ D*_B(W)` takes values in `B_V`, i.e. comes from
`D*_{B_V}(W)`.
Catalogue: nt-con-d-b-and-d-b-as-functors-on-rep-g-v. -/
theorem exists_envelopeDualPeriodModule (V W : FDRep E G)
    (hW : ObjectProperty.tannakianClosure V W) (d : dualPeriodModule B W.ρ) :
    ∃ d' : envelopeDualPeriodModule B V W,
      ∀ w, ((d' : W →ₗ[E] periodAlgebra B V) w : B) = (d : W →ₗ[E] B) w :=
  ⟨⟨{ toFun := fun w => ⟨(d : W →ₗ[E] B) w, Algebra.subset_adjoin ⟨W, hW, d, w, rfl⟩⟩
      map_add' := fun w w' => Subtype.ext ((d : W →ₗ[E] B).map_add w w')
      map_smul' := fun c w => Subtype.ext ((d : W →ₗ[E] B).map_smul c w) },
    fun g w => Subtype.ext (d.2 g w)⟩, fun _ => rfl⟩

/-- Degenerate: `D*_{B_V}(W) = 0` when `W = 0`.
Catalogue: nt-con-d-b-and-d-b-as-functors-on-rep-g-v. -/
theorem envelopeDualPeriodModule_eq_bot (V W : FDRep E G) [Subsingleton W] :
    envelopeDualPeriodModule B V W = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun f _ => LinearMap.ext fun w => by
    rw [Subsingleton.elim w 0, map_zero, LinearMap.zero_apply]

namespace AmbientSubcategory

/-- Characterisation: `B_alg` contains the periods of every `B`-admissible object of `Rep(G)`.
Catalogue: nt-con-the-global-torsor-t-b-spec-b-alg-of-isomorphisms-of-fiber-fu. -/
theorem periods_subset_admissiblePeriodAlgebra (R : AmbientSubcategory E G) (W : FDRep E G)
    (hR : R.property W) (hW : FDRep.admissible B W) :
    periods B W.ρ ⊆ R.admissiblePeriodAlgebra B :=
  fun _ hb => Algebra.subset_adjoin ⟨W, hR, hW, hb⟩

/-- Characterisation: `B_alg` is the least `F`-subalgebra containing the periods of the
`B`-admissible objects of `Rep(G)` (periods of non-admissible objects are not required).
Catalogue: nt-con-the-global-torsor-t-b-spec-b-alg-of-isomorphisms-of-fiber-fu. -/
theorem admissiblePeriodAlgebra_le (R : AmbientSubcategory E G) (S : Subalgebra 𝔽 B)
    (h : ∀ W : FDRep E G, R.property W → FDRep.admissible B W → periods B W.ρ ⊆ S) :
    R.admissiblePeriodAlgebra B ≤ S :=
  Algebra.adjoin_le fun _ ⟨W, hR, hW, hb⟩ => h W hR hW hb

/-- Characterisation: `B_alg` is stable under `G`.
Catalogue: nt-con-the-global-torsor-t-b-spec-b-alg-of-isomorphisms-of-fiber-fu. -/
theorem smul_mem_admissiblePeriodAlgebra (R : AmbientSubcategory E G) (g : G) {b : B}
    (hb : b ∈ R.admissiblePeriodAlgebra B) : g • b ∈ R.admissiblePeriodAlgebra B := by
  let φ : B →ₐ[𝔽] B := { MulSemiringAction.toRingHom G B g with commutes' := fun c => c.2 g }
  have hle : R.admissiblePeriodAlgebra B ≤ (R.admissiblePeriodAlgebra B).comap φ := by
    refine Algebra.adjoin_le fun b' hb' => Algebra.subset_adjoin ?_
    obtain ⟨W, hR, hW, d, w, rfl⟩ := hb'
    exact ⟨W, hR, hW, d, W.ρ g w, d.2 g w⟩
  exact hle hb

/-- Agreement: the global torsor is the spectrum of `B_alg`, not of `B`.
Catalogue: nt-con-the-global-torsor-t-b-spec-b-alg-of-isomorphisms-of-fiber-fu. -/
theorem admissiblePeriodTorsor_left (R : AmbientSubcategory E G) :
    (R.admissiblePeriodTorsor B).left = Spec (CommRingCat.of (R.admissiblePeriodAlgebra B)) :=
  rfl

/-- Degenerate: if every `B`-admissible object of `Rep(G)` has trivial `G`-action, all its periods
are `G`-fixed, so `B_alg = F`.
Catalogue: nt-con-the-global-torsor-t-b-spec-b-alg-of-isomorphisms-of-fiber-fu. -/
theorem admissiblePeriodAlgebra_eq_bot (R : AmbientSubcategory E G)
    (h : ∀ W : FDRep E G, R.property W → FDRep.admissible B W → ∀ (g : G) (w : W), W.ρ g w = w) :
    R.admissiblePeriodAlgebra B = ⊥ :=
  eq_bot_iff.2 <| Algebra.adjoin_le fun b ⟨W, hR, hW, d, w, hb⟩ =>
    Algebra.mem_bot.2 ⟨⟨b, fun g => by rw [← hb, ← d.2 g w, h W hR hW g w]⟩, rfl⟩

/-- Characterisation: the action of `G` on `T_B` is a RIGHT action, `x · (gh) = (x · g) · h`, i.e.
`act (g * h) = act g ≫ act h` (a left action, or `g⁻¹` in place of `g`, fails this).
Catalogue: nt-con-the-global-torsor-t-b-spec-b-alg-of-isomorphisms-of-fiber-fu. -/
theorem admissiblePeriodTorsorAct_mul (R : AmbientSubcategory E G) (g h : G) :
    R.admissiblePeriodTorsorAct B (g * h) =
      R.admissiblePeriodTorsorAct B g ≫ R.admissiblePeriodTorsorAct B h := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact mul_smul g h (x : B)

/-- Characterisation: `O(G_B) ⊆ O(G_alg)`, i.e. `G_B` is a quotient of `G_alg`.
Catalogue: nt-def-pro-algebraic-envelope-g-b-relative-to-the-b-admissible-repr. -/
theorem admissibleCoordinateRing_le (R : AmbientSubcategory E G) :
    R.admissibleCoordinateRing B ≤ R.proalgebraicCoordinateRing :=
  iSup_le fun V => le_iSup_of_le (⟨V.1, V.2.1⟩ : {V : FDRep E G // R.property V}) le_rfl

/-- Characterisation: `O(G_B)` is the least subalgebra containing the matrix coefficients of the
`B`-admissible objects of `Rep(G)`.
Catalogue: nt-def-pro-algebraic-envelope-g-b-relative-to-the-b-admissible-repr. -/
theorem admissibleCoordinateRing_le_of (R : AmbientSubcategory E G) (S : Subalgebra E (G → E))
    (h : ∀ V : FDRep E G, R.property V → FDRep.admissible B V → (coefficientMap V).range ≤ S) :
    R.admissibleCoordinateRing B ≤ S :=
  iSup_le fun V => h V.1 V.2.1 V.2.2

/-- Degenerate: if every object of `Rep(G)` is `B`-admissible (e.g. `B = 0`), `G_B = G_alg`.
Catalogue: nt-def-pro-algebraic-envelope-g-b-relative-to-the-b-admissible-repr. -/
theorem admissibleCoordinateRing_eq (R : AmbientSubcategory E G)
    (h : ∀ V : FDRep E G, R.property V → FDRep.admissible B V) :
    R.admissibleCoordinateRing B = R.proalgebraicCoordinateRing :=
  le_antisymm (admissibleCoordinateRing_le B R) <| iSup_le fun V =>
    le_iSup_of_le (⟨V.1, V.2, h V.1 V.2⟩ : {V : FDRep E G // R.property V ∧ FDRep.admissible B V})
      le_rfl

end AmbientSubcategory

end FDRep

namespace Module

/-- Characterisation: a pair `f : M → R ⊗ N`, `g : N → R ⊗ M` satisfying BOTH inverse laws is a
point of `Isom(M, N)(R)`, and the `R`-linear extension of its `hom` is bijective. One law alone is
not enough: with only `g ∘ f = id` (or only `f ∘ g = id`) a point of `Isom(0, k)` (resp.
`Isom(k, 0)`) would exist over every `R`, against `isEmpty_isomPoint_of_subsingleton_left`.
Catalogue: nt-con-universal-gl-v-torsor-t-b. -/
theorem IsomPoint.bijective_liftBaseChange_mk (k M N R : Type u) [CommRing k] [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] [CommRing R] [Algebra k R]
    (f : M →ₗ[k] R ⊗[k] N) (g : N →ₗ[k] R ⊗[k] M)
    (h₁ : ∀ n, f.liftBaseChange R (g n) = 1 ⊗ₜ n) (h₂ : ∀ m, g.liftBaseChange R (f m) = 1 ⊗ₜ m) :
    Function.Bijective ((IsomPoint.mk f g h₁ h₂ : IsomPoint k M N R).hom.liftBaseChange R) := by
  refine Function.bijective_iff_has_inverse.2 ⟨g.liftBaseChange R, fun y => ?_, fun y => ?_⟩
  · induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r m => rw [LinearMap.liftBaseChange_tmul, LinearMap.map_smul, h₂, smul_tmul',
        smul_eq_mul, mul_one]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  · induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r n => rw [LinearMap.liftBaseChange_tmul, LinearMap.map_smul, h₁, smul_tmul',
        smul_eq_mul, mul_one]
    | add y z hy hz => rw [map_add, map_add, hy, hz]

end Module

namespace FDRep.RegularC2

open Representation

variable (E : Type u) [Field E] (G : Type u) [Group G]

/-- The coordinate ring `O(G) = (G → E)` of a finite group, as a type of its own. -/
def RegFun : Type u := G → E

noncomputable instance : CommRing (RegFun E G) := inferInstanceAs (CommRing (G → E))

noncomputable instance : Algebra E (RegFun E G) := inferInstanceAs (Algebra E (G → E))

/-- `G` acts on `O(G)` by right translation, `(g • f)(x) = f(x g)`. -/
instance : MulSemiringAction G (RegFun E G) where
  smul g f := fun x => (show G → E from f) (x * g)
  one_smul _ := funext fun x => by simp only [HSMul.hSMul, mul_one]
  mul_smul _ _ _ := funext fun x => by simp only [HSMul.hSMul, mul_assoc]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

instance : SMulCommClass G E (RegFun E G) where
  smul_comm _ _ _ := rfl

variable {E G}

/-- A function in `O(G)`, as a function `G → E`. -/
abbrev RegFun.app (f : RegFun E G) : G → E := f

theorem RegFun.smul_apply (g : G) (f : RegFun E G) (x : G) :
    RegFun.app (g • f) x = RegFun.app f (x * g) :=
  rfl

variable [DecidableEq G]

/-- The indicator function `δ_h ∈ O(G)`. -/
def delta (h : G) : RegFun E G := (Pi.single h 1 : G → E)

theorem smul_delta (g h : G) : g • (delta h : RegFun E G) = delta (h * g⁻¹) := by
  funext x
  change (Pi.single h 1 : G → E) (x * g) = (Pi.single (h * g⁻¹) 1 : G → E) x
  simp only [Pi.single_apply, eq_mul_inv_iff_mul_eq]

omit [Group G] in
theorem delta_mul_delta (h k : G) :
    (delta h : RegFun E G) * delta k = if h = k then delta h else 0 := by
  funext x
  change (Pi.single h 1 : G → E) x * (Pi.single k 1 : G → E) x = _
  split_ifs with hk
  · subst hk
    change _ = (Pi.single h 1 : G → E) x
    by_cases hx : x = h <;> simp [hx]
  · change _ = (0 : G → E) x
    by_cases hx : x = h
    · subst hx; simp [Ne.symm hk]
    · simp [Pi.single_apply, hx]

variable [Fintype G]

omit [Group G] in
theorem sum_delta : ∑ h, (delta h : RegFun E G) = 1 := by
  funext x
  change (∑ h, (Pi.single h 1 : G → E)) x = 1
  simp [Finset.sum_apply, Pi.single_apply]

variable {V : Type u} [AddCommGroup V] [Module E V]

/-- The trivialisation `w ↦ ∑_h δ_h ⊗ ρ(h⁻¹) w` of `B ⊗_E V`. -/
noncomputable def sec (ρ : Representation E G V) : V →ₗ[E] RegFun E G ⊗[E] V :=
  ∑ h, TensorProduct.mk E (RegFun E G) V (delta h) ∘ₗ ρ h⁻¹

theorem sec_apply (ρ : Representation E G V) (v : V) :
    sec ρ v = ∑ h, delta h ⊗ₜ ρ h⁻¹ v := by
  simp [sec, LinearMap.sum_apply]

theorem sec_map {W : Type u} [AddCommGroup W] [Module E W] {ρ : Representation E G V}
    {σ : Representation E G W} (f : V →ₗ[E] W) (hf : ∀ g v, f (ρ g v) = σ g (f v)) (v : V) :
    f.baseChange (RegFun E G) (sec ρ v) = sec σ (f v) := by
  simp only [sec_apply, map_sum, LinearMap.baseChange_tmul, hf]

theorem sec_of_trivial (ρ : Representation E G V) (hρ : ∀ g v, ρ g v = v) (v : V) :
    sec ρ v = 1 ⊗ₜ v := by
  simp only [sec_apply, hρ, ← sum_tmul, sum_delta]

theorem sec_mul {V₁ V₂ : Type u} [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
    (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂) (v₁ : V₁) (v₂ : V₂) :
    (AlgebraTensorModule.distribBaseChange E (RegFun E G) V₁ V₂).symm
      (sec ρ₁ v₁ ⊗ₜ[RegFun E G] sec ρ₂ v₂) = sec (ρ₁.tprod ρ₂) (v₁ ⊗ₜ v₂) := by
  simp only [sec_apply, sum_tmul, tmul_sum, map_sum,
    AlgebraTensorModule.distribBaseChange_symm_tmul, delta_mul_delta, ite_tmul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Representation.tprod_apply, map_tmul]

local notation "𝔽" => FixedPoints.subalgebra E (RegFun E G) G

omit [DecidableEq G] [Fintype G] in
theorem baseChange_smul {W : Type u} [AddCommGroup W] [Module E W] (f : V →ₗ[E] W) (c : 𝔽)
    (y : RegFun E G ⊗[E] V) : f.baseChange (RegFun E G) (c • y) = c • f.baseChange _ y := by
  rw [← algebraMap_smul (RegFun E G) c y, LinearMap.map_smul, algebraMap_smul]

variable (R : Type u) [CommRing R] [Algebra (FixedPoints.subalgebra E (RegFun E G) G) R]

omit [DecidableEq G] [Fintype G] in
theorem lTensor_one_tmul {P Q : Type u} [AddCommMonoid P] [Module 𝔽 P] [AddCommMonoid Q]
    [Module 𝔽 Q] (φ : P →ₗ[𝔽] Q) (p : P) : φ.lTensor R ((1 : R) ⊗ₜ p) = 1 ⊗ₜ φ p :=
  LinearMap.lTensor_tmul _ _ _ _

omit [DecidableEq G] [Fintype G] in
theorem distrib_one_tmul {P Q : Type u} [AddCommMonoid P] [Module 𝔽 P] [AddCommMonoid Q]
    [Module 𝔽 Q] (p : P) (q : Q) :
    (AlgebraTensorModule.distribBaseChange 𝔽 R P Q).symm (((1 : R) ⊗ₜ p) ⊗ₜ ((1 : R) ⊗ₜ q)) =
      1 ⊗ₜ (p ⊗ₜ q) := by
  rw [AlgebraTensorModule.distribBaseChange_symm_tmul, mul_one]

omit [DecidableEq G] [Fintype G] in
/-- Elements of `F = B^G` are constant functions. -/
theorem fixed_eq_algebraMap (c : 𝔽) : c = algebraMap E 𝔽 (RegFun.app (c : RegFun E G) 1) := by
  refine Subtype.ext (funext fun x => ?_)
  change RegFun.app (c : RegFun E G) x = RegFun.app (c : RegFun E G) 1
  rw [← congrArg (fun f : RegFun E G => RegFun.app f 1) (c.2 x)]
  change RegFun.app (c : RegFun E G) x = RegFun.app (c : RegFun E G) (1 * x)
  rw [one_mul]

/-- Evaluation at `h ∈ G`, `O(G) ⊗_E V → V`. -/
noncomputable def evAt (h : G) : RegFun E G ⊗[E] V →ₗ[E] V :=
  TensorProduct.lid E V ∘ₗ (LinearMap.proj h : (G → E) →ₗ[E] E).rTensor V

omit [Group G] [DecidableEq G] [Fintype G] in
theorem evAt_tmul (h : G) (b : RegFun E G) (v : V) : evAt h (b ⊗ₜ v) = RegFun.app b h • v := rfl

theorem evAt_sec (ρ : Representation E G V) (v : V) : evAt 1 (sec ρ v) = v := by
  rw [sec_apply, map_sum, Finset.sum_eq_single 1]
  · rw [evAt_tmul, inv_one, map_one, Module.End.one_apply]
    change (Pi.single (1 : G) (1 : E) : G → E) 1 • v = v
    rw [Pi.single_eq_same, one_smul]
  · intro h _ hh
    rw [evAt_tmul]
    change (Pi.single h (1 : E) : G → E) 1 • _ = 0
    rw [Pi.single_eq_of_ne (Ne.symm hh), zero_smul]
  · intro h; exact absurd (Finset.mem_univ 1) h

omit [Group G] in
theorem eq_sum_evAt (x : RegFun E G ⊗[E] V) : x = ∑ h, delta h ⊗ₜ evAt h x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, tmul_zero, Finset.sum_const_zero]
  | tmul b v =>
    have hb : RegFun.app b = ∑ h, RegFun.app b h • (Pi.single h 1 : G → E) := by
      ext x
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [show b = ∑ h, RegFun.app b h • delta h from hb]
    rw [sum_tmul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [evAt_tmul, smul_tmul]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, tmul_add, Finset.sum_add_distrib]

omit [DecidableEq G] [Fintype G] in
theorem evAt_one_tprod (ρ : Representation E G V) (g : G) (x : RegFun E G ⊗[E] V) :
    evAt 1 ((ofDistribMulAction E G (RegFun E G)).tprod ρ g x) = ρ g (evAt g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b v =>
    rw [Representation.tprod_apply, map_tmul, evAt_tmul, evAt_tmul, map_smul,
      ofDistribMulAction_apply_apply, RegFun.smul_apply, one_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem sec_mem (ρ : Representation E G V) (v : V) : sec ρ v ∈ periodModule (RegFun E G) ρ := by
  intro g
  rw [sec_apply, map_sum]
  simp only [Representation.tprod_apply, map_tmul, ofDistribMulAction_apply_apply, smul_delta]
  refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun h => ?_
  simp only [Equiv.coe_mulRight, mul_inv_rev, inv_inv, ← Module.End.mul_apply, ← map_mul]

/-- The `F`-linear extension `F ⊗_E V → D_B(V)` of the trivialisation. -/
noncomputable def secBase (ρ : Representation E G V) :
    𝔽 ⊗[E] V →ₗ[𝔽] periodModule (RegFun E G) ρ :=
  ((sec ρ).liftBaseChange 𝔽).codRestrict _ fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul c v => rw [LinearMap.liftBaseChange_tmul]; exact Submodule.smul_mem _ c (sec_mem ρ v)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem secBase_tmul (ρ : Representation E G V) (c : 𝔽) (v : V) :
    (secBase ρ (c ⊗ₜ v) : RegFun E G ⊗[E] V) = c • sec ρ v :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- The components `u_W = 1 ⊗ secBase` of the canonical point over an `F`-algebra `R`. -/
noncomputable def regApp {V : FDRep E G} (W : (ObjectProperty.tannakianClosure V).FullSubcategory) :
    𝔽 ⊗[E] W.obj →ₗ[𝔽] R ⊗[𝔽] periodModule (RegFun E G) W.obj.ρ :=
  TensorProduct.mk 𝔽 R _ 1 ∘ₗ secBase W.obj.ρ

theorem regApp_apply {V : FDRep E G} (W : (ObjectProperty.tannakianClosure V).FullSubcategory)
    (x : 𝔽 ⊗[E] W.obj) : regApp R W x = 1 ⊗ₜ secBase W.obj.ρ x :=
  rfl

theorem regApp_naturality (V : FDRep E G)
    {W W' : (ObjectProperty.tannakianClosure V).FullSubcategory} (f : W ⟶ W') (x : 𝔽 ⊗[E] W.obj) :
    regApp R W' (f.hom.hom.hom.hom.baseChange 𝔽 x) =
      ((FDRep.periodFunctor (RegFun E G) V).map f).hom.lTensor R (regApp R W x) := by
  have h : secBase W'.obj.ρ (f.hom.hom.hom.hom.baseChange 𝔽 x) =
      ((FDRep.periodFunctor (RegFun E G) V).map f).hom (secBase W.obj.ρ x) := by
    apply Subtype.ext
    change _ = f.hom.hom.hom.hom.baseChange (RegFun E G)
      (secBase W.obj.ρ x : RegFun E G ⊗[E] W.obj)
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, ZeroMemClass.coe_zero]
    | tmul c w =>
      have hf : ∀ (g : G) (w : W.obj), f.hom.hom.hom.hom (W.obj.ρ g w) =
          W'.obj.ρ g (f.hom.hom.hom.hom w) := fun g w =>
        congrArg (fun h => h.hom.hom w) (f.hom.comm g)
      rw [LinearMap.baseChange_tmul, secBase_tmul, secBase_tmul, baseChange_smul, sec_map _ hf]
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  rw [regApp_apply, regApp_apply]
  exact (congrArg (TensorProduct.mk 𝔽 R _ 1) h).trans (lTensor_one_tmul R
    ((FDRep.periodFunctor (RegFun E G) V).map f).hom (secBase W.obj.ρ x)).symm

theorem regApp_unit (V : FDRep E G) :
    regApp R (𝟙_ (ObjectProperty.tannakianClosure V).FullSubcategory) (1 ⊗ₜ[E] (1 : E)) =
      1 ⊗ₜ FDRep.unitPeriod (RegFun E G) := by
  rw [regApp_apply]
  refine congrArg (TensorProduct.mk 𝔽 R _ 1) (Subtype.ext ?_)
  rw [secBase_tmul, one_smul, sec_of_trivial _ fun _ _ => rfl]
  rfl

theorem regApp_tensor (V : FDRep E G)
    (W₁ W₂ W₃ : (ObjectProperty.tannakianClosure V).FullSubcategory)
    (t : Representation.IntertwiningMap (Representation.tprod W₁.obj.ρ W₂.obj.ρ) W₃.obj.ρ)
    (w₁ : W₁.obj) (w₂ : W₂.obj) :
    regApp R W₃ (1 ⊗ₜ t (w₁ ⊗ₜ w₂)) =
      (periodModule.map (RegFun E G) t ∘ₗ periodMul (RegFun E G) W₁.obj.ρ W₂.obj.ρ).lTensor R
        ((AlgebraTensorModule.distribBaseChange 𝔽 R _ _).symm
          (regApp R W₁ (1 ⊗ₜ w₁) ⊗ₜ regApp R W₂ (1 ⊗ₜ w₂))) := by
  simp only [regApp_apply]
  rw [distrib_one_tmul (E := E) (G := G), lTensor_one_tmul (E := E) (G := G)]
  refine congrArg (TensorProduct.mk 𝔽 R _ 1) (Subtype.ext ?_)
  change _ = t.toLinearMap.baseChange (RegFun E G)
    ((AlgebraTensorModule.distribBaseChange E (RegFun E G) W₁.obj W₂.obj).symm
      ((secBase W₁.obj.ρ (1 ⊗ₜ w₁) : RegFun E G ⊗[E] W₁.obj) ⊗ₜ[RegFun E G]
        (secBase W₂.obj.ρ (1 ⊗ₜ w₂) : RegFun E G ⊗[E] W₂.obj)))
  rw [secBase_tmul, secBase_tmul, secBase_tmul, one_smul, one_smul, one_smul, sec_mul,
    sec_map t.toLinearMap fun g x => LinearMap.congr_fun (t.isIntertwining' g) x]
  rfl

/-- The canonical point of `Hom^⊗(ω, η)(R)` for `B = O(G)`, `G` finite (`F = B^G = E`):
`u_W(w) = 1 ⊗ ∑_h δ_h ⊗ h⁻¹ w`, the trivialisation of `B ⊗_E W`. -/
noncomputable def regTensorHom (V : FDRep E G) : FDRep.TensorHom (RegFun E G) V R where
  app W := regApp R W
  naturality f x := regApp_naturality R V f x
  map_unit := regApp_unit R V
  map_tensor := regApp_tensor R V

theorem sec_evAt (ρ : Representation E G V) (p : periodModule (RegFun E G) ρ) :
    sec ρ (evAt 1 (p : RegFun E G ⊗[E] V)) = p := by
  have hp (h : G) : ρ h⁻¹ (evAt 1 (p : RegFun E G ⊗[E] V)) = evAt h (p : RegFun E G ⊗[E] V) := by
    have e := evAt_one_tprod ρ h (p : RegFun E G ⊗[E] V)
    rw [p.2 h] at e
    rw [e, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [sec_apply]
  simp only [hp]
  exact (eq_sum_evAt _).symm

/-- `D_B(V) → F ⊗_E V`, `p ↦ 1 ⊗ p(1)`: the inverse of the trivialisation. -/
noncomputable def evBase (ρ : Representation E G V) :
    periodModule (RegFun E G) ρ →ₗ[𝔽] 𝔽 ⊗[E] V where
  toFun p := 1 ⊗ₜ evAt 1 (p : RegFun E G ⊗[E] V)
  map_add' p q := by simp only [Submodule.coe_add, map_add, tmul_add]
  map_smul' c p := by
    rw [fixed_eq_algebraMap c, algebraMap_smul, RingHom.id_apply, algebraMap_smul,
      Submodule.coe_smul_of_tower, map_smul, tmul_smul]

theorem evBase_secBase (ρ : Representation E G V) (m : 𝔽 ⊗[E] V) :
    evBase ρ (secBase ρ m) = m := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c v =>
    have h1 : c ⊗ₜ[E] v = c • ((1 : 𝔽) ⊗ₜ v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul]
    change c • (1 ⊗ₜ evAt 1 (secBase ρ (1 ⊗ₜ v) : RegFun E G ⊗[E] V)) = _
    rw [secBase_tmul, one_smul, evAt_sec]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A point of Fontaine's universal torsor `T_B = Isom(F ⊗_E V, D_B(V))` over an `F`-algebra `R`
for `B = O(G)`: the trivialisation `1 ⊗ v ↦ ∑_h δ_h ⊗ h⁻¹ v`, inverse `p ↦ 1 ⊗ p(1)`. -/
noncomputable def regTorsorPoint (ρ : Representation E G V) :
    Module.IsomPoint 𝔽 (𝔽 ⊗[E] V) (periodModule (RegFun E G) ρ) R where
  hom := TensorProduct.mk 𝔽 R _ 1 ∘ₗ secBase ρ
  inv := TensorProduct.mk 𝔽 R _ 1 ∘ₗ evBase ρ
  hom_inv n := by
    rw [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.liftBaseChange_one_tmul,
      LinearMap.comp_apply, TensorProduct.mk_apply]
    refine congrArg (TensorProduct.mk 𝔽 R _ 1) (Subtype.ext ?_)
    change (secBase ρ (1 ⊗ₜ evAt 1 (n : RegFun E G ⊗[E] V)) : RegFun E G ⊗[E] V) = n
    rw [secBase_tmul, one_smul, sec_evAt]
  inv_hom m := by
    rw [LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.liftBaseChange_one_tmul,
      LinearMap.comp_apply, TensorProduct.mk_apply, evBase_secBase]

/-- The regular representation `ℚ[C₂]` of the cyclic group of order two, as an object of
`FDRep ℚ C₂`. -/
noncomputable abbrev regularRep : FDRep ℚ (Multiplicative (ZMod 2)) :=
  FDRep.of (Representation.ofMulAction ℚ (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))

/-- Inhabitant of `FDRep.TensorHom`: the canonical point of `Hom^⊗(ω, η)(F)` for `G = C₂`,
`E = ℚ`, `B = O(C₂) = ℚ × ℚ` with the swap action, `V = ℚ[C₂]` the regular (two-dimensional,
non-trivial) representation, over the nonzero `F`-algebra `R = F = ℚ`.
Catalogue: nt-not-hom-tensor-and-isom-tensor-functors-tannakian-formalism. -/
noncomputable def tensorC2_prepWitness :
    FDRep.TensorHom (RegFun ℚ (Multiplicative (ZMod 2))) regularRep
      (FixedPoints.subalgebra ℚ (RegFun ℚ (Multiplicative (ZMod 2))) (Multiplicative (ZMod 2))) :=
  regTensorHom _ regularRep

/-- Inhabitant of `Module.IsomPoint`: the `F`-point of Fontaine's universal `GL_V`-torsor
`T_B = Isom(F ⊗_ℚ V, D_B(V))` for `G = C₂`, `E = ℚ`, `B = O(C₂)`, `V = ℚ[C₂]` (both sides
two-dimensional over `F = ℚ`): the trivialisation `1 ⊗ v ↦ δ_1 ⊗ v + δ_σ ⊗ σ v`, with inverse
`p ↦ 1 ⊗ p(1)`.
Catalogue: nt-con-universal-gl-v-torsor-t-b. -/
noncomputable def torsorC2_prepWitness :
    Module.IsomPoint
      (FixedPoints.subalgebra ℚ (RegFun ℚ (Multiplicative (ZMod 2))) (Multiplicative (ZMod 2)))
      (FixedPoints.subalgebra ℚ (RegFun ℚ (Multiplicative (ZMod 2))) (Multiplicative (ZMod 2))
        ⊗[ℚ] regularRep)
      (periodModule (RegFun ℚ (Multiplicative (ZMod 2))) regularRep.ρ)
      (FixedPoints.subalgebra ℚ (RegFun ℚ (Multiplicative (ZMod 2))) (Multiplicative (ZMod 2))) :=
  regTorsorPoint _ regularRep.ρ

end FDRep.RegularC2

