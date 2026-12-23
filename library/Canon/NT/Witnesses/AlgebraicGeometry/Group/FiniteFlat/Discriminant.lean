import Canon.AlgebraicGeometry.Group.FiniteFlat.Discriminant
import Canon.AlgebraicGeometry.Group.FiniteFlat.Discriminant.Sanity
import Mathlib.FieldTheory.RatFunc.Basic

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Group.FiniteFlat.Discriminant

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GroupScheme _root_.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- The spectrum of the group algebra `Γ(S, O_S)[ℤ/n]`, a scheme over `Spec Γ(S, O_S)`.  The group
scheme `μ_n` over `S` is its base change to `S`. -/
abbrev muCoord (S : Scheme.{u}) (n : ℕ) : Scheme.{u} :=
  Spec (.of (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))))

/-- `μ_n` (`n > 0`) over any `S` is finite flat of order `n`. -/
theorem mu_isFiniteFlatOfOrder (n : ℕ) [NeZero n] :
    IsFiniteFlatOfOrder (mu S n).X n := by
  have : Module.Free Γ(S, ⊤) (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))) :=
    .of_equiv (MonoidAlgebra.coeffLinearEquiv _).symm
  have : Module.FinitePresentation Γ(S, ⊤) (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))) :=
    Module.finitePresentation_of_projective _ _
  have hF : IsFinite (muCoord S n ↘ Spec Γ(S, ⊤)) := by
    rw [specOverSpec_over, IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.2 inferInstance
  have hFl : Flat (muCoord S n ↘ Spec Γ(S, ⊤)) := by
    rw [specOverSpec_over, Flat.SpecMap_iff]; exact RingHom.flat_algebraMap_iff.2 inferInstance
  have hP : LocallyOfFinitePresentation (muCoord S n ↘ Spec Γ(S, ⊤)) := by
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.2 inferInstance
  refine ⟨inferInstance, ?_, ?_, ?_, Nat.pos_of_neZero n, fun s => ?_⟩
  · change IsFinite (pullback.snd (muCoord S n ↘ Spec Γ(S, ⊤)) S.toSpecΓ); infer_instance
  · change Flat (pullback.snd (muCoord S n ↘ Spec Γ(S, ⊤)) S.toSpecΓ); infer_instance
  · change LocallyOfFinitePresentation (pullback.snd (muCoord S n ↘ Spec Γ(S, ⊤)) S.toSpecΓ)
    infer_instance
  · change Scheme.Hom.finrank (pullback.snd (muCoord S n ↘ Spec Γ(S, ⊤)) S.toSpecΓ) s = n
    rw [Scheme.Hom.finrank_pullback_snd, specOverSpec_over]
    have := PrimeSpectrum.nontrivial (S.toSpecΓ s)
    refine (Scheme.Hom.finrank_SpecMap_algebraMap Γ(S, ⊤)
      (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))) (S.toSpecΓ s)).trans ?_
    rw [Module.rankAtStalk_eq_finrank_of_free]
    change Module.finrank Γ(S, ⊤) (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))) = n
    rw [(MonoidAlgebra.coeffLinearEquiv Γ(S, ⊤)).finrank_eq, Module.finrank_finsupp_self]
    simp

/-- `∐_A f` preserves the index of a point. -/
theorem sigmaIndex_sigmaMap {X Y : Scheme.{u}} (f : X ⟶ Y) (A : Type u)
    (y : (∐ fun _ : A => X : Scheme.{u})) :
    sigmaIndex Y A ((Limits.Sigma.map fun _ : A => f) y) = sigmaIndex X A y := by
  obtain ⟨⟨a, x⟩, rfl⟩ := (sigmaMk fun _ : A => X).surjective y
  have h1 : (Limits.Sigma.map fun _ : A => f) (sigmaMk _ ⟨a, x⟩) =
      sigmaMk (fun _ : A => Y) ⟨a, f x⟩ := by
    rw [sigmaMk_mk, sigmaMk_mk, ← Scheme.Hom.comp_apply, Sigma.ι_map, Scheme.Hom.comp_apply]
  change ((sigmaMk _).symm _).1 = ((sigmaMk _).symm _).1
  rw [h1, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

/-- `∐_A S ⟶ S` is the base change of `∐_A Spec Γ(S) ⟶ Spec Γ(S)` along `S ⟶ Spec Γ(S)`. -/
theorem isPullback_sigmaDesc (S : Scheme.{u}) (A : Type u) [CommGroup A] :
    IsPullback (Limits.Sigma.map fun _ : A => S.toSpecΓ) (Sigma.desc fun _ : A => 𝟙 S)
      (Sigma.desc fun _ : A => 𝟙 (Spec Γ(S, ⊤))) S.toSpecΓ := by
  have w : Limits.Sigma.map (fun _ : A => S.toSpecΓ) ≫ Sigma.desc (fun _ : A => 𝟙 (Spec Γ(S, ⊤))) =
      Sigma.desc (fun _ : A => 𝟙 S) ≫ S.toSpecΓ := by
    ext a; simp
  let eS {T : Scheme.{u}} (t : T ⟶ S) := (constantRepresentableBy S A).homEquiv (X := Over.mk t)
  let eR {T : Scheme.{u}} (t : T ⟶ Spec Γ(S, ⊤)) :=
    (constantRepresentableBy (Spec Γ(S, ⊤)) A).homEquiv (X := Over.mk t)
  have key {T : Scheme.{u}} (t : T ⟶ S) (g : Over.mk t ⟶ Over.mk (Sigma.desc fun _ : A => 𝟙 S)) :
      eR (t ≫ S.toSpecΓ) (Over.homMk (g.left ≫ Limits.Sigma.map fun _ : A => S.toSpecΓ) (by
        change (g.left ≫ _) ≫ Sigma.desc _ = t ≫ S.toSpecΓ
        rw [Category.assoc, w, ← Category.assoc]
        exact congrArg (· ≫ S.toSpecΓ) (Over.w g))) = eS t g :=
    LocallyConstant.ext fun y => sigmaIndex_sigmaMap _ _ _
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s => ((eS s.snd).symm (eR (s.snd ≫ S.toSpecΓ)
      (Over.homMk s.fst s.condition))).left) (fun s => ?_) (fun s => ?_) (fun s m h1 h2 => ?_))
  · have h := key s.snd ((eS s.snd).symm (eR (s.snd ≫ S.toSpecΓ) (Over.homMk s.fst s.condition)))
    exact congrArg CommaMorphism.left ((eR _).injective (h.trans ((eS s.snd).apply_symm_apply _)))
  · exact Over.w ((eS s.snd).symm _)
  · have h := key s.snd (Over.homMk m h2)
    refine congrArg CommaMorphism.left ((eS s.snd).eq_symm_apply.2 (h.symm.trans ?_))
    congr 1
    ext
    exact h1

/-- The constant group scheme `A_S = ∐_A S` of a finite group is finite over `S`. -/
theorem isFinite_constant_hom (A : Type u) [CommGroup A] [Finite A] :
    IsFinite (constant S A).X.hom := by
  have := Fintype.ofFinite A
  have hdesc : (Sigma.desc fun _ : A => 𝟙 (Spec Γ(S, ⊤))) = sigmaSpec (fun _ : A => Γ(S, ⊤)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (A → Γ(S, ⊤)))) := by
    ext a
    rw [ι_sigmaSpec_assoc, Sigma.ι_desc, ← Spec.map_comp, ← Spec.map_id]
    rfl
  have hF : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (A → Γ(S, ⊤))))) := by
    rw [IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.2 inferInstance
  have hF' : IsFinite (Sigma.desc fun _ : A => 𝟙 (Spec Γ(S, ⊤))) := by
    rw [hdesc]; infer_instance
  change IsFinite (Sigma.desc fun _ : A => 𝟙 S)
  exact MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_sigmaDesc S A) hF'

/-- The coordinate `ζ ∈ Γ(T, O_T)` of a `T`-point of `μ_n` (the image of `[1]`). -/
def muCoordinate {n : ℕ} {T : Over S} (y : T ⟶ (mu S n).X) : Γ(T.left, ⊤) :=
  (baseChangeHomEquiv (CommRingCat.ofHom (algebraMap Γ(S, ⊤)
    (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))))) T y).1.hom
    (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)

/-- `muCoordinate` is the module's `muPointCoord`. -/
theorem muPointCoord_eq {n : ℕ} {T : Over S} (y : T ⟶ (mu S n).X) :
    muPointCoord y = muCoordinate y :=
  rfl

/-- The coordinate of a pulled-back point `g ≫ y` is `Γ(g)` of the coordinate of `y`. -/
theorem muCoordinate_comp {n : ℕ} {T T' : Over S} (g : T' ⟶ T) (y : T ⟶ (mu S n).X) :
    muCoordinate (g ≫ y) = g.left.appTop.hom (muCoordinate y) := by
  change ((ΓSpecIso _).inv ≫ ((g ≫ y).left ≫ pullback.fst _ _).appTop).hom _ =
    g.left.appTop.hom (((ΓSpecIso _).inv ≫ (y.left ≫ pullback.fst _ _).appTop).hom _)
  change ((ΓSpecIso _).inv ≫ (g.left ≫ y.left ≫ pullback.fst _ _).appTop).hom _ = _
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- The coordinate of a `T`-point of `μ_n` is an `n`-th root of unity. -/
theorem muCoordinate_pow {n : ℕ} {T : Over S} (y : T ⟶ (mu S n).X) :
    muCoordinate y ^ n = 1 := by
  unfold muCoordinate
  rw [← map_pow, MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self,
    ofAdd_zero, ← MonoidAlgebra.one_def, map_one]

/-- A `T`-point of `μ_n` (`n > 0`) is determined by its coordinate. -/
theorem muCoordinate_injective {n : ℕ} [NeZero n] {T : Over S}
    {y z : T ⟶ (mu S n).X} (h : muCoordinate y = muCoordinate z) : y = z := by
  apply (baseChangeHomEquiv _ T).injective
  apply Subtype.ext
  apply CommRingCat.hom_ext
  apply MonoidAlgebra.ringHom_ext
  · intro r
    exact (congrArg (fun q => q.hom r) (baseChangeHomEquiv _ T y).2).trans
      (congrArg (fun q => q.hom r) (baseChangeHomEquiv _ T z).2).symm
  · intro m
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, (Multiplicative.ofAdd (1 : ZMod n)) ^ k = m :=
      ⟨(Multiplicative.toAdd m).val, by rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]; rfl⟩
    have hk : MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n) ^ k) (1 : Γ(S, ⊤)) =
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) 1 ^ k := by
      rw [MonoidAlgebra.single_pow, one_pow]
    rw [hk, map_pow, map_pow]
    exact congrArg (· ^ k) h

/-- On a point of `Spec A ×_R Spec A`, the comultiplication sends a grouplike `a` to the product
of its two coordinates. -/
theorem appTop_comul_grouplike {R A : Type u} [CommRing R] [CommRing A]
    [Bialgebra R A] {X : Scheme.{u}}
    (W : X ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))) (a : A)
    (ha : Bialgebra.comulAlgHom R A a = a ⊗ₜ a) :
    ((ΓSpecIso (.of A)).inv ≫ (W ≫ (pullbackSpecIso R A A).hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R A))).appTop).hom a =
      ((ΓSpecIso (.of A)).inv ≫ (W ≫ pullback.fst _ _).appTop).hom a *
      ((ΓSpecIso (.of A)).inv ≫ (W ≫ pullback.snd _ _).appTop).hom a := by
  have hC : (ΓSpecIso (.of A)).inv ≫ (W ≫ (pullbackSpecIso R A A).hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R A))).appTop =
      CommRingCat.ofHom (Bialgebra.comulAlgHom R A) ≫ (ΓSpecIso (.of (A ⊗[R] A))).inv ≫
        (W ≫ (pullbackSpecIso R A A).hom).appTop := by
    rw [← Category.assoc W, Scheme.Hom.comp_appTop, ← ΓSpecIso_inv_naturality_assoc]
  have hL : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] A) ≫
      (ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (W ≫ (pullbackSpecIso R A A).hom).appTop =
      (ΓSpecIso (.of A)).inv ≫ (W ≫ pullback.fst _ _).appTop := by
    rw [ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, Category.assoc,
      pullbackSpecIso_hom_fst]
  have hR : CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A)) ≫
      (ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (W ≫ (pullbackSpecIso R A A).hom).appTop =
      (ΓSpecIso (.of A)).inv ≫ (W ≫ pullback.snd _ _).appTop := by
    rw [ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, Category.assoc,
      pullbackSpecIso_hom_snd]
  rw [hC, ← hL, ← hR]
  change ((ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (W ≫ (pullbackSpecIso R A A).hom).appTop).hom
      (Bialgebra.comulAlgHom R A a) =
    ((ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (W ≫ (pullbackSpecIso R A A).hom).appTop).hom (a ⊗ₜ 1) *
    ((ΓSpecIso (.of (A ⊗[R] A))).inv ≫ (W ≫ (pullbackSpecIso R A A).hom).appTop).hom (1 ⊗ₜ a)
  rw [ha, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The coordinate of a product of `T`-points of `μ_n` is the product of coordinates. -/
theorem muCoordinate_mul {n : ℕ} {T : Over S} (y z : T ⟶ (mu S n).X) :
    muCoordinate (y * z) = muCoordinate y * muCoordinate z := by
  let F := Over.pullback S.toSpecΓ
  let M : Over (Spec Γ(S, ⊤)) := (muCoord S n).asOver (Spec Γ(S, ⊤))
  have hF {M₁ M₂ : Over (Spec Γ(S, ⊤))} (h : M₁ ⟶ M₂) :
      (F.map h).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ h.left := by
    simp only [F, Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  have hy : (y.left ≫ pullback.fst _ _) ≫ M.hom = T.hom ≫ S.toSpecΓ :=
    (Category.assoc _ _ _).trans ((congrArg (y.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.toSpecΓ) (Over.w y))))
  have hz : (z.left ≫ pullback.fst _ _) ≫ M.hom = T.hom ≫ S.toSpecΓ :=
    (Category.assoc _ _ _).trans ((congrArg (z.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.toSpecΓ) (Over.w z))))
  have hW : (lift y z).left ≫ (Functor.LaxMonoidal.μ F M M).left ≫ pullback.fst _ _ =
      pullback.lift (y.left ≫ pullback.fst _ _) (z.left ≫ pullback.fst _ _)
        (hy.trans hz.symm) := by
    apply pullback.hom_ext
    · have h2 : pullback.fst (M ⊗ M).hom S.toSpecΓ ≫ pullback.fst M.hom M.hom =
          (F.map (fst M M)).left ≫ pullback.fst M.hom S.toSpecΓ := (hF (fst M M)).symm
      have h3 := congrArg (fun q => q.left ≫ pullback.fst M.hom S.toSpecΓ)
        (Functor.Monoidal.μ_fst F M M)
      have h4 := congrArg (fun q => q.left ≫ pullback.fst M.hom S.toSpecΓ) (lift_fst y z)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((lift y z).left ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg ((Functor.LaxMonoidal.μ F M M).left ≫ ·) h2).trans
        ((Category.assoc _ _ _).symm.trans h3)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (h4.trans (pullback.lift_fst _ _ _).symm)
    · have h2 : pullback.fst (M ⊗ M).hom S.toSpecΓ ≫ pullback.snd M.hom M.hom =
          (F.map (snd M M)).left ≫ pullback.fst M.hom S.toSpecΓ := (hF (snd M M)).symm
      have h3 := congrArg (fun q => q.left ≫ pullback.fst M.hom S.toSpecΓ)
        (Functor.Monoidal.μ_snd F M M)
      have h4 := congrArg (fun q => q.left ≫ pullback.fst M.hom S.toSpecΓ) (lift_snd y z)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((lift y z).left ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg ((Functor.LaxMonoidal.μ F M M).left ≫ ·) h2).trans
        ((Category.assoc _ _ _).symm.trans h3)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (h4.trans (pullback.lift_snd _ _ _).symm)
  have key : (y * z).left ≫ pullback.fst _ _ =
      pullback.lift (y.left ≫ pullback.fst _ _) (z.left ≫ pullback.fst _ _)
        (hy.trans hz.symm) ≫ μ[M].left := by
    have e : (y * z).left ≫ pullback.fst M.hom S.toSpecΓ = (lift y z).left ≫
        (Functor.LaxMonoidal.μ F M M).left ≫ (F.map μ[M]).left ≫ pullback.fst M.hom S.toSpecΓ :=
      (Category.assoc _ _ _).trans (congrArg ((lift y z).left ≫ ·)
        (Category.assoc (Functor.LaxMonoidal.μ F M M).left (F.map μ[M]).left _))
    refine e.trans ?_
    refine (congrArg ((lift y z).left ≫ (Functor.LaxMonoidal.μ F M M).left ≫ ·) (hF μ[M])).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ μ[M].left) hW)
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  change ((ΓSpecIso _).inv ≫ ((y * z).left ≫ pullback.fst _ _).appTop).hom _ =
    ((ΓSpecIso _).inv ≫ (y.left ≫ pullback.fst _ _).appTop).hom _ *
    ((ΓSpecIso _).inv ≫ (z.left ≫ pullback.fst _ _).appTop).hom _
  rw [key, mul_spec_asOver_spec_left]
  refine (appTop_comul_grouplike (R := Γ(S, ⊤))
    (A := MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))) _ _ ?_).trans ?_
  · simp
  · erw [pullback.lift_fst, pullback.lift_snd]
    rfl

/-- The group homomorphism `ℤ/n → R, m ↦ u^m` of an `n`-th root of unity `u`. -/
def zmodPowHom {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (u : R) (hu : u ^ n = 1) :
    Multiplicative (ZMod n) →* R where
  toFun m := u ^ (Multiplicative.toAdd m).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hu, pow_add]

/-- The `T`-point of `μ_n` with coordinate an `n`-th root of unity `u`. -/
def muPoint {n : ℕ} [NeZero n] (T : Over S) (u : Γ(T.left, ⊤)) (hu : u ^ n = 1) :
    T ⟶ (mu S n).X :=
  (baseChangeHomEquiv (CommRingCat.ofHom (algebraMap Γ(S, ⊤)
    (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))))) T).symm
    ⟨CommRingCat.ofHom (MonoidAlgebra.liftNCRingHom T.hom.appTop.hom (zmodPowHom u hu)
      fun _ _ => Commute.all _ _), by
      ext r
      simp [MonoidAlgebra.coe_algebraMap]⟩

/-- The point `muPoint T u` has coordinate `u`. -/
theorem muCoordinate_muPoint {n : ℕ} [NeZero n] (T : Over S) (u : Γ(T.left, ⊤))
    (hu : u ^ n = 1) : muCoordinate (muPoint T u hu) = u := by
  unfold muCoordinate muPoint
  erw [Equiv.apply_symm_apply]
  simp [zmodPowHom, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hu]

section Split

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ/p`, written multiplicatively, in universe `u`. -/
abbrev ZModP : Type u := Multiplicative (ULift.{u} (ZMod p))

/-- The split extension `N = μ_p × (ℤ/p)_S`, a commutative group scheme of order `p²`. -/
abbrev splitExt (S : Scheme.{u}) : CommGrp (Over S) :=
  ⟨(mu S p).X ⊗ (constant S (ZModP.{u} p)).X⟩

/-- The inclusion `μ_p ↪ μ_p × (ℤ/p)_S`, `ζ ↦ (ζ, 1)`. -/
def splitExtι (S : Scheme.{u}) : (mu S p).X ⟶ (splitExt p S).X :=
  lift (𝟙 _) (toUnit _ ≫ η[(constant S (ZModP.{u} p)).X])

/-- The projection `μ_p × (ℤ/p)_S → (ℤ/p)_S`. -/
def splitExtπ (S : Scheme.{u}) : (splitExt p S).X ⟶ (constant S (ZModP.{u} p)).X :=
  snd _ _

/-- `μ_p ↪ μ_p × (ℤ/p)_S` is an embedding of group schemes: a homomorphism, and a closed
immersion (a section of the separated projection onto `μ_p`, `(ℤ/p)_S` being finite over `S`). -/
theorem isEmbedding_splitExtι (S : Scheme.{u}) : IsEmbedding (splitExtι p S) := by
  have hm : IsMonHom (splitExtι p S) := by unfold splitExtι; infer_instance
  refine ⟨hm, ?_⟩
  have := isFinite_constant_hom (S := S) (ZModP.{u} p)
  have : IsSeparated (fst (mu S p).X (constant S (ZModP.{u} p)).X).left := by
    rw [Over.fst_left]; infer_instance
  have h : (splitExtι p S).left ≫ (fst (mu S p).X (constant S (ZModP.{u} p)).X).left = 𝟙 _ := by
    rw [← Over.comp_left, splitExtι, lift_fst, Over.id_left]
  have : IsClosedImmersion
      ((splitExtι p S).left ≫ (fst (mu S p).X (constant S (ZModP.{u} p)).X).left) := by
    rw [h]; infer_instance
  exact IsClosedImmersion.of_comp _ (fst (mu S p).X (constant S (ZModP.{u} p)).X).left

/-- The embedding `μ_2 ↪ μ_2 × (ℤ/2)` over `Spec ℤ`: the kernel of the split extension of
`(ℤ/2)` by `μ_2`, a closed subgroup scheme of a group scheme of order `4`. -/
theorem isEmbedding_splitExt_two_int : IsEmbedding (splitExtι 2 (Spec (.of ℤ))) :=
  isEmbedding_splitExtι 2 _

end Split

section Kummer

variable (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]

/-- The split extension `0 → μ_p → μ_p × (ℤ/p)_K → (ℤ/p)_K → 0` over a field `K`, of class
`α(N) = [1] ∈ K×/K×ᵖ`: `μ_p = ker π`, and `π⁻¹(1) = μ_p × {1}` is the trivial Kummer torsor
`{x | xᵖ = 1}`, on which `μ_p` acts by multiplication of coordinates. -/
def splitMuExtension : MuExtension K p where
  N := splitExt p (Spec (.of K))
  i := splitExtι p _
  π := splitExtπ p _
  isEmbedding := isEmbedding_splitExtι p _
  isMonHom_π := by unfold splitExtπ; infer_instance
  ker T x hx := by
    refine ⟨x ≫ fst _ _, ?_, fun ζ hζ => ?_⟩
    · refine hom_ext _ _ ?_ ?_
      · rw [Category.assoc, splitExtι, lift_fst, Category.comp_id]
      · have h1 : x ≫ snd _ _ = (1 : T ⟶ (constant (Spec (.of K)) (ZModP.{u} p)).X) := hx
        rw [h1, Category.assoc, splitExtι, lift_snd, ← Hom.one_def, MonObj.comp_one]
    · rw [← hζ, Category.assoc, splitExtι, lift_fst, Category.comp_id]
  alpha := 1
  torsor T :=
    { toFun x := ⟨muCoordinate (x.1 ≫ fst _ _), by
        rw [muCoordinate_pow, Units.val_one, map_one]⟩
      invFun y := ⟨lift (muPoint T y.1 (by simpa using y.2)) (constantOne p T), lift_snd _ _⟩
      left_inv x := Subtype.ext (hom_ext _ _
        (by rw [lift_fst]; exact muCoordinate_injective (muCoordinate_muPoint _ _ _))
        (by rw [lift_snd]; exact x.2.symm))
      right_inv y := Subtype.ext (by
        change muCoordinate (lift _ _ ≫ fst _ _) = y.1
        rw [lift_fst]; exact muCoordinate_muPoint _ _ _) }
  torsor_smul T ζ x hx hx' := by
    change muCoordinate ((ζ ≫ splitExtι p _ * x) ≫ fst _ _) =
      muCoordinate ζ * muCoordinate (x ≫ fst _ _)
    rw [MonObj.mul_comp, Category.assoc, splitExtι, lift_fst, Category.comp_id, muCoordinate_mul]
  torsor_natural g x hx hx' := by
    change muCoordinate ((g ≫ x) ≫ fst _ _) = g.left.appTop.hom (muCoordinate (x ≫ fst _ _))
    rw [Category.assoc, muCoordinate_comp]

/-- The split extension `μ_3 × ℤ/3` over `K = 𝔽_3(t)` (Milne's setting: `K` the fraction field
of the discrete valuation ring `𝔽_3[t]_(t)` of characteristic `p = 3`), of class `α(N) = [1]`. -/
def splitMuExtensionThree : MuExtension (RatFunc (ZMod 3)) 3 :=
  splitMuExtension (RatFunc (ZMod 3)) 3

/-- The split extension has trivial class: `α(N) = 1` in `K×/K×ᵖ`. -/
theorem splitMuExtension_alphaClass : (splitMuExtension K p).alphaClass = 1 :=
  rfl

end Kummer

section Integers

/-- The functor of points `T ↦ LocallyConstant T ℤ` of `ℤ_S`, as a functor to groups. -/
abbrev constIntFunctor : (Over (Spec (.of ℤ)))ᵒᵖ ⥤ GrpCat.{0} :=
  constantFunctor (Spec (.of ℤ)) (Multiplicative ℤ) ⋙ forget₂ CommGrpCat GrpCat

/-- `∐_{n ∈ ℤ} S` represents `T ↦ LocallyConstant T ℤ`. -/
abbrev constIntRepr :
    (constIntFunctor ⋙ forget _).RepresentableBy
      (Over.mk (Sigma.desc fun _ : Multiplicative ℤ => 𝟙 (Spec (.of ℤ)))) :=
  constantRepresentableBy (Spec (.of ℤ)) (Multiplicative ℤ)

/-- The constant group scheme `ℤ_S = ∐_{n ∈ ℤ} S` over `S = Spec ℤ`, not finite over `S`, with
the group law of its functor of points `T ↦ LocallyConstant T ℤ`. -/
def constInt : Grp (Over (Spec (.of ℤ))) :=
  letI := GrpObj.ofRepresentableBy _ constIntFunctor constIntRepr
  ⟨Over.mk (Sigma.desc fun _ : Multiplicative ℤ => 𝟙 (Spec (.of ℤ)))⟩

/-- The range of a coproduct inclusion `X ⟶ ∐_A X` is closed: it is a fibre of the index map. -/
theorem isClosed_range_sigmaι {X : Scheme.{u}} (A : Type u) (a : A) :
    IsClosed (Set.range (Sigma.ι (fun _ : A => X) a)) := by
  have h : Set.range (Sigma.ι (fun _ : A => X) a) = {y | sigmaIndex X A y = a} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      change ((sigmaMk _).symm _).1 = a
      rw [← sigmaMk_mk, Homeomorph.symm_apply_apply]
    · intro hy
      obtain ⟨⟨b, x⟩, rfl⟩ := (sigmaMk fun _ : A => X).surjective y
      change ((sigmaMk _).symm _).1 = a at hy
      rw [Homeomorph.symm_apply_apply] at hy
      subst hy
      exact ⟨x, by rw [sigmaMk_mk]⟩
  rw [h]
  exact (sigmaIndex X A).isLocallyConstant.isClosed_fiber a

/-- A coproduct inclusion `X ⟶ ∐_A X` is a closed immersion (an open immersion with closed
range). -/
theorem isClosedImmersion_sigmaι {X : Scheme.{u}} (A : Type u) (a : A) :
    IsClosedImmersion (Sigma.ι (fun _ : A => X) a) :=
  IsClosedImmersion.of_isPreimmersion _ (isClosed_range_sigmaι A a)

/-- The unit section `S ⟶ ℤ_S` is the inclusion of the copy of `S` indexed by `0`. -/
theorem unit_constInt_left :
    (toUnit (𝟙_ (Over (Spec (.of ℤ)))) ≫ η[constInt.X]).left =
      Sigma.ι (fun _ : Multiplicative ℤ => Spec (.of ℤ)) 1 := by
  let R := constIntRepr
  let Φ := ((yonedaGrpObjIsoOfRepresentableBy _ constIntFunctor R).hom.app
    (op (𝟙_ (Over (Spec (.of ℤ)))))).hom
  have h : toUnit (𝟙_ (Over (Spec (.of ℤ)))) ≫ η[constInt.X] =
      Over.homMk (Sigma.ι (fun _ : Multiplicative ℤ => Spec (.of ℤ)) 1) (Sigma.ι_desc _ _) := by
    apply R.homEquiv.injective
    refine (Φ.map_one).trans (LocallyConstant.ext fun y => ?_)
    change (1 : Multiplicative ℤ) =
      ((sigmaMk _).symm ((Sigma.ι (fun _ : Multiplicative ℤ => Spec (.of ℤ)) 1) y)).1
    rw [← sigmaMk_mk, Homeomorph.symm_apply_apply]
  rw [h]
  rfl

/-- The unit section `S ⟶ ℤ_S` is an embedding of group schemes (not an isomorphism). -/
theorem isEmbedding_unit_constInt :
    IsEmbedding (toUnit (𝟙_ (Over (Spec (.of ℤ)))) ≫ η[constInt.X]) := by
  refine ⟨inferInstance, ?_⟩
  rw [unit_constInt_left]
  exact isClosedImmersion_sigmaι _ _

/-- A homomorphism `j` from a finite group scheme over `Spec ℤ` to `ℤ_S` is trivial: its index
function `φ` has finite range (the source is quasi-compact) and `φ(yⁿ) = φ(y)ⁿ`. -/
theorem eq_one_of_isFinite {H : Over (Spec (.of ℤ))} [GrpObj H] (hH : IsFinite H.hom)
    (j : H ⟶ constInt.X) [IsMonHom j] : j = 1 := by
  let R := constIntRepr
  let Φ := ((yonedaGrpObjIsoOfRepresentableBy _ constIntFunctor R).hom.app (op H)).hom
  have : CompactSpace H.left := QuasiCompact.compactSpace_of_compactSpace H.hom
  let φ : LocallyConstant H.left (Multiplicative ℤ) := R.homEquiv j
  have key (n : ℕ) (y : H.left) : φ (((𝟙 H) ^ n).left y) = φ y ^ n := by
    have h1 : ((𝟙 H) ^ n) ≫ j = j ^ n := by rw [MonObj.pow_comp, Category.id_comp]
    have h2 : (R.homEquiv (j ^ n) : LocallyConstant H.left (Multiplicative ℤ)) = φ ^ n :=
      Φ.map_pow j n
    have h3 : (R.homEquiv (((𝟙 H) ^ n) ≫ j) : LocallyConstant H.left (Multiplicative ℤ)) =
        φ.comap ⟨((𝟙 H) ^ n).left, ((𝟙 H) ^ n).left.continuous⟩ :=
      R.homEquiv_comp _ _
    have h5 : φ.comap ⟨((𝟙 H) ^ n).left, ((𝟙 H) ^ n).left.continuous⟩ = φ ^ n :=
      h3.symm.trans ((congrArg R.homEquiv h1).trans h2)
    exact DFunLike.congr_fun h5 y
  have hφ : φ = 1 := by
    ext y
    by_contra hy
    have ha : Multiplicative.toAdd (φ y) ≠ 0 := fun h0 => hy (toAdd_eq_zero.1 h0)
    have hinj : Function.Injective fun n : ℕ => φ y ^ n := by
      intro m n hmn
      have h := congrArg Multiplicative.toAdd hmn
      simp only [toAdd_pow, nsmul_eq_mul] at h
      exact_mod_cast mul_right_cancel₀ ha h
    apply Set.infinite_range_of_injective hinj
    exact φ.range_finite.subset (by rintro _ ⟨n, rfl⟩; exact ⟨_, key n y⟩)
  apply R.homEquiv.injective
  exact hφ.trans Φ.map_one.symm

/-- The maximal finite subgroup scheme of `ℤ_S` over `S = Spec ℤ` is the trivial group, embedded
by the unit section (not an isomorphism, `ℤ_S` not being finite). Milne's `N_v^f` for the
quasi-finite (not finite) `N = ℤ`: `N^f = 0`, of order `1`. -/
def maximalFiniteSubgroupConstInt : MaximalFiniteSubgroup constInt.X where
  sub := 𝟙_ _
  incl := toUnit _ ≫ η
  isEmbedding := isEmbedding_unit_constInt
  order := 1
  isFiniteFlatOfOrder := isFiniteFlatOfOrder_one_tensorUnit
  maximal H _ j hj hH := by
    have := hj.isMonHom
    refine ⟨toUnit H, ?_⟩
    rw [← Category.assoc, toUnit_unique (toUnit H ≫ toUnit _) (toUnit H),
      eq_one_of_isFinite hH j]
    rfl

/-- The discriminant of the maximal finite subgroup `maximalFiniteSubgroupConstInt` of `ℤ_S` is
`(1)`: the inclusion of the subgroup is an isomorphism. -/
theorem maximalFiniteSubgroupConstInt_discriminant :
    maximalFiniteSubgroupConstInt.discriminant = ⊤ :=
  have : IsIso maximalFiniteSubgroupConstInt.sub.hom := inferInstanceAs (IsIso (𝟙 _))
  MaximalFiniteSubgroup.discriminant_eq_top_of_isIso _

end Integers

end NT.Witnesses.AlgebraicGeometry.Group.FiniteFlat.Discriminant
