import Canon.LanglandsStatement.ExtensionCharacter
import Canon.LanglandsStatement.RootSection
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Basic

/-!
# Differentials along the bundles with fixed torus bundle

A line on the stack of bundles has at most one square root on the bundles with fixed torus bundle,
as these have an affine space as atlas and no invertible functions but the constants.  So the
differentials of a character do not depend on the square root.

## Main results

* `LanglandsStatement.exists_rootSection_iso`: **square roots are isomorphic.**
* `SatakeTheory.MainEquivalence.isDifferentialAlong_rootSection`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement ClassicalLanglands
open DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- Isomorphic modules give isomorphic constant lines. -/
private def constantIso (Y : ClassicalPrestack k) {V V' : ModuleCat.{u} k} [Module.Invertible k V]
    [Module.Invertible k V'] (ε : V ≃ₗ[k] V') :
    StackLine.Iso (StackLine.constant Y V) (StackLine.constant Y V') where
  app a := ε.baseChange k (Y.p.obj a) V V'
  naturality {a b} φ x := by
    change ε.baseChange k (Y.p.obj b) V V' ((Y.p.map φ).hom.toLinearMap.rTensor V x) =
      (Y.p.map φ).hom.toLinearMap.rTensor V' (ε.baseChange k (Y.p.obj a) V V' x)
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s v => rfl
    | add x y hx hy => simp only [map_add, hx, hy]

private theorem constantIso_smul {V V' : ModuleCat.{u} k} [Module.Invertible k V]
    [Module.Invertible k V'] (ε : V ≃ₗ[k] V') (s : kˣ) (a : Y.obj)
    (x : (StackLine.constant Y V).module a) :
    (constantIso Y ((LinearEquiv.smulOfUnit s).trans ε)).app a x =
      algebraMap k (Y.p.obj a) s • (constantIso Y ε).app a x := by
  change ((LinearEquiv.smulOfUnit s).trans ε).baseChange k (Y.p.obj a) V V' x =
    algebraMap k (Y.p.obj a) s • ε.baseChange k (Y.p.obj a) V V' x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul b v =>
    change b ⊗ₜ ε ((s : k) • v) = _
    simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- Isomorphic square roots of the inverse image of a line give isomorphic lifts. -/
private theorem exists_iso_of_lineIso {L : StackLine X} {M M' : StackLine Y}
    {F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory} {i : StackLine.Iso (M.tensor M) (L.pullback F)}
    {i' : StackLine.Iso (M'.tensor M') (L.pullback F)} (θ : StackLine.Iso M M')
    (h : ∀ z (x y : M.module z), i.app z (x ⊗ₜ y) = i'.app z (θ.app z x ⊗ₜ θ.app z y)) :
    ∃ e : ∀ z, (rootSection F i).obj z ≅ (rootSection F i').obj z,
      (∀ z, (e z).hom.point = 𝟙 _) ∧ ∀ ⦃z z' : Y.obj⦄ (g : z ⟶ z'),
        (rootSection F i).map g ≫ (e z').hom = (e z).hom ≫ (rootSection F i').map g := by
  have hid (z : Y.obj) : 𝟙 (Y.p.obj z) =
      eqToHom (F.w_obj z).symm ≫ X.p.map (𝟙 (F.obj z)) ≫ eqToHom (F.w_obj z) := by simp
  have hspan (z : Y.obj) : Submodule.span (Y.p.obj z) (Set.range (θ.app z)) = ⊤ := by
    rw [(θ.app z).surjective.range_eq, Submodule.span_univ]
  let m (z : Y.obj) : (rootSection F i).obj z ⟶ (rootSection F i').obj z :=
    { point := 𝟙 _
      root := transportMap (F.w_obj z) (F.w_obj z) (θ.app z).toLinearMap.toAddMonoidHom
      root_smul := transportMap_smul (F.w_obj z) (F.w_obj z) _ (hid z) (θ.app z).map_smul
      span_range_root := span_transportModule_eq_top (F.w_obj z) _ (hspan z)
      map_square := fun x y => (L.map_id _ _).trans (h z x y) }
  have (z : Y.obj) : IsIso (m z) := by
    have := SquareRootPoint.isStronglyCocartesian (m z)
    have : IsIso ((SquareRootPoint.base L).map (m z)) :=
      inferInstanceAs (IsIso (X.p.map (𝟙 _)))
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (SquareRootPoint.base L)
      ((SquareRootPoint.base L).map (m z)) (m z)
  exact ⟨fun z => asIso (m z), fun z => rfl, fun z z' g => SquareRootPoint.Hom.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm) (AddMonoidHom.ext (θ.naturality g))⟩

/-- Square roots on isomorphic lines differ by an invertible function. -/
private theorem exists_ratio {N M M' : StackLine Y} (i : StackLine.Iso (M.tensor M) N)
    (i' : StackLine.Iso (M'.tensor M') N) (θ : StackLine.Iso M M') :
    ∃ u : ∀ z, Y.p.obj z, (∀ z, IsUnit (u z)) ∧
      (∀ ⦃z z' : Y.obj⦄ (g : z ⟶ z'), (Y.p.map g).hom (u z) = u z') ∧
        ∀ z (x y : M.module z), i'.app z (θ.app z x ⊗ₜ θ.app z y) = u z • i.app z (x ⊗ₜ y) := by
  let ψ (z : Y.obj) : N.module z ≃ₗ[Y.p.obj z] N.module z := (i.app z).symm.trans
    ((TensorProduct.congr (θ.app z) (θ.app z)).trans (i'.app z))
  have h1 (z : Y.obj) (x y : M.module z) :
      ψ z (i.app z (x ⊗ₜ y)) = i'.app z (θ.app z x ⊗ₜ θ.app z y) :=
    congrArg (fun t => i'.app z (TensorProduct.congr (θ.app z) (θ.app z) t))
      ((i.app z).symm_apply_apply _)
  have hN (z : Y.obj) : Function.Bijective (Module.toModuleEnd (Y.p.obj z) (S := Y.p.obj z)
    (N.module z)) := Module.Invertible.toModuleEnd_bijective _ _
  choose u hu using fun z => (hN z).2 (ψ z).toLinearMap
  have hu' (z : Y.obj) (x : N.module z) : u z • x = ψ z x := DFunLike.congr_fun (hu z) x
  refine ⟨u, fun z => ?_, fun z z' g => ?_, fun z x y => (h1 z x y).symm.trans (hu' z _).symm⟩
  · obtain ⟨w, hw⟩ := (hN z).2 (ψ z).symm.toLinearMap
    refine IsUnit.of_mul_eq_one w ((hN z).1 ?_)
    rw [map_mul, map_one, hu, hw]
    ext x
    exact (ψ z).apply_symm_apply x
  · refine (hN z').1 (LinearMap.ext_on (N.span_range_map g) ?_)
    rintro _ ⟨x, rfl⟩
    refine (N.map_smul g (u z) x).symm.trans (((congrArg (N.map g) (hu' z x)).trans ?_).trans
      (hu' z' _).symm)
    obtain ⟨x, rfl⟩ := (i.app z).surjective x
    let p : M.module z ⊗[Y.p.obj z] M.module z →+ N.module z' :=
      (N.map g).comp ((i.app z).trans (ψ z)).toLinearMap.toAddMonoidHom
    let q : M.module z ⊗[Y.p.obj z] M.module z →+ N.module z' :=
      ((ψ z').toLinearMap.toAddMonoidHom.comp (N.map g)).comp (i.app z).toLinearMap.toAddMonoidHom
    suffices ∀ x, p x = q x from this x
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      refine (congrArg (N.map g) (h1 z a b)).trans ((i'.naturality g _).symm.trans ?_)
      refine ((congrArg (i'.app z') (congrArg₂ (· ⊗ₜ ·) (θ.naturality g a).symm
        (θ.naturality g b).symm)).trans (h1 z' _ _).symm).trans (congrArg (ψ z') ?_)
      exact i.naturality g (a ⊗ₜ b)

end LanglandsStatement

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {L : StackLine (bunStack X (hopfGroup k H))}
  {V V' : ModuleCat.{u} k} [Module.Invertible k V] [Module.Invertible k V']
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P X F) V).tensor
    (StackLine.constant (bunUnipotentStack P X F) V)) (L.pullback (bunUnipotentToBunGroup P X F)))
  (i' : StackLine.Iso ((StackLine.constant (bunUnipotentStack P X F) V').tensor
    (StackLine.constant (bunUnipotentStack P X F) V')) (L.pullback (bunUnipotentToBunGroup P X F)))

include hG

/-- Invertible functions on the bundles with fixed torus bundle are constant. -/
private theorem exists_forall_eq_algebraMap {u : ∀ z : BunUnipotentPoint P X F, z.borel.algebra}
    (hu : ∀ z, IsUnit (u z)) (h : ∀ ⦃z z' : BunUnipotentPoint P X F⦄ (g : z ⟶ z'),
      g.borel.map (u z) = u z') : ∃ c : k, c ≠ 0 ∧ ∀ z, u z = algebraMap k _ c := by
  obtain ⟨n, N, a, ha, hpairs⟩ := BunUnipotentPoint.exists_atlasPoint_curve hG P X F
  have h1 {A : CommAlgCat.{u} k} (hA : A = CommAlgCat.of k (MvPolynomial (Fin n) k)) (x : A)
      (hx : IsUnit x) : ∃ c : k, c ≠ 0 ∧ x = algebraMap k _ c := by
    subst hA
    obtain ⟨c, hc, h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hx
    exact ⟨c, hc.ne_zero, h⟩
  obtain ⟨c, hc, hca⟩ := h1 ha (u a) (hu a)
  refine ⟨c, hc, fun z => ?_⟩
  obtain ⟨b, m₁, m₀, x, hx, -⟩ := hpairs z
  obtain ⟨r, ⟨hr, -⟩, -⟩ := hx z.borel.algebra (𝟙 _) 0
  have h2 (y : z.borel.algebra) : r (m₁.borel.map y) = y :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hr) y
  rw [← h2 (u z), h, ← h m₀, hca]
  simp

/-- **Square roots are isomorphic** on the bundles with fixed torus bundle. -/
theorem LanglandsStatement.exists_rootSection_iso :
    ∃ e : ∀ z, (rootSection (bunUnipotentToBunGroup P X F) i).obj z ≅
        (rootSection (bunUnipotentToBunGroup P X F) i').obj z,
      (∀ z, (e z).hom.point = 𝟙 _) ∧ ∀ ⦃z z' : BunUnipotentPoint P X F⦄ (g : z ⟶ z'),
        (rootSection _ i).map g ≫ (e z').hom = (e z).hom ≫ (rootSection _ i').map g := by
  obtain ⟨v⟩ := Module.Invertible.free_iff_linearEquiv.1 (inferInstance : Module.Free k V)
  obtain ⟨v'⟩ := Module.Invertible.free_iff_linearEquiv.1 (inferInstance : Module.Free k V')
  obtain ⟨u, hu, hmap, h⟩ := exists_ratio i i' (constantIso _ (v.trans v'.symm))
  obtain ⟨c, hc, hcu⟩ := exists_forall_eq_algebraMap hG (u := u) hu hmap
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ two_pos
  have hs₀ : s ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hc (by rw [← hs, zero_pow two_ne_zero])
  refine exists_iso_of_lineIso (constantIso _
    ((LinearEquiv.smulOfUnit (Units.mk0 s hs₀)).trans (v.trans v'.symm))) fun z x y => ?_
  let a := algebraMap k ((bunUnipotentStack P X F).p.obj z) s
  have h1 : a * a * u z = 1 := by
    refine (congrArg (a * a * ·) (hcu z)).trans ?_
    change a * a * algebraMap k ((bunUnipotentStack P X F).p.obj z) c = 1
    rw [← map_mul, ← map_mul, ← sq, hs, inv_mul_cancel₀ hc, map_one]
  rw [constantIso_smul, constantIso_smul]
  refine Eq.symm ((congrArg (i'.app z) (TensorProduct.smul_tmul_smul _ _ _ _)).trans
    (((i'.app z).map_smul _ _).trans ((congrArg _ (h z x y)).trans ((smul_smul _ _ _).trans ?_))))
  exact (congrArg (· • i.app z (x ⊗ₜ y)) h1).trans (one_smul _ _)

/-- Differentials of functions do not depend on the square root. -/
theorem SatakeTheory.MainEquivalence.isDifferentialAlong_rootSection
    {ψ ψ' : (bunUnipotentStack P X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
    (hψ : ∀ A, lineValue ψ A = lineValue ψ' A) {x : (squareRootGerbe L).obj} {ξ : Covector x}
    (h : ξ.IsDifferentialAlong (rootSection (bunUnipotentToBunGroup P X F) i) ψ) :
    ξ.IsDifferentialAlong (rootSection (bunUnipotentToBunGroup P X F) i') ψ' := by
  obtain ⟨e, he, hnat⟩ := exists_rootSection_iso hG i i'
  obtain ⟨z, m, hm, h⟩ := h
  refine ⟨z, (e z).inv ≫ m, inferInstance, fun w g D => ?_⟩
  have h1 : (e w).hom ≫ (rootSection (bunUnipotentToBunGroup P X F) i').map g ≫ (e z).inv ≫ m =
      (rootSection (bunUnipotentToBunGroup P X F) i).map g ≫ m := by
    rw [← reassoc_of% (hnat g), Iso.hom_inv_id_assoc]
  have h2 {f f' : (rootSection (bunUnipotentToBunGroup P X F) i).obj w ⟶ x} (hf : f = f')
      (D : tangentVectors ((squareRootGerbe L).p.map f).hom) :
      ξ.toFun f D = ξ.toFun f' ⟨D.1, hf ▸ D.2⟩ := by
    subst hf
    rfl
  rw [← ξ.map_comp (e w).hom, h2 h1]
  refine (h g _).trans (congrArg D.1 ?_)
  have h3 : (squareRootGerbe L).p.map (e w).hom = 𝟙 _ :=
    (congrArg (bunStack X (hopfGroup k H)).p.map (he w)).trans
      (CategoryTheory.Functor.map_id _ _)
  have h4 (χ : (bunUnipotentStack P X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory) :
      (eqToHom ((χ.w_obj w).trans
        ((rootSection (bunUnipotentToBunGroup P X F) i).w_obj w).symm)).hom
          (affineLine.coord k (χ.obj w)) =
        (eqToHom ((rootSection (bunUnipotentToBunGroup P X F) i).w_obj w).symm).hom
          (lineValue χ w) := by
    rw [← eqToHom_trans (χ.w_obj w) ((rootSection _ i).w_obj w).symm]
    rfl
  rw [h4 ψ, hψ, ← h4 ψ', h3]
  rfl
