import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Exists
import Canon.Lemmas.MainEquivalence.DeepBundles.KernelFrame
import Canon.MainEquivalence.AtlasPoint

/-!
# Presentations of the first cohomology of a bundle

A torsor on a curve with two charts and a representation give a family of vector bundles. Sections
over the overlap that span the first cohomology at a point of the parameters span it near this
point, and there their relations with the sections over the charts are free. Every change of the
parameters carries such presentations to presentations.

## Main results

* `MainEquivalence.IsCohomologyPresentation.mapRows`: presentations after a change of the
  parameters.
* `MainEquivalence.exists_isCohomologyPresentation`: presentations near a point.
-/

noncomputable section

universe u

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' R'' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] [CommRing R''] [Algebra k R''] {C : TwoChartCurve k}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {T'' : TwoChartTorsor H C R''} {n : ℕ}
  {c : Fin n → Fin n → H} {a m : ℕ}

/-- The map of sections over a chart is semilinear over the parameters. -/
theorem chart_mapRows_baseSMul {A : Type u} [CommRing A] [Algebra k A] {f : R →ₐ[k] R'}
    {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)}
    (h : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P') (r : R)
    (v : P.rows c) : h.mapRows (r • v) = f r • h.mapRows v := by
  refine (h.mapRows_smul _ _).trans (congrArg (· • h.mapRows v) ?_)
  change Algebra.TensorProduct.map f (AlgHom.id k A) (r ⊗ₜ[k] 1) = f r ⊗ₜ[k] 1
  rw [Algebra.TensorProduct.map_tmul, map_one]

/-- Presentations in terms of sections. -/
theorem isCohomologyPresentation_iff {b : Fin a → T.P.rows c}
    {κ : ((T.P₀.rows c × T.P₁.rows c) × (Fin a → R)) →ₗ[R] (Fin m → R)} :
    IsCohomologyPresentation T c b κ ↔
      Function.Bijective fun p : (T.P₀.rows c × T.P₁.rows c) × (Fin a → R) ↦
        (T.ι₀.mapRows p.1.1 - T.ι₁.mapRows p.1.2 + ∑ j, p.2 j • b j, κ p) := by
  refine (congrArg Function.Bijective (funext fun p ↦ ?_)).to_iff
  refine congrArg (·, κ p) ?_
  rw [LinearMap.coprod_apply, cechBase_zero_apply, Fintype.linearCombination_apply]

/-- Sections over the charts and coefficients after an extension of scalars. -/
theorem exists_cochainsEquiv [Algebra R R'] [IsScalarTower k R R']
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) (a : ℕ) :
    ∃ e : R' ⊗[R] ((T.P₀.rows c × T.P₁.rows c) × (Fin a → R)) ≃ₗ[R']
        (T'.P₀.rows c × T'.P₁.rows c) × (Fin a → R'), ∀ v₀ v₁ y,
      e (1 ⊗ₜ ((v₀, v₁), y)) = ((h.hom₀.mapRows v₀, h.hom₁.mapRows v₁), algebraMap R R' ∘ y) := by
  obtain ⟨e₀, he₀⟩ := h.hom₀.exists_rowsEquiv hc
  obtain ⟨e₁, he₁⟩ := h.hom₁.exists_rowsEquiv hc
  obtain ⟨e, he⟩ := TensorProduct.exists_prodEquiv e₀ e₁ a
  refine ⟨e, fun v₀ v₁ y ↦ ?_⟩
  rw [he, he₀, he₁]
  exact congrArg (·, _) (Prod.ext (one_smul _ _) (one_smul _ _))

/-- The differential of a presentation commutes with a change of the parameters. -/
theorem coprod_mapRows {f : R →ₐ[k] R'} (h : TwoChartTorsor.Hom f T T') (b : Fin a → T.P.rows c)
    (v₀ : T.P₀.rows c) (v₁ : T.P₁.rows c) (y : Fin a → R) :
    (T'.cechBase c 0).coprod (Fintype.linearCombination R' fun i ↦ h.homOverlap.mapRows (b i))
        ((h.hom₀.mapRows v₀, h.hom₁.mapRows v₁), f ∘ y) =
      h.homOverlap.mapRows
        ((T.cechBase c 0).coprod (Fintype.linearCombination R b) ((v₀, v₁), y)) := by
  simp only [LinearMap.coprod_apply, Fintype.linearCombination_apply, map_add, map_sum,
    mapRows_baseSMul, TwoChartTorsor.cechBase_apply, ← h.cech_mapPair]
  rfl

/-- Presentations of a base change come from coordinates for the relations after an extension of
scalars. -/
theorem isCohomologyPresentation_comp_symm [Algebra R R'] [IsScalarTower k R R']
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) {b : Fin a → T.P.rows c}
    {κ : R' ⊗[R] ((T.P₀.rows c × T.P₁.rows c) × (Fin a → R)) →ₗ[R'] (Fin m → R')}
    (hκ : Function.Bijective ((((T.cechBase c 0).coprod
      (Fintype.linearCombination R b)).baseChange R').prod κ))
    {e : R' ⊗[R] ((T.P₀.rows c × T.P₁.rows c) × (Fin a → R)) ≃ₗ[R']
        (T'.P₀.rows c × T'.P₁.rows c) × (Fin a → R')} (he : ∀ v₀ v₁ y,
      e (1 ⊗ₜ ((v₀, v₁), y)) = ((h.hom₀.mapRows v₀, h.hom₁.mapRows v₁), algebraMap R R' ∘ y)) :
    IsCohomologyPresentation T' c (fun i ↦ h.homOverlap.mapRows (b i))
      (κ ∘ₗ e.symm.toLinearMap) := by
  obtain ⟨e', he'⟩ := h.homOverlap.exists_rowsEquiv hc
  refine LinearMap.bijective_prod_comp_symm hκ e e' ?_
  rintro ⟨⟨v₀, v₁⟩, y⟩
  rw [he, he']
  exact (coprod_mapRows h b _ _ _).trans (one_smul _ _).symm

/-- Linear maps of sections and coefficients are determined by their values at the images under a
change of the parameters. -/
theorem linearMap_ext_of_hom (hc : FDComod.IsComatrix (k := k) c) {f : R →ₐ[k] R'}
    (h : TwoChartTorsor.Hom f T T') {S N : Type u} [CommRing S] {g : R' →+* S} [AddCommGroup N]
    [Module S N] {κ κ' : ((T'.P₀.rows c × T'.P₁.rows c) × (Fin a → R')) →ₛₗ[g] N}
    (hκ : ∀ v₀ v₁ y, κ ((h.hom₀.mapRows v₀, h.hom₁.mapRows v₁), f ∘ y) =
      κ' ((h.hom₀.mapRows v₀, h.hom₁.mapRows v₁), f ∘ y)) : κ = κ' := by
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  obtain ⟨e, he⟩ := exists_cochainsEquiv
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T') hc a
  refine LinearMap.ext_of_extension e ?_
  rintro ⟨⟨v₀, v₁⟩, y⟩
  rw [he]
  exact hκ v₀ v₁ y

/-- Presentations after a change of the parameters. -/
theorem IsCohomologyPresentation.mapRows {b : Fin a → T.P.rows c}
    {κ : ((T.P₀.rows c × T.P₁.rows c) × (Fin a → R)) →ₗ[R] (Fin m → R)}
    (hb : IsCohomologyPresentation T c b κ) (hc : FDComod.IsComatrix (k := k) c) {f : R →ₐ[k] R'}
    (h : TwoChartTorsor.Hom f T T') :
    ∃ κ' : ((T'.P₀.rows c × T'.P₁.rows c) × (Fin a → R')) →ₗ[R'] (Fin m → R'),
      IsCohomologyPresentation T' c (fun i ↦ h.homOverlap.mapRows (b i)) κ' ∧
      ∀ v₀ v₁ y, κ' ((h.hom₀.mapRows v₀, h.hom₁.mapRows v₁), f ∘ y) = f ∘ κ ((v₀, v₁), y) := by
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  obtain ⟨e, he⟩ := exists_cochainsEquiv
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T') hc a
  let ε := TensorProduct.piScalarRight R R' R' (Fin m)
  have hκ : Function.Bijective ((((T.cechBase c 0).coprod
      (Fintype.linearCombination R b)).baseChange R').prod (ε.toLinearMap ∘ₗ κ.baseChange R')) :=
    ((LinearEquiv.refl R' _).prodCongr ε).bijective.comp (LinearMap.bijective_prod_baseChange hb)
  refine ⟨_, isCohomologyPresentation_comp_symm
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T') hc hκ he, fun v₀ v₁ y ↦ ?_⟩
  refine (congrArg (ε ∘ κ.baseChange R') (e.symm_apply_eq.2 (he v₀ v₁ y).symm)).trans ?_
  rw [Function.comp_apply, LinearMap.baseChange_tmul, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  exact funext fun j ↦ (Algebra.algebraMap_eq_smul_one _).symm

/-- Coordinates for relations that are carried from a family to two others are carried from the
first of these to the second. -/
theorem relations_mapRows (hc : FDComod.IsComatrix (k := k) c) {f : R →ₐ[k] R'} {g : R' →ₐ[k] R''}
    (h : TwoChartTorsor.Hom f T T') (h' : TwoChartTorsor.Hom g T' T'')
    {κ : (T.P₀.rows c × T.P₁.rows c) × (Fin a → R) → (Fin m → R)}
    {κ' : ((T'.P₀.rows c × T'.P₁.rows c) × (Fin a → R')) →ₗ[R'] (Fin m → R')}
    {κ'' : ((T''.P₀.rows c × T''.P₁.rows c) × (Fin a → R'')) →ₗ[R''] (Fin m → R'')}
    (hκ' : ∀ v₀ v₁ y, κ' ((h.hom₀.mapRows v₀, h.hom₁.mapRows v₁), f ∘ y) = f ∘ κ ((v₀, v₁), y))
    (hκ'' : ∀ v₀ v₁ y, κ'' ((h'.hom₀.mapRows (h.hom₀.mapRows v₀),
      h'.hom₁.mapRows (h.hom₁.mapRows v₁)), g ∘ f ∘ y) = g ∘ f ∘ κ ((v₀, v₁), y))
    (v₀ : T'.P₀.rows c) (v₁ : T'.P₁.rows c) (y : Fin a → R') :
    κ'' ((h'.hom₀.mapRows v₀, h'.hom₁.mapRows v₁), g ∘ y) = g ∘ κ' ((v₀, v₁), y) := by
  let p : ((T'.P₀.rows c × T'.P₁.rows c) × (Fin a → R')) →ₛₗ[(g : R' →+* R'')] (Fin m → R'') :=
    { toFun x := κ'' ((h'.hom₀.mapRows x.1.1, h'.hom₁.mapRows x.1.2), g ∘ x.2)
      map_add' x y := by
        rw [← map_add]
        exact congrArg κ'' (Prod.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
          (funext fun _ ↦ map_add g _ _))
      map_smul' s x := by
        rw [← map_smul]
        exact congrArg κ'' (Prod.ext (Prod.ext (chart_mapRows_baseSMul h'.hom₀ _ _)
          (chart_mapRows_baseSMul h'.hom₁ _ _))
          (funext fun _ ↦ map_mul g _ _)) }
  let q : ((T'.P₀.rows c × T'.P₁.rows c) × (Fin a → R')) →ₛₗ[(g : R' →+* R'')] (Fin m → R'') :=
    { toFun x := g ∘ κ' x
      map_add' x y := by
        rw [map_add]
        exact funext fun _ ↦ map_add g _ _
      map_smul' s x := by
        rw [map_smul]
        exact funext fun _ ↦ map_mul g _ _ }
  have hpq : p = q := linearMap_ext_of_hom hc h fun v₀ v₁ y ↦
    (hκ'' v₀ v₁ y).trans (congrArg (g ∘ ·) (hκ' v₀ v₁ y).symm)
  exact LinearMap.congr_fun hpq ((v₀, v₁), y)

/-- Presentations exist near every point for sections that span the first cohomology everywhere. -/
theorem exists_isCohomologyPresentation_of_surjective (hc : FDComod.IsComatrix (k := k) c)
    {b : Fin a → T.P.rows c}
    (hb : Function.Surjective ((T.cechBase c 0).coprod (Fintype.linearCombination R b)))
    {κ₀ : Type u} [Field κ₀] [Algebra k κ₀] (f₀ : R →ₐ[k] κ₀) :
    ∃ g, f₀ g ≠ 0 ∧ ∃ m : ℕ,
      ∀ {R' : Type u} [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'}
        (h : TwoChartTorsor.Hom f T T'), IsUnit (f g) →
          ∃ κ : ((T'.P₀.rows c × T'.P₁.rows c) × (Fin a → R')) →ₗ[R'] (Fin m → R'),
            IsCohomologyPresentation T' c (fun i ↦ h.homOverlap.mapRows (b i)) κ := by
  have := T.projective_overlap hc
  obtain ⟨i, hi, hfin, hproj, h₁⟩ := T.chart₀ hc
  obtain ⟨i', hi', hfin', hproj', h₂⟩ := T.chartTwist hc 0
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Fintype.linearCombination R b = ψ := ⟨_, rfl⟩
  rw [hψ] at hb
  obtain ⟨hK, hK'⟩ : Module.Finite R (LinearMap.ker ((T.cechBase c 0).coprod ψ)) ∧
      Module.Projective R (LinearMap.ker ((T.cechBase c 0).coprod ψ)) :=
    ClassicalLanglands.DetCohomology.Lattice.finite_projective_ker h₁ h₂ ψ hb
  let : Algebra R κ₀ := f₀.toRingHom.toAlgebra
  obtain ⟨g, hg, m, hm⟩ := LinearMap.exists_forall_bijective_prod κ₀ hb
  subst hψ
  refine ⟨g, hg, m, fun {R'} _ _ f T' h hu ↦ ?_⟩
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  obtain ⟨e, he⟩ := exists_cochainsEquiv
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T') hc a
  obtain ⟨κ, hκ⟩ := hm hu
  exact ⟨_, isCohomologyPresentation_comp_symm
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T') hc hκ he⟩

/-- Sections span the first cohomology of a base change if the differential becomes surjective after
the extension of scalars. -/
theorem surjective_baseChange_coprod_iff [Algebra R R'] [IsScalarTower k R R']
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) (b : Fin a → T.P.rows c) :
    Function.Surjective
        (((T.cechBase c 0).coprod (Fintype.linearCombination R b)).baseChange R') ↔
      Function.Surjective ((T'.cechBase c 0).coprod (Fintype.linearCombination R' fun i ↦
        h.homOverlap.mapRows (b i))) := by
  obtain ⟨e, he⟩ := exists_cochainsEquiv h hc a
  obtain ⟨e', he'⟩ := h.homOverlap.exists_rowsEquiv hc
  rw [← e'.toEquiv.comp_surjective, ← e.toEquiv.surjective_comp]
  refine (congrArg Function.Surjective (congrArg DFunLike.coe
    (LinearMap.ext_of_extension (.refl _ _) (κ := e'.toLinearMap ∘ₗ LinearMap.baseChange R' _)
      (κ' := LinearMap.coprod _ _ ∘ₗ e.toLinearMap) ?_))).to_iff
  rintro ⟨⟨v₀, v₁⟩, y⟩
  simp only [LinearEquiv.refl_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he,
    LinearMap.baseChange_tmul, he']
  exact (one_smul _ _).trans (coprod_mapRows h b _ _ _).symm

/-- Sections that span the first cohomology at a point span it near this point. -/
theorem exists_forall_surjective_coprod (hc : FDComod.IsComatrix (k := k) c) {κ₀ : Type u}
    [Field κ₀] [Algebra k κ₀] {f₀ : R →ₐ[k] κ₀} {T₀ : TwoChartTorsor H C κ₀}
    (h₀ : TwoChartTorsor.Hom f₀ T T₀) {b : Fin a → T.P.rows c}
    (hb : LinearMap.range (T₀.cechBase c 0) ⊔
      Submodule.span κ₀ (Set.range fun i ↦ h₀.homOverlap.mapRows (b i)) = ⊤) :
    ∃ g, f₀ g ≠ 0 ∧
      ∀ {R' : Type u} [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'}
        (h : TwoChartTorsor.Hom f T T'), IsUnit (f g) →
          Function.Surjective ((T'.cechBase c 0).coprod (Fintype.linearCombination R' fun i ↦
            h.homOverlap.mapRows (b i))) := by
  let D := (T.cechBase c 0).coprod (Fintype.linearCombination R b)
  have : Module.Finite R (T.P.rows c ⧸ LinearMap.range D) := by
    obtain ⟨N, ψ, hψ⟩ := T.exists_surjective_coprod hc 0
    refine .of_surjective (Submodule.mkQ _ ∘ₗ ψ) fun q ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨⟨x, w⟩, rfl⟩ := hψ y
    exact ⟨w, (Submodule.Quotient.eq _).2 ⟨(-x, 0), by simp [D]⟩⟩
  rw [← Fintype.range_linearCombination, ← LinearMap.range_coprod, LinearMap.range_eq_top] at hb
  let : Algebra R κ₀ := f₀.toRingHom.toAlgebra
  have : IsScalarTower k R κ₀ := IsScalarTower.of_algHom f₀
  obtain ⟨g, hg, hD⟩ := LinearMap.exists_forall_smul_mem_range
    ((surjective_baseChange_coprod_iff (R' := κ₀) h₀ hc b).2 hb)
  refine ⟨g, hg, fun {R'} _ _ f T' h hu ↦ ?_⟩
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  exact (surjective_baseChange_coprod_iff (R' := R') h hc b).1
    (D.surjective_baseChange_of_isUnit hD hu)

/-- **Presentations exist** near a point, for sections that span the first cohomology at this
point. -/
theorem exists_isCohomologyPresentation (hc : FDComod.IsComatrix (k := k) c) {κ₀ : Type u}
    [Field κ₀] [Algebra k κ₀] {f₀ : R →ₐ[k] κ₀} {T₀ : TwoChartTorsor H C κ₀}
    (h₀ : TwoChartTorsor.Hom f₀ T T₀) {b : Fin a → T.P.rows c}
    (hb : LinearMap.range (T₀.cechBase c 0) ⊔
      Submodule.span κ₀ (Set.range fun i ↦ h₀.homOverlap.mapRows (b i)) = ⊤) :
    ∃ g, f₀ g ≠ 0 ∧ ∃ m : ℕ,
      ∀ {R' : Type u} [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'}
        (h : TwoChartTorsor.Hom f T T'), IsUnit (f g) →
          ∃ κ : ((T'.P₀.rows c × T'.P₁.rows c) × (Fin a → R')) →ₗ[R'] (Fin m → R'),
            IsCohomologyPresentation T' c (fun i ↦ h.homOverlap.mapRows (b i)) κ := by
  obtain ⟨g₁, hg₁, h₁⟩ := exists_forall_surjective_coprod hc h₀ hb
  obtain ⟨T₁, ⟨j⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R (Localization.Away g₁))
  obtain ⟨f₁, -, rfl, -⟩ := j.exists_hom_away (c := c) h₀ hg₁.isUnit
  obtain ⟨z, hz, m, hm⟩ := exists_isCohomologyPresentation_of_surjective hc
    (h₁ j (IsLocalization.Away.algebraMap_isUnit g₁)) f₁
  obtain ⟨r, x, hx⟩ := IsLocalization.Away.surj g₁ z
  refine ⟨g₁ * x, ?_, m, fun {R'} _ _ f T' h hu ↦ ?_⟩
  · rw [map_mul]
    refine mul_ne_zero hg₁ ?_
    change f₁ (algebraMap _ _ x) ≠ 0
    rw [← hx, map_mul, map_pow]
    exact mul_ne_zero hz (pow_ne_zero _ hg₁)
  · rw [map_mul, IsUnit.mul_iff] at hu
    obtain ⟨f', -, rfl, -⟩ := j.exists_hom_away (c := c) h hu.1
    obtain ⟨h', hh'⟩ := j.exists_factor (χ := f') rfl h
    have hu' : IsUnit (f' (algebraMap _ _ x)) := hu.2
    rw [← hx, map_mul, IsUnit.mul_iff] at hu'
    rw [show (fun i ↦ h.homOverlap.mapRows (b i)) = fun i ↦ h'.homOverlap.mapRows
      (j.homOverlap.mapRows (b i)) from funext fun i ↦ Subtype.ext (funext fun l ↦
        (DFunLike.congr_fun (congrArg (·.2.2) hh') _).symm)]
    exact hm h' hu'.1

end MainEquivalence
