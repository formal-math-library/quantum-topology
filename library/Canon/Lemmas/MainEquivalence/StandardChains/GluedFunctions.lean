import Canon.Lemmas.LanglandsTheory.SegalLocal.GlueHom

/-!
# Functions glue from an open and a completion

A function on an open part of a scheme extends to the scheme if it extends over a completion along
the complement.

## Main results

* `MainEquivalence.exists_function_of_hasGlueCharts`
-/

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicGeometry BeilinsonDrinfeldGrassmannian
open scoped Polynomial

namespace MainEquivalence

/-- A fraction over the powers of `f` that has no denominators in a completion along `f`. -/
theorem exists_algebraMap_eq_of_isPowerCompletion {S T : Type*} [CommRing S] [CommRing T]
    [Algebra S T] {f : S} (hT : IsPowerCompletion f T)
    [Algebra (Localization.Away f) (Localization.Away (algebraMap S T f))]
    [IsScalarTower S (Localization.Away f) (Localization.Away (algebraMap S T f))]
    {x : Localization.Away f} {t : T}
    (h : algebraMap _ (Localization.Away (algebraMap S T f)) x = algebraMap T _ t) :
    ∃ s, algebraMap S (Localization.Away f) s = x := by
  obtain ⟨n, s, hs⟩ := IsLocalization.Away.surj f x
  have hi : Function.Injective (algebraMap T (Localization.Away (algebraMap S T f))) :=
    IsLocalization.injective _ (Submonoid.powers_le.2 (mem_nonZeroDivisors_iff_left.2 hT.regular))
  have e : algebraMap S T s = algebraMap S T f ^ n * t := hi <| by
    rw [map_mul, map_pow, ← h, ← IsScalarTower.algebraMap_apply S T,
      ← IsScalarTower.algebraMap_apply S T,
      IsScalarTower.algebraMap_apply S (Localization.Away f) _ s, ← hs, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply S (Localization.Away f), mul_comm]
  obtain ⟨s', rfl⟩ := Ideal.mem_span_singleton.1
    (hT.dvd n s (Ideal.mem_span_singleton.2 ⟨t, e⟩))
  refine ⟨s', ?_⟩
  have hu : IsUnit (algebraMap S (Localization.Away f) f ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit f).pow n
  refine hu.mul_right_cancel ?_
  rw [hs, map_mul, map_pow, mul_comm]

variable {k : Type u} [Field k] {Y U D E : Over (Spec (CommRingCat.of k))} {j : U ⟶ Y} {i : D ⟶ Y}
  {u : E ⟶ U} {w : E ⟶ D}

/-- **Functions on an open part that extend over a completion** extend. -/
theorem exists_function_of_hasGlueCharts (h : HasGlueCharts j i) (hE : IsPullback u w j i)
    {a : U ⟶ (Spec (.of k[X])).asOver (Spec (.of k))}
    {b : D ⟶ (Spec (.of k[X])).asOver (Spec (.of k))} (hab : u ≫ a = w ≫ b) :
    ∃ m : Y ⟶ (Spec (.of k[X])).asOver (Spec (.of k)), j ≫ m = a := by
  have := h.1
  choose S T iS iT iA iB iC iD f c v e hc hle hy hf hT hv he using fun y => h.2 ⊤ y trivial
  have hfam : IsOpenFamily c := ⟨hc, fun y => ⟨y, hy y⟩⟩
  have loc : ∀ y, ∃ g : (Spec (.of (S y))).asOver (Spec (.of k)) ⟶
      (Spec (.of k[X])).asOver (Spec (.of k)),
        specInclusion k (S y) (Localization.Away (f y)) ≫ g = v y ≫ a := by
    intro y
    let _ := awayAlgebra (f y) (T y)
    have := isScalarTower_awayAlgebra (f y) (T y)
    have : IsScalarTower k (Localization.Away (f y))
        (Localization.Away (algebraMap (S y) (T y) (f y))) := .of_algebraMap_eq fun r => by
      rw [IsScalarTower.algebraMap_apply k (S y) (Localization.Away (f y)),
        ← IsScalarTower.algebraMap_apply (S y) (Localization.Away (f y)),
        ← IsScalarTower.algebraMap_apply k (S y)]
    have hI := isPullback_specInclusion_away (k := k) (T := T y) (f y)
    obtain ⟨l, hl, hl'⟩ := hE.exists_lift
      (specInclusion k (Localization.Away (f y))
        (Localization.Away (algebraMap (S y) (T y) (f y))) ≫ v y)
      (specInclusion k (T y) (Localization.Away (algebraMap (S y) (T y) (f y))) ≫ e y)
      (by rw [Category.assoc, (hv y).w, reassoc_of% hI.w, Category.assoc, (he y).w])
    obtain ⟨α, hα⟩ := algHomEquivSpec.surjective (v y ≫ a)
    obtain ⟨β, hβ⟩ := algHomEquivSpec.surjective (e y ≫ b)
    have hαβ : (IsScalarTower.toAlgHom k (Localization.Away (f y))
          (Localization.Away (algebraMap (S y) (T y) (f y)))).comp α =
        (IsScalarTower.toAlgHom k (T y)
          (Localization.Away (algebraMap (S y) (T y) (f y)))).comp β := by
      refine algHomEquivSpec.injective ?_
      rw [algHomEquivSpec_comp, algHomEquivSpec_comp, hα, hβ, ← Category.assoc, ← Category.assoc,
        ← hl, ← hl', Category.assoc, Category.assoc, hab]
    obtain ⟨s, hs⟩ := exists_algebraMap_eq_of_isPowerCompletion (hT y)
      (DFunLike.congr_fun hαβ Polynomial.X)
    refine ⟨algHomEquivSpec (Polynomial.aeval s), ?_⟩
    rw [← hα, specInclusion, ← algHomEquivSpec_comp]
    refine congrArg algHomEquivSpec (Polynomial.algHom_ext ?_)
    simpa using hs
  choose g hg using loc
  obtain ⟨m, hm⟩ := hfam.exists_desc_overlaps g fun y y' {T₀} p q _ hpq => by
    have : IsAffine ((Spec (.of k[X])).asOver (Spec (.of k))).left :=
      inferInstanceAs (IsAffine (Spec (.of k[X])))
    have : Flat (p ≫ c y).left := by
      have := hc y
      rw [Over.comp_left]
      infer_instance
    let O := (p ≫ c y).left ⁻¹ᵁ j.left.opensRange
    have hO : Set.range (O.ι ≫ (p ≫ c y).left) ⊆ Set.range j.left := by
      rintro _ ⟨z, rfl⟩
      exact z.2
    let r : Over.mk (O.ι ≫ T₀.hom) ⟶ U := Over.homMk (IsOpenImmersion.lift j.left _ hO) (by
      rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w (p ≫ c y)]
      rfl)
    let ι : Over.mk (O.ι ≫ T₀.hom) ⟶ T₀ := openInclusion O
    have hr : r ≫ j = ι ≫ p ≫ c y := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hO)
    have key : ∀ (y : Y.left) (p : T₀ ⟶ (Spec (.of (S y))).asOver (Spec (.of k))),
        r ≫ j = ι ≫ p ≫ c y → ι ≫ p ≫ g y = r ≫ a := by
      intro y p hp
      obtain ⟨t, ht, ht'⟩ := (hv y).exists_lift r (ι ≫ p) (hp.trans (Category.assoc _ _ _).symm)
      rw [← ht, Category.assoc, ← hg, ← Category.assoc t, ht', Category.assoc]
    exact Over.OverMorphism.ext (h.isFlatlyDense.hom_ext (p ≫ c y).left
      (congrArg CommaMorphism.left ((key y p hr).trans (key y' q (hpq ▸ hr)).symm)))
  refine ⟨m, (hfam.of_isPullback fun y => (hv y)).hom_ext fun y => ?_⟩
  rw [reassoc_of% (hv y).w, hm, hg]

section Nodes

open ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ρ : FactorisationOperation.{v}} {R : CommAlgCat.{u} k}
  {x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)}
  (hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x)

/-- **Functions off some labels that extend to the disc around them** extend. -/
theorem exists_function_of_disc {n m p : ChainNode ρ} {J : Set (FactorisationOperation.Label ρ)}
    (hm : m.punctured = ∅) (hs : p.support = m.support) (hp : p.punctured = m.support)
    (h : aroundAll n J ≤ m) (h₁ : aroundAll n (J ∪ m.support) ≤ p) (h₂ : m ≤ p)
    {a : functionsFunctor.obj ((aroundAll n (J ∪ m.support)).disc x)}
    {b : functionsFunctor.obj (m.disc x)}
    (e : (functionsFunctor.map (ChainNode.discHom hx h₁)).hom a =
      (functionsFunctor.map (ChainNode.discHom hx h₂)).hom b) :
    ∃ c, (functionsFunctor.map (ChainNode.discHom hx
      (aroundAll_mono n (Set.subset_union_left : J ⊆ J ∪ m.support)))).hom c = a := by
  obtain ⟨Q, mq, mi, mh, hms, hmi, hmc⟩ := m
  obtain ⟨ps, pq, pi, ph, hps, hpi, hpc⟩ := p
  dsimp only at hs hp hm h₁ a
  subst hm hs hp
  have hemp : ChainNode.pointsAt x (∅ : Set (FactorisationOperation.Label ρ)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun q hq => ((ChainNode.mem_pointsAt _).1 hq).choose_spec.1
  have key {D D' : PuncturedDiscData X} (f : D ⟶ D') (a : functionsFunctor.obj D) :
      functionsTestHom X f ≫ algHomEquivSpec (Polynomial.aeval a) =
        algHomEquivSpec (Polynomial.aeval (R := k) ((functionsFunctor.map f).hom a)) := by
    refine (congrArg (· ≫ _) (show algHomEquivSpec (functionsFunctor.map f).hom =
      functionsTestHom X f from rfl).symm).trans
      ((algHomEquivSpec_comp _ _).symm.trans (congrArg _ (Polynomial.algHom_ext ?_)))
    simp
  obtain ⟨m, hm⟩ := exists_function_of_hasGlueCharts
    (hasGlueCharts_labelsPiece (x := x) (J := J) (ChainNode.discHom hx h) rfl hemp)
    (isPullback_labelsPiece (x := x) (J := J) (ChainNode.discHom hx h) rfl hemp
      (ChainNode.discHom hx h₁) (ChainNode.discHom hx h₂) rfl rfl)
    (a := algHomEquivSpec (Polynomial.aeval a)) (b := algHomEquivSpec (Polynomial.aeval b))
    ((key _ a).trans ((congrArg (fun z => algHomEquivSpec (Polynomial.aeval z)) e).trans
      (key _ b).symm))
  obtain ⟨μ, rfl⟩ := algHomEquivSpec.surjective m
  have hμ : μ = Polynomial.aeval (μ Polynomial.X) := Polynomial.algHom_ext (by simp)
  rw [hμ] at hm
  refine ⟨μ Polynomial.X, ?_⟩
  have h' := DFunLike.congr_fun (algHomEquivSpec.injective ((key _ _).symm.trans hm)) Polynomial.X
  simp only [Polynomial.aeval_X] at h'
  exact h'

end Nodes

end MainEquivalence

end
