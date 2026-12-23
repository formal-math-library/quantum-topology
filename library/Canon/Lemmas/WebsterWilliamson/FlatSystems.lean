import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.ConstructibleTowers
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.LevelReductions
import Canon.Lemmas.WebsterWilliamson.UniversalTransitions

/-!
# Adic systems of flat modules

Let `c` be a number. A projective system in an abelian category is adic, if its `m`-th member is the
quotient by `c ^ m` of the next one. The transition maps of an adic system of flat modules, such as
an `ℓ`-adic sheaf without torsion, are universal.

## Main results

* `WebsterWilliamson.Adic.hasUniversalTransitions_of_isAdicSystem`: complexes of flat modules.
* `WebsterWilliamson.Adic.hasUniversalTransitions_of_isTorsionFree`: sheaves without torsion.
-/

open CategoryTheory Limits Opposite DerivedCategory

noncomputable section

namespace WebsterWilliamson.Adic

open Supplements Supplements.WebsterWilliamson Supplements.Towers FurtherNotions.WebsterWilliamson

section

variable {C : Type*} [Category* C] [Abelian C] {c : ℕ}

/-- The `n`-th member of an adic system is the reduction of the next one modulo `c ^ n`. -/
theorem isIso_homEquiv_symm_towerTransition {V : PowerSystem C c} (hV : IsAdicSystem c V.obj)
    (n : ℕ) :
    IsIso (((levelAdjunction (fun _ _ ↦ .rfl) (monotone_powerTorsion c) n).homEquiv _ _).symm
      ((towerTransition (monotone_powerTorsion c) (powerSystemEquivalence C c) n).app V)) := by
  obtain ⟨w, ⟨h⟩⟩ := hV n
  let adj := levelAdjunction (B := powerTorsion C c) (fun _ _ ↦ Iff.rfl) (monotone_powerTorsion c) n
  let φ := (adj.homEquiv _ _).symm
    ((towerTransition (monotone_powerTorsion c) (powerSystemEquivalence C c) n).app V)
  let π := cokernel.π (c ^ n • 𝟙 (V.obj.obj (op (n + 1))))
  have hφ : π ≫ φ.hom = V.obj.map (homOfLE n.le_succ).op :=
    congr(($((adj.homEquiv_unit _ _ φ).symm.trans ((adj.homEquiv _ _).apply_symm_apply _))).hom)
  obtain ⟨ψ, hψ⟩ := CokernelCofork.IsColimit.desc' h π (cokernel.condition _)
  have : IsIso ((powerTorsion C c n).ι.map φ) := by
    refine ⟨ψ, (cancel_epi π).1 ?_, Cofork.IsColimit.hom_ext h ?_⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) hφ).trans
        (hψ.trans (Category.comp_id _).symm))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.hom) hψ).trans
        (hφ.trans (Category.comp_id _).symm))
  exact isIso_of_reflects_iso φ (powerTorsion C c n).ι

/-- An adic system of flat modules, as a complex in one degree. -/
theorem isAdicSystem_and_hasRoots_single {V : PowerSystem C c} (hV : IsAdicSystem c V.obj)
    (hV' : ∀ m, HasRoots c 1 m (V.obj.obj (op (m + 1)))) (i j : ℤ) :
    IsAdicSystem c (((HomologicalComplex.single _ (.up ℤ) i).obj V).X j).obj ∧
      ∀ m, HasRoots c 1 m ((((HomologicalComplex.single _ (.up ℤ) i).obj V).X j).obj.obj
        (op (m + 1))) := by
  obtain rfl | h := eq_or_ne j i
  · have : ((HomologicalComplex.single _ (.up ℤ) j).obj V).X j = V := if_pos rfl
    rw [this]
    exact ⟨hV, hV'⟩
  · have h (m : ℕ) : IsZero ((((HomologicalComplex.single _ (.up ℤ) i).obj V).X j).obj.obj
        (op m)) := (ObjectProperty.ι _ ⋙ (evaluation _ _).obj (op m)).map_isZero
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) i V j h)
    exact ⟨fun m ↦ ⟨(h m).eq_of_tgt _ _, ⟨CokernelCofork.IsColimit.ofπ _ _ (fun _ _ ↦ 0)
      (fun _ _ ↦ (h _).eq_of_src _ _) fun _ _ _ _ ↦ (h m).eq_of_src _ _⟩⟩,
      fun m X x _ ↦ ⟨X, 𝟙 X, inferInstance, 0, (h _).eq_of_tgt _ _⟩⟩

variable [EnoughInjectives C] (hC : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧ Mono (c • 𝟙 P))
  {K : CochainComplex (PowerSystem C c) ℤ} {a b : ℤ} (ha : K.IsStrictlyGE a)
  (hb : K.IsStrictlyLE b) (hK : ∀ i, IsAdicSystem c (K.X i).obj)
  (hK' : ∀ i m, HasRoots c 1 m ((K.X i).obj.obj (op (m + 1))))

include hC ha hb hK hK'

/-- The transition maps of a bounded complex of adic systems of flat modules are universal. -/
theorem hasUniversalTransitions_of_isAdicSystem : HasUniversalTransitions (Q.obj K) := by
  intro n W i
  let e := powerSystemEquivalence C c
  let hB := monotone_powerTorsion (A := C) c
  let hc (n : ℕ) (V : C) : powerTorsion C c n V ↔ c ^ n • 𝟙 V = 0 := Iff.rfl
  let G := classInclusion hB n
  let adj : levelReduction hc n ⊣ G := levelAdjunction hc hB n
  let θ := towerTransition hB e n
  let P := ((towerMember e (n + 1)).mapHomologicalComplex (.up ℤ)).obj K
  let φ := (adj.mapComplexes.homEquiv P _).symm ((complexTransition θ).app K)
  have (i : ℤ) : IsIso (φ.f i) := isIso_homEquiv_symm_towerTransition (hK i) n
  have : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ
  have := enoughInjectives_of_pow hc
  have h := bijective_derivedUnit_comp_map_of_hasRoots (isReduction_levelAdjunction hc hB n)
    (exists_epi_hasRoots hc hC n) (P := P) (a := a) (b := b) inferInstance inferInstance
      (fun i ↦ by
        have h₀ : c ^ (1 + n) • 𝟙 ((K.X i).obj.obj (op (n + 1))) = 0 := by
          rw [add_comm 1 n]
          exact (K.X i).property (n + 1)
        obtain ⟨w, h⟩ := (hasRoots_iff_exact h₀).1 (hK' i n)
        exact (hasRoots_iff_exact (ObjectProperty.hom_ext _ h₀)).2 ⟨ObjectProperty.hom_ext _ w,
          (ShortComplex.exact_map_iff_of_faithful _ (powerTorsion C c (n + 1)).ι).1 h⟩)
      (K := (singleFunctor _ i).obj W) ⟨i, inferInstance⟩
  let i := (towerMember e n).mapDerivedCategoryFactors.app K ≪≫ (Q.mapIso (asIso φ)).symm
  have hi : i.hom ≫ Q.map φ = (towerMember e n).mapDerivedCategoryFactors.hom.app K := by
    simp [i]
  refine bijective_comp_map_of_iso i
    ((towerMember e (n + 1)).mapDerivedCategoryFactors.app K) ?_ h
  rw [← cancel_mono (G.mapDerivedCategory.map (Q.map φ)), Category.assoc, Category.assoc,
    derivedUnit_comp_map, Equiv.apply_symm_apply, ← Functor.map_comp, hi]
  refine (congrArg (· ≫ _) (derivedTransition_app θ K)).trans ?_
  simp [← Functor.map_comp]

omit ha hb hK hK' in
/-- The transition maps of an adic system of flat modules are universal. -/
theorem hasUniversalTransitions_of_hasRoots {V : PowerSystem C c} (hV : IsAdicSystem c V.obj)
    (hV' : ∀ m, HasRoots c 1 m (V.obj.obj (op (m + 1)))) (i : ℤ) :
    HasUniversalTransitions ((singleFunctor _ i).obj V) :=
  hasUniversalTransitions_of_isAdicSystem hC (K := (HomologicalComplex.single _ (.up ℤ) i).obj V)
    (a := i) (b := i) inferInstance inferInstance
      (fun j ↦ (isAdicSystem_and_hasRoots_single hV hV' i j).1)
        fun j ↦ (isAdicSystem_and_hasRoots_single hV hV' i j).2

end

section Sheaf

variable {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D} {R : Type} [CommRing R]
  [HasSheafify J (ModuleCat.{0} R)] [EnoughInjectives (Sheaf J (ModuleCat.{0} R))] {c : ℕ}

/-- The transition maps of an adic system of sheaves without torsion are universal. -/
theorem hasUniversalTransitions_of_isTorsionFree (hc : ∀ x : R, c • x = 0 → x = 0)
    {V : PowerSystem (Sheaf J (ModuleCat.{0} R)) c} (hV : IsAdicSystem c V.obj)
    (hV' : ∀ (m : ℕ) (q : Dᵒᵖ) (s : (V.obj.obj (op (m + 1))).obj.obj q), c • s = 0 →
      (V.obj.map (homOfLE m.le_succ).op).hom.app q s = 0) (i : ℤ) :
    HasUniversalTransitions ((singleFunctor _ i).obj V) := by
  refine hasUniversalTransitions_of_hasRoots (exists_epi_mono_smul hc) hV (fun m X x hx ↦ ?_) i
  obtain ⟨w, ⟨hw⟩⟩ := hV m
  have hx' : x ≫ V.obj.map (homOfLE m.le_succ).op = 0 := Sheaf.hom_ext
    (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
      hV' m p (x.hom.app p s) (by rw [pow_one] at hx; exact congr(($hx).hom.app p s)))))
  obtain ⟨Y, q, hq, y, hy⟩ :=
    (ShortComplex.exact_of_g_is_cokernel (.mk _ _ w) hw).exact_up_to_refinements x hx'
  exact ⟨Y, q, hq, y, hy.trans ((Preadditive.comp_nsmul ..).trans
    (congrArg (c ^ m • ·) (Category.comp_id y)))⟩

end Sheaf

end WebsterWilliamson.Adic
