import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Injective dimension and maps of complexes

A module has finite injective dimension as soon as the cyclic modules have finite projective
dimension. Consequently there are no maps in the derived category from a complex in high degrees
to a complex in low degrees, and neither complex need be bounded.

## Main results

* `SatakeTheory.CoarseFunctor.hasInjectiveDimensionLT_of_quotient`
* `SatakeTheory.CoarseFunctor.subsingleton_hom_of_isGE_of_isLE`
-/

noncomputable section

open CategoryTheory Category Limits Abelian Pretriangulated DerivedCategory
  CochainComplex.HomComplex

universe w v u

namespace SatakeTheory.CoarseFunctor

section Modules

variable {R : Type u} [Ring R]

/-- A module with no extensions by cyclic modules is injective. -/
theorem injective_of_subsingleton_ext (N : ModuleCat.{u} R)
    (h : ∀ I : Ideal R, Subsingleton (Ext.{u} (ModuleCat.of R (R ⧸ I)) N 1)) : Injective N := by
  rw [← Module.injective_iff_injective_object]
  refine Module.Baer.injective fun I g => ?_
  have hS : (ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ
      (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero).ShortExact :=
    ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ I)
      (Submodule.injective_subtype I) (Submodule.mkQ_surjective I)
  obtain ⟨φ, hφ⟩ := Ext.contravariant_sequence_exact₁ hS N
    (Ext.mk₀ (ModuleCat.ofHom g)) (zero_add 1) ((h I).elim _ _)
  obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective φ
  have hφ : ModuleCat.ofHom I.subtype ≫ φ = ModuleCat.ofHom g :=
    Ext.homEquiv₀.symm.injective (by simpa using hφ)
  exact ⟨φ.hom, fun x hx => congrArg (fun f => f.hom ⟨x, hx⟩) hφ⟩

/-- **Cyclic modules detect the injective dimension.** -/
theorem hasInjectiveDimensionLT_of_quotient (n : ℕ) (N : ModuleCat.{u} R)
    (h : ∀ (I : Ideal R) (i : ℕ), n < i →
      Subsingleton (Ext.{u} (ModuleCat.of R (R ⧸ I)) N i)) :
    HasInjectiveDimensionLT N (n + 1) := by
  induction n generalizing N with
  | zero =>
    have := injective_of_subsingleton_ext N fun I => h I 1 zero_lt_one
    infer_instance
  | succ n ih =>
    have hS : (ShortComplex.mk _ _ (cokernel.condition (Injective.ι N))).ShortExact :=
      { exact := ShortComplex.exact_cokernel _ }
    refine hS.hasInjectiveDimensionLT_X₁ (n + 1) (ih _ fun I i hi =>
      subsingleton_of_forall_eq 0 fun x => ?_) inferInstance
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ _ hS x rfl
      ((h I (i + 1) (by omega)).elim _ _)
    rw [y.eq_zero_of_hasInjectiveDimensionLT 1 (by omega), Ext.zero_comp]

end Modules

section Complexes

variable {C : Type u} [Category.{v} C]

/-- An object embeds in an injective object, trivially when it is injective itself. -/
theorem exists_injective_mono [EnoughInjectives C] (X : C) :
    ∃ (I : C) (f : X ⟶ I), Injective I ∧ Mono f ∧ (Injective X → IsIso f) := by
  by_cases hX : Injective X
  · exact ⟨X, 𝟙 X, hX, inferInstance, fun _ => inferInstance⟩
  · exact ⟨_, Injective.ι X, inferInstance, inferInstance, fun h => (hX h).elim⟩

variable [Abelian C]

/-- A complex of injective objects without differentials is K-injective. -/
theorem isKInjective_of_d_eq_zero (E : CochainComplex C ℤ) [∀ j, Injective (E.X j)]
    (hE : ∀ i j, E.d i j = 0) : E.IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    have hφ (i j : ℤ) (h : i + -1 = j) : ∃ φ : K.X i ⟶ E.X j, K.d j i ≫ φ = f.f j := by
      have hS : (K.sc' (j - 1) j i).Exact :=
        (K.exactAt_iff' _ _ _ (by simp) (by simp; omega)).1 (hK j)
      have hf : K.d (j - 1) j ≫ f.f j = 0 := by rw [← f.comm, hE, comp_zero]
      exact ⟨hS.descToInjective (f.f j) hf, hS.comp_descToInjective _ _⟩
    choose φ hφ using hφ
    refine ⟨(Cochain.equivHomotopy f 0).symm ⟨Cochain.mk φ, ?_⟩⟩
    ext p
    rw [Cochain.ofHom_zero, add_zero, δ_v (-1) 0 (neg_add_cancel 1) _ p p (add_zero p) (p - 1)
      (p + 1) rfl rfl, hE, comp_zero, zero_add, Int.negOnePow_zero, one_smul, Cochain.mk_v,
      Cochain.ofHom_v, hφ]

/-- A complex maps to any complex of injective objects without differentials, with prescribed maps
on homology. -/
theorem exists_hom_of_homology (N E : CochainComplex C ℤ) [∀ j, Injective (E.X j)]
    (hE : ∀ i j, E.d i j = 0) (f : ∀ j, N.homology j ⟶ E.X j) :
    ∃ φ : N ⟶ E, ∀ j, ∃ e : E.homology j ≅ E.X j,
      HomologicalComplex.homologyMap φ j ≫ e.hom = f j := by
  let φ : N ⟶ E :=
    { f j := N.pOpcycles j ≫ Injective.factorThru (f j) (N.homologyι j)
      comm' i j _ := by rw [hE, comp_zero, HomologicalComplex.d_pOpcycles_assoc, zero_comp] }
  refine ⟨φ, fun j => ?_⟩
  have := E.isIso_homologyι j _ rfl (hE _ _)
  have := E.isIso_pOpcycles _ j rfl (hE _ _)
  refine ⟨asIso (E.homologyι j) ≪≫ (asIso (E.pOpcycles j)).symm, ?_⟩
  have h : HomologicalComplex.opcyclesMap φ j =
      Injective.factorThru (f j) (N.homologyι j) ≫ E.pOpcycles j := by
    rw [← cancel_epi (N.pOpcycles j), HomologicalComplex.p_opcyclesMap, assoc]
  simp [h]

variable [HasDerivedCategory.{w} C]

/-- There are no maps from a complex in high degrees to a complex of injective objects without
differentials in low degrees. -/
theorem subsingleton_hom_of_d_eq_zero (E : CochainComplex C ℤ) [∀ j, Injective (E.X j)]
    (hE : ∀ i j, E.d i j = 0) {a : ℤ} (ha : ∀ j, a ≤ j → IsZero (E.X j)) (K : DerivedCategory C)
    [K.IsGE a] : Subsingleton (K ⟶ Q.obj E) := by
  obtain ⟨K', _, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isGE a
  have := isKInjective_of_d_eq_zero E hE
  have hK (f : K' ⟶ E) : f = 0 := by
    ext j
    by_cases hj : j < a
    · exact (K'.isZero_of_isStrictlyGE a j hj).eq_of_src _ _
    · exact (ha j (not_lt.1 hj)).eq_of_tgt _ _
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _ E).surjective
    ((quotientCompQhIso C).hom.app K' ≫ e.inv ≫ x ≫ (quotientCompQhIso C).inv.app E)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  rw [hK g, Functor.map_zero, Functor.map_zero] at hg
  simpa using hg.symm

/-- A complex maps to a complex of injective objects without differentials, by monomorphisms on
homology. -/
theorem exists_hom_mono_homology [EnoughInjectives C] (N : DerivedCategory C) :
    ∃ (E : CochainComplex C ℤ) (φ : N ⟶ Q.obj E), (∀ j, Injective (E.X j)) ∧
      (∀ i j, E.d i j = 0) ∧ ∀ j, Nonempty ((homologyFunctor C j).obj (Q.obj E) ≅ E.X j) ∧
        Mono ((homologyFunctor C j).map φ) ∧
        (Injective ((homologyFunctor C j).obj N) → IsIso ((homologyFunctor C j).map φ)) := by
  obtain ⟨N', ⟨e⟩⟩ : ∃ N', Nonempty (N ≅ Q.obj N') :=
    ⟨Q.objPreimage N, ⟨(Q.objObjPreimageIso N).symm⟩⟩
  choose I f hI hf hf' using fun j => exists_injective_mono (N'.homology j)
  let E : CochainComplex C ℤ := { X := I, d := fun _ _ => 0 }
  have : ∀ j, Injective (E.X j) := hI
  obtain ⟨φ, hφ⟩ := exists_hom_of_homology N' E (fun _ _ => rfl) f
  refine ⟨E, e.hom ≫ Q.map φ, hI, fun _ _ => rfl, fun j => ?_⟩
  obtain ⟨ε, hε⟩ := hφ j
  have hφ : HomologicalComplex.homologyMap φ j = f j ≫ ε.inv := (Iso.eq_comp_inv ε).2 hε
  have key : (homologyFunctor C j).map (Q.map φ) = (homologyFunctorFactors C j).hom.app N' ≫
      (HomologicalComplex.homologyFunctor C _ j).map φ ≫
        (homologyFunctorFactors C j).inv.app E :=
    (NatIso.naturality_2 (homologyFunctorFactors C j) φ).symm
  refine ⟨⟨(homologyFunctorFactors C j).app E ≪≫ ε⟩, ?_, fun h => ?_⟩
  · have : Mono ((HomologicalComplex.homologyFunctor C _ j).map φ) := by
      change Mono (HomologicalComplex.homologyMap φ j)
      rw [hφ]
      infer_instance
    rw [Functor.map_comp, key]
    infer_instance
  · have := hf' j (Injective.of_iso
      ((homologyFunctor C j).mapIso e ≪≫ (homologyFunctorFactors C j).app N') h)
    have : IsIso ((HomologicalComplex.homologyFunctor C _ j).map φ) := by
      change IsIso (HomologicalComplex.homologyMap φ j)
      rw [hφ]
      infer_instance
    rw [Functor.map_comp, key]
    infer_instance

/-- **Vanishing by injective dimension.** There are no maps from a complex in degrees `≥ a` to a
complex in degrees `≤ b` whose homology has injective dimension `< n` when `b + n ≤ a`. -/
theorem subsingleton_hom_of_hasInjectiveDimensionLT [EnoughInjectives C] (n : ℕ) {a b : ℤ}
    (hab : b + n ≤ a) (K N : DerivedCategory C) [K.IsGE a] [N.IsLE b]
    (hN : ∀ j, HasInjectiveDimensionLT ((homologyFunctor C j).obj N) n) :
    Subsingleton (K ⟶ N) := by
  induction n generalizing K N a with
  | zero =>
    have h (j : ℤ) : IsZero ((homologyFunctor C j).obj N) :=
      (hasInjectiveDimensionLT_zero_iff_isZero _).1 (hN j)
    have : IsIso (0 : N ⟶ N) := (DerivedCategory.isIso_iff _ _).2 fun j => (h j).isIso (h j) _
    exact ⟨fun x y => (cancel_mono (0 : N ⟶ N)).1 (by simp)⟩
  | succ n ih =>
    obtain ⟨E, φ, hI, hd, hE⟩ := exists_hom_mono_homology N
    obtain ⟨T, g, δ, hT⟩ := distinguished_cocone_triangle φ
    have hg : φ ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have hepi (j : ℤ) : Epi ((homologyFunctor C j).map g) :=
      (HomologySequence.epi_homologyMap_mor₂_iff _ hT j (j + 1)).2
        ((HomologySequence.mono_homologyMap_mor₁_iff _ hT j (j + 1)).1 (hE _).2.1)
    have hzero (j : ℤ) (hj : Injective ((homologyFunctor C j).obj N)) :
        IsZero ((homologyFunctor C j).obj T) := by
      have := (hE j).2.2 hj
      exact IsZero.of_epi_eq_zero ((homologyFunctor C j).map g)
        ((HomologySequence.epi_homologyMap_mor₁_iff _ hT j).1
          (inferInstanceAs (Epi ((homologyFunctor C j).map φ))))
    have hinj (j : ℤ) (hj : b < j) : Injective ((homologyFunctor C j).obj N) :=
      (N.isZero_of_isLE b j hj).injective
    have : T.IsLE b := (T.isLE_iff b).2 fun j hj => hzero j (hinj j hj)
    have : (K⟦(1 : ℤ)⟧).IsGE (a - 1) := TStructure.t.isGE_shift K a 1 (a - 1)
    have hdim (j : ℤ) : HasInjectiveDimensionLT ((homologyFunctor C j).obj T) n := by
      obtain - | n := n
      · have := hN j
        exact (hzero j inferInstance).hasInjectiveDimensionLT_zero
      · have hS : (ShortComplex.mk ((homologyFunctor C j).map φ) ((homologyFunctor C j).map g)
            (by rw [← Functor.map_comp, hg, Functor.map_zero])).ShortExact :=
          { exact := HomologySequence.exact₂ _ hT j
            mono_f := (hE j).2.1
            epi_g := hepi j }
        have : Injective ((homologyFunctor C j).obj (Q.obj E)) :=
          Injective.of_iso (hE j).1.some.symm (hI j)
        exact hS.hasInjectiveDimensionLT_X₃ (n + 1)
          (hasInjectiveDimensionLT_of_ge _ 1 _ (by omega)) (hN j)
    have hTK : Subsingleton (K⟦(1 : ℤ)⟧ ⟶ T) :=
      ih (a := a - 1) (by push_cast at hab; omega) _ _ hdim
    have : Subsingleton (K ⟶ Q.obj E) := subsingleton_hom_of_d_eq_zero E hd (a := a)
      (fun j hj => by
        have := (hE j).2.2 (hinj j (by omega))
        exact ((N.isZero_of_isLE b j (by omega)).of_iso
          ((asIso ((homologyFunctor C j).map φ)).symm)).of_iso (hE j).1.some.symm) K
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have hx : x⟦(1 : ℤ)⟧' ≫ φ⟦(1 : ℤ)⟧' = 0 := by
      rw [← Functor.map_comp, Subsingleton.elim (x ≫ φ) 0, Functor.map_zero]
    obtain ⟨(y : K⟦(1 : ℤ)⟧ ⟶ T), (hy : x⟦(1 : ℤ)⟧' = y ≫ δ)⟩ :=
      Triangle.coyoneda_exact₁ _ hT _ hx
    rw [hTK.elim y 0, zero_comp] at hy
    exact (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_injective
      (hy.trans (Functor.map_zero ..).symm)

end Complexes

/-- **Vanishing over a ring whose cyclic modules have bounded projective dimension.** There are no
maps from a complex in degrees `≥ a` to the shift by `i` of a complex in degrees `≤ b` when `i` is
large. Neither complex need be bounded. -/
theorem subsingleton_hom_of_isGE_of_isLE {R : Type u} [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (n : ℕ)
    (hR : ∀ I : Ideal R, HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ I)) (n + 1))
    (K N : DerivedCategory (ModuleCat.{u} R)) {a b i : ℤ} [K.IsGE a] [N.IsLE b]
    (h : b + n < a + i) : Subsingleton (K ⟶ N⟦i⟧) := by
  have := TStructure.t.isLE_shift N b i (b - i)
  exact subsingleton_hom_of_hasInjectiveDimensionLT (n + 1) (a := a) (b := b - i)
    (by push_cast; omega) K _ fun j => hasInjectiveDimensionLT_of_quotient n _ fun I i hi =>
      HasProjectiveDimensionLT.subsingleton _ (n + 1) i hi _

end SatakeTheory.CoarseFunctor
