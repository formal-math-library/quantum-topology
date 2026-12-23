import Canon.Lemmas.StatementNotions.EtaleCohomology.Framework
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.FiniteLevel
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Retraction

/-!
# Flasque functors from flasque functors on algebras of finite type

Over a Noetherian ring, a functor on algebras of finite type with natural retractions for étale
covers extends to a functor on all algebras with the same property.
-/

universe u

open CategoryTheory TensorProduct

namespace StatementNotions.EtaleCohomology

variable {k : Type u} [CommRing k]

/-- A functor on algebras of finite type with the properties of `IsFlasque`. -/
structure IsFlasqueOnFiniteType (F : FGAlgCat.{u} k ⥤ AddCommGrpCat.{u}) : Prop where
  bijective_prod (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [Algebra.FiniteType k R] [Algebra.FiniteType k S] :
    Function.Bijective fun x : F.obj (FGAlgCat.of k (R × S)) ↦
      (F.map (FGAlgCat.ofHom (AlgHom.fst k R S)) x, F.map (FGAlgCat.ofHom (AlgHom.snd k R S)) x)
  exists_retraction (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra A B] [Algebra.Etale A B] [Module.FaithfullyFlat A B] :
    ∃ ρ : ∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        [Algebra.FiniteType k E], F.obj (FGAlgCat.of k (E ⊗[A] B)) →+ F.obj (FGAlgCat.of k E),
      (∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        [Algebra.FiniteType k E] (x : F.obj (FGAlgCat.of k E)),
        ρ E (F.map (FGAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := k))) x) = x) ∧
      ∀ (E E' : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        [Algebra.FiniteType k E] [CommRing E'] [Algebra k E'] [Algebra A E'] [IsScalarTower k A E']
        [Algebra.FiniteType k E'] (f : E →ₐ[A] E') (x : F.obj (FGAlgCat.of k (E ⊗[A] B))),
        F.map (FGAlgCat.ofHom (f.restrictScalars k)) (ρ E x) =
          ρ E' (F.map (FGAlgCat.ofHom (tensorMap B f)) x)

section

variable {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] [Algebra A B]
  [Algebra A' A] [Algebra A' B'] (e : B ≃ₐ[A] A ⊗[A'] B')

/-- The base change of `E` along `A → B = A ⊗[A'] B'` is the base change along `A' → B'`. -/
noncomputable def cancelEquiv (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [Algebra A' E]
    [IsScalarTower A' A E] : E ⊗[A'] B' ≃ₐ[k] E ⊗[A] B :=
  ((Algebra.TensorProduct.cancelBaseChange A' A E E B').symm.trans
    (Algebra.TensorProduct.congr AlgEquiv.refl e.symm)).restrictScalars k

lemma cancelEquiv_tmul {E : Type u} [CommRing E] [Algebra k E] [Algebra A E] [Algebra A' E]
    [IsScalarTower A' A E] (x : E) (b : B') :
    cancelEquiv (k := k) e E (x ⊗ₜ b) = x ⊗ₜ e.symm (1 ⊗ₜ b) := by
  simp [cancelEquiv]

variable {E E' : Type u} [CommRing E] [Algebra k E] [Algebra A E] [Algebra A' E]
  [IsScalarTower A' A E] [CommRing E'] [Algebra k E'] [Algebra A E'] [Algebra A' E']
  [IsScalarTower A' A E']

lemma cancelEquiv_symm_comp_includeLeft :
    (cancelEquiv (k := k) e E).symm.toAlgHom.comp (Algebra.TensorProduct.includeLeft (S := k)) =
      Algebra.TensorProduct.includeLeft := by
  refine AlgHom.ext fun x ↦ (cancelEquiv (k := k) e E).symm_apply_eq.2 ?_
  refine Eq.trans ?_ (cancelEquiv_tmul e x 1).symm
  rw [← Algebra.TensorProduct.one_def, map_one]
  rfl

variable [Algebra k A] [Algebra k A'] [IsScalarTower k A E] [IsScalarTower k A' E]
  [IsScalarTower k A E'] [IsScalarTower k A' E']

lemma cancelEquiv_symm_comp_tensorMap (f : E →ₐ[A] E') :
    (cancelEquiv (k := k) e E').symm.toAlgHom.comp (tensorMap B f) =
      (tensorMap B' (f.restrictScalars A')).comp (cancelEquiv e E).symm.toAlgHom := by
  refine AlgHom.ext fun z ↦ (cancelEquiv (k := k) e E').symm_apply_eq.2 ?_
  obtain ⟨w, rfl⟩ := (cancelEquiv (k := k) e E).surjective z
  have h : (cancelEquiv (k := k) e E).symm.toAlgHom (cancelEquiv e E w) = w :=
    (cancelEquiv (k := k) e E).symm_apply_apply w
  rw [AlgHom.comp_apply, h]
  clear h
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x b =>
    rw [cancelEquiv_tmul]
    exact (cancelEquiv_tmul e (f x) b).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end

namespace IsFlasqueOnFiniteType

variable {F : FGAlgCat.{u} k ⥤ AddCommGrpCat.{u}} (hF : IsFlasqueOnFiniteType F)

include hF in
lemma bijective_prod_extension (R S : Type u) [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] :
    Function.Bijective fun x : (extension F).obj (.of k (R × S)) ↦
      ((extension F).map (CommAlgCat.ofHom (AlgHom.fst k R S)) x,
        (extension F).map (CommAlgCat.ofHom (AlgHom.snd k R S)) x) := by
  constructor
  · intro x y h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    rw [← sub_eq_zero] at h1 h2 ⊢
    replace h1 :=
      (map_sub ((extension F).map (CommAlgCat.ofHom (AlgHom.fst k R S))).hom x y).trans h1
    replace h2 :=
      (map_sub ((extension F).map (CommAlgCat.ofHom (AlgHom.snd k R S))).hom x y).trans h2
    generalize x - y = z at h1 h2 ⊢
    obtain ⟨T, _, _, _, φ, t, rfl⟩ := extension.exists_mk z
    obtain ⟨T₁, _, _, _, f₁, ψ₁, h3, h4⟩ :=
      extension.exists_map_eq_zero ((extension.map_mk _ _ _).symm.trans h1)
    obtain ⟨T₂, _, _, _, f₂, ψ₂, h5, h6⟩ :=
      extension.exists_map_eq_zero ((extension.map_mk _ _ _).symm.trans h2)
    have h7 : F.map (FGAlgCat.ofHom (f₁.prod f₂)) t = 0 := by
      refine (hF.bijective_prod T₁ T₂).1 (Prod.ext ?_ ?_)
      · exact (ConcreteCategory.congr_hom (F.map_comp (FGAlgCat.ofHom (f₁.prod f₂))
          (FGAlgCat.ofHom (AlgHom.fst k T₁ T₂))) t).symm.trans (h4.trans (map_zero _).symm)
      · exact (ConcreteCategory.congr_hom (F.map_comp (FGAlgCat.ofHom (f₁.prod f₂))
          (FGAlgCat.ofHom (AlgHom.snd k T₁ T₂))) t).symm.trans (h6.trans (map_zero _).symm)
    have h8 : (AlgHom.prodMap ψ₁ ψ₂).comp (f₁.prod f₂) = φ :=
      AlgHom.ext fun x ↦ Prod.ext (DFunLike.congr_fun h3 x) (DFunLike.congr_fun h5 x)
    rw [← h8, ← extension.mk_map, h7, map_zero]
  · rintro ⟨x, y⟩
    obtain ⟨T, _, _, _, φ, t, rfl⟩ := extension.exists_mk x
    obtain ⟨T', _, _, _, φ', t', rfl⟩ := extension.exists_mk y
    obtain ⟨s, hs⟩ := (hF.bijective_prod T T').2 (t, t')
    have h1 : F.map (FGAlgCat.ofHom (AlgHom.fst k T T')) s = t := congr_arg Prod.fst hs
    have h2 : F.map (FGAlgCat.ofHom (AlgHom.snd k T T')) s = t' := congr_arg Prod.snd hs
    exact ⟨extension.mk F (AlgHom.prodMap φ φ') s, Prod.ext
      ((extension.map_mk _ _ _).trans ((extension.mk_map (AlgHom.fst k T T') φ s).symm.trans
        (congr_arg (extension.mk F φ) h1)))
      ((extension.map_mk _ _ _).trans ((extension.mk_map (AlgHom.snd k T T') φ' s).symm.trans
        (congr_arg (extension.mk F φ') h2)))⟩

include hF in
lemma exists_retraction_of_isNoetherianRing [IsNoetherianRing k] (A B : Type u) [CommRing A]
    [CommRing B] [Algebra k A] [Algebra A B] [Algebra.Etale A B] [Module.FaithfullyFlat A B] :
    ∃ ρ : ∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E],
        (extension F).obj (.of k (E ⊗[A] B)) →+ (extension F).obj (.of k E),
      (∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        (x : (extension F).obj (.of k E)), ρ E ((extension F).map
          (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := k))) x) = x) ∧
      ∀ (E E' : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        [CommRing E'] [Algebra k E'] [Algebra A E'] [IsScalarTower k A E'] (f : E →ₐ[A] E')
        (x : (extension F).obj (.of k (E ⊗[A] B))),
        (extension F).map (CommAlgCat.ofHom (f.restrictScalars k)) (ρ E x) =
          ρ E' ((extension F).map (CommAlgCat.ofHom (tensorMap B f)) x) := by
  obtain ⟨A', B', _, _, _, _, _, _, _, _, _, ⟨e⟩⟩ := exists_finiteType_faithfullyFlat k A B
  obtain ⟨ρ₀, h1, h2⟩ := hF.exists_retraction A' B'
  obtain ⟨ρ, h3, h4⟩ := exists_retraction_extension h2 h1
  have h5 (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
      [Algebra A' E] [IsScalarTower A' A E] : IsScalarTower k A' E := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k A E, IsScalarTower.algebraMap_apply k A' A,
      IsScalarTower.algebraMap_apply A' A E]
  let ρ' (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
      [Algebra A' E] [IsScalarTower A' A E] :
      (extension F).obj (.of k (E ⊗[A] B)) →+ (extension F).obj (.of k E) :=
    have := h5 E
    (ρ E).comp ((extension F).map (CommAlgCat.ofHom (cancelEquiv (k := k) e E).symm.toAlgHom)).hom
  have h6 (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E] [Algebra A' E]
      [IsScalarTower A' A E] (x : (extension F).obj (.of k E)) : ρ' E ((extension F).map
        (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := k))) x) = x := by
    have := h5 E
    refine (congr_arg (ρ E) ?_).trans (h3 E x)
    rw [← cancelEquiv_symm_comp_includeLeft e]
    exact (ConcreteCategory.congr_hom ((extension F).map_comp (CommAlgCat.ofHom _)
      (CommAlgCat.ofHom _)) x).symm
  have h7 (E E' : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
      [Algebra A' E] [IsScalarTower A' A E] [CommRing E'] [Algebra k E'] [Algebra A E']
      [IsScalarTower k A E'] [Algebra A' E'] [IsScalarTower A' A E'] (f : E →ₐ[A] E')
      (x : (extension F).obj (.of k (E ⊗[A] B))) :
      (extension F).map (CommAlgCat.ofHom (f.restrictScalars k)) (ρ' E x) =
        ρ' E' ((extension F).map (CommAlgCat.ofHom (tensorMap B f)) x) := by
    have := h5 E
    have := h5 E'
    refine (h4 E E' (f.restrictScalars A') _).trans (congr_arg (ρ E') ?_)
    refine (ConcreteCategory.congr_hom ((extension F).map_comp (CommAlgCat.ofHom _)
      (CommAlgCat.ofHom _)) x).symm.trans (Eq.trans ?_ (ConcreteCategory.congr_hom
        ((extension F).map_comp (CommAlgCat.ofHom _) (CommAlgCat.ofHom _)) x))
    exact congr_arg (fun f ↦ (extension F).map (CommAlgCat.ofHom f) x)
      (cancelEquiv_symm_comp_tensorMap e f).symm
  refine ⟨fun E _ _ _ _ ↦
    letI := Algebra.compHom E (algebraMap A' A)
    haveI : IsScalarTower A' A E := .of_algebraMap_eq fun _ ↦ rfl
    ρ' E, fun E _ _ _ _ ↦ ?_, fun E E' _ _ _ _ _ _ _ _ ↦ ?_⟩
  · let := Algebra.compHom E (algebraMap A' A)
    have : IsScalarTower A' A E := .of_algebraMap_eq fun _ ↦ rfl
    exact h6 E
  · let := Algebra.compHom E (algebraMap A' A)
    have : IsScalarTower A' A E := .of_algebraMap_eq fun _ ↦ rfl
    let := Algebra.compHom E' (algebraMap A' A)
    have : IsScalarTower A' A E' := .of_algebraMap_eq fun _ ↦ rfl
    exact h7 E E'

include hF in
/-- The extension to all algebras of a flasque functor on algebras of finite type is flasque. -/
theorem isFlasque_extension [IsNoetherianRing k] : IsFlasque (extension F) where
  preservesFilteredColimits := inferInstance
  bijective_prod := hF.bijective_prod_extension
  exists_retraction := hF.exists_retraction_of_isNoetherianRing

end IsFlasqueOnFiniteType

end StatementNotions.EtaleCohomology
