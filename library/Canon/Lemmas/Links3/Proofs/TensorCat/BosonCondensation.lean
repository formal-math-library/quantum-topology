import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.Links3.Proofs.TensorCat.AdjunctionLocalModules
import Canon.Lemmas.Links3.Proofs.TensorCat.BosonSum
import Canon.Lemmas.TensorCat.LocalModule.BosonCentralize
import Canon.Other.Proofs.Category.ModularExtension.Stacking
import Canon.Published3.TensorCat.BosonCondensation
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Condensation of a boson

The proofs describe the condensation of a boson `φ` by a functor from the centralizer of `φ` whose
right adjoint takes the unit object to `𝟙 ⊞ φ`.  The official notion is the category of local
modules over an algebra `𝟙 ⊕ φ`.

## Main results

* `Published3.Links.BosonCondensation.isBosonCondensation_iff`: for fusion categories over a field
  in which `2` is invertible, the two notions agree; over the other fields there are no official
  condensations.
-/

open CategoryTheory MonoidalCategory Limits TensorCat

universe w v v₁ v₂ u u₁ u₂

namespace Published3.Links.BosonCondensation

section Composite

open MonObj
open Functor.LaxMonoidal (ε)
open scoped Obj

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {P : Type u₁} [Category.{v₁} P]
  [MonoidalCategory P] {Q : Type u₂} [Category.{v₂} Q] [MonoidalCategory Q] (J : D ⥤ Q)
  [J.LaxMonoidal] {R : P ⥤ D} [R.LaxMonoidal]

/-- The unit of the algebra `J (R 𝟙)`. -/
theorem one_obj : η[(R ⋙ J).obj (𝟙_ P)] = ε J ≫ J.map (ε R) := by
  rw [Functor.obj.η_def]
  exact (congrArg (_ ≫ ·) ((R ⋙ J).map_id _)).trans (Category.comp_id _)

/-- The product of the algebra `J (R 𝟙)`. -/
theorem tensorHom_mul_obj {X : D} (f : X ⟶ R.obj (𝟙_ P)) :
    (J.map f ⊗ₘ J.map f) ≫ μ[(R ⋙ J).obj (𝟙_ P)] = Functor.LaxMonoidal.μ J X X ≫
      J.map ((f ⊗ₘ f) ≫ Functor.LaxMonoidal.μ R _ _ ≫ R.map (λ_ _).hom) := by
  rw [Functor.obj.μ_def, Functor.LaxMonoidal.comp_μ, J.map_comp, J.map_comp, Category.assoc]
  exact Functor.LaxMonoidal.μ_natural_assoc J f f _

end Composite

section Adjunction

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [Field k] {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D]
  {P : Type u₂} [Category.{v₂} P] [Preadditive P] [Linear k P] {F : D ⥤ P} {R : P ⥤ D} (adj : F ⊣ R)

include adj

/-- The right adjoint of a linear functor is linear. -/
theorem linear_rightAdjoint [F.Linear k] [R.Additive] : R.Linear k where
  map_smul f c := (adj.homEquiv _ _).symm.injective (by
    simp [Adjunction.homEquiv_counit, Functor.map_smul])

variable [MonoidalCategory D] [MonoidalCategory P] [F.Monoidal] [R.LaxMonoidal] [adj.IsMonoidal]

/-- The morphisms from the unit object to the algebra `R 𝟙` are multiples of its unit. -/
theorem exists_eq_smul_ε [R.Additive] [R.Linear k] (hP : ∀ f : 𝟙_ P ⟶ 𝟙_ P, ∃ c : k, f = c • 𝟙 _)
    (f : 𝟙_ D ⟶ R.obj (𝟙_ P)) : ∃ c : k, f = c • ε R := by
  obtain ⟨g, rfl⟩ := (adj.homEquiv _ _).surjective f
  obtain ⟨c, hc⟩ := hP (ε F ≫ g)
  refine ⟨c, ?_⟩
  have hg : g = c • η F := by
    rw [← Category.id_comp g, ← Functor.Monoidal.η_ε F, Category.assoc, hc, Linear.comp_smul,
      Category.comp_id]
  rw [hg, adj.homEquiv_unit, R.map_smul, Linear.comp_smul, adj.unit_app_unit_comp_map_η]

/-- The product of an invertible object of the algebra `R 𝟙` with itself is not zero. -/
theorem tensorHom_μ_ne_zero [F.Additive] [HasKernels P] [Simple (𝟙_ P)] {X : D} (e : X ⊗ X ≅ 𝟙_ D)
    {f : X ⟶ R.obj (𝟙_ P)} (hf : f ≠ 0) :
    (f ⊗ₘ f) ≫ μ R (𝟙_ P) (𝟙_ P) ≫ R.map (λ_ (𝟙_ P)).hom ≠ 0 := by
  intro h
  rw [← Category.assoc, ← zero_comp, cancel_mono] at h
  have e' : F.obj X ⊗ F.obj X ≅ 𝟙_ P :=
    Functor.Monoidal.μIso F X X ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm
  have : Simple (F.obj X) := simple_of_tensorIso_unit e' e'
  let g := (adj.homEquiv _ _).symm f
  have h0 : g ≠ 0 := fun h0 => hf (by
    rw [← (adj.homEquiv _ _).apply_symm_apply f]
    exact (congrArg _ h0).trans (adj.homAddEquiv_zero _ _))
  have := isIso_of_hom_simple h0
  have h' : δ F X X ≫ (g ⊗ₘ g) = 0 := by
    have h1 := congrArg (fun f => F.map f ≫ adj.counit.app _) h
    simp only [F.map_comp, Category.assoc, adj.map_μ_comp_counit_app_tensor, F.map_zero,
      zero_comp] at h1
    rw [← h1, ← δ_natural_assoc, tensorHom_comp_tensorHom]
    simp only [g, Adjunction.homEquiv_counit]
  exact id_nonzero (𝟙_ P) ((cancel_epi ((δ F X X ≫ (g ⊗ₘ g)) ≫ (λ_ (𝟙_ P)).hom)).1 (by
    rw [h', zero_comp, zero_comp, zero_comp]))

end Adjunction

section FreeModules

variable {P : Type u₁} [Category.{v₁} P] {Q : Type u₂} [Category.{v₂} Q] [MonoidalCategory Q]
  [BraidedCategory Q] {A : Q} [MonObj A] [IsCommMonObj A] {K : ObjectProperty Q}
  {F : K.FullSubcategory ⥤ P} {H : P ⥤ LocalMod A} (u : K.ι ⟶ F ⋙ H ⋙ LocalMod.forget A)
  (hu : ∀ X, IsIso (u.app X ▷ A ≫ ((F ⋙ H).obj X).act)) (hA : ∀ X, K X → Centralize X A)
  (hK : ∀ M : LocalMod A, K M.X)

include hu hA in
/-- A morphism from the generators of a free module to a module extends to a map of modules. -/
theorem exists_hom_gen (X : K.FullSubcategory) {N : LocalMod A} (m : X.obj ⟶ N.X) :
    ∃ f : H.obj (F.obj X) ⟶ N, u.app X ≫ f.1 = m := by
  let e := LocalMod.freeDesc (hA _ X.property) (H.obj (F.obj X)) (u.app X)
  have : IsIso e := LocalMod.isIso_of_isIso_underlying e (hu X)
  refine ⟨inv e ≫ LocalMod.freeDesc (hA _ X.property) N m, ?_⟩
  have h : u.app X = LocalMod.freeGen X.obj (hA _ X.property) ≫ e.1 :=
    (LocalMod.freeGen_freeDesc _ _ _).symm
  have h' : e.1 ≫ (inv e ≫ LocalMod.freeDesc (hA _ X.property) N m).1 =
      (LocalMod.freeDesc (hA _ X.property) N m).1 :=
    congrArg Subtype.val (IsIso.hom_inv_id_assoc e _)
  exact (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h').trans (LocalMod.freeGen_freeDesc _ _ _)))

variable [H.Full] [H.Faithful]

/-- Maps from a free module to a module are morphisms from the generators. -/
noncomputable def homEquiv (X : K.FullSubcategory) (Y : P) :
    (F.obj X ⟶ Y) ≃ (X ⟶ (K.lift (H ⋙ LocalMod.forget A) fun _ => hK _).obj Y) :=
  Equiv.ofBijective (fun f => ObjectProperty.homMk (u.app X ≫ (H.map f).1))
    ⟨fun f g h => H.map_injective (LaxLocalModules.hom_ext_gen (u.app X) (hu X)
      (congrArg K.ι.map h)), fun m => by
        obtain ⟨f, hf⟩ := exists_hom_gen u hu hA X m.hom
        exact ⟨H.preimage f, ObjectProperty.hom_ext _
          ((congrArg (fun g => u.app X ≫ g.1) (H.map_preimage f)).trans hf)⟩⟩

/-- The bijection is natural in the generators. -/
theorem homEquiv_map_comp {X X' : K.FullSubcategory} {Y : P} (f : X' ⟶ X) (g : F.obj X ⟶ Y) :
    homEquiv u hu hA hK X' Y (F.map f ≫ g) = f ≫ homEquiv u hu hA hK X Y g :=
  ObjectProperty.hom_ext _ ((congrArg (fun h => u.app _ ≫ h.1) (H.map_comp _ g)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (H.map g).1) (u.naturality f).symm).trans
      (Category.assoc _ _ _))))

/-- The underlying objects of the local modules give a right adjoint. -/
noncomputable def adjunction : F ⊣ K.lift (H ⋙ LocalMod.forget A) fun _ => hK _ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv u hu hA hK
      homEquiv_naturality_left_symm f g := by
        rw [Equiv.symm_apply_eq, homEquiv_map_comp, Equiv.apply_symm_apply]
      homEquiv_naturality_right f g := ObjectProperty.hom_ext _
        ((congrArg (fun g => u.app _ ≫ g.1) (H.map_comp f g)).trans (Category.assoc _ _ _).symm) }

end FreeModules

section Condensation

open MonObj
open Functor.LaxMonoidal (ε)
open scoped Obj

variable {k : Type w} [Field k] {Q : Type u₁} [Category.{v₁} Q] [Abelian Q] [Linear k Q]
  [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear k Q] [BraidedCategory Q]
  [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {P : Type u₂} [Category.{v₂} P] [Abelian P] [Linear k P] [MonoidalCategory P] [BraidedCategory P]
  {φ : Q} {F : (centralizer (ObjectProperty.singleton φ)).FullSubcategory ⥤ P} [F.Braided]

/-- The functor to the local modules over an algebra `𝟙 ⊕ φ` has a right adjoint. -/
theorem exists_adjunction (h : IsBosonCondensation k φ F) :
    Nonempty (φ ⊗ φ ≅ 𝟙_ Q) ∧ (∀ Y : P, ∃ X, Nonempty (Retract Y (F.obj X))) ∧
      ∃ R : P ⥤ (centralizer (ObjectProperty.singleton φ)).FullSubcategory,
        Nonempty (F ⊣ R) ∧ Nonempty ((R.obj (𝟙_ P)).obj ≅ 𝟙_ Q ⊞ φ) := by
  obtain ⟨A, _, _, j, ε, hc, ⟨hl⟩, hj, H, _, _, _, _, u, _, hu⟩ := h
  obtain ⟨p, q, hs⟩ := exists_isBosonSum_of_isColimit hl hj
  have hA (X : Q) (hX : centralizer (ObjectProperty.singleton φ) X) : Centralize X A :=
    (hs.centralize (hX φ ((ObjectProperty.singleton_iff _ _).2 rfl)).symm).symm
  have hK (M : LocalMod A) : centralizer (ObjectProperty.singleton φ) M.X :=
    fun Y hY => (ObjectProperty.singleton_iff _ _).1 hY ▸ LocalMod.centralize_of_mul_eq j ε hj M
  refine ⟨⟨ε⟩, fun Y => ?_, _, ⟨adjunction u hu hA hK⟩, ⟨?_⟩⟩
  · obtain ⟨i, r, hir⟩ := LocalMod.exists_retract_free hc.2.1 (H.obj Y) (hA _ (hK _))
    let X : (centralizer (ObjectProperty.singleton φ)).FullSubcategory := ⟨(H.obj Y).X, hK _⟩
    let e := LocalMod.freeDesc (hA _ X.property) (H.obj (F.obj X)) (u.app X)
    have : IsIso e := LocalMod.isIso_of_isIso_underlying e (hu X)
    exact ⟨X, ⟨H.preimage (i ≫ e), H.preimage (inv e ≫ r), H.map_injective (by simp [hir])⟩⟩
  · exact (LocalMod.forget A).mapIso (Functor.Monoidal.εIso H).symm ≪≫
      hl.coconePointUniqueUpToIso (BinaryBiproduct.isColimit (𝟙_ Q) φ)

/-- An algebra `𝟙 ⊕ φ` is condensable only if `2` is invertible. -/
theorem two_ne_zero_of_isBosonCondensation (h1 : 𝟙 (𝟙_ Q) ≠ 0) (h : IsBosonCondensation k φ F) :
    (2 : k) ≠ 0 := by
  obtain ⟨A, _, _, j, ε, hc, ⟨hl⟩, hj, -⟩ := h
  obtain ⟨p, q, hs⟩ := exists_isBosonSum_of_isColimit hl hj
  have hη : η[A] ≠ 0 := fun h => h1 (by rw [← hs.one_comp_p, h, zero_comp])
  exact two_ne_zero_of_isSeparableAlgebra hs h1 (fun f =>
    ((finrank_eq_one_iff_of_nonzero' _ hη).1 hc.2.2 f).imp fun _ h => h.symm) hc.2.1

variable [RigidCategory Q] [Canon.IsFusionCategory k Q] [MonoidalPreadditive P]
  [MonoidalLinear k P] [RigidCategory P] [Canon.IsFusionCategory k P]

/-- A functor whose right adjoint takes the unit object to `𝟙 ⊞ φ` is the functor to the local
modules over an algebra `𝟙 ⊕ φ`. -/
theorem isBosonCondensation [F.Additive] [F.Linear k] (h2 : (2 : k) ≠ 0) (ε₀ : φ ⊗ φ ≅ 𝟙_ Q)
    (hF : ∀ Y : P, ∃ X, Nonempty (Retract Y (F.obj X)))
    {R : P ⥤ (centralizer (ObjectProperty.singleton φ)).FullSubcategory} (adj : F ⊣ R)
    (e : (R.obj (𝟙_ P)).obj ≅ 𝟙_ Q ⊞ φ) : IsBosonCondensation k φ F := by
  let _ := adj.rightAdjointLaxMonoidal
  have : adj.IsMonoidal := inferInstance
  let _ := ProjectionFormula.laxBraided adj
  have : R.Additive := adj.right_adjoint_additive
  have : R.Linear k := linear_rightAdjoint adj
  have := IsFusion.of_otherFusionCategory k P
  have := IsFusion.of_otherFusionCategory k Q
  have : Simple (𝟙_ P) := IsFusion.simple_unit k P
  have : Simple (𝟙_ Q) := IsFusion.simple_unit k Q
  let J := (centralizer (ObjectProperty.singleton φ)).ι
  let A := (R ⋙ J).obj (𝟙_ P)
  have hP (f : 𝟙_ P ⟶ 𝟙_ P) : ∃ c : k, f = c • 𝟙 _ :=
    ((finrank_eq_one_iff_of_nonzero' _ (id_nonzero _)).1
      Canon.IsFusionCategory.finrank_end_unit f).imp fun _ h => h.symm
  have hA (f : 𝟙_ Q ⟶ A) : ∃ c : k, f = c • η[A] := by
    obtain ⟨c, hc⟩ := exists_eq_smul_ε (k := k) adj hP (ObjectProperty.homMk f)
    refine ⟨c, (congrArg J.map hc).trans ((J.map_smul _ _).trans (congrArg (c • ·) ?_))⟩
    exact ((Category.id_comp _).symm.trans (one_obj J (R := R)).symm)
  let r : φ ⟶ A := biprod.inr ≫ e.inv
  have hφ : centralizer (ObjectProperty.singleton φ) φ :=
    (centralizer (ObjectProperty.singleton φ)).prop_of_retract
      ⟨r, e.hom ≫ biprod.snd, by simp [r]⟩ (R.obj (𝟙_ P)).property
  let r' : (⟨φ, hφ⟩ : (centralizer (ObjectProperty.singleton φ)).FullSubcategory) ⟶ R.obj (𝟙_ P) :=
    ObjectProperty.homMk r
  have : Simple φ := simple_of_tensorIso_unit ε₀ ε₀
  have hr : (r ⊗ₘ r) ≫ μ[A] ≠ 0 := fun h0 =>
    tensorHom_μ_ne_zero adj (ObjectProperty.isoMk _ ε₀) (f := r')
      (fun h => id_nonzero φ (by
        have h : r = 0 := congrArg J.map h
        have h' : r ≫ e.hom ≫ biprod.snd = 𝟙 φ := by simp [r]
        rw [← h', h, zero_comp]))
      (J.map_injective (by
        rw [J.map_zero]
        exact (Category.id_comp _).symm.trans ((tensorHom_mul_obj J r').symm.trans h0)))
  obtain ⟨p, q, ε, hs⟩ := exists_isBosonSum (A := A) e ε₀ (id_nonzero _) hA hr
  have hη : η[A] ≠ 0 := fun h => id_nonzero (𝟙_ Q) (by rw [← hs.one_comp_p, h, zero_comp])
  have hc : IsCondensable k A := ⟨inferInstance, isSeparableAlgebra h2 hs,
    (finrank_eq_one_iff_of_nonzero' _ hη).2 fun f => (hA f).imp fun _ h => h.symm⟩
  have hJ (X : (centralizer (ObjectProperty.singleton φ)).FullSubcategory) :
      Centralize (J.obj X) A :=
    (hs.centralize (X.property φ ((ObjectProperty.singleton_iff _ _).2 rfl)).symm).symm
  have hD (X : (centralizer (ObjectProperty.singleton φ)).FullSubcategory) :
      ∃ X', Nonempty (ExactPairing X X') := ⟨Xᘁ, ⟨inferInstance⟩⟩
  have hM (M : LocalMod A) : J.essImage M.X :=
    J.obj_mem_essImage ⟨M.X, fun Y hY => (ObjectProperty.singleton_iff _ _).1 hY ▸
      LocalMod.centralize_of_mul_eq r ε hs.mul M⟩
  let := LaxLocalModules.monoidal J adj hD hJ hF
  have := LaxLocalModules.faithful_toLocalMod J adj hF
  have := LaxLocalModules.full_toLocalMod J adj hD hF
  have := LaxLocalModules.essSurj_toLocalMod J adj hD hJ hc.2.1 hM
  exact ⟨A, inferInstance, inferInstance, r, ε, hc, nonempty_isColimit hs, hs.mul,
    LaxLocalModules.toLocalMod (R ⋙ J), { }, { }, ⟨LocalMod.hom_ext (R ⋙ J).map_add⟩,
    ⟨fun f c => LocalMod.hom_ext ((R ⋙ J).map_smul c f)⟩, LaxLocalModules.genNatTrans J adj,
    LaxLocalModules.isMonoidal_genNatTrans J adj,
    fun X => LaxLocalModules.isIso_gen_act J adj X (Xᘁ)⟩

/-- **The condensation of a boson.**  For fusion categories over any field, a functor is an official
condensation of `φ` exactly when it is one in the sense of the proofs and `2` is invertible in the
field: otherwise no algebra on `𝟙 ⊕ φ` is separable. -/
theorem isBosonCondensation_iff (φ : Q)
    (F : (centralizer (ObjectProperty.singleton φ)).FullSubcategory ⥤ P) [h : F.Braided]
    [h' : F.Additive] [h'' : F.Linear k] :
    IsBosonCondensation k φ F ↔ (2 : k) ≠ 0 ∧
      @Canon.IsCondensation k _ Q _ _ _ _ _ _ _ _ P _ _ _ _ _ _ _ _ _ _ φ F h h' h'' := by
  refine ⟨fun hF => ⟨two_ne_zero_of_isBosonCondensation ?_ hF, exists_adjunction hF⟩,
    fun ⟨h2, ⟨ε⟩, hF, _, ⟨adj⟩, ⟨e⟩⟩ => isBosonCondensation h2 ε hF adj e⟩
  have := IsFusion.of_otherFusionCategory k Q
  have : Simple (𝟙_ Q) := IsFusion.simple_unit k Q
  exact id_nonzero _

end Condensation

end Published3.Links.BosonCondensation
