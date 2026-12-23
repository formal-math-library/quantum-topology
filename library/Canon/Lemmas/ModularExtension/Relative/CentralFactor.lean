import Canon.Lemmas.ModularExtension.Relative.MonoidalIso
import Canon.Lemmas.TensorCat.CentralAlgebra.Central
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.WittGroup.CondensationFPdim
import Canon.Lemmas.TensorCat.WittGroup.LocalFactor

/-!
# A fusion category as the modules over a central algebra

Let `G : P ⥤ Z(M)` be a braided functor from a braided fusion category to the Drinfeld centre of a
fusion category, `F` its composite with the forgetful functor, `A` a condensable algebra of `P` and
`e : F A ⟶ 𝟙` a morphism of algebras. The functor `h ↦ F h ≫ e` on free modules is monoidal, since
the half-braidings move the factor `F A` past the objects `F W`
(`TensorCat.FreeMod.μ_slide_evalAt_of_central`). When the morphisms `X ⟶ A` have the dimension of
the morphisms `F X ⟶ 𝟙`, and the dimension of `M` is that of the category of modules, it extends to
an equivalence of the modules over `A` with `M`, under which `F` is the free module functor:
`TensorCat.ProjMod.exists_equivalence_of_central`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory MonObj

universe w v u u₂

namespace CategoryTheory.Idempotents.Karoubi

attribute [local instance] monoidalCategory functorExtensionMonoidal

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  (G : C ⥤ D) [G.Monoidal]

/-- The extension of a functor to the Karoubi envelopes restricts to it. -/
def extensionIso : toKaroubi C ⋙ (functorExtension₂ C D).obj G ≅ G ⋙ toKaroubi D :=
  (functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app G

/-- The extension of a monoidal functor restricts to it as a monoidal functor. -/
instance isMonoidal_extensionIso_hom : NatTrans.IsMonoidal (extensionIso G).hom where
  unit := by
    apply Hom.ext
    change (Functor.LaxMonoidal.ε G ≫ G.map (𝟙 (𝟙_ C))) ≫ 𝟙 _ = 𝟙 _ ≫ Functor.LaxMonoidal.ε G
    simp
  tensor X Y := by
    apply Hom.ext
    change (((G.map (𝟙 X) ⊗ₘ G.map (𝟙 Y)) ≫ Functor.LaxMonoidal.μ G X Y) ≫
      G.map (𝟙 (X ⊗ Y))) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ Functor.LaxMonoidal.μ G X Y
    simp

end CategoryTheory.Idempotents.Karoubi

namespace TensorCat

namespace FreeMod

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  {M : Type u₂} [Category.{v} M] [MonoidalCategory M]
  (G : P ⥤ DrinfeldCenter M) [G.Braided] {E : P}
  (e : (G ⋙ DrinfeldCenter.forget M).obj E ⟶ 𝟙_ M)

/-- Evaluating the factor `E` is compatible with a right factor when the functor factors through
a braided functor to the Drinfeld centre. -/
theorem μ_slide_evalAt_of_central (V W : P) :
    Functor.LaxMonoidal.μ (G ⋙ DrinfeldCenter.forget M) (V ⊗ E) W ≫
        (G ⋙ DrinfeldCenter.forget M).map (slide E V W) ≫
          evalAt (G ⋙ DrinfeldCenter.forget M) e (V ⊗ W) =
      evalAt (G ⋙ DrinfeldCenter.forget M) e V ▷ (G ⋙ DrinfeldCenter.forget M).obj W ≫
        Functor.LaxMonoidal.μ (G ⋙ DrinfeldCenter.forget M) V W := by
  let Φ := G ⋙ DrinfeldCenter.forget M
  let b := DrinfeldCenter.halfBraiding (G.obj W) (Φ.obj E)
  have hb : Functor.LaxMonoidal.μ Φ E W ≫ Φ.map (β_ W E).inv =
      b.inv ≫ Functor.LaxMonoidal.μ Φ W E := by
    have h := congrArg (DrinfeldCenter.forget M).map (Functor.LaxBraided.braided (F := G) W E)
    rw [Functor.map_comp, Functor.map_comp, DrinfeldCenter.forget_map_braiding_hom] at h
    have h1 : Functor.LaxMonoidal.μ Φ W E ≫ Φ.map (β_ W E).hom =
        b.hom ≫ Functor.LaxMonoidal.μ Φ E W := by
      exact (congrArg (· ≫ Φ.map (β_ W E).hom) (Category.id_comp _)).trans
        (h.trans (congrArg (b.hom ≫ ·) (Category.id_comp _).symm))
    rw [← cancel_mono (Φ.map (β_ W E).hom), Category.assoc, Category.assoc, h1,
      Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id, Φ.map_id, Category.comp_id]
  have hn : b.inv ≫ Φ.obj W ◁ e = e ▷ Φ.obj W ≫ (λ_ (Φ.obj W)).hom ≫ (ρ_ (Φ.obj W)).inv := by
    have h := DrinfeldCenter.halfBraiding_naturality (G.obj W) e
    have h1 : (DrinfeldCenter.halfBraiding (G.obj W) (𝟙_ M)).hom =
        (ρ_ (Φ.obj W)).hom ≫ (λ_ (Φ.obj W)).inv :=
      HalfBraiding.β_tensorUnit_hom_eq (show Center M from G.obj W).2
    rw [h1] at h
    have h2 : Φ.obj W ◁ e ≫ (ρ_ (Φ.obj W)).hom ≫ (λ_ (Φ.obj W)).inv = b.hom ≫ e ▷ Φ.obj W := h
    rw [Iso.inv_comp_eq, ← reassoc_of% h2, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← cancel_epi (Functor.LaxMonoidal.μ Φ V E ▷ Φ.obj W), slide, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, Functor.LaxMonoidal.associativity_assoc,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, ← whiskerLeft_comp_assoc, hb,
    μ_associator_inv_evalAt, ← whiskerLeft_comp_assoc, Category.assoc, μ_evalAt,
    ← comp_whiskerRight_assoc, μ_evalAt, reassoc_of% hn]
  monoidal

variable [MonObj E] [IsCommMonObj E] (Φ : P ⥤ M) [Φ.Monoidal] (e' : Φ.obj E ⟶ 𝟙_ M)
  (he₁ : Functor.LaxMonoidal.ε Φ ≫ Φ.map η[E] ≫ e' = 𝟙 (𝟙_ M))
  (he₂ : Functor.LaxMonoidal.μ Φ E E ≫ Φ.map μ[E] ≫ e' = (e' ⊗ₘ e') ≫ (λ_ (𝟙_ M)).hom)
  (hs : ∀ V W : P, Functor.LaxMonoidal.μ Φ (V ⊗ E) W ≫ Φ.map (slide E V W) ≫
    evalAt Φ e' (V ⊗ W) = evalAt Φ e' V ▷ Φ.obj W ≫ Functor.LaxMonoidal.μ Φ V W)

/-- The functor on free modules extends the given monoidal functor as a monoidal functor. -/
theorem isMonoidal_freeLiftIso_hom :
    letI := liftMonoidalOfSlide Φ e' he₁ he₂ hs
    NatTrans.IsMonoidal (freeLiftIso Φ e' he₁ he₂).hom :=
  letI := liftMonoidalOfSlide Φ e' he₁ he₂ hs
  { unit := (Category.comp_id _).trans
      ((congrArg (Functor.LaxMonoidal.ε Φ ≫ ·) ((lift Φ e' he₁ he₂).map_id _)).trans
        (Category.comp_id _))
    tensor := fun V W => ((Category.comp_id _).trans
      ((congrArg (Functor.LaxMonoidal.μ Φ V W ≫ ·) ((lift Φ e' he₁ he₂).map_id _)).trans
        (Category.comp_id _))).trans
          ((congrArg (· ≫ Functor.LaxMonoidal.μ Φ V W) (id_tensorHom_id _ _)).trans
            (Category.id_comp _)).symm }

end FreeMod

namespace ProjMod

variable (k : Type w) [Field k] [IsAlgClosed k]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear k P] [IsFusion k P]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [MonoidalPreadditive M] [MonoidalLinear k M] [IsFusion k M]
  {A : P} [MonObj A] [IsCommMonObj A]

omit [IsAlgClosed k] [IsFusion k M] [IsCommMonObj A] [BraidedCategory P] [MonObj A] in
/-- When the dimension of the morphisms from `F X` to the unit object is at most that of the
morphisms from `X` to `A`, for all `X`, then the dimension of the morphisms from `F V` to `F W` is
at most that of the morphisms from `V` to `W ⊗ A`. -/
theorem finrank_map_hom_le (F : P ⥤ M) [F.Monoidal]
    (h : ∀ X : P, Module.finrank k (F.obj X ⟶ 𝟙_ M) ≤ Module.finrank k (X ⟶ A)) (V W : P) :
    Module.finrank k (F.obj V ⟶ F.obj W) ≤ Module.finrank k (V ⟶ W ⊗ A) := by
  let _ : RigidCategory P := IsMultitensor.rigidCategory k P
  let _ := Functor.Monoidal.mapExactPairing F W (Wᘁ : P)
  rw [← (Semisimple.tensorLeftHomLinearEquiv (k := k) V W (Wᘁ : P) A).finrank_eq]
  refine (Eq.trans ?_ (Linear.homCongr k (Functor.Monoidal.μIso F (Wᘁ : P) V)
    (Iso.refl (𝟙_ M))).finrank_eq).trans_le (h _)
  rw [(Semisimple.tensorLeftHomLinearEquiv (k := k) (F.obj V) (F.obj W) (F.obj (Wᘁ : P))
    (𝟙_ M)).finrank_eq]
  exact (Linear.homCongr k (Iso.refl _) (ρ_ (F.obj W)).symm).finrank_eq

/-- **A fusion category as the modules over a central algebra.**  Let `G : P ⥤ Z(M)` be a braided
functor with underlying functor `F : P ⥤ M`, and `e : F A ⟶ 𝟙` a morphism of algebras for a
condensable algebra `A`. If every morphism `F X ⟶ 𝟙` factors through `e` by a morphism `X ⟶ A`, and
the dimension of `M` is at most that of the category of `A`-modules, then the modules over `A` are
monoidally equivalent to `M`, the free module on `V` corresponding to `F V`. -/
theorem exists_equivalence_of_central (hA : IsCondensable k A) (G : P ⥤ DrinfeldCenter M)
    [G.Braided] [(G ⋙ DrinfeldCenter.forget M).Additive]
    [(G ⋙ DrinfeldCenter.forget M).Linear k]
    (e : (G ⋙ DrinfeldCenter.forget M).obj A ⟶ 𝟙_ M)
    (he₁ : Functor.LaxMonoidal.ε (G ⋙ DrinfeldCenter.forget M) ≫
      (G ⋙ DrinfeldCenter.forget M).map η[A] ≫ e = 𝟙 (𝟙_ M))
    (he₂ : Functor.LaxMonoidal.μ (G ⋙ DrinfeldCenter.forget M) A A ≫
      (G ⋙ DrinfeldCenter.forget M).map μ[A] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ M)).hom)
    (he₃ : ∀ (X : P) (g : (G ⋙ DrinfeldCenter.forget M).obj X ⟶ 𝟙_ M),
      ∃ h : X ⟶ A, (G ⋙ DrinfeldCenter.forget M).map h ≫ e = g)
    (hFP : FPdimCat k M * FPdim A ≤ FPdimCat k P) :
    ∃ (K : ProjMod A ⥤ M) (_ : K.Monoidal), K.IsEquivalence ∧ K.Additive ∧ K.Linear k ∧
      Functor.MonoidallyIso (free A ⋙ K) (G ⋙ DrinfeldCenter.forget M) := by
  let Φ := G ⋙ DrinfeldCenter.forget M
  let _ : Linear k (Karoubi M) := Karoubi.linear k
  have : IsIdempotentComplete M :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  let L := FreeMod.lift Φ e he₁ he₂
  have : L.Linear k := FreeMod.lift_linear Φ e he₁ he₂ k
  let _ : L.Monoidal :=
    FreeMod.liftMonoidalOfSlide Φ e he₁ he₂ (FreeMod.μ_slide_evalAt_of_central G e)
  let _ := Karoubi.monoidalCategory (C := M)
  let H := (functorExtension₂ (FreeMod A) M).obj L
  let _ : H.Monoidal := Karoubi.functorExtensionMonoidal L
  have : H.Additive := { map_add := fun {_ _ f g} => Karoubi.hom_ext _ _ L.map_add }
  have : H.Linear k := { map_smul := fun f r => Karoubi.hom_ext _ _ (Functor.map_smul L r f.f) }
  have : IsFusion k (ProjMod A) := ProjMod.isFusion k hA
  have : H.Faithful := by
    have hsimple : Simple (𝟙_ M) := simple_unit_of_isSemisimple k
    exact faithful_of_monoidal k H fun h => id_nonzero (𝟙_ M) (congrArg Karoubi.Hom.f h)
  have : L.Faithful :=
    ⟨fun {V W} f g h => (toKaroubi (FreeMod A)).map_injective
      (H.map_injective (Karoubi.hom_ext _ _ h))⟩
  have : L.Full := by
    refine ⟨fun {V W} => ?_⟩
    have := IsLocallyFinite.finite_hom (k := k) (C := M)
    have := IsLocallyFinite.finite_hom (k := k) (C := P)
    have : FiniteDimensional k (V ⟶ W) :=
      Module.Finite.equiv (FreeMod.homLinearEquiv k V W).symm
    have hdim := finrank_map_hom_le k Φ (fun X => LinearMap.finrank_le_finrank_of_surjective
      (f := (Linear.rightComp k (Φ.obj X) e).comp (Φ.mapLinearMap k)) (he₃ X)) V.obj W.obj
    rw [← (FreeMod.homLinearEquiv k V W).finrank_eq] at hdim
    have hinj : Function.Injective (L.mapLinearMap k (X := V) (Y := W)) :=
      fun _ _ h => L.map_injective h
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) hdim)).1 hinj
  have : H.Full := functorExtension₂_obj_full L
  let q : M ≌ Karoubi M := toKaroubiEquivalence M
  have : q.functor.Additive := inferInstanceAs (toKaroubi M).Additive
  have : q.functor.Linear k := { map_smul := fun _ _ => Karoubi.hom_ext _ _ rfl }
  let _ : q.functor.Monoidal := Karoubi.toKaroubiMonoidalB
  let _ : q.inverse.Monoidal := q.inverseMonoidal
  have hess : (H ⋙ q.inverse).EssSurj := by
    refine essSurj_of_FPdimCat_le k (H ⋙ q.inverse) ?_
    have h0 : 0 < FPdim A := zero_lt_one.trans_le (FrobeniusPerron.one_le_FPdim k A fun h => by
      have h1 : Subsingleton (𝟙_ P ⟶ A) := ⟨fun f g => h.eq_of_tgt f g⟩
      exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans hA.2.2))
    refine le_of_mul_le_mul_right ?_ h0
    rwa [ProjMod.FPdimCat_mul_FPdim k]
  have := isMonoidal_inverseMonoidal q
  have h₁ : Functor.MonoidallyIso (FreeMod.free A ⋙ L) Φ := ⟨FreeMod.freeLiftIso Φ e he₁ he₂,
    FreeMod.isMonoidal_freeLiftIso_hom Φ e he₁ he₂ (FreeMod.μ_slide_evalAt_of_central G e)⟩
  have h₂ : Functor.MonoidallyIso (toKaroubi (FreeMod A) ⋙ H) (L ⋙ q.functor) :=
    ⟨Karoubi.extensionIso L, Karoubi.isMonoidal_extensionIso_hom L⟩
  refine ⟨H ⋙ q.inverse, inferInstance, { }, inferInstance, inferInstance, ?_⟩
  have h₃ : Functor.MonoidallyIso (free A ⋙ H) (Φ ⋙ q.functor) :=
    (Functor.MonoidallyIso.assoc _ _ _).trans ((h₂.comp_left (FreeMod.free A)).trans
      ((Functor.MonoidallyIso.assoc _ _ _).symm.trans (h₁.comp_right q.functor)))
  exact (Functor.MonoidallyIso.assoc _ _ _).symm.trans ((h₃.comp_right q.inverse).trans
    ((Functor.MonoidallyIso.assoc _ _ _).trans
      (((Functor.MonoidallyIso.unit q).comp_left Φ).trans (Functor.MonoidallyIso.comp_id Φ))))

end ProjMod

end TensorCat
