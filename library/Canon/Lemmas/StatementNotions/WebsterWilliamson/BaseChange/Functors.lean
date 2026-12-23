import Canon.StatementNotions.WebsterWilliamson.ScalarExtensionTriangles
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Functors on an extension of scalars

The linear functors on the idempotent completion of an extension of scalars are determined by their
values on the maps of the original category. The extension of a homological functor is homological.

## Main definitions and results

* `WebsterWilliamson.ScalarExtension.extensionIso`: the extension of a functor extends it.
* `WebsterWilliamson.ScalarExtension.karoubiNatIso`: isomorphisms of linear functors.
* `WebsterWilliamson.ScalarExtension.isHomological_of_comp`
-/

open CategoryTheory Limits Idempotents Pretriangulated

noncomputable section

namespace WebsterWilliamson.ScalarExtension

/-- A direct summand of an exact complex is exact. -/
theorem exact_of_retract {A : Type*} [Category* A] [Abelian A] {S T : ShortComplex A}
    (hT : T.Exact) (r : Retract S T) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology] at hT ⊢
  let s := r.map (ShortComplex.homologyFunctor A)
  exact (IsZero.iff_id_eq_zero _).2
    (s.retract.symm.trans ((congrArg (· ≫ s.r) (hT.eq_of_tgt s.i 0)).trans zero_comp))

section

variable {C D : Type*} [Category* C] [Category* D] [IsIdempotentComplete D] (F : C ⥤ D)

/-- The extension of a functor to the idempotent completion extends the functor. -/
def functorExtensionIso : toKaroubi C ⋙ (functorExtension C D).obj F ≅ F :=
  Functor.isoWhiskerRight ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F)
    (toKaroubiEquivalence D).inverse ≪≫
      Functor.isoWhiskerLeft F (toKaroubiEquivalence D).unitIso.symm

instance [Preadditive C] [Preadditive D] [F.Additive] : ((functorExtension C D).obj F).Additive :=
  have : ((functorExtension₂ C D).obj F).Additive := ⟨Karoubi.hom_ext _ _ F.map_add⟩
  have := (toKaroubiEquivalence D).inverse_additive
  inferInstanceAs (_ ⋙ _).Additive

end

section

variable {R A C D : Type*} [CommRing R] [CommRing A] [Algebra R A] [Category* C] [Preadditive C]
  [Linear R C] [Category* D] [Preadditive D] [Linear A D]

/-- A functor on the idempotent completion of an extension of scalars is linear, if its restriction
to the extension of scalars is. -/
theorem linear_of_toKaroubi (H : Karoubi (ScalarExtension R A C) ⥤ D)
    [(toKaroubi _ ⋙ H).Linear A] : H.Linear A where
  map_smul {P Q} f a := by
    have h (g : P ⟶ Q) : H.map g =
        H.map P.decompId_i ≫ (toKaroubi _ ⋙ H).map g.f ≫ H.map Q.decompId_p := by
      rw [Functor.comp_map, ← H.map_comp, ← H.map_comp]
      congr 1
      ext
      simp
    rw [h, h f, ← Linear.comp_smul, ← Linear.smul_comp, ← Functor.map_smul]
    rfl

/-- An isomorphism of linear functors on an extension of scalars. It only has to be natural for the
maps of the original category. -/
def natIso {F G : ScalarExtension R A C ⥤ D} [F.Additive] [F.Linear A] [G.Additive] [G.Linear A]
    (e : of R A C ⋙ F ≅ of R A C ⋙ G) : F ≅ G :=
  NatIso.ofComponents (fun X ↦ e.app X.obj) fun f ↦ by
    induction f using hom_induction with
    | add f g hf hg =>
      rw [F.map_add, G.map_add, Preadditive.add_comp, hf, hg, Preadditive.comp_add]
    | homMk a f =>
      rw [← mul_one a, ← smul_homMk, F.map_smul, G.map_smul, Linear.smul_comp, Linear.comp_smul]
      exact congrArg _ (e.hom.naturality f)

/-- An isomorphism of linear functors on the idempotent completion of an extension of scalars. It
only has to be natural for the maps of the original category. -/
def karoubiNatIso {F G : Karoubi (ScalarExtension R A C) ⥤ D} [F.Additive] [F.Linear A] [G.Additive]
    [G.Linear A] (e : (of R A C ⋙ toKaroubi _) ⋙ F ≅ (of R A C ⋙ toKaroubi _) ⋙ G) : F ≅ G :=
  whiskeringLeftObjToKaroubiFullyFaithful.preimageIso
    (natIso (F := toKaroubi _ ⋙ F) (G := toKaroubi _ ⋙ G) e)

/-- An isomorphism of a linear functor on the idempotent completion of an extension of scalars with
a shift of another one, from an isomorphism of their restrictions to the original category. -/
def karoubiShiftIso [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear R] {F G : Karoubi (ScalarExtension R A C) ⥤ D} [F.Additive]
    [F.Linear A] [G.Additive] [G.Linear A] {F' G' : C ⥤ D} (e : (of R A C ⋙ toKaroubi _) ⋙ F ≅ F')
    (e' : (of R A C ⋙ toKaroubi _) ⋙ G ≅ G') {n : ℤ} (i : shiftFunctor C n ⋙ F' ≅ G') :
    shiftFunctor _ n ⋙ F ≅ G :=
  karoubiNatIso <| (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((of R A C ⋙ toKaroubi _).commShiftIso n).symm F ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫ i ≪≫ e'.symm

variable (F : C ⥤ D) [F.Additive]
  (hF : ∀ ⦃X Y : C⦄ (r : R) (f : X ⟶ Y), F.map (r • f) = algebraMap R A r • F.map f)

/-- The extension of a functor to an extension of scalars extends the functor. -/
def liftIso : of R A C ⋙ lift F hF ≅ F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans ((one_smul A (F.map f)).trans (Category.id_comp _).symm)

variable [IsIdempotentComplete D]

instance (F : ScalarExtension R A C ⥤ D) [F.Linear A] : ((functorExtension _ D).obj F).Linear A :=
  have : (toKaroubi _ ⋙ (functorExtension _ D).obj F).Linear A :=
    Functor.linear_of_iso A (functorExtensionIso F).symm
  linear_of_toKaroubi _

/-- The extension of a functor to the idempotent completion of an extension of scalars extends the
functor. -/
def extensionIso :
    (of R A C ⋙ toKaroubi _) ⋙ (functorExtension _ D).obj (lift F hF) ≅ F :=
  Functor.isoWhiskerLeft (of R A C) (functorExtensionIso (lift F hF)) ≪≫ liftIso F hF

end

variable {R A C D : Type*} [CommRing R] [Field A] [CharZero A] [Algebra R A] [FaithfulSMul R A]
  [Algebra.IsAlgebraic R A] [Category* C] [Preadditive C] [Linear R C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear R]
  [Pretriangulated C] [Category* D] [Abelian D]

/-- A functor on the idempotent completion of an extension of scalars is homological, if its
restriction to the original category is. -/
theorem isHomological_of_comp (H : Karoubi (ScalarExtension R A C) ⥤ D) [H.PreservesZeroMorphisms]
    [((of R A C ⋙ toKaroubi _) ⋙ H).IsHomological] : H.IsHomological where
  exact T hT := by
    obtain ⟨U, hU, ⟨r⟩⟩ := hT
    exact exact_of_retract (((of R A C ⋙ toKaroubi _) ⋙ H).map_distinguished_exact U hU)
      { i := ⟨H.map r.i.hom₁, H.map r.i.hom₂, H.map r.i.hom₃, by
          exact (H.map_comp _ _).symm.trans ((congrArg _ r.i.comm₁.symm).trans (H.map_comp _ _)), by
          exact (H.map_comp _ _).symm.trans ((congrArg _ r.i.comm₂.symm).trans (H.map_comp _ _))⟩
        r := ⟨H.map r.r.hom₁, H.map r.r.hom₂, H.map r.r.hom₃, by
          exact (H.map_comp _ _).symm.trans ((congrArg _ r.r.comm₁.symm).trans (H.map_comp _ _)), by
          exact (H.map_comp _ _).symm.trans ((congrArg _ r.r.comm₂.symm).trans (H.map_comp _ _))⟩
        retract := by
          ext
          · exact (H.map_comp _ _).symm.trans
              ((congrArg (H.map ·.hom₁) r.retract).trans (H.map_id _))
          · exact (H.map_comp _ _).symm.trans
              ((congrArg (H.map ·.hom₂) r.retract).trans (H.map_id _))
          · exact (H.map_comp _ _).symm.trans
              ((congrArg (H.map ·.hom₃) r.retract).trans (H.map_id _)) }

end WebsterWilliamson.ScalarExtension
