import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.SingleHomology
import Canon.CategoryTheory.Localization.HomotopicalCategory

namespace Canon.Models.CochainCylinder

open CategoryTheory MorphismProperty Limits HomologicalComplex

/-- The category of cochain complexes of abelian groups (`ℤ`-modules), indexed by `ℤ`. -/
abbrev ChZ : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- The inverse image of the isomorphisms under any functor has the 2-of-6 property. -/
theorem inverseImage_isomorphisms_hasTwoOutOfSixProperty {C : Type*} [Category* C]
    {D : Type*} [Category* D] (F : C ⥤ D) :
    ((isomorphisms D).inverseImage F).HasTwoOutOfSixProperty where
  of_twoOutOfSix f g h hfg hgh := by
    have hfg' : IsIso (F.map f ≫ F.map g) := by rw [← F.map_comp]; exact hfg
    have hgh' : IsIso (F.map g ≫ F.map h) := by rw [← F.map_comp]; exact hgh
    have hg : IsIso (F.map g) := by
      have : IsSplitMono (F.map g) :=
        IsSplitMono.mk' ⟨F.map h ≫ inv (F.map g ≫ F.map h), by
          rw [← Category.assoc, IsIso.hom_inv_id]⟩
      have : Epi (F.map g) := epi_of_epi (F.map f) (F.map g)
      exact isIso_of_epi_of_isSplitMono _
    have hf : IsIso (F.map f) := IsIso.of_isIso_comp_right (F.map f) (F.map g)
    have hh : IsIso (F.map h) := IsIso.of_isIso_comp_left (F.map g) (F.map h)
    refine ⟨hf, hg, hh, ?_⟩
    change IsIso (F.map (f ≫ g ≫ h))
    rw [F.map_comp, F.map_comp]
    infer_instance

/-- The quasi-isomorphisms of cochain complexes of abelian groups have the 2-of-6 property
(each cohomology functor inverts them, and the isomorphisms have 2-of-6). -/
theorem quasiIsoZ_hasTwoOutOfSixProperty :
    (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).HasTwoOutOfSixProperty
    where
  of_twoOutOfSix f g h hfg hgh := by
    have key : ∀ {X Y : ChZ} (u : X ⟶ Y),
        HomologicalComplex.quasiIso _ _ u ↔ ∀ i, (isomorphisms _).inverseImage
          (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) i) u := by
      intro X Y u
      rw [HomologicalComplex.mem_quasiIso_iff, quasiIso_iff]
      refine forall_congr' fun i => ?_
      rw [quasiIsoAt_iff_isIso_homologyMap]
      rfl
    rw [key] at hfg hgh
    have H := fun i => (inverseImage_isomorphisms_hasTwoOutOfSixProperty
      (HomologicalComplex.homologyFunctor _ _ i)).of_twoOutOfSix f g h (hfg i) (hgh i)
    exact ⟨(key _).2 fun i => (H i).1, (key _).2 fun i => (H i).2.1,
      (key _).2 fun i => (H i).2.2.1, (key _).2 fun i => (H i).2.2.2⟩

/-- The isomorphisms of abelian groups have the 2-of-6 property. -/
theorem isomorphismsZ_hasTwoOutOfSixProperty :
    (isomorphisms (ModuleCat.{0} ℤ)).HasTwoOutOfSixProperty := by
  simpa using inverseImage_isomorphisms_hasTwoOutOfSixProperty (𝟭 (ModuleCat.{0} ℤ))

/-- Cochain complexes of abelian groups with the quasi-isomorphisms as weak equivalences form a
homotopical category (cf. Riehl, Categorical Homotopy Theory, §2.3, p. 22, there for bounded
below complexes). -/
@[instance_reducible] noncomputable def quasiIsoZHomotopical :
    HomotopicalAlgebra.HomotopicalCategory ChZ where
  weakEquivalences := HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
  isMultiplicative := inferInstance
  twoOutOfSix := quasiIsoZ_hasTwoOutOfSixProperty

/-- Abelian groups with the isomorphisms as weak equivalences. -/
@[instance_reducible] noncomputable def isoZHomotopical :
    HomotopicalAlgebra.HomotopicalCategory (ModuleCat.{0} ℤ) where
  weakEquivalences := isomorphisms _
  isMultiplicative := inferInstance
  twoOutOfSix := isomorphismsZ_hasTwoOutOfSixProperty

/-- Every index of `ComplexShape.up ℤ` has a predecessor. -/
lemma up_hasPred : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j :=
  fun j => ⟨j - 1, by simp⟩

/-- The map `K ⟶ K ⊞ K` whose homotopy cofiber is the cylinder `Cyl K`. -/
noncomputable abbrev cylBase (K : ChZ) : K ⟶ K ⊞ K := biprod.lift (𝟙 K) (-𝟙 K)

/-- A map of complexes, as a map of the arrows `cylBase`. -/
noncomputable def cylArrowHom {K L : ChZ} (f : K ⟶ L) :
    Arrow.mk (cylBase K) ⟶ Arrow.mk (cylBase L) :=
  Arrow.homMk f (biprod.map f f) (by apply biprod.hom_ext <;> simp)

/-- The cylinder functor `K ↦ Cyl K` on cochain complexes of abelian groups. -/
noncomputable def cylinderFunctor : ChZ ⥤ ChZ where
  obj K := K.cylinder
  map f := homotopyCofiber.mapArrowHom _ _ up_hasPred (cylArrowHom f)
  map_id K := by
    have : cylArrowHom (𝟙 K) = 𝟙 _ :=
      Arrow.hom_ext _ _ (by simp [cylArrowHom])
        (by dsimp [cylArrowHom]; apply biprod.hom_ext' <;> simp)
    rw [this, homotopyCofiber.mapArrowHom_id]
  map_comp f g := by
    have : cylArrowHom (f ≫ g) = cylArrowHom f ≫ cylArrowHom g :=
      Arrow.hom_ext _ _ (by simp [cylArrowHom])
        (by dsimp [cylArrowHom]; apply biprod.hom_ext' <;> simp)
    rw [this, homotopyCofiber.mapArrowHom_comp]

/-- The fold map `K ⊞ K ⟶ K` is natural in `K`. -/
lemma biprod_map_desc_id {K L : ChZ} (f : K ⟶ L) (i : ℤ) :
    (biprod.map f f).f i ≫ (biprod.desc (𝟙 L) (𝟙 L)).f i =
      (biprod.desc (𝟙 K) (𝟙 K)).f i ≫ f.f i := by
  rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f]
  congr 1
  apply biprod.hom_ext' <;> simp

/-- The projection `π : Cyl K ⟶ K` is natural in `K`. -/
lemma cylinderFunctor_map_π {K L : ChZ} (f : K ⟶ L) :
    cylinderFunctor.map f ≫ cylinder.π L = cylinder.π K ≫ f := by
  ext i : 1
  show (cylinderFunctor.map f).f i ≫ (cylinder.π L).f i = (cylinder.π K).f i ≫ f.f i
  by_cases hi : (ComplexShape.up ℤ).Rel i ((ComplexShape.up ℤ).next i)
  · refine homotopyCofiber.ext_from_X (cylBase K) _ i hi ?_ ?_
    · simp [cylinderFunctor, homotopyCofiber.mapArrowHom, cylArrowHom,
        homotopyCofiber.inrCompHomotopy_hom _ _ _ _ hi]
    · simp [cylinderFunctor, homotopyCofiber.mapArrowHom, cylArrowHom, biprod_map_desc_id]
  · exact homotopyCofiber.ext_from_X' (cylBase K) i hi
      (by simp [cylinderFunctor, homotopyCofiber.mapArrowHom, cylArrowHom, biprod_map_desc_id])

/-- The inclusion `ι₀ : K ⟶ Cyl K` is natural in `K`. -/
lemma ι₀_cylinderFunctor_map {K L : ChZ} (f : K ⟶ L) :
    cylinder.ι₀ K ≫ cylinderFunctor.map f = f ≫ cylinder.ι₀ L := by
  simp [cylinderFunctor, homotopyCofiber.mapArrowHom, cylArrowHom, cylinder.ι₀]

/-- The natural projection `π : Cyl ⟶ 𝟭`. -/
noncomputable def cylinderπ : cylinderFunctor ⟶ 𝟭 ChZ where
  app K := cylinder.π K
  naturality _ _ f := cylinderFunctor_map_π f

/-- The natural inclusion `ι₀ : 𝟭 ⟶ Cyl`. -/
noncomputable def cylinderι₀ : 𝟭 ChZ ⟶ cylinderFunctor where
  app K := cylinder.ι₀ K
  naturality _ _ f := (ι₀_cylinderFunctor_map f).symm

/-- `π : Cyl K ⟶ K` is a quasi-isomorphism (a homotopy equivalence). -/
lemma quasiIso_π (K : ChZ) :
    HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) (cylinder.π K) :=
  homotopyEquivalences_le_quasiIso _ _ _ ⟨cylinder.homotopyEquiv K up_hasPred, rfl⟩

/-- `ι₀ : K ⟶ Cyl K` is a quasi-isomorphism (a homotopy equivalence). -/
lemma quasiIso_ι₀ (K : ChZ) :
    HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) (cylinder.ι₀ K) :=
  homotopyEquivalences_le_quasiIso _ _ _ ⟨(cylinder.homotopyEquiv K up_hasPred).symm, rfl⟩

/-- `Cyl` sends quasi-isomorphisms to quasi-isomorphisms (2-of-3 on the naturality square of
`π`). -/
lemma cylinderFunctor_map_quasiIso {K L : ChZ} (f : K ⟶ L)
    (hf : HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) f) :
    HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
      (cylinderFunctor.map f) := by
  have h1 : HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
      (cylinderFunctor.map f ≫ cylinder.π L) := by
    rw [cylinderFunctor_map_π]
    exact (HomologicalComplex.quasiIso _ _).comp_mem _ _ (quasiIso_π K) hf
  exact MorphismProperty.of_postcomp
    (W := HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))
    (W' := HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))
    _ _ (quasiIso_π L) h1

/-- The complex `ℤ[0]`: the group `ℤ` in degree `0`, zero elsewhere. -/
noncomputable abbrev zeroZ : ChZ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- The group `ℤ` is not a zero object of `ModuleCat ℤ`. -/
lemma not_isZero_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := by
  intro h
  have h1 := congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => g.hom (1 : ℤ))
    (h.eq_of_src (𝟙 _) 0)
  simp at h1

/-- `ℤ[0]` is zero in degree `-1`. -/
lemma isZero_zeroZ_X : IsZero (zeroZ.X (-1)) :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide)

/-- The cylinder of `ℤ[0]` is not zero in degree `-1`: it contains `ℤ[0]` in degree `0` as a
direct summand (the inclusion `inlX` is split by `fstX`). -/
lemma not_isZero_cylinder_zeroZ_X : ¬ IsZero ((zeroZ.cylinder).X (-1)) := by
  intro h
  have hrel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  have hsplit := homotopyCofiber.inlX_fstX (cylBase zeroZ) 0 (-1) hrel
  have h0 : IsZero (zeroZ.X 0) := by
    rw [IsZero.iff_id_eq_zero, ← hsplit, h.eq_of_src (homotopyCofiber.fstX _ _ _ _) 0,
      comp_zero]
  exact not_isZero_int (h0.of_iso (HomologicalComplex.singleObjXSelf _ 0 _).symm)

/-- `π : Cyl ℤ[0] ⟶ ℤ[0]` is not an isomorphism. -/
lemma not_isIso_π_zeroZ : ¬ IsIso (cylinder.π zeroZ) := fun _ =>
  not_isZero_cylinder_zeroZ_X
    (isZero_zeroZ_X.of_iso ((HomologicalComplex.eval _ _ (-1)).mapIso (asIso (cylinder.π zeroZ))))

/-- `ι₀ : ℤ[0] ⟶ Cyl ℤ[0]` is not an isomorphism. -/
lemma not_isIso_ι₀_zeroZ : ¬ IsIso (cylinder.ι₀ zeroZ) := fun _ =>
  not_isZero_cylinder_zeroZ_X (isZero_zeroZ_X.of_iso
    ((HomologicalComplex.eval _ _ (-1)).mapIso (asIso (cylinder.ι₀ zeroZ))).symm)

/-- A direct sum `K ⊞ K` of complexes is zero in degree `i` when `K` is. -/
lemma isZero_biprod_X {K : ChZ} {i : ℤ} (h : IsZero (K.X i)) : IsZero ((K ⊞ K).X i) := by
  rw [IsZero.iff_id_eq_zero]
  have h1 : HomologicalComplex.Hom.f (𝟙 (K ⊞ K)) i = HomologicalComplex.Hom.f
      (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : K ⊞ K ⟶ K ⊞ K) i := by
    rw [biprod.total]
  rw [HomologicalComplex.id_f] at h1
  rw [h1, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    h.eq_of_tgt ((biprod.fst : K ⊞ K ⟶ K).f i) 0, h.eq_of_tgt ((biprod.snd : K ⊞ K ⟶ K).f i) 0,
    zero_comp, zero_comp, add_zero]

/-- The cylinder of `K` is zero in degree `j` when `K` is zero in degrees `j` and `j + 1`. -/
lemma isZero_cylinder_X {K : ChZ} {i j : ℤ} (hij : j + 1 = i) (hi : IsZero (K.X i))
    (hj : IsZero (K.X j)) : IsZero (K.cylinder.X j) := by
  have hrel : (ComplexShape.up ℤ).Rel j i := hij
  rw [IsZero.iff_id_eq_zero]
  refine homotopyCofiber.ext_from_X (cylBase K) i j hrel ?_ ?_
  · exact hi.eq_of_src _ _
  · exact (isZero_biprod_X hj).eq_of_src _ _

/-- The cylinder of `K` is not zero in degree `j` when `K` is not zero in degree `j + 1`: the
inclusion `inlX` of `K.X (j + 1)` is split by `fstX`. -/
lemma not_isZero_cylinder_X {K : ChZ} {i j : ℤ} (hij : j + 1 = i) (hi : ¬ IsZero (K.X i)) :
    ¬ IsZero (K.cylinder.X j) := by
  intro h
  have hrel : (ComplexShape.up ℤ).Rel j i := hij
  exact hi (by rw [IsZero.iff_id_eq_zero, ← homotopyCofiber.inlX_fstX (cylBase K) i j hrel,
    h.eq_of_src (homotopyCofiber.fstX _ _ _ _) 0, comp_zero])

/-- `ι₀ : Cyl ℤ[0] ⟶ Cyl (Cyl ℤ[0])` is not an isomorphism: in degree `-2` its source is zero
and its target is not. -/
lemma not_isIso_ι₀_cylinder_zeroZ : ¬ IsIso (cylinder.ι₀ zeroZ.cylinder) := fun _ =>
  (not_isZero_cylinder_X (K := zeroZ.cylinder) (i := -1) (j := -2) (by norm_num)
    not_isZero_cylinder_zeroZ_X)
    ((isZero_cylinder_X (K := zeroZ) (i := -1) (j := -2) (by norm_num) isZero_zeroZ_X
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide))).of_iso
      ((HomologicalComplex.eval _ _ (-2)).mapIso (asIso (cylinder.ι₀ zeroZ.cylinder))).symm)

/-- The cylinder functor is not the identity functor: `Cyl ℤ[0] ≠ ℤ[0]`. -/
lemma cylinderFunctor_ne_id : cylinderFunctor ≠ 𝟭 ChZ := by
  intro h
  have h' : zeroZ.cylinder = zeroZ := Functor.congr_obj h zeroZ
  have h'' := not_isZero_cylinder_zeroZ_X
  rw [h'] at h''
  exact h'' isZero_zeroZ_X

/-- The zero map `ℤ[0] ⟶ ℤ[0]` is not a quasi-isomorphism: its `H⁰` is the zero map of `ℤ`. -/
lemma not_quasiIso_zero_zeroZ :
    ¬ HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) (0 : zeroZ ⟶ zeroZ) :=
  fun h => by
    have : QuasiIso (0 : zeroZ ⟶ zeroZ) := h
    have hi : IsIso (homologyMap (0 : zeroZ ⟶ zeroZ) 0) := inferInstance
    rw [homologyMap_zero] at hi
    exact not_isZero_int ((IsZero.of_mono_zero (zeroZ.homology 0) (zeroZ.homology 0)).of_iso
      (singleObjHomologySelfIso _ 0 _).symm)

/-- The cylinder of `K` is not zero in degree `i` when `K` is not zero in degree `i`: `K.X i` is a
direct summand of `(K ⊞ K).X i` (split by `biprod.fst`), itself a direct summand of
`(Cyl K).X i` (the inclusion `inrX` is split by `sndX`). -/
lemma not_isZero_cylinder_X_self {K : ChZ} {i : ℤ} (hi : ¬ IsZero (K.X i)) :
    ¬ IsZero (K.cylinder.X i) := by
  intro h
  apply hi
  have hb : IsZero ((K ⊞ K).X i) := by
    rw [IsZero.iff_id_eq_zero, ← homotopyCofiber.inrX_sndX (cylBase K) i,
      h.eq_of_tgt (homotopyCofiber.inrX (cylBase K) i) 0, zero_comp]
  have hs : (biprod.inl : K ⟶ K ⊞ K).f i ≫ (biprod.fst : K ⊞ K ⟶ K).f i = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, biprod.inl_fst, HomologicalComplex.id_f]
  rw [IsZero.iff_id_eq_zero, ← hs, hb.eq_of_src ((biprod.fst : K ⊞ K ⟶ K).f i) 0, comp_zero]

end Canon.Models.CochainCylinder
