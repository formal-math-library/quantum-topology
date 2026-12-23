import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Fibres of families of objects over a curve

Let an exact functor `G` carry the modules over a Dedekind domain `R` to a triangulated category.
Then the maps from an object `Y` to the image of a module are a module over `R`.  If the maps to the
image of `R` are torsion-free in each degree, then the maps to the image of `R ⧸ I` are their
quotients.

## Main definitions and results

* `SatakeTheory.MainEquivalence.homFunctor`: the maps from an object to the images of objects.
* `SatakeTheory.MainEquivalence.nonempty_fibre_equiv`: their values at quotients of the ring.
* `SatakeTheory.MainEquivalence.nonempty_equiv_fun`: the fibres of a torsion-free module have the same
  rank.
-/

universe v u

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.MainEquivalence

section Hom

variable (R : Type*) [CommRing R] {C D : Type*} [Category* C] [Preadditive C] [Linear R C]
  [Category.{v} D] [Preadditive D] (G : C ⥤ D) [G.Additive] (Y : D)

/-- The maps from an object to the image of an object of an `R`-linear category, as a module. -/
abbrev moduleHom (M : C) : Module R (Y ⟶ G.obj M) where
  smul r g := g ≫ G.map (r • 𝟙 M)
  one_smul g := by
    change g ≫ G.map _ = g
    rw [one_smul, G.map_id, Category.comp_id]
  mul_smul r s g := by
    change g ≫ G.map _ = (g ≫ G.map _) ≫ G.map _
    rw [Category.assoc, ← G.map_comp, Linear.comp_smul, Category.comp_id, smul_smul]
  smul_zero r := zero_comp
  smul_add r g h := Preadditive.add_comp _ _ _ _ _ _
  add_smul r s g := by
    change g ≫ G.map _ = g ≫ G.map _ + g ≫ G.map _
    rw [add_smul, G.map_add, Preadditive.comp_add]
  zero_smul g := by
    change g ≫ G.map _ = 0
    rw [zero_smul, G.map_zero, comp_zero]

attribute [local instance] moduleHom

/-- The maps from an object to the images of the objects of an `R`-linear category under an additive
functor. -/
def homFunctor : C ⥤ ModuleCat.{v} R where
  obj M := ModuleCat.of R (Y ⟶ G.obj M)
  map f := ModuleCat.ofHom
    { toFun g := g ≫ G.map f
      map_add' g h := Preadditive.add_comp _ _ _ _ _ _
      map_smul' r g := by
        change (g ≫ G.map _) ≫ G.map f = (g ≫ G.map f) ≫ G.map _
        rw [Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp, Linear.smul_comp,
          Linear.comp_smul, Category.id_comp, Category.comp_id, RingHom.id_apply] }
  map_id M := by
    refine ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
    exact (congrArg (g ≫ ·) (G.map_id M)).trans (Category.comp_id g)
  map_comp f h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
    exact (congrArg (g ≫ ·) (G.map_comp f h)).trans (Category.assoc _ _ _).symm

instance : (homFunctor R G Y).Additive where
  map_add := by
    refine ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
    exact (congrArg (g ≫ ·) G.map_add).trans (Preadditive.comp_add _ _ _ _ _ _)

instance : (homFunctor R G Y).Linear R where
  map_smul {M N} f r := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (g : Y ⟶ G.obj M) ↦ ?_)
    change g ≫ G.map (r • f) = (g ≫ G.map f) ≫ G.map (r • 𝟙 N)
    rw [Category.assoc, ← G.map_comp, Linear.comp_smul, Category.comp_id]

/-- Isomorphic objects have the same maps to the images of objects. -/
theorem nonempty_homFunctor_equiv {Y Y' : D} (i : Y ≅ Y') (M : C) :
    Nonempty ((homFunctor R G Y).obj M ≃ₗ[R] (homFunctor R G Y').obj M) :=
  ⟨{ toFun g := i.inv ≫ g
     invFun g := i.hom ≫ g
     left_inv g := i.hom_inv_id_assoc g
     right_inv g := i.inv_hom_id_assoc g
     map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
     map_smul' _ _ := (Category.assoc _ _ _).symm }⟩

/-- The action of a functor on maps from an object. -/
def mapHom {E : Type*} [Category.{v} E] [Preadditive E] (e : D ⥤ E) [e.Additive] :
    homFunctor R G Y ⟶ homFunctor R (G ⋙ e) (e.obj Y) where
  app _ := ModuleCat.ofHom
    { toFun g := e.map g
      map_add' _ _ := e.map_add
      map_smul' _ g := e.map_comp g _ }
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun g ↦ e.map_comp g _)

end Hom

variable {R : Type u} [CommRing R]

section Algebra

variable (H : ModuleCat.{u} R ⥤ ModuleCat.{v} R) [H.Additive]

/-- The values of an additive functor at a projective module of finite rank come from its values at
the ring. -/
theorem exists_eq_sum_map (P : ModuleCat.{u} R) [Module.Finite R P] [Module.Projective R P] :
    ∃ (n : ℕ) (a : Fin n → (P ⟶ ModuleCat.of R R)) (b : Fin n → (ModuleCat.of R R ⟶ P)),
      ∀ z : H.obj P, z = ∑ j, H.map (b j) (H.map (a j) z) := by
  obtain ⟨n, f, g, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  let a (j : Fin n) : P ⟶ ModuleCat.of R R := ModuleCat.ofHom (LinearMap.proj j ∘ₗ g)
  let b (j : Fin n) : ModuleCat.of R R ⟶ P :=
    ModuleCat.ofHom (f ∘ₗ LinearMap.single R (fun _ ↦ R) j)
  have h₁ : 𝟙 P = ∑ j, a j ≫ b j := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    refine (LinearMap.congr_fun h x).symm.trans ?_
    change f (g x) = ∑ j, f (Pi.single j (g x j))
    rw [← map_sum, Finset.univ_sum_single])
  refine ⟨n, a, b, fun z ↦ ?_⟩
  have h₂ := LinearMap.congr_fun (congrArg (ModuleCat.Hom.hom ∘ H.map) h₁) z
  simp only [Function.comp, H.map_id, H.map_sum, H.map_comp, ModuleCat.hom_sum,
    LinearMap.sum_apply] at h₂
  exact h₂

/-- If the value at the ring is torsion-free, then so is the value at each projective module of
finite rank. -/
theorem eq_zero_of_smul_eq_zero [IsDomain R] [Module.IsTorsionFree R (H.obj (ModuleCat.of R R))]
    (P : ModuleCat.{u} R) [Module.Finite R P] [Module.Projective R P] {r : R} (hr : r ≠ 0)
    {z : H.obj P} (hz : r • z = 0) : z = 0 := by
  obtain ⟨n, a, b, h⟩ := exists_eq_sum_map H P
  rw [h z]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h₂ : r • H.map (a j) z = 0 := by rw [← map_smul, hz, map_zero]
  rw [(smul_eq_zero_iff_right hr).mp h₂, map_zero]

/-- The values at an ideal that is projective of finite rank have images in its multiples. -/
theorem map_subtype_mem_smul_top [H.Linear R] {I : Ideal R} [Module.Finite R I]
    [Module.Projective R I] (z : H.obj (ModuleCat.of R I)) :
    H.map (ModuleCat.ofHom I.subtype) z ∈ I • (⊤ : Submodule R (H.obj (ModuleCat.of R R))) := by
  obtain ⟨n, a, b, h⟩ := exists_eq_sum_map H (ModuleCat.of R I)
  rw [h z, map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : I, r = b j (1 : R) := ⟨_, rfl⟩
  have h₁ : b j ≫ ModuleCat.ofHom I.subtype = (r : R) • 𝟙 (ModuleCat.of R R) :=
    ModuleCat.hom_ext (LinearMap.ext_ring (by
      rw [hr]
      exact (mul_one _).symm))
  have h₂ := LinearMap.congr_fun (congrArg (ModuleCat.Hom.hom ∘ H.map) h₁) (H.map (a j) z)
  simp only [Function.comp, H.map_comp, H.map_smul, H.map_id] at h₂
  exact Eq.mpr (congrArg (· ∈ _) h₂) (Submodule.smul_mem_smul r.2 trivial)

/-- The ideals of a Dedekind domain are projective. -/
theorem projective_ideal [IsDedekindDomain R] (I : Ideal R) : Module.Projective R I :=
  have := Module.finitePresentation_of_finite R I
  Module.Flat.projective_of_finitePresentation

variable [H.Linear R] [IsDedekindDomain R]

/-- If the value at the ring is torsion-free, then the value at an ideal of a Dedekind domain embeds
into it. -/
theorem injective_map_subtype [Module.IsTorsionFree R (H.obj (ModuleCat.of R R))] {I : Ideal R}
    (hI : I ≠ ⊥) : Function.Injective (H.map (ModuleCat.ofHom I.subtype)) := by
  have := projective_ideal I
  obtain ⟨r, hr, hr₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦
    eq_zero_of_smul_eq_zero H (ModuleCat.of R I) hr₀ ?_
  have h₁ : ModuleCat.ofHom I.subtype ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton R I ⟨r, hr⟩) =
      r • 𝟙 (ModuleCat.of R I) :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (mul_comm _ _))
  have h₂ := LinearMap.congr_fun (congrArg (ModuleCat.Hom.hom ∘ H.map) h₁) z
  simp only [Function.comp, H.map_comp, H.map_smul, H.map_id] at h₂
  exact h₂.symm.trans ((congrArg _ hz).trans (LinearMap.map_zero _))

/-- The kernel of the map to the value at a quotient of the ring. -/
theorem ker_map_mkQ {I : Ideal R} (h : ∀ x, H.map (ModuleCat.ofHom I.mkQ) x = 0 →
    ∃ z, H.map (ModuleCat.ofHom I.subtype) z = x) :
    LinearMap.ker (H.map (ModuleCat.ofHom I.mkQ)).hom = I • ⊤ := by
  have := projective_ideal I
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.smul_le.mpr fun r hr x _ ↦ ?_)
  · obtain ⟨z, rfl⟩ := h x hx
    exact map_subtype_mem_smul_top H z
  · have h₁ : r • ModuleCat.ofHom I.mkQ = 0 := ModuleCat.hom_ext (LinearMap.ext fun y ↦
      (Submodule.Quotient.mk_eq_zero _).mpr (I.mul_mem_right y hr))
    have h₂ := LinearMap.congr_fun (congrArg (ModuleCat.Hom.hom ∘ H.map) h₁) x
    simp only [Function.comp, H.map_smul, H.map_zero] at h₂
    exact (LinearMap.map_smul _ r x).trans h₂

end Algebra

/-- The fibres of a finite torsion-free module over a Dedekind domain have the same rank. -/
theorem nonempty_equiv_fun {N : Type*} [AddCommGroup N] [Module R N] [IsDedekindDomain R]
    [Module.Finite R N] [Module.IsTorsionFree R N] (m : Ideal R) [m.IsMaximal] :
    Nonempty ((N ⧸ m • (⊤ : Submodule R N)) ≃ₗ[R] (Fin (Module.finrank R N) → R ⧸ m)) := by
  let e : (R ⧸ m) ≃ₗ[R] m.ResidueField :=
    LinearEquiv.ofBijective (IsScalarTower.toAlgHom R (R ⧸ m) m.ResidueField).toLinearMap
      m.bijective_algebraMap_quotient_residueField
  have h : Module.finrank m.ResidueField (m.Fiber N) =
      Module.finrank m.ResidueField (Fin (Module.finrank R N) → m.ResidueField) := by
    rw [Ideal.finrank_fiber_eq_finrank, Module.finrank_fin_fun]
  exact ⟨(TensorProduct.quotTensorEquivQuotSMul N m).symm ≪≫ₗ e.rTensor N ≪≫ₗ
    (LinearEquiv.ofFinrankEq _ _ h).restrictScalars R ≪≫ₗ LinearEquiv.piCongrRight fun _ ↦ e.symm⟩

variable {D : Type*} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsDedekindDomain R]
  (G : ModuleCat.{u} R ⥤ D) [G.Additive] (Y : D)

omit [IsDedekindDomain R] in
/-- An ideal and the quotient by it. -/
theorem shortExact_subtype_mkQ (I : Ideal R) :
    (ShortComplex.mk (ModuleCat.ofHom I.subtype) (ModuleCat.ofHom I.mkQ)
      (ModuleCat.hom_ext (LinearMap.ext fun r ↦
        (Submodule.Quotient.mk_eq_zero _).mpr r.2))).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro (r : R) (hr : I.mkQ r = 0)
    exact ⟨(⟨r, (Submodule.Quotient.mk_eq_zero _).mp hr⟩ : I), rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr I.injective_subtype
  epi_g := (ModuleCat.epi_iff_surjective _).mpr I.mkQ_surjective

/-- **Fibres.**  Let short exact sequences of modules over a Dedekind domain go to triangles.  If
the maps from `Y⟦i⟧` to the image of the ring are torsion-free, then the maps from `Y⟦i + 1⟧` to the
image of a quotient of the ring are the quotient of the maps to the image of the ring. -/
theorem nonempty_fibre_equiv (hG : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact →
      ∃ d, Triangle.mk (G.map S.f) (G.map S.g) d ∈ distTriang D) (i : ℤ)
    [Module.IsTorsionFree R ((homFunctor R G (Y⟦i⟧)).obj (ModuleCat.of R R))] {I : Ideal R}
    (hI : I ≠ ⊥) :
    Nonempty (((homFunctor R G (Y⟦i + 1⟧)).obj (ModuleCat.of R R) ⧸
      I • (⊤ : Submodule R ((homFunctor R G (Y⟦i + 1⟧)).obj (ModuleCat.of R R)))) ≃ₗ[R]
      (homFunctor R G (Y⟦i + 1⟧)).obj (ModuleCat.of R (R ⧸ I))) := by
  obtain ⟨d, hd⟩ := hG _ (shortExact_subtype_mkQ I)
  have h₁ := ker_map_mkQ (homFunctor R G (Y⟦i + 1⟧)) (I := I) fun x hx ↦
    (Triangle.coyoneda_exact₂ _ hd x hx).imp fun _ ↦ Eq.symm
  have h₂ : Function.Surjective
      ((homFunctor R G (Y⟦i + 1⟧)).map (ModuleCat.ofHom I.mkQ)).hom := fun g ↦ by
    let s : (Y⟦i⟧)⟦(1 : ℤ)⟧ ≅ Y⟦i + 1⟧ := (shiftFunctorAdd D i 1).symm.app Y
    obtain ⟨w, hw⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (s.hom ≫ g ≫ d)
    have h₃ : w ≫ G.map (ModuleCat.ofHom I.subtype) = 0 :=
      (shiftFunctor D (1 : ℤ)).map_injective (by
        rw [Functor.map_comp, hw, Functor.map_zero]
        exact (Category.assoc _ _ _).trans ((congrArg (s.hom ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (g ≫ ·) (comp_distTriang_mor_zero₃₁ _ hd)).trans comp_zero))).trans comp_zero))
    have h₄ : w = 0 := injective_map_subtype (homFunctor R G (Y⟦i⟧)) hI (h₃.trans zero_comp.symm)
    rw [h₄, Functor.map_zero] at hw
    exact (Triangle.coyoneda_exact₃ _ hd g ((cancel_epi s.hom).mp
      (hw.symm.trans comp_zero.symm))).imp fun _ ↦ Eq.symm
  exact ⟨Submodule.quotEquivOfEq _ _ h₁.symm ≪≫ₗ LinearMap.quotKerEquivOfSurjective _ h₂⟩

end SatakeTheory.MainEquivalence
