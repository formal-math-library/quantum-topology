import Canon.Lemmas.StatementNotions.WebsterWilliamson.FunctorExact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The torsion elements of an object as a projective system

Let `c` be a number. The subobjects of an object of an abelian category that the powers of `c` kill
form a projective system, where the transition maps are the multiplication by `c`. For example, the
groups `ℤ / ℓ ^ m` form the system of the group `ℚ_ℓ / ℤ_ℓ`.

## Main definitions

* `WebsterWilliamson.torsionSystem c`: the functor that takes an object to this system.

## Main results

* `WebsterWilliamson.shortExact_map_torsionSystem`: it is exact on the objects where `c` is an
  epimorphism.
* `WebsterWilliamson.torsionSystemCompIso`: it commutes with left exact functors.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A] (c : ℕ)

/-- The functor that takes an object to the projective system of the subobjects that the powers of
`c` kill. The transition maps are the multiplication by `c`. -/
def torsionSystem : A ⥤ ℕᵒᵖ ⥤ A where
  obj X :=
    { obj m := kernel (c ^ m.unop • 𝟙 X)
      map {i j} f := kernel.lift _ (c ^ (i.unop - j.unop) • kernel.ι _) (by
        have h := leOfHom f.unop
        have h' := kernel.condition (c ^ i.unop • 𝟙 X)
        rw [Preadditive.comp_nsmul] at h'
        rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, smul_smul, ← pow_add,
          Nat.add_sub_cancel' h, h'])
      map_id i := by simp
      map_comp {i j l} f g := by
        have h₁ := leOfHom f.unop
        have h₂ := leOfHom g.unop
        have h : i.unop - l.unop = (j.unop - l.unop) + (i.unop - j.unop) := by lia
        simp [← cancel_mono (kernel.ι _), h, pow_add, smul_smul, Preadditive.comp_nsmul] }
  map φ :=
    { app m := kernel.map _ _ φ φ (by simp [Preadditive.comp_nsmul, Preadditive.nsmul_comp])
      naturality i j f := by
        simp [← cancel_mono (kernel.ι _), Preadditive.comp_nsmul, Preadditive.nsmul_comp] }
  map_id X := NatTrans.ext (funext fun m ↦ by simp)
  map_comp φ ψ := NatTrans.ext (funext fun m ↦ by simp [← cancel_mono (kernel.ι _)])

/-- The inclusion of the subobject that `c ^ m` kills. -/
def torsionι (m : ℕᵒᵖ) : torsionSystem c ⋙ (evaluation _ _).obj m ⟶ 𝟭 A where
  app X := kernel.ι (c ^ m.unop • 𝟙 X)
  naturality _ _ _ := kernel.lift_ι _ _ _

variable {c}

instance (m : ℕᵒᵖ) (X : A) : Mono ((torsionι c m).app X) :=
  inferInstanceAs (Mono (kernel.ι _))

theorem torsionSystem_map_comp_torsionι (X : A) {i j : ℕᵒᵖ} (f : i ⟶ j) :
    ((torsionSystem c).obj X).map f ≫ (torsionι c j).app X =
      c ^ (i.unop - j.unop) • (torsionι c i).app X :=
  kernel.lift_ι _ _ _

theorem pow_smul_torsionι (m : ℕ) (X : A) : c ^ m • (torsionι c (op m)).app X = 0 :=
  ((Preadditive.comp_nsmul _ _ _).trans (congrArg (c ^ m • ·) (Category.comp_id _))).symm.trans
    (kernel.condition (c ^ m • 𝟙 X))

theorem exists_comp_torsionι_eq {m : ℕ} {X Y : A} {f : Y ⟶ X} (hf : c ^ m • f = 0) :
    ∃ g, g ≫ (torsionι c (op m)).app X = f :=
  ⟨kernel.lift (c ^ m • 𝟙 X) f (by rw [Preadditive.comp_nsmul, Category.comp_id, hf]),
    kernel.lift_ι _ _ _⟩

instance : (torsionSystem c : A ⥤ _).Additive where
  map_add {X Y f g} := NatTrans.ext (funext fun m ↦ (cancel_mono ((torsionι c m).app Y)).1 (by
    have h (f : X ⟶ Y) := (torsionι c m).naturality f
    dsimp at h ⊢
    rw [Preadditive.add_comp, h, h, h, Preadditive.comp_add]))

theorem epi_pow_smul {X : A} (h : Epi (c • 𝟙 X)) (m : ℕ) : Epi (c ^ m • 𝟙 X) := by
  induction m with
  | zero =>
    rw [pow_zero, one_smul]
    infer_instance
  | succ m ih =>
    rw [pow_succ, ← smul_smul, ← Category.id_comp (c • 𝟙 X), ← Preadditive.nsmul_comp]
    infer_instance

/-- The functor is exact on the short exact sequences where `c` is an epimorphism on the first
object. -/
theorem shortExact_map_torsionSystem {S : ShortComplex A} (hS : S.ShortExact)
    (h : Epi (c • 𝟙 S.X₁)) : (S.map (torsionSystem c)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hι (m : ℕᵒᵖ) {X Y : A} (φ : X ⟶ Y) : ((torsionSystem c).map φ).app m ≫
      (torsionι c m).app Y = (torsionι c m).app X ≫ φ := (torsionι c m).naturality φ
  have h₁ (m : ℕᵒᵖ) : Mono (((torsionSystem c).map S.f).app m) :=
    mono_of_mono_fac (hι m S.f)
  have h₂ (m : ℕᵒᵖ) : Epi (((torsionSystem c).map S.g).app m) :=
    (epi_iff_surjective_up_to_refinements _).2 fun {Y} y ↦ by
      obtain ⟨Y₁, q₁, _, x, hx⟩ :=
        surjective_up_to_refinements_of_epi S.g (y ≫ (torsionι c m).app _)
      have hx' : (c ^ m.unop • x) ≫ S.g = 0 := by
        rw [Preadditive.nsmul_comp, ← hx, ← Preadditive.comp_nsmul, ← Preadditive.comp_nsmul,
          pow_smul_torsionι, comp_zero, comp_zero]
      have := epi_pow_smul h m.unop
      obtain ⟨Y₂, q₂, _, z, hz⟩ :=
        surjective_up_to_refinements_of_epi (c ^ m.unop • 𝟙 S.X₁) (hS.exact.lift _ hx')
      obtain ⟨w, hw⟩ := exists_comp_torsionι_eq (m := m.unop) (f := q₂ ≫ x - z ≫ S.f) (by
        rw [smul_sub, ← Preadditive.comp_nsmul, ← hS.exact.lift_f _ hx', ← Category.assoc, hz]
        simp [Preadditive.comp_nsmul, Preadditive.nsmul_comp])
      refine ⟨Y₂, q₂ ≫ q₁, inferInstance, w, (cancel_mono ((torsionι c m).app _)).1 ?_⟩
      dsimp
      rw [Category.assoc, Category.assoc, Category.assoc, hι, reassoc_of% hw, hx]
      simp
  refine { exact := exact_of_evaluation fun m ↦ ?_
           mono_f := @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ h₁
           epi_g := @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ h₂ }
  refine (ShortComplex.exact_iff_exact_up_to_refinements _).2
    fun Y (y : Y ⟶ ((torsionSystem c).obj S.X₂).obj m)
      (hy : y ≫ ((torsionSystem c).map S.g).app m = 0) ↦ ?_
  let ι (X : A) : ((torsionSystem c).obj X).obj m ⟶ X := (torsionι c m).app X
  have : Mono (ι S.X₂) := inferInstanceAs (Mono ((torsionι c m).app _))
  have hy' : (y ≫ ι S.X₂) ≫ S.g = 0 := by
    rw [Category.assoc, ← show _ = ι S.X₂ ≫ S.g from hι m S.g, reassoc_of% hy, zero_comp]
  have h₀ : c ^ m.unop • ι S.X₂ = 0 := pow_smul_torsionι m.unop _
  obtain ⟨w, hw : w ≫ ι S.X₁ = _⟩ := exists_comp_torsionι_eq (m := m.unop)
    (f := hS.exact.lift _ hy') (by
      rw [← cancel_mono S.f, Preadditive.nsmul_comp, hS.exact.lift_f, ← Preadditive.comp_nsmul, h₀,
        comp_zero, zero_comp])
  refine ⟨Y, 𝟙 Y, inferInstance, w, (cancel_mono (ι S.X₂)).1 ?_⟩
  have h₃ : ((torsionSystem c).map S.f).app m ≫ ι S.X₂ = ι S.X₁ ≫ S.f := hι m S.f
  refine (congrArg (· ≫ _) (Category.id_comp y)).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact (hS.exact.lift_f _ hy').symm.trans ((congrArg (· ≫ S.f) hw.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (w ≫ ·) h₃.symm)))

variable {B : Type*} [Category* B] [Abelian B] (c) (G : A ⥤ B) [G.Additive]
  [PreservesFiniteLimits G]

/-- The image of the subobject that `c ^ m` kills under a left exact functor. -/
def torsionMemberIso (X : A) (m : ℕᵒᵖ) : G.obj (((torsionSystem c).obj X).obj m) ≅
    ((torsionSystem c).obj (G.obj X)).obj m :=
  PreservesKernel.iso G _ ≪≫ kernelIsoOfEq (by rw [G.map_nsmul, G.map_id])

theorem torsionMemberIso_hom_comp (X : A) (m : ℕᵒᵖ) : (torsionMemberIso c G X m).hom ≫
    (torsionι c m).app (G.obj X) = G.map ((torsionι c m).app X) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (kernelIsoOfEq_hom_comp_ι _)).trans
    ((congrArg (· ≫ _) (PreservesKernel.iso_hom G _)).trans (kernelComparison_comp_ι _ G)))

/-- A left exact functor commutes with the systems of torsion elements. -/
def torsionSystemCompIso :
    torsionSystem c ⋙ (Functor.whiskeringRight _ _ _).obj G ≅ G ⋙ torsionSystem c :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents (torsionMemberIso c G X) fun {i j} f ↦ by
      have h := congrArg G.map (torsionSystem_map_comp_torsionι (c := c) X f)
      have h' := torsionSystem_map_comp_torsionι (c := c) (G.obj X) f
      rw [← cancel_mono ((torsionι c j).app _), Category.assoc, Category.assoc,
        torsionMemberIso_hom_comp]
      dsimp
      rw [h', ← G.map_comp, h, Preadditive.comp_nsmul, torsionMemberIso_hom_comp, G.map_nsmul])
    fun {X Y} f ↦ NatTrans.ext (funext fun m ↦ (cancel_mono ((torsionι c m).app (G.obj Y))).1 (by
      have h := congrArg G.map ((torsionι c m).naturality f)
      have h' := (torsionι c m).naturality (G.map f)
      dsimp at h h' ⊢
      rw [G.map_comp, G.map_comp, ← torsionMemberIso_hom_comp, ← torsionMemberIso_hom_comp] at h
      rw [Category.assoc, Category.assoc, h', h, Category.assoc]))

end WebsterWilliamson
