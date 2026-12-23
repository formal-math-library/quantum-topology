import Canon.Other.Proofs.Lemmas.Category.ProjectiveGenerator.Extension
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Exactness of a sequence of right exact functors at a generator

A sequence of right exact functors out of an abelian category that is a cokernel sequence at a
generator is one at every object. Hence a family of right exact linear functors that depends right
exactly on its parameter at a generator does so at every object.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 1.8.
-/

open CategoryTheory Limits

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {A : Type u₂} [Category.{v₂} A] [Abelian A] {U : C}

/-- If `F₁ ⟶ F₂ ⟶ F₃` is exact with epimorphic second arrow at a generator, so it is at every
object. -/
theorem exact_and_epi_app_of_generator {F₁ F₂ F₃ : C ⥤ A} [F₂.Additive] [F₃.Additive]
    [PreservesFiniteColimits F₂] [PreservesFiniteColimits F₃]
    (hgen : ∀ X : C, ∃ (n : ℕ) (s : Fin n → (U ⟶ X)), ∀ {Y : C} (f g : X ⟶ Y),
      (∀ i, s i ≫ f = s i ≫ g) → f = g)
    (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃) (w : α ≫ β = 0)
    (hU : (ShortComplex.mk (α.app U) (β.app U) (congr_app w U)).Exact ∧ Epi (β.app U)) (Z : C) :
    (ShortComplex.mk (α.app Z) (β.app Z) (congr_app w Z)).Exact ∧ Epi (β.app Z) := by
  have := Abelian.hasFiniteBiproducts (C := C)
  choose n s hs using hgen
  let F : C → C := fun X ↦ ⨁ fun _ : Fin (n X) ↦ U
  let e : ∀ X, F X ⟶ X := fun X ↦ biproduct.desc (s X)
  have he : ∀ X, Epi (e X) := fun X ↦ ⟨fun f g hfg ↦ hs X f g fun i ↦ by
    simpa [e] using congrArg (biproduct.ι (fun _ : Fin (n X) ↦ U) i ≫ ·) hfg⟩
  have htotal : ∀ {G : C ⥤ A} [G.Additive] {X : C} {W : A} (u v : G.obj (F X) ⟶ W),
      (∀ i, G.map (biproduct.ι (fun _ : Fin (n X) ↦ U) i) ≫ u =
        G.map (biproduct.ι (fun _ : Fin (n X) ↦ U) i) ≫ v) → u = v := by
    intro G _ X W u v huv
    rw [← Category.id_comp u, ← Category.id_comp v, ← G.map_id, ← biproduct.total, G.map_sum,
      Preadditive.sum_comp, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [G.map_comp, Category.assoc, huv i, Category.assoc]
  have hepi : ∀ X, Epi (β.app X) := fun X ↦ ⟨fun g g' hg ↦ by
    have := he X
    have := hU.2
    rw [← cancel_epi (F₃.map (e X))]
    refine htotal _ _ fun i ↦ ?_
    rw [← F₃.map_comp_assoc, ← F₃.map_comp_assoc, ← cancel_epi (β.app U),
      ← β.naturality_assoc, ← β.naturality_assoc, hg]⟩
  refine ⟨?_, hepi Z⟩
  have hcU := ((ShortComplex.exact_and_epi_g_iff_g_is_cokernel _).1 hU).some
  have := hepi Z
  refine ShortComplex.exact_of_g_is_cokernel _
    (CokernelCofork.IsColimit.ofπ' _ (congr_app w Z) fun {W} u hu ↦ Classical.choice ?_)
  have hv : ∀ i, α.app U ≫ F₂.map (s Z i) ≫ u = 0 := fun i ↦ by
    rw [← α.naturality_assoc, hu, comp_zero]
  let v : F₃.obj (F Z) ⟶ W := ∑ i, F₃.map (biproduct.π (fun _ : Fin (n Z) ↦ U) i) ≫
    (CokernelCofork.IsColimit.desc' hcU (F₂.map (s Z i) ≫ u) (hv i)).1
  have hβv : β.app (F Z) ≫ v = F₂.map (e Z) ≫ u := by
    have hd : ∀ i, β.app U ≫ (CokernelCofork.IsColimit.desc' hcU (F₂.map (s Z i) ≫ u) (hv i)).1 =
        F₂.map (s Z i) ≫ u :=
      fun i ↦ (CokernelCofork.IsColimit.desc' hcU (F₂.map (s Z i) ≫ u) (hv i)).2
    simp only [v, e, Preadditive.comp_sum, ← β.naturality_assoc, hd, biproduct.desc_eq,
      F₂.map_sum, Preadditive.sum_comp, F₂.map_comp, Category.assoc]
  have := he Z
  let d := kernel.ι (e Z)
  have hd : F₃.map d ≫ v = 0 := by
    have := hepi (kernel (e Z))
    rw [← cancel_epi (β.app (kernel (e Z))), comp_zero, ← β.naturality_assoc, hβv,
      ← F₂.map_comp_assoc, kernel.condition, F₂.map_zero, zero_comp]
  let hc := CokernelCofork.mapIsColimit _
    ((ShortComplex.exact_and_epi_g_iff_g_is_cokernel
      (ShortComplex.mk d (e Z) (kernel.condition _))).1
        ⟨ShortComplex.exact_kernel _, he Z⟩).some F₃
  obtain ⟨r, hr⟩ := CokernelCofork.IsColimit.desc' hc v hd
  let r' : F₃.obj Z ⟶ W := r
  replace hr : F₃.map (e Z) ≫ r' = v := hr
  exact ⟨⟨r', by rw [← cancel_epi (F₂.map (e Z)), β.naturality_assoc, hr, hβv]⟩⟩

/-- A family of right exact linear functors that is right exact linear in the parameter at a
generator is so at every object. -/
theorem isRightExactLinear_flip_obj_of_generator {k : Type w} [CommRing k] [Linear k C]
    [Linear k A] {B : Type u₃} [Category.{v₃} B] [Abelian B] [Linear k B] (K : B ⥤ C ⥤ A)
    (hK : ∀ b, IsRightExactLinear k (K.obj b))
    (hgen : ∀ X : C, ∃ (n : ℕ) (s : Fin n → (U ⟶ X)), ∀ {Y : C} (f g : X ⟶ Y),
      (∀ i, s i ≫ f = s i ≫ g) → f = g)
    (hU : IsRightExactLinear k (K.flip.obj U)) (Z : C) :
    IsRightExactLinear k (K.flip.obj Z) := by
  obtain ⟨_, _, _⟩ := hU
  have hadd : K.Additive := ⟨fun {b b' f g} ↦ by
    obtain ⟨_, _, _⟩ := hK b
    exact natTrans_ext_of_generator hgen ((K.flip.obj U).map_add (f := f) (g := g))⟩
  have hlin : K.Linear k := ⟨fun {b b'} f r ↦ by
    obtain ⟨_, _, _⟩ := hK b
    exact natTrans_ext_of_generator hgen ((K.flip.obj U).map_smul r f)⟩
  have : (K.flip.obj Z).Additive := ⟨fun {b b' f g} ↦ congr_app (K.map_add (f := f) (g := g)) Z⟩
  refine ⟨this, ⟨fun {b b'} f r ↦ congr_app (K.map_smul r f) Z⟩, ?_⟩
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (K.flip.obj Z)).2
    fun S hS ↦ ?_
  obtain ⟨_, _, _⟩ := hK S.X₂
  obtain ⟨_, _, _⟩ := hK S.X₃
  exact exact_and_epi_app_of_generator hgen (K.map S.f) (K.map S.g)
    (by rw [← K.map_comp, S.zero, K.map_zero])
    ((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (K.flip.obj U)).1 inferInstance
      S hS) Z

end Canon
