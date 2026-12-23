import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.RingTheory.FiniteStability

/-!
# Noetherian maps between images

Let a functor be linear over a field and let every map between the images of two objects be a sum of
images of maps, multiplied by elements of a noetherian ring.  If the maps between the objects are
finitely generated over a ring of finite type, then those between the images are noetherian.

## Main results

* `SatakeTheory.isNoetherian_hom_map`
-/

open CategoryTheory Opposite TensorProduct

noncomputable section

namespace SatakeTheory

section Full

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] (F : C ⥤ D)
  [F.Additive] {A X : C} {A' X' : D} (e : F.obj A ≅ A') (f : F.obj X ≅ X')

/-- The action of a functor on endomorphisms, up to isomorphism. -/
def mapEndIso : (End A)ᵐᵒᵖ →+* (End A')ᵐᵒᵖ where
  toFun a := .op (e.inv ≫ F.map a.unop ≫ e.hom)
  map_one' := MulOpposite.unop_injective (by
    change e.inv ≫ F.map (𝟙 A) ≫ e.hom = 𝟙 A'
    simp)
  map_mul' a b := MulOpposite.unop_injective (by
    change e.inv ≫ F.map (a.unop ≫ b.unop) ≫ e.hom =
      (e.inv ≫ F.map a.unop ≫ e.hom) ≫ e.inv ≫ F.map b.unop ≫ e.hom
    simp)
  map_zero' := MulOpposite.unop_injective ((congrArg (e.inv ≫ · ≫ e.hom) (F.map_zero A A)).trans
    ((congrArg (e.inv ≫ ·) Limits.zero_comp).trans Limits.comp_zero))
  map_add' _ _ := MulOpposite.unop_injective ((congrArg (e.inv ≫ · ≫ e.hom) F.map_add).trans
    ((congrArg (e.inv ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
      (Preadditive.comp_add _ _ _ _ _ _)))

instance [F.Full] : RingHomSurjective (mapEndIso F e) :=
  ⟨fun a => ⟨.op (F.preimage (e.hom ≫ a.unop ≫ e.inv)), MulOpposite.unop_injective (by
    change e.inv ≫ F.map (F.preimage (e.hom ≫ a.unop ≫ e.inv)) ≫ e.hom = a.unop
    simp)⟩⟩

/-- The action of a functor on maps, up to isomorphism. -/
def mapHomIso : (A ⟶ X) →ₛₗ[mapEndIso F e] (A' ⟶ X') where
  toFun g := e.inv ≫ F.map g ≫ f.hom
  map_add' g h := by simp
  map_smul' a g := by
    change e.inv ≫ F.map (a.unop ≫ g) ≫ f.hom =
      (e.inv ≫ F.map a.unop ≫ e.hom) ≫ e.inv ≫ F.map g ≫ f.hom
    simp

theorem surjective_mapHomIso [F.Full] : Function.Surjective (mapHomIso F e f) := fun g =>
  ⟨F.preimage (e.hom ≫ g ≫ f.inv), by
    change e.inv ≫ F.map (F.preimage (e.hom ≫ g ≫ f.inv)) ≫ f.hom = g
    simp⟩

include e f

/-- Maps from an object are noetherian if they are so before a full functor. -/
theorem isNoetherian_hom_of_full [F.Full] [IsNoetherian (End A)ᵐᵒᵖ (A ⟶ X)] :
    IsNoetherian (End A')ᵐᵒᵖ (A' ⟶ X') :=
  isNoetherian_of_surjective (mapHomIso F e f)
    (LinearMap.range_eq_top.2 (surjective_mapHomIso F e f))

/-- Maps from an object are finitely generated if they are so before a full functor. -/
theorem finite_hom_of_full [F.Full] [Module.Finite (End A)ᵐᵒᵖ (A ⟶ X)] :
    Module.Finite (End A')ᵐᵒᵖ (A' ⟶ X') :=
  Module.Finite.of_surjective (mapHomIso F e f) (surjective_mapHomIso F e f)

end Full

variable {k C D : Type*} [Field k] [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D] (L : C ⥤ D) [L.Additive] [L.Linear k] {M N : C}

variable (k) in
/-- The action of a linear functor on endomorphisms, up to isomorphism. -/
def mapEndAlg {M' : D} (e : L.obj M ≅ M') : (End M)ᵐᵒᵖ →ₐ[k] (End M')ᵐᵒᵖ :=
  { mapEndIso L e with
    commutes' := fun c => MulOpposite.unop_injective (by
      change e.inv ≫ L.map (c • 𝟙 M) ≫ e.hom = c • 𝟙 M'
      simp) }

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra k R] [Algebra k B] [IsNoetherianRing R]
  [Algebra.FiniteType k B] [Linear R D]

/-- **Noetherian maps between images.** -/
theorem isNoetherian_hom_map [IsScalarTower k R (L.obj M ⟶ L.obj M)] {β : B →ₐ[k] (End M)ᵐᵒᵖ}
    (hβ : Function.Surjective β) [Module.Finite (End M)ᵐᵒᵖ (M ⟶ N)]
    (h : Submodule.span R (Set.range fun f : M ⟶ N => L.map f) = ⊤) :
    IsNoetherian (End (L.obj M))ᵐᵒᵖ (L.obj M ⟶ L.obj N) := by
  let ψ : R →ₐ[k] (End (L.obj M))ᵐᵒᵖ :=
    { toFun r := .op (r • 𝟙 _)
      map_one' := MulOpposite.unop_injective (one_smul _ _)
      map_mul' r s := MulOpposite.unop_injective (by
        change (r * s) • 𝟙 (L.obj M) = (r • 𝟙 _) ≫ (s • 𝟙 _)
        rw [mul_smul, smul_comm]
        simp)
      map_zero' := MulOpposite.unop_injective (zero_smul _ _)
      map_add' r s := MulOpposite.unop_injective (add_smul _ _ _)
      commutes' c := MulOpposite.unop_injective (algebraMap_smul R c (𝟙 (L.obj M))) }
  let φ := mapEndAlg k L (Iso.refl (L.obj M))
  have hφ (a) : φ a = .op (L.map a.unop) := MulOpposite.unop_injective (by
    change 𝟙 _ ≫ L.map a.unop ≫ 𝟙 _ = L.map a.unop
    simp)
  let θ : R ⊗[k] B →ₐ[k] (End (L.obj M))ᵐᵒᵖ :=
    Algebra.TensorProduct.lift ψ (φ.comp β) fun r b => (congrArg (Commute (ψ r)) (hφ (β b))).mpr <|
      MulOpposite.unop_injective (by
        change (r • 𝟙 _) ≫ L.map (β b).unop = L.map (β b).unop ≫ (r • 𝟙 _)
        simp)
  have hθ (r b) : θ (r ⊗ₜ b) = ψ r * φ (β b) := Algebra.TensorProduct.lift_tmul ..
  let : Module (R ⊗[k] B) (L.obj M ⟶ L.obj N) := Module.compHom _ θ.toRingHom
  let : SMul (R ⊗[k] B) (End (L.obj M))ᵐᵒᵖ := ⟨fun t a => θ t * a⟩
  have : IsScalarTower (R ⊗[k] B) (End (L.obj M))ᵐᵒᵖ (L.obj M ⟶ L.obj N) :=
    ⟨fun t a x => mul_smul (θ t) a x⟩
  have : IsNoetherianRing (R ⊗[k] B) := Algebra.FiniteType.isNoetherianRing R _
  have : Module.Finite (R ⊗[k] B) (L.obj M ⟶ L.obj N) := by
    classical
    obtain ⟨s, hs⟩ := Module.finite_def.1 (inferInstance : Module.Finite (End M)ᵐᵒᵖ (M ⟶ N))
    let T := Submodule.span (R ⊗[k] B) (SetLike.coe (s.image fun f => L.map f))
    have h1 (f : M ⟶ N) : L.map f ∈ T := by
      induction (hs ▸ Submodule.mem_top : f ∈ Submodule.span (End M)ᵐᵒᵖ (SetLike.coe s)) using
        Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem _ hx)
      | zero => simp
      | add x y _ _ hx hy => rw [L.map_add]; exact add_mem hx hy
      | smul a x _ hx =>
        obtain ⟨b, rfl⟩ := hβ a
        refine (congrArg (· ∈ T) ?_).mpr (T.smul_mem (1 ⊗ₜ b) hx)
        refine (L.map_comp _ _).trans (congrArg (· • L.map x) ?_ :
          (.op (L.map (β b).unop) : (End (L.obj M))ᵐᵒᵖ) • L.map x = θ (1 ⊗ₜ b) • L.map x)
        rw [hθ, map_one, one_mul, hφ]
    refine Module.finite_def.2 ⟨s.image fun f => L.map f, eq_top_iff.2 fun g _ => ?_⟩
    induction (h ▸ Submodule.mem_top : g ∈ Submodule.span R (Set.range fun f : M ⟶ N => L.map f))
      using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact h1 f
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
    | smul r x _ hx =>
      refine (congrArg (· ∈ T) ?_).mpr (T.smul_mem (r ⊗ₜ 1) (hx trivial))
      refine Eq.trans ?_ (congrArg (· • x) ?_ : ψ r • x = θ (r ⊗ₜ 1) • x)
      · change r • x = (r • 𝟙 _) ≫ x
        simp
      · rw [hθ, map_one, map_one, mul_one]
  exact isNoetherian_of_tower (R ⊗[k] B) inferInstance

end SatakeTheory

end
