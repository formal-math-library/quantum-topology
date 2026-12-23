/-
Finite-dimensional linear presheaves on a finite semisimple linear category are representable.
-/
import Canon.Lemmas.Ostrik.Representable
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Representability of linear presheaves

Let `M` be a finite semisimple linear category over an algebraically closed field `k`.

* `TensorCat.BoundaryStrip.exists_representing`: a linear functor `P` from `Mᵒᵖ` to vector
  spaces with finite-dimensional values is `b ↦ Hom(b, R)` for an object `R`.
-/

universe w v u u'

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace TensorCat.BoundaryStrip

variable (k : Type w) [Field k] [IsAlgClosed k] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear k M] [IsFiniteAbelian k M] [IsSemisimple M]
  (P : Mᵒᵖ ⥤ ModuleCat.{v} k) [P.Additive] [∀ b : Mᵒᵖ, Module.Finite k (P.obj b)]
  (hP : ∀ {b b' : M} (r : k) (f : b ⟶ b'), P.map (r • f).op = r • P.map f.op)

/-- The element `x` of the presheaf pulled back along `f`, as a linear map in `f`. -/
def pullLinear {R : M} (x : P.obj (op R)) (b : M) : (b ⟶ R) →ₗ[k] P.obj (op b) where
  toFun f := P.map f.op x
  map_add' f g := by rw [op_add, P.map_add]; rfl
  map_smul' r f := by rw [hP]; rfl

omit [IsAlgClosed k] [∀ b : Mᵒᵖ, Module.Finite k (P.obj b)] in
/-- A presheaf is represented by `R` through an element `x` as soon as `f ↦ P f x` is bijective
on the representatives of the simple classes. -/
theorem bijective_pullLinear {R : M} (x : P.obj (op R))
    (h : ∀ a : SimpleClass M, Function.Bijective (pullLinear k P hP x a.out)) (b : M) :
    Function.Bijective (pullLinear k P hP x b) := by
  obtain ⟨m, a, ι, π, hsum⟩ := exists_simpleClass_decomposition k b
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have h1 : ∀ i, ι i ≫ g = 0 := fun i => (h (a i)).1 <| by
      change P.map (ι i ≫ g).op x = pullLinear k P hP x _ 0
      rw [op_comp, P.map_comp, map_zero]
      change P.map (ι i).op (pullLinear k P hP x b g) = 0
      rw [hg, map_zero]
    calc g = (∑ i, π i ≫ ι i) ≫ g := by rw [hsum, Category.id_comp]
      _ = 0 := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, h1 i, comp_zero]
  · intro y
    choose g hg using fun i => (h (a i)).2 (P.map (ι i).op y)
    refine ⟨∑ i, π i ≫ g i, ?_⟩
    rw [map_sum]
    calc ∑ i, pullLinear k P hP x b (π i ≫ g i) = ∑ i, P.map (π i ≫ ι i).op y := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change P.map (π i ≫ g i).op x = _
          rw [op_comp, op_comp, P.map_comp, P.map_comp]
          exact congrArg (P.map (π i).op) (hg i)
      _ = P.map (𝟙 b).op y := by
          rw [← hsum, op_sum, P.map_sum]
          exact (LinearMap.sum_apply _ _ _).symm.trans
            (congrArg (fun f : P.obj (op b) →ₗ[k] P.obj (op b) => f y)
              (ModuleCat.hom_sum _ _).symm)
      _ = y := by rw [op_id, P.map_id]; rfl

/-- **Linear presheaves with finite-dimensional values are representable.** -/
theorem exists_representing :
    ∃ (R : M) (x : P.obj (op R)), ∀ b : M, Function.Bijective (pullLinear k P hP x b) := by
  classical
  have : HasFiniteBiproducts M := IsLocallyFinite.hasFiniteBiproducts k M
  have : HasKernels M := IsLocallyFinite.hasKernels k M
  have : ∀ X Y : M, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have : Finite (SimpleClass M) := SimpleClass.finite_of_isFiniteAbelian k M
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  let d : SimpleClass M → ℕ := fun a => Module.finrank k (P.obj (op a.out))
  let B : ∀ a : SimpleClass M, Module.Basis (Fin (d a)) k (P.obj (op a.out)) :=
    fun a => Module.finBasis k _
  let J : Type u := Σ a : SimpleClass M, Fin (d a)
  let _ : Fintype J := inferInstanceAs (Fintype (Σ a : SimpleClass M, Fin (d a)))
  let S : J → M := fun j => j.1.out
  let x : P.obj (op (⨁ S)) := ∑ j : J, P.map (biproduct.π S j).op (B j.1 j.2)
  have hι : ∀ j₀ : J, pullLinear k P hP x (S j₀) (biproduct.ι S j₀) = B j₀.1 j₀.2 := by
    intro j₀
    change P.map (biproduct.ι S j₀).op x = _
    rw [map_sum, Finset.sum_eq_single j₀]
    · change (P.map (biproduct.π S j₀).op ≫ P.map (biproduct.ι S j₀).op) (B j₀.1 j₀.2) = _
      rw [← P.map_comp, ← op_comp, biproduct.ι_π_self, op_id, P.map_id]
      rfl
    · intro j _ hj
      change (P.map (biproduct.π S j).op ≫ P.map (biproduct.ι S j₀).op) (B j.1 j.2) = _
      rw [← P.map_comp, ← op_comp, biproduct.ι_π_ne S (Ne.symm hj), op_zero, P.map_zero]
      rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨⨁ S, x, bijective_pullLinear k P hP x fun a => ?_⟩
  have hrep : ∀ g : a.out ⟶ ⨁ S,
      ∃ c : Fin (d a) → k, g = ∑ i, c i • biproduct.ι S ⟨a, i⟩ := by
    intro g
    have hc : ∀ i : Fin (d a), ∃ c : k, c • 𝟙 a.out = g ≫ biproduct.π S ⟨a, i⟩ :=
      fun i => endomorphism_simple_eq_smul_id k (g ≫ biproduct.π S ⟨a, i⟩ : a.out ⟶ a.out)
    choose c hc using hc
    refine ⟨c, biproduct.hom_ext _ _ fun j => ?_⟩
    obtain ⟨a', i⟩ := j
    rw [Preadditive.sum_comp]
    by_cases ha : a' = a
    · subst ha
      rw [Finset.sum_eq_single i, Linear.smul_comp, biproduct.ι_π_self]
      · exact (hc i).symm
      · intro i' _ hi
        rw [Linear.smul_comp, biproduct.ι_π_ne S (fun h => hi (eq_of_heq (Sigma.mk.inj h).2)), smul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · have h0 : g ≫ biproduct.π S ⟨a', i⟩ = 0 := by
        by_contra h
        have : IsIso (g ≫ biproduct.π S ⟨a', i⟩) := isIso_of_hom_simple h
        exact ha (SimpleClass.eq_of_nonempty_out_iso
          ⟨(asIso (g ≫ biproduct.π S ⟨a', i⟩)).symm⟩)
      rw [h0, Finset.sum_eq_zero]
      intro i' _
      rw [Linear.smul_comp, biproduct.ι_π_ne S
        (fun h => ha (congrArg Sigma.fst h).symm), smul_zero]
  have hval : ∀ c : Fin (d a) → k,
      pullLinear k P hP x a.out (∑ i, c i • biproduct.ι S ⟨a, i⟩) = ∑ i, c i • B a i := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    exact congrArg _ (hι ⟨a, i⟩)
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    obtain ⟨c, rfl⟩ := hrep g
    rw [hval] at hg
    simp [Fintype.linearIndependent_iff.1 (B a).linearIndependent c hg]
  · exact fun y => ⟨∑ i, (B a).repr y i • biproduct.ι S ⟨a, i⟩,
      by rw [hval]; exact (B a).sum_repr y⟩

end TensorCat.BoundaryStrip
