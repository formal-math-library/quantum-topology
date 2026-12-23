import Canon.StringNet.ExtendedClosedSpace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# String nets on a surface with embedded discs: generators, relations and maps out of the space

Basic lemmas on `StringNet.extendedSpace`, as for `StringNet.space`: the relations in the form
in which they are used, the fact that the classes of coloured graphs span,
the construction of linear maps out of the space from a function on coloured graphs, and the
class of a coloured graph as a multilinear function of its vertices.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Graph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}
  {Y : F → Option (Center C)}

/-- A combination of classes of graphs with the same colours on the strands that agree outside
one face, and whose vertices in that face add up to zero with the coefficients, is zero. -/
theorem sum_smul_extendedMk_eq_zero {X : E → C} (f : F) {n : ℕ} (c : Fin n → k)
    (ψ : Fin n → ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)
    (h : ∀ i j f', f' ≠ f → ψ i f' = ψ j f') (hf : ∑ i, c i • ψ i f = 0) :
    ∑ i, c i • extendedMk k M o base Y X (ψ i) = 0 := by
  have hmem : ∑ i, c i • Finsupp.single (⟨X, ψ i⟩ : ExtendedGraph C M o base Y) (1 : k) ∈
      extendedRelations k C M o base Y :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨X, f, n, c, ψ, h, hf, rfl⟩)
  have h2 : (extendedRelations k C M o base Y).mkQ _ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [map_sum] at h2
  simp only [map_smul] at h2
  exact h2

/-- Additivity of the class of a coloured graph in the colour of one vertex. -/
theorem extendedMk_add {X : E → C}
    {ψ ψ₁ ψ₂ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f} (f : F)
    (h : ∀ f', f' ≠ f → ψ₁ f' = ψ f' ∧ ψ₂ f' = ψ f') (hf : ψ f = ψ₁ f + ψ₂ f) :
    extendedMk k M o base Y X ψ =
      extendedMk k M o base Y X ψ₁ + extendedMk k M o base Y X ψ₂ := by
  have hv : ∀ (i : Fin 3) f', f' ≠ f → (![ψ, ψ₁, ψ₂] i) f' = ψ f' := fun i f' hf' => by
    fin_cases i
    exacts [rfl, (h f' hf').1, (h f' hf').2]
  have h0 := sum_smul_extendedMk_eq_zero f ![(1 : k), -1, -1] ![ψ, ψ₁, ψ₂]
    (fun i j f' hf' => (hv i f' hf').trans (hv j f' hf').symm) (by
      rw [Fin.sum_univ_three]
      change (1 : k) • ψ f + (-1 : k) • ψ₁ f + (-1 : k) • ψ₂ f = 0
      rw [hf, one_smul, neg_one_smul, neg_one_smul]
      abel)
  rw [Fin.sum_univ_three] at h0
  change (1 : k) • extendedMk k M o base Y X ψ + (-1 : k) • extendedMk k M o base Y X ψ₁ +
    (-1 : k) • extendedMk k M o base Y X ψ₂ = 0 at h0
  rw [one_smul, neg_one_smul, neg_one_smul] at h0
  rw [← sub_eq_zero]
  refine Eq.trans ?_ h0
  abel

/-- Homogeneity of the class of a coloured graph in the colour of one vertex. -/
theorem extendedMk_smul {X : E → C}
    {ψ ψ₁ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f} (f : F) (c : k)
    (h : ∀ f', f' ≠ f → ψ₁ f' = ψ f') (hf : ψ f = c • ψ₁ f) :
    extendedMk k M o base Y X ψ = c • extendedMk k M o base Y X ψ₁ := by
  have hv : ∀ (i : Fin 2) f', f' ≠ f → (![ψ, ψ₁] i) f' = ψ f' := fun i f' hf' => by
    fin_cases i
    exacts [rfl, h f' hf']
  have h0 := sum_smul_extendedMk_eq_zero f ![(1 : k), -c] ![ψ, ψ₁]
    (fun i j f' hf' => (hv i f' hf').trans (hv j f' hf').symm) (by
      rw [Fin.sum_univ_two]
      change (1 : k) • ψ f + (-c) • ψ₁ f = 0
      rw [hf, one_smul, neg_smul, add_neg_cancel])
  rw [Fin.sum_univ_two] at h0
  change (1 : k) • extendedMk k M o base Y X ψ + (-c) • extendedMk k M o base Y X ψ₁ = 0 at h0
  rw [one_smul, neg_smul] at h0
  rw [← sub_eq_zero, sub_eq_add_neg]
  exact h0

/-- The slide relation: a family of morphisms `g e : X e ⟶ X' e` on the strands may be absorbed
in the vertices at either end of the strands. -/
theorem extendedMk_slide {X X' : E → C} (g : ∀ e, X e ⟶ X' e)
    (ψ : ∀ f : F, discSource (Y f) ⟶
      listObj (fun d => mixed (o.1 d) (X (M.edge d)) (X' (M.edge d))) (walk M (base f))) :
    extendedMk k M o base Y X
        (fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) =
      extendedMk k M o base Y X'
        (fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _) := by
  have : Finsupp.single
        (⟨X, fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _⟩ :
          ExtendedGraph C M o base Y) (1 : k) -
      Finsupp.single
        (⟨X', fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _⟩ :
          ExtendedGraph C M o base Y) 1 ∈ extendedRelations k C M o base Y :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨X, X', g, ψ, rfl⟩)
  have h2 : (extendedRelations k C M o base Y).mkQ _ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 this
  rw [map_sub, sub_eq_zero] at h2
  exact h2

/-- The classes of coloured graphs span the space. -/
theorem span_range_extendedMk :
    Submodule.span k (Set.range fun G : ExtendedGraph C M o base Y =>
      extendedMk k M o base Y G.1 G.2) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb =>
    have : (Submodule.Quotient.mk (a + b) : extendedSpace k C M o base Y) =
        (extendedRelations k C M o base Y).mkQ a + (extendedRelations k C M o base Y).mkQ b :=
      map_add (extendedRelations k C M o base Y).mkQ a b
    rw [this]
    exact Submodule.add_mem _ ha hb
  | single G c =>
    have : (Finsupp.single G c : ExtendedGraph C M o base Y →₀ k) =
        c • Finsupp.single G 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : (Submodule.Quotient.mk (c • Finsupp.single G 1) : extendedSpace k C M o base Y) =
        c • (extendedRelations k C M o base Y).mkQ (Finsupp.single G 1) :=
      map_smul (extendedRelations k C M o base Y).mkQ c _
    rw [this, h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨G, rfl⟩)

/-- Two linear maps out of the space that agree on the classes of coloured graphs are equal. -/
theorem extendedHom_ext {W : Type*} [AddCommGroup W] [Module k W]
    {φ φ' : extendedSpace k C M o base Y →ₗ[k] W}
    (h : ∀ (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f),
      φ (extendedMk k M o base Y X ψ) = φ' (extendedMk k M o base Y X ψ)) : φ = φ' := by
  apply LinearMap.ext_on_range
    (span_range_extendedMk (k := k) (M := M) (o := o) (base := base) (Y := Y))
  rintro ⟨X, ψ⟩
  exact h X ψ

/-- The linear map out of the space given by a function on coloured graphs that is additive and
homogeneous in the colour of each vertex and respects the slide relation. -/
noncomputable def extendedLift {W : Type*} [AddCommGroup W] [Module k W]
    (φ : ∀ X : E → C, (∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) → W)
    (hadd : ∀ (X : E → C)
      (ψ ψ₁ ψ₂ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) (f : F),
      (∀ f', f' ≠ f → ψ₁ f' = ψ f' ∧ ψ₂ f' = ψ f') → ψ f = ψ₁ f + ψ₂ f →
      φ X ψ = φ X ψ₁ + φ X ψ₂)
    (hsmul : ∀ (X : E → C)
      (ψ ψ₁ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) (f : F) (c : k),
      (∀ f', f' ≠ f → ψ₁ f' = ψ f') → ψ f = c • ψ₁ f → φ X ψ = c • φ X ψ₁)
    (hslide : ∀ (X X' : E → C) (g : ∀ e, X e ⟶ X' e)
      (ψ : ∀ f : F, discSource (Y f) ⟶
        listObj (fun d => mixed (o.1 d) (X (M.edge d)) (X' (M.edge d))) (walk M (base f))),
      φ X (fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) =
        φ X' (fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _)) :
    extendedSpace k C M o base Y →ₗ[k] W :=
  (extendedRelations k C M o base Y).liftQ
    (Finsupp.lift W k (ExtendedGraph C M o base Y) fun G => φ G.1 G.2) (by
    rw [extendedRelations, extendedCellRelations, extendedEdgeRelations, sup_le_iff,
      Submodule.span_le, Submodule.span_le]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨X, f, n, c, ψ, h, hf, rfl⟩
      classical
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sum, map_smul, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul]
      cases n with
      | zero => simp
      | succ n =>
        let L : (discSource (Y f) ⟶ boundaryWord M o base X f) →ₗ[k] W :=
          { toFun := fun a => φ X (Function.update (ψ 0) f a)
            map_add' := fun a b => hadd X _ _ _ f
              (fun f' hf' => by simp [Function.update_of_ne hf']) (by simp)
            map_smul' := fun c a => hsmul X _ _ f c
              (fun f' hf' => by simp [Function.update_of_ne hf']) (by simp) }
        have hL : ∀ i, φ X (ψ i) = L (ψ i f) := fun i => congrArg (φ X) <| funext fun f' => by
          by_cases hf' : f' = f
          · subst hf'
            simp
          · rw [Function.update_of_ne hf']
            exact h i 0 f' hf'
        simp only [hL, ← map_smul, ← map_sum, hf, map_zero]
    · rintro _ ⟨X, X', g, ψ, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul]
      exact sub_eq_zero.2 (hslide X X' g ψ))

/-- The value of a lifted map on the class of a coloured graph. -/
@[simp]
theorem extendedLift_mk {W : Type*} [AddCommGroup W] [Module k W]
    (φ : ∀ X : E → C, (∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) → W)
    (hadd) (hsmul) (hslide)
    (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedLift (k := k) φ hadd hsmul hslide (extendedMk k M o base Y X ψ) = φ X ψ := by
  have h : extendedLift (k := k) φ hadd hsmul hslide (extendedMk k M o base Y X ψ) =
      Finsupp.lift W k (ExtendedGraph C M o base Y) (fun G => φ G.1 G.2)
        (Finsupp.single ⟨X, ψ⟩ 1) := rfl
  rw [h]
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]

end Graph

/-- The class in the string-net space of an extended surface of the coloured graph with the
colours `X` on its strands, as a multilinear function of its vertices. -/
noncomputable def extendedMkMultilinear (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : F → D) (Y : F → Option (Center C)) (X : E → C) :
    MultilinearMap k (fun f : F => (discSource (Y f) ⟶ boundaryWord M o base X f))
      (extendedSpace k C M o base Y) where
  toFun ψ := extendedMk k M o base Y X ψ
  map_update_add' ψ f x y :=
    extendedMk_add f (fun f' hf' => by simp only [Function.update_of_ne hf', and_self])
      (by simp only [Function.update_self])
  map_update_smul' ψ f c x :=
    extendedMk_smul f c (fun f' hf' => by simp only [Function.update_of_ne hf'])
      (by simp only [Function.update_self])

/-- The value of the multilinear map of classes: the class of the coloured graph. -/
@[simp]
theorem extendedMkMultilinear_apply (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : F → D) (Y : F → Option (Center C)) (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedMkMultilinear k M o base Y X ψ = extendedMk k M o base Y X ψ :=
  rfl

end StringNet
