import Canon.StringNet.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# The string-net space of a cell decomposition: generators, relations and maps out of it

Basic lemmas on `StringNet.space`: the three families of relations in the form in which they are
used, the fact that the classes of coloured graphs span, and the construction of linear maps
out of the space from a function on coloured graphs.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Graph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}

/-- A combination of classes of graphs with the same colours on the strands that agree outside
one face, and whose vertices in that face add up to zero with the coefficients, is zero. -/
theorem sum_smul_mk_eq_zero {X : E → C} (f : F) {n : ℕ} (c : Fin n → k)
    (ψ : Fin n → ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f)
    (h : ∀ i j f', f' ≠ f → ψ i f' = ψ j f') (hf : ∑ i, c i • ψ i f = 0) :
    ∑ i, c i • mk k M o base X (ψ i) = 0 := by
  have hmem : ∑ i, c i • Finsupp.single (⟨X, ψ i⟩ : Graph C M o base) (1 : k) ∈
      relations k C M o base :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨X, f, n, c, ψ, h, hf, rfl⟩)
  have h2 : (relations k C M o base).mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [map_sum] at h2
  simp only [map_smul] at h2
  exact h2

/-- Additivity of the class of a coloured graph in the colour of one vertex. -/
theorem mk_add {X : E → C} {ψ ψ₁ ψ₂ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f} (f : F)
    (h : ∀ f', f' ≠ f → ψ₁ f' = ψ f' ∧ ψ₂ f' = ψ f') (hf : ψ f = ψ₁ f + ψ₂ f) :
    mk k M o base X ψ = mk k M o base X ψ₁ + mk k M o base X ψ₂ := by
  have hv : ∀ (i : Fin 3) f', f' ≠ f → (![ψ, ψ₁, ψ₂] i) f' = ψ f' := fun i f' hf' => by
    fin_cases i
    exacts [rfl, (h f' hf').1, (h f' hf').2]
  have h0 := sum_smul_mk_eq_zero f ![(1 : k), -1, -1] ![ψ, ψ₁, ψ₂]
    (fun i j f' hf' => (hv i f' hf').trans (hv j f' hf').symm) (by
      rw [Fin.sum_univ_three]
      change (1 : k) • ψ f + (-1 : k) • ψ₁ f + (-1 : k) • ψ₂ f = 0
      rw [hf, one_smul, neg_one_smul, neg_one_smul]
      abel)
  rw [Fin.sum_univ_three] at h0
  change (1 : k) • mk k M o base X ψ + (-1 : k) • mk k M o base X ψ₁ +
    (-1 : k) • mk k M o base X ψ₂ = 0 at h0
  rw [one_smul, neg_one_smul, neg_one_smul] at h0
  rw [← sub_eq_zero]
  refine Eq.trans ?_ h0
  abel

/-- Homogeneity of the class of a coloured graph in the colour of one vertex. -/
theorem mk_smul {X : E → C} {ψ ψ₁ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f} (f : F) (c : k)
    (h : ∀ f', f' ≠ f → ψ₁ f' = ψ f') (hf : ψ f = c • ψ₁ f) :
    mk k M o base X ψ = c • mk k M o base X ψ₁ := by
  have hv : ∀ (i : Fin 2) f', f' ≠ f → (![ψ, ψ₁] i) f' = ψ f' := fun i f' hf' => by
    fin_cases i
    exacts [rfl, h f' hf']
  have h0 := sum_smul_mk_eq_zero f ![(1 : k), -c] ![ψ, ψ₁]
    (fun i j f' hf' => (hv i f' hf').trans (hv j f' hf').symm) (by
      rw [Fin.sum_univ_two]
      change (1 : k) • ψ f + (-c) • ψ₁ f = 0
      rw [hf, one_smul, neg_smul, add_neg_cancel])
  rw [Fin.sum_univ_two] at h0
  change (1 : k) • mk k M o base X ψ + (-c) • mk k M o base X ψ₁ = 0 at h0
  rw [one_smul, neg_smul] at h0
  rw [← sub_eq_zero, sub_eq_add_neg]
  exact h0

/-- The slide relation: a family of morphisms `g e : X e ⟶ Y e` on the strands may be absorbed
in the vertices at either end of the strands. -/
theorem mk_slide {X Y : E → C} (g : ∀ e, X e ⟶ Y e)
    (ψ : ∀ f : F, 𝟙_ C ⟶
      listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d))) (walk M (base f))) :
    mk k M o base X (fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) =
      mk k M o base Y (fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _) := by
  have : Finsupp.single
        (⟨X, fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _⟩ :
          Graph C M o base) (1 : k) -
      Finsupp.single
        (⟨Y, fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _⟩ :
          Graph C M o base) 1 ∈ relations k C M o base :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨X, Y, g, ψ, rfl⟩)
  have h2 : (relations k C M o base).mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero _).2 this
  rw [map_sub, sub_eq_zero] at h2
  exact h2

/-- The class of a coloured graph with a zero vertex colour is zero. -/
theorem mk_eq_zero {X : E → C} {ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f} (f : F)
    (hf : ψ f = 0) : mk k M o base X ψ = 0 := by
  have := mk_smul (k := k) (ψ := ψ) (ψ₁ := ψ) f 0 (fun _ _ => rfl) (by rw [hf, zero_smul])
  rw [zero_smul] at this
  exact this

/-- The classes of coloured graphs span the string-net space. -/
theorem span_range_mk :
    Submodule.span k (Set.range fun G : Graph C M o base => mk k M o base G.1 G.2) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb =>
    have : (Submodule.Quotient.mk (a + b) : space k C M o base) =
        (relations k C M o base).mkQ a + (relations k C M o base).mkQ b :=
      map_add (relations k C M o base).mkQ a b
    rw [this]
    exact Submodule.add_mem _ ha hb
  | single G c =>
    have : (Finsupp.single G c : Graph C M o base →₀ k) = c • Finsupp.single G 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : (Submodule.Quotient.mk (c • Finsupp.single G 1) : space k C M o base) =
        c • (relations k C M o base).mkQ (Finsupp.single G 1) :=
      map_smul (relations k C M o base).mkQ c _
    rw [this, h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨G, rfl⟩)

/-- Two linear maps out of the string-net space that agree on the classes of coloured graphs
are equal. -/
theorem hom_ext {W : Type*} [AddCommGroup W] [Module k W] {φ φ' : space k C M o base →ₗ[k] W}
    (h : ∀ (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f),
      φ (mk k M o base X ψ) = φ' (mk k M o base X ψ)) : φ = φ' := by
  apply LinearMap.ext_on_range (span_range_mk (k := k) (M := M) (o := o) (base := base))
  rintro ⟨X, ψ⟩
  exact h X ψ

/-- The linear map out of the string-net space given by a function on coloured graphs that is
additive and homogeneous in the colour of each vertex and respects the slide relation. -/
noncomputable def lift {W : Type*} [AddCommGroup W] [Module k W]
    (φ : ∀ X : E → C, (∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) → W)
    (hadd : ∀ (X : E → C) (ψ ψ₁ ψ₂ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (f : F),
      (∀ f', f' ≠ f → ψ₁ f' = ψ f' ∧ ψ₂ f' = ψ f') → ψ f = ψ₁ f + ψ₂ f →
      φ X ψ = φ X ψ₁ + φ X ψ₂)
    (hsmul : ∀ (X : E → C) (ψ ψ₁ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (f : F) (c : k),
      (∀ f', f' ≠ f → ψ₁ f' = ψ f') → ψ f = c • ψ₁ f → φ X ψ = c • φ X ψ₁)
    (hslide : ∀ (X Y : E → C) (g : ∀ e, X e ⟶ Y e)
      (ψ : ∀ f : F, 𝟙_ C ⟶
        listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d))) (walk M (base f))),
      φ X (fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) =
        φ Y (fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _)) :
    space k C M o base →ₗ[k] W :=
  (relations k C M o base).liftQ (Finsupp.lift W k (Graph C M o base) fun G => φ G.1 G.2) (by
    rw [relations, cellRelations, edgeRelations, sup_le_iff, Submodule.span_le,
      Submodule.span_le]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨X, f, n, c, ψ, h, hf, rfl⟩
      classical
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sum, map_smul, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul]
      cases n with
      | zero => simp
      | succ n =>
        let L : (𝟙_ C ⟶ boundaryWord M o base X f) →ₗ[k] W :=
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
    · rintro _ ⟨X, Y, g, ψ, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul]
      exact sub_eq_zero.2 (hslide X Y g ψ))

/-- The value of a lifted map on the class of a coloured graph. -/
@[simp]
theorem lift_mk {W : Type*} [AddCommGroup W] [Module k W]
    (φ : ∀ X : E → C, (∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) → W) (hadd) (hsmul) (hslide)
    (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    lift (k := k) φ hadd hsmul hslide (mk k M o base X ψ) = φ X ψ := by
  have h : lift (k := k) φ hadd hsmul hslide (mk k M o base X ψ) =
      Finsupp.lift W k (Graph C M o base) (fun G => φ G.1 G.2) (Finsupp.single ⟨X, ψ⟩ 1) := rfl
  rw [h]
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]

end Graph

end StringNet
