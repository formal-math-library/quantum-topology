import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OpenTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerBasis

/-!
# Objects for the bounds for the poles from D-modules

Let a functor on the D-modules on a curve have values in a monoidal category with a monoidal functor
like the fibre at a point.  It carries the differential operators with poles to objects for the
bounds for the poles.  Functions and vector fields on the complement of the point act on them.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsPowerBasis.poleVectors`: the objects.

## Main results

* `SatakeTheory.CoarseFunctor.IsPowerBasis.exists_mul`: products, from products of functions.
* `SatakeTheory.CoarseFunctor.IsPowerBasis.hasOperator_function`: functions.
* `SatakeTheory.CoarseFunctor.IsPowerBasis.hasOperator_field`: vector fields.
-/

universe w u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open DerivedGeometry LaurentSeries

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Vectors that make an object a coproduct separate maps, if tensor products keep coproducts. -/
theorem isSpanning_of_bijective {D ι : Type*} [Category* D] [MonoidalCategory D] {A : D}
    (hD : ∀ M : D, PreservesColimitsOfShape (Discrete ι) (tensorRight M)) {c : ι → (𝟙_ D ⟶ A)}
    (hc : ∀ Q, Function.Bijective fun (g : A ⟶ Q) i => c i ≫ g) : IsSpanning c := by
  intro Y Q g g' h
  have := hD Y
  obtain ⟨hs⟩ := nonempty_isColimit_of_bijective hc
  refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (tensorRight Y) _ c hs) _ _
    fun i => ?_
  exact (cancel_epi (λ_ Y).inv).1 (h i)

section Unit

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
  [Preadditive D] [Linear k D] [MonoidalCategory D]
  (hu : ∀ f : 𝟙_ D ⟶ 𝟙_ D, ∃ c : k, f = c • 𝟙 (𝟙_ D))

include hu

/-- If the unit has only scalars as endomorphisms, nonzero maps to a copy of it are invertible. -/
theorem isIso_of_ne_zero {B : D} (e : 𝟙_ D ≅ B) {o : 𝟙_ D ⟶ B} (ho : o ≠ 0) : IsIso o := by
  obtain ⟨c, hc⟩ := hu (o ≫ e.inv)
  have h : o = c • e.hom := by
    rw [← Category.comp_id o, ← e.inv_hom_id, ← Category.assoc, hc, Linear.smul_comp,
      Category.id_comp]
  have hc0 : c ≠ 0 := fun h0 => ho (by rw [h, h0, zero_smul])
  refine ⟨c⁻¹ • e.inv, ?_, ?_⟩
  · rw [h, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul,
      e.hom_inv_id]
  · rw [h, Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul,
      e.inv_hom_id]

/-- Two products on an object with the same fibre as the unit agree up to a scalar. -/
theorem exists_comp_map_eq_smul_vectorMul {G : C ⥤ D} [G.Monoidal] {a b : C} {ι : a ⟶ b}
    [IsIso (G.map ι)] {ω₀ : a ≅ a ⊗ a} {ω : b ⟶ b ⊗ b} (h : ι ≫ ω = ω₀.hom ≫ (ι ⊗ₘ ι))
    {o : 𝟙_ D ⟶ G.obj b} [IsIso o] (ho : o ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ o ≫ G.map ω = c • vectorMul G o o := by
  have : IsIso (G.map (ι ⊗ₘ ι)) := by
    rw [Functor.Monoidal.map_tensor]
    infer_instance
  have : IsIso (G.map ι ≫ G.map ω) := by
    rw [← G.map_comp, h, G.map_comp]
    infer_instance
  have := IsIso.of_isIso_comp_left (G.map ι) (G.map ω)
  have : IsIso (vectorMul G o o) := by
    rw [vectorMul]
    infer_instance
  obtain ⟨c, hc⟩ := hu (o ≫ G.map ω ≫ inv (vectorMul G o o))
  have e : o ≫ G.map ω = c • vectorMul G o o := by
    rw [← cancel_mono (inv (vectorMul G o o)), Category.assoc, hc, Linear.smul_comp,
      IsIso.hom_inv_id]
  refine ⟨c, fun h0 => ho ?_, e⟩
  rw [h0, zero_smul] at e
  exact (cancel_mono (G.map ω)).1 (e.trans zero_comp.symm)

end Unit

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
  {s : Γ(X.left, W₁)} (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s) {C D : Type*} [Category* C]
  [MonoidalCategory C] [Category* D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {Ψ : DModule X ⥤ C} {G : C ⥤ D} {σ : Γ(X.left, W₁) →+* PowerSeries k}
  {δ : ℕ → (𝟙_ D ⟶ (Ψ ⋙ G).obj (extendOperators h₁))} (hδ : IsPowerBasis h₁ (Ψ ⋙ G) σ s δ)
  (hσ : σ s = PowerSeries.X)
  [∀ n : ℤ, IsIso ((Ψ ⋙ G).map (gluedSnd h₀ h₁ (polePower hs n)))]

include hδ hσ in
/-- **Products of operators with poles** from products of functions. -/
theorem IsPowerBasis.exists_mul [Preadditive C] [Linear k C] [MonoidalPreadditive D] [G.Linear k]
    [G.Monoidal]
    (hD : ∀ M : D, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (tensorRight M))
    (hD' : ∀ M : D, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (tensorLeft M))
    (h1 : factorsFiniteSums.{w} D (𝟙_ D)) (hu : ∀ f : 𝟙_ D ⟶ 𝟙_ D, ∃ c : k, f = c • 𝟙 (𝟙_ D))
    {a : C} (ε : 𝟙_ D ≅ G.obj a)
    {ι : a ⟶ Ψ.obj ((extendAffine h₁).obj (DModule.structureSheaf X))} [IsIso (G.map ι)]
    {ω₀ : a ≅ a ⊗ a} {ω : Ψ.obj ((extendAffine h₁).obj (DModule.structureSheaf X)) ⟶ _}
    (hω : ι ≫ ω = ω₀.hom ≫ (ι ⊗ₘ ι)) {n m e : ℤ} (h : n + m = e)
    {ν : Ψ.obj (glued h₀ h₁ (polePower hs (-e))) ⟶
      Ψ.obj (glued h₀ h₁ (polePower hs (-n))) ⊗ Ψ.obj (glued h₀ h₁ (polePower hs (-m)))}
    (hν : ∀ a b : ℕ, ν ≫ (Ψ.map (gluedSnd h₀ h₁ _ ≫ timesFunction h₁ (s ^ a)) ⊗ₘ
      Ψ.map (gluedSnd h₀ h₁ _ ≫ timesFunction h₁ (s ^ b))) =
        Ψ.map (gluedSnd h₀ h₁ _ ≫ timesFunction h₁ (s ^ a * s ^ b)) ≫ ω) :
    ∃ ν' : Ψ.obj (glued h₀ h₁ (polePower hs (-e))) ⟶
      Ψ.obj (glued h₀ h₁ (polePower hs (-n))) ⊗ Ψ.obj (glued h₀ h₁ (polePower hs (-m))),
      ∀ l, poleCoef h₀ h₁ hs δ e l ≫ G.map ν' = ∑ i ∈ Finset.Icc (-n) (l + m),
        vectorMul G (poleCoef h₀ h₁ hs δ n i) (poleCoef h₀ h₁ hs δ m (l - i)) := by
  obtain ⟨o, ho⟩ : ∃ o, δ 0 ≫ (Ψ ⋙ G).map (timesFunction h₁ 1) = o := ⟨_, rfl⟩
  have ho' : o ≠ 0 := fun h => (hδ.comp_one 0).1 (ho.trans h) rfl
  have : IsIso o := isIso_of_ne_zero hu (ε ≪≫ asIso (G.map ι)) ho'
  obtain ⟨c, hc, hω'⟩ := exists_comp_map_eq_smul_vectorMul hu hω ho'
  refine ⟨c⁻¹ • ν, fun l => ?_⟩
  let f (a : ℕ) := Ψ.map (gluedSnd h₀ h₁ (polePower hs (-n)) ≫ timesFunction h₁ (s ^ a))
  let g (a : ℕ) := Ψ.map (gluedSnd h₀ h₁ (polePower hs (-m)) ≫ timesFunction h₁ (s ^ a))
  let x := poleCoef h₀ h₁ hs δ n
  let y := poleCoef h₀ h₁ hs δ m
  have hx (l : ℤ) (i : ℕ) : x l ≫ G.map (f i) = if l + n = i then o else 0 :=
    (hδ.poleCoef_comp_pow h₀ h₁ hs hσ n l i).trans (by rw [ho])
  have hy (l : ℤ) (i : ℕ) : y l ≫ G.map (g i) = if l + m = i then o else 0 :=
    (hδ.poleCoef_comp_pow h₀ h₁ hs hσ m l i).trans (by rw [ho])
  refine sub_eq_zero.1 ((cancel_mono (Functor.OplaxMonoidal.δ G _ _)).1
    ((eq_zero_of_tensor_coordinates hD hD' h1 (hδ.bijective_poleCoef h₀ h₁ hs n)
      (hδ.bijective_poleCoef h₀ h₁ hs m) (o := o) (α := fun i => G.map (f i.down))
      (β := fun i => G.map (g i.down)) (fun i j hij => ?_) (fun i => ?_) (fun i j hij => ?_)
      (fun i => ?_) fun i j => ?_).trans zero_comp.symm))
  · exact (hx _ _).trans (if_neg fun h => hij (ULift.ext _ _ (by omega)))
  · exact (hx _ _).trans (if_pos (sub_add_cancel _ _))
  · exact (hy _ _).trans (if_neg fun h => hij (ULift.ext _ _ (by omega)))
  · exact (hy _ _).trans (if_pos (sub_add_cancel _ _))
  · obtain ⟨a⟩ := i
    obtain ⟨b⟩ := j
    rw [Category.assoc, Functor.OplaxMonoidal.δ_natural, ← Category.assoc, Preadditive.sub_comp,
      Preadditive.sum_comp]
    refine (congrArg (· ≫ _) (sub_eq_zero.2 ?_)).trans zero_comp
    have hν' : G.map (c⁻¹ • ν) ≫ G.map (f a ⊗ₘ g b) = c⁻¹ • (Ψ ⋙ G).map
        (gluedSnd h₀ h₁ (polePower hs (-e)) ≫ timesFunction h₁ (s ^ (a + b))) ≫ G.map ω := by
      rw [← G.map_comp, Linear.smul_comp, hν, pow_add, G.map_smul, G.map_comp]
      rfl
    have h₃ : poleCoef h₀ h₁ hs δ e l ≫ (c⁻¹ • (Ψ ⋙ G).map
        (gluedSnd h₀ h₁ (polePower hs (-e)) ≫ timesFunction h₁ (s ^ (a + b))) ≫ G.map ω) =
          if l + e = (a + b : ℕ) then vectorMul G o o else 0 := by
      rw [Linear.comp_smul, ← Category.assoc, hδ.poleCoef_comp_pow h₀ h₁ hs hσ, ho]
      split_ifs
      · rw [hω', smul_smul, inv_mul_cancel₀ hc, one_smul]
      · rw [zero_comp, smul_zero]
    have h₄ (i : ℤ) : vectorMul G (x i) (y (l - i)) ≫ G.map (f a ⊗ₘ g b) =
        if i = a - n then if l + e = (a + b : ℕ) then vectorMul G o o else 0 else 0 := by
      rw [vectorMul_map, hx, hy]
      by_cases hi : i = a - n
      · rw [if_pos hi, if_pos (by omega)]
        by_cases hl : l + e = (a + b : ℕ)
        · rw [if_pos hl, if_pos (by omega)]
        · rw [if_neg hl, if_neg (by omega)]
          simp [vectorMul]
      · rw [if_neg hi, if_neg (by omega)]
        simp [vectorMul]
    rw [Category.assoc, hν', h₃]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => (h₄ i).symm)
    rw [Finset.sum_ite_eq']
    split_ifs with hl h'
    · rfl
    · exact absurd (Finset.mem_Icc.2 (by omega)) h'
    · rfl
    · rfl

section Vectors

variable [G.LaxMonoidal]
  (hm : ∀ {n m e : ℤ} (_ : n + m = e), ∃ ν : Ψ.obj (glued h₀ h₁ (polePower hs (-e))) ⟶
    Ψ.obj (glued h₀ h₁ (polePower hs (-n))) ⊗ Ψ.obj (glued h₀ h₁ (polePower hs (-m))),
    ∀ l, poleCoef h₀ h₁ hs δ e l ≫ G.map ν = ∑ i ∈ Finset.Icc (-n) (l + m),
      vectorMul G (poleCoef h₀ h₁ hs δ n i) (poleCoef h₀ h₁ hs δ m (l - i)))

/-- **Objects for the bounds for the poles** from D-modules. -/
def IsPowerBasis.poleVectors : PoleVectors G where
  obj n := Ψ.obj (glued h₀ h₁ (polePower hs (-n)))
  coef := poleCoef h₀ h₁ hs δ
  coef_eq_zero := poleCoef_eq_zero h₀ h₁ hs δ
  incl h := Ψ.map ((poleModules hs h₀ h₁).map (homOfLE (neg_le_neg h)))
  incl_self n := by rw [← Ψ.map_id]; exact congrArg Ψ.map ((poleModules hs h₀ h₁).map_id _)
  incl_comp h h' := (Ψ.map_comp _ _).symm.trans
    (congrArg Ψ.map ((poleModules hs h₀ h₁).map_comp _ _).symm)
  coef_incl h := hδ.poleCoef_comp_map h₀ h₁ hs hσ (neg_le_neg h)
  exists_mul := hm

variable [AlgebraicGeometry.IsIntegral X.left] [Nonempty W₀] [Nonempty W₁]
  [Nonempty (W₀ ⊓ W₁ : X.left.Opens)] {E : X.left.functionField →+* k⸨X⸩}
  (hE : ∀ f, E (X.left.germToFunctionField W₁ f) = σ f)
  (hs' : X.left.basicOpen s = W₀ ⊓ W₁)

include hE hs'

/-- **Functions on the complement of the point** act on the objects. -/
theorem IsPowerBasis.hasOperator_function (f : Γ(X.left, W₀)) : ∃ e : ℕ,
    (∀ i < (-e : ℤ), (E (X.left.germToFunctionField W₀ f)).coeff i = 0) ∧
    (hδ.poleVectors h₀ h₁ hs hσ hm).HasOperator
      (fun i j => (E (X.left.germToFunctionField W₀ f)).coeff (i - j)) e := by
  obtain ⟨e, g, hg⟩ := exists_mul_restrictSections_pow_eq h₁ hs' inf_le_right
    (restrictSections X inf_le_left f)
  have h (i : ℤ) : (E (X.left.germToFunctionField W₀ f)).coeff i =
      (σ g : k⸨X⸩).coeff (i + e) := by
    rw [← hE, ← germToFunctionField_restrictSections (inf_le_right : W₀ ⊓ W₁ ≤ W₁), ← hg, map_mul,
      map_mul, germToFunctionField_restrictSections, germToFunctionField_restrictSections, hE,
      map_pow, hσ]
    refine Eq.trans ?_ (congrArg (fun x : k⸨X⸩ => (_ * x).coeff (i + e))
      (HahnSeries.ofPowerSeries_X_pow e)).symm
    rw [HahnSeries.coeff_mul_single_add, mul_one]
  refine ⟨e, fun i hi => ?_, fun {n l} hl => ?_⟩
  · rw [h, PowerSeries.coeff_coe, if_pos (by omega)]
  · have e₁ := functionOperator_mul_polePower hs (a := -l) (b := -n) (by omega) hg
    refine ⟨Ψ.map (gluedMap h₀ h₁ e₁), hδ.poleCoef_comp_gluedMap h₀ h₁ hs hl e₁ fun j b => ?_⟩
    rw [coeff_functionOperator hσ]
    beta_reduce
    split_ifs with hb
    · rw [h, PowerSeries.coeff_coe, if_neg (by omega)]
      exact congrArg (fun i => (σ g).coeff i) (by omega)
    · rfl

attribute [local instance] sectionsAlgebra
attribute [local instance 2000] HahnSeries.instAlgebra

/-- **Vector fields on the complement of the point** act on the objects. -/
theorem IsPowerBasis.hasOperator_field {θ : k⸨X⸩} {θ₀ : Derivation k Γ(X.left, W₀) Γ(X.left, W₀)}
    (hθ : ∀ a, θ * derivative k (E (X.left.germToFunctionField W₀ a)) =
      E (X.left.germToFunctionField W₀ (θ₀ a))) :
    ∃ e : ℕ, (∀ i < (1 - e : ℤ), θ.coeff i = 0) ∧ (hδ.poleVectors h₀ h₁ hs hσ hm).HasOperator
      (fun i j => j * θ.coeff (i - j + 1)) e := by
  obtain ⟨P, e, g, hg, hP⟩ := exists_fieldOperator h₀ h₁ hs' θ₀ E (seriesField θ) hθ
  have h (i : ℤ) : θ.coeff i = (σ g : k⸨X⸩).coeff (i + e - 1) := by
    have hX : E (X.left.germToFunctionField W₁ s) = HahnSeries.single 1 1 :=
      (hE s).trans ((congrArg _ hσ).trans HahnSeries.ofPowerSeries_X)
    have h' := congrArg (fun x : k⸨X⸩ => x.coeff (i + e)) hg
    rw [hE g, hX, seriesField_apply, derivative_apply, hasseDeriv_single] at h'
    simpa [HahnSeries.coeff_mul_single, HahnSeries.coeff_single_mul] using h'.symm
  refine ⟨e, fun i hi => ?_, fun {n l} hl => ?_⟩
  · rw [h, PowerSeries.coeff_coe, if_pos (by omega)]
  · obtain ⟨Q, e₁, hQ⟩ := hP n
    subst hl
    refine ⟨Ψ.map (gluedMap h₀ h₁ e₁), hδ.poleCoef_comp_gluedMap h₀ h₁ hs rfl e₁ fun j b => ?_⟩
    rw [hQ, map_zsmul, map_mul, map_pow, hσ, map_zsmul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hb
    · rw [h, PowerSeries.coeff_coe, if_neg (by omega), zsmul_eq_mul]
      refine congrArg₂ (· * ·) ?_ (congrArg (fun i => (σ g).coeff i) (by omega))
      push_cast
      rfl
    · exact smul_zero _

end Vectors

end SatakeTheory.CoarseFunctor

end
