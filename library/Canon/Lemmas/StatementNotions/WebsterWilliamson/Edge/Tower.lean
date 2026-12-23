import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Classes
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.RingTheory.Flat.Basic

/-!
# The tower of an exact complex

Let `C` be a bounded complex in an abelian category that is exact in positive degrees. The cycles of
two successive degrees are the ends of a short exact sequence, whose middle is a term of `C`. The
groups of maps into the shifts of an object `E` of the derived category, with coefficients in a
field `K` that is flat over the ground ring, therefore form a tower of long exact sequences. An
endomorphism of `C` acts on it, and it is natural in `C` and in `E`.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.Maps`: the maps in the derived category, with coefficients
  in `K`.
* `StatementNotions.WebsterWilliamson.Edge.layeredTower`: the tower of an exact complex.
* `StatementNotions.WebsterWilliamson.Edge.layeredTowerHom`: its naturality.
-/

universe w v u

open CategoryTheory DerivedCategory Limits Pretriangulated TensorProduct

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {A : Type u} [Category.{v} A] [Abelian A]

section Sequences

variable {C D : CochainComplex A ℤ}

/-- The cycles of two successive degrees of a complex, with the term between them. -/
def cyclesSequence (C : CochainComplex A ℤ) (i j : ℤ) : ShortComplex A :=
  .mk (C.iCycles i) (C.toCycles i j) (by simp [← cancel_mono (C.iCycles j)])

/-- A map of complexes on the cycles of two successive degrees. -/
def cyclesSequenceMap (f : C ⟶ D) (i j : ℤ) : cyclesSequence C i j ⟶ cyclesSequence D i j where
  τ₁ := HomologicalComplex.cyclesMap f i
  τ₂ := f.f i
  τ₃ := HomologicalComplex.cyclesMap f j
  comm₁₂ := HomologicalComplex.cyclesMap_i f i
  comm₂₃ := by simp [cyclesSequence, ← cancel_mono (D.iCycles j)]

theorem cyclesSequence_shortExact {i j : ℤ} (h : i + 1 = j) (hC : C.ExactAt j) :
    (cyclesSequence C i j).ShortExact where
  exact := by
    have : Mono (cyclesSequence C i j).f := inferInstanceAs (Mono (C.iCycles i))
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun k hk =>
      ⟨C.liftCycles k j (by simp [h]) ?_, C.liftCycles_i _ _ _ _⟩)
    exact (congrArg (k ≫ ·) (C.toCycles_i i j).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ C.iCycles j) hk).trans zero_comp))
  mono_f := inferInstanceAs (Mono (C.iCycles i))
  epi_g := Preadditive.epi_of_isZero_cokernel' _ (C.homologyIsCokernel i j (by simp [← h]))
    hC.isZero_homology

end Sequences

variable [HasDerivedCategory.{w} A] (R : Type) [CommRing R] [Linear R A] (K : Type)

/-- The maps of degree `a` in the derived category, with coefficients in `K`. -/
abbrev Maps [CommRing K] [Algebra R K] (X : A) (E : DerivedCategory A) (a : ℤ) : Type _ :=
  K ⊗[R] ShiftedHom ((singleFunctor A 0).obj X) E a

variable {R K}

namespace Maps

variable [CommRing K] [Algebra R K]

/-- Composition with a map on either side. -/
def map {X X' : A} {E E' : DerivedCategory A} (f : X' ⟶ X) (g : E ⟶ E') (a : ℤ) :
    Maps R K X E a →ₗ[K] Maps R K X' E' a :=
  LinearMap.baseChange K
    { toFun x := (singleFunctor A 0).map f ≫ x ≫ g⟦a⟧'
      map_add' := by simp
      map_smul' := by simp }

theorem map_map {X X' X'' : A} {E E' E'' : DerivedCategory A} (f : X' ⟶ X) (g : E ⟶ E')
    (f' : X'' ⟶ X') (g' : E' ⟶ E'') (a : ℤ) (x : Maps R K X E a) :
    map f' g' a (map f g a x) = map (f' ≫ f) (g ≫ g') a x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul c x => simp [map]

theorem map_comm {X X₁ X₂ X' : A} {E E₁ E₂ E' : DerivedCategory A} {f₁ : X₁ ⟶ X} {f₁' : X' ⟶ X₁}
    {f₂ : X₂ ⟶ X} {f₂' : X' ⟶ X₂} (hf : f₁' ≫ f₁ = f₂' ≫ f₂) {g₁ : E ⟶ E₁} {g₁' : E₁ ⟶ E'}
    {g₂ : E ⟶ E₂} {g₂' : E₂ ⟶ E'} (hg : g₁ ≫ g₁' = g₂ ≫ g₂') {a : ℤ} (x : Maps R K X E a) :
    map f₁' g₁' a (map f₁ g₁ a x) = map f₂' g₂' a (map f₂ g₂ a x) := by
  rw [map_map, map_map, hf, hg]

variable {S S' : ShortComplex A} (hS : S.ShortExact) (hS' : S'.ShortExact) (E : DerivedCategory A)
  {a a' : ℤ} (h : a + 1 = a')

/-- The boundary map of a short exact sequence. -/
def bound : Maps R K S.X₁ E a →ₗ[K] Maps R K S.X₃ E a' :=
  LinearMap.baseChange K
    { toFun x := ShiftedHom.comp hS.singleδ x h
      map_add' := by simp
      map_smul' := by simp }

/-- The boundary maps are natural. -/
theorem bound_map (φ : S ⟶ S') {E E' : DerivedCategory A} (g : E ⟶ E') (x : Maps R K S'.X₁ E a) :
    bound hS E' h (map φ.τ₁ g a x) = map φ.τ₃ g a' (bound hS' E h x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    have h₁ : hS.singleδ ≫ ((singleFunctor A 0).map φ.τ₁)⟦(1 : ℤ)⟧' = _ ≫ hS'.singleδ :=
      (ShortComplex.ShortExact.singleTriangle.map hS hS' φ).comm₃
    have h₂ := (shiftFunctorAdd' (DerivedCategory A) a 1 a' h).inv.naturality g
    dsimp at h₂
    simp [map, bound, ShiftedHom.comp, h₂, reassoc_of% h₁]

variable [Module.Flat R K]

include hS in
theorem exact_map_map (a : ℤ) :
    Function.Exact (map (R := R) (K := K) S.g (𝟙 E) a) (map S.f (𝟙 E) a) := by
  refine Module.Flat.lTensor_exact K fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y : (singleFunctor A 0).obj S.X₃ ⟶ _, x = (singleFunctor A 0).map S.g ≫ y :=
      Triangle.yoneda_exact₂ _ hS.singleTriangle_distinguished x (by simpa using! hx)
    exact ⟨y, by simp [hy]⟩
  · rintro ⟨y, rfl⟩
    simp [← Functor.map_comp_assoc]

theorem exact_map_bound :
    Function.Exact (map (R := R) (K := K) S.f (𝟙 E) a) (bound hS E h) := by
  refine Module.Flat.lTensor_exact K fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y : ((singleFunctor A 0).obj S.X₂)⟦(1 : ℤ)⟧ ⟶ _,
        x⟦(1 : ℤ)⟧' = (-(shiftFunctor _ (1 : ℤ)).map ((singleFunctor A 0).map S.f)) ≫ y :=
      Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hS.singleTriangle_distinguished) _
        (by simpa [ShiftedHom.comp, ← Category.assoc] using! hx)
    obtain ⟨y, rfl⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective y
    exact ⟨-y, (shiftFunctor _ (1 : ℤ)).map_injective (by simp [hy])⟩
  · rintro ⟨y, rfl⟩
    have hδ : hS.singleδ ≫ ((singleFunctor A 0).map S.f)⟦(1 : ℤ)⟧' = 0 :=
      comp_distTriang_mor_zero₃₁ _ hS.singleTriangle_distinguished
    simp [ShiftedHom.comp, reassoc_of% hδ]

theorem exact_bound_map :
    Function.Exact (bound (R := R) (K := K) hS E h) (map S.g (𝟙 E) a') := by
  refine Module.Flat.lTensor_exact K fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y : ((singleFunctor A 0).obj S.X₁)⟦(1 : ℤ)⟧ ⟶ _, x = hS.singleδ ≫ y :=
      Triangle.yoneda_exact₃ _ hS.singleTriangle_distinguished x (by simpa using! hx)
    obtain ⟨z, hz⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective
      (y ≫ (shiftFunctorAdd' (DerivedCategory A) a 1 a' h).hom.app E)
    exact ⟨z, by simp [ShiftedHom.comp, hz, hy]⟩
  · rintro ⟨y, rfl⟩
    have hδ : (singleFunctor A 0).map S.g ≫ hS.singleδ = 0 :=
      comp_distTriang_mor_zero₂₃ _ hS.singleTriangle_distinguished
    simp [ShiftedHom.comp, reassoc_of% hδ]

end Maps

variable [Field K] [Algebra R K] [Module.Flat R K] {C D : CochainComplex A ℤ}
  {E E' : DerivedCategory A} (hC : ∀ p : ℤ, 0 < p → C.ExactAt p) (hD : ∀ p : ℤ, 0 < p → D.ExactAt p)
  {m m' : ℕ} (hm : ∀ j : ℕ, m ≤ j → IsZero (C.X j)) (hm' : ∀ j : ℕ, m' ≤ j → IsZero (D.X j))
  {t : C ⟶ C} {t' : D ⟶ D} {μ : ℤ → K} (hμ : Function.Injective μ)
  (ht : ∀ (j : ℕ) (a : ℤ) (x : Maps R K (C.X j) E a), Maps.map (t.f j) (𝟙 E) a x = μ a • x)
  (ht' : ∀ (j : ℕ) (a : ℤ) (x : Maps R K (D.X j) E' a), Maps.map (t'.f j) (𝟙 E') a x = μ a • x)

/-- The tower of a bounded complex that is exact in positive degrees, with the operator of an
endomorphism that acts on the groups of the terms of the complex by a scalar in each degree. -/
def layeredTower : LayeredTower.{0, w} K :=
  have hS (j : ℕ) : (cyclesSequence C j (j + 1 : ℕ)).ShortExact :=
    cyclesSequence_shortExact (by simp) (hC _ (by positivity))
  { N j a := .of K (Maps R K (C.cycles j) E a)
    P j a := .of K (Maps R K (C.X j) E a)
    incl j a := Maps.map (C.toCycles j (j + 1 : ℕ)) (𝟙 E) a
    proj j a := Maps.map (C.iCycles j) (𝟙 E) a
    bound j a a' h := Maps.bound (hS j) E h
    exact_incl_proj j a := Maps.exact_map_map (hS j) E a
    exact_proj_bound j a a' h := Maps.exact_map_bound (hS j) E h
    exact_bound_incl j a a' h := Maps.exact_bound_map (hS j) E h
    exists_eq_zero := by
      refine ⟨m, fun j a x hj => ?_⟩
      have h := (singleFunctor A 0).map_isZero (IsZero.of_mono (C.iCycles j) (hm j hj))
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | add x y hx hy => rw [hx, hy, add_zero]
      | tmul c x => rw [h.eq_of_src x 0, TensorProduct.tmul_zero]
    op j a := Maps.map (HomologicalComplex.cyclesMap t j) (𝟙 E) a
    μ := μ
    μ_injective := hμ
    incl_op j a x :=
      (Maps.map_comm (cyclesSequenceMap t j (j + 1 : ℕ)).comm₂₃.symm rfl x).trans (ht j a _)
    op_proj j a x := (Maps.map_comm (HomologicalComplex.cyclesMap_i t _) rfl x).trans
      ((congrArg _ (ht j a x)).trans (map_smul _ _ _))
    bound_op j a a' h := Maps.bound_map (hS j) (hS j) h (cyclesSequenceMap t _ _) (𝟙 E) }

/-- A map of complexes that commutes with the endomorphisms and a map of objects of the derived
category give a morphism of towers. -/
def layeredTowerHom {f : D ⟶ C} (hf : t' ≫ f = f ≫ t) (g : E ⟶ E') :
    (layeredTower hC hm hμ ht).Hom (layeredTower hD hm' hμ ht') :=
  have hg : 𝟙 E ≫ g = g ≫ 𝟙 E' := (Category.id_comp g).trans (Category.comp_id g).symm
  { N j a := Maps.map (HomologicalComplex.cyclesMap f j) g a
    P j a := Maps.map (f.f j) g a
    proj _ _ := Maps.map_comm (HomologicalComplex.cyclesMap_i f _) hg
    bound j _ _ h x := (Maps.bound_map _ _ h (cyclesSequenceMap f j (j + 1 : ℕ)) g x).symm
    op _ _ := Maps.map_comm ((HomologicalComplex.cyclesMap_comp _ _ _).symm.trans
      ((congrArg (HomologicalComplex.cyclesMap · _) hf.symm).trans
        (HomologicalComplex.cyclesMap_comp _ _ _))) hg }

end StatementNotions.WebsterWilliamson.Edge
