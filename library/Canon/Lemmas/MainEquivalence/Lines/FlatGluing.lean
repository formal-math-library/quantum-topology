import Canon.Lemmas.SatakeTheory.Package.RingTheory.Flat.FiniteFamilyDescent
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Modules given on a flat cover

Modules over algebras over `A`, given covariantly on a category whose weak coproducts are base
changes, glue along a finite flat cover: the compatible families of elements on the cover form a
module over `A` whose base change to each member of the cover is the given module, and they have
values everywhere.

## Main definition

* `LanglandsStatement.gluedModule`: the module of compatible families.

## Main results

* `LanglandsStatement.IsCartesianFamily.bijective_liftBaseChange`: its base changes.
* `LanglandsStatement.IsCartesianFamily.exists_extension`: its values.
-/

universe u v w

open CategoryTheory TensorProduct

noncomputable section

namespace LanglandsStatement

section Cover

variable {A : Type u} [CommRing A] {ι : Type*} [Finite ι] {B : ι → Type u}
  [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Module.Flat A (B i)]
  (hB : ∀ p : PrimeSpectrum A, ∃ i q, PrimeSpectrum.comap (algebraMap A (B i)) q = p)
  {N N' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']

include hB

/-- A linear map is bijective if it is so over each algebra of a finite flat cover. -/
theorem bijective_of_forall_lTensor {r : N →ₗ[A] N'}
    (h : ∀ i, Function.Bijective (r.lTensor (B i))) : Function.Bijective r := by
  classical
  cases nonempty_fintype ι
  have := SatakePackage.Algebra.TensorProduct.faithfullyFlat_pi hB
  refine (Module.FaithfullyFlat.lTensor_bijective_iff_bijective A (∀ i, B i) r).1 ?_
  have key : ∀ t i, TensorProduct.piLeft A N' B (r.lTensor (∀ i, B i) t) i =
      r.lTensor (B i) (TensorProduct.piLeft A N B t i) := fun t i => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | tmul b x => simp
  refine (Function.Bijective.of_comp_iff' (TensorProduct.piLeft A N' B).bijective _).1 ?_
  rw [show (TensorProduct.piLeft A N' B) ∘ (r.lTensor (∀ i, B i)) =
    (fun (t : ∀ i, B i ⊗[A] N) i => r.lTensor (B i) (t i)) ∘ TensorProduct.piLeft A N B from
      funext fun t => funext (key t)]
  exact (Function.Bijective.piMap h).comp (LinearEquiv.bijective _)

/-- An element of a module is zero if it is so over each algebra of a finite flat cover. -/
theorem eq_zero_of_forall_tmul {x : N} (h : ∀ i, (1 : B i) ⊗ₜ[A] x = 0) : x = 0 := by
  classical
  cases nonempty_fintype ι
  have := SatakePackage.Algebra.TensorProduct.faithfullyFlat_pi hB
  refine Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := ∀ i, B i) N ?_
  refine (TensorProduct.piLeft A N B).injective (funext fun i => ?_)
  simpa using h i

end Cover

variable {A : Type u} [CommRing A] {J : Type w} [Category.{v} J] {S : J → Type u}
  [∀ b, CommRing (S b)] [∀ b, Algebra A (S b)] {M : J → Type u} [∀ b, AddCommGroup (M b)]
  [∀ b, Module A (M b)] [∀ b, Module (S b) (M b)] [∀ b, IsScalarTower A (S b) (M b)]

/-- Modules over algebras, given on a category in which any two objects have a weak coproduct whose
module is the base change.  Maps from a weak coproduct with given restrictions exist; they need not
be unique. -/
structure IsCartesianFamily (σ : ∀ {b c : J}, (b ⟶ c) → S b →+* S c)
    (μ : ∀ {b c : J}, (b ⟶ c) → M b →ₗ[A] M c) : Prop where
  ring_comp {b c d : J} (f : b ⟶ c) (g : c ⟶ d) (s : S b) : σ (f ≫ g) s = σ g (σ f s)
  map_smul {b c : J} (f : b ⟶ c) (s : S b) (x : M b) : μ f (s • x) = σ f s • μ f x
  map_id (b : J) (x : M b) : μ (𝟙 b) x = x
  map_comp {b c d : J} (f : b ⟶ c) (g : c ⟶ d) (x : M b) : μ (f ≫ g) x = μ g (μ f x)
  exists_coproduct (b c : J) : ∃ (d : J) (i : b ⟶ d) (j : c ⟶ d),
    (∀ {e : J} (f : b ⟶ e) (g : c ⟶ e), ∃ h : d ⟶ e, i ≫ h = f ∧ j ≫ h = g) ∧
      ∃ E : S b ⊗[A] M c ≃+ M d, ∀ s x, E (s ⊗ₜ x) = σ i s • μ j x

/-- The families of elements that agree wherever they can be compared. -/
def gluedModule (μ : ∀ {b c : J}, (b ⟶ c) → M b →ₗ[A] M c) {ι : Type*} (a : ι → J) :
    Submodule A (∀ i, M (a i)) where
  carrier := {x | ∀ (i j : ι) {c : J} (f : a i ⟶ c) (g : a j ⟶ c), μ f (x i) = μ g (x j)}
  add_mem' hx hy i j _ f g := by simp only [Pi.add_apply, map_add, hx i j f g, hy i j f g]
  zero_mem' i j _ f g := by simp only [Pi.zero_apply, map_zero]
  smul_mem' r x hx i j _ f g := by simp only [Pi.smul_apply, map_smul, hx i j f g]

/-- The elements of a compatible family at one index. -/
def gluedComponent (μ : ∀ {b c : J}, (b ⟶ c) → M b →ₗ[A] M c) {ι : Type*} (a : ι → J) (l : ι) :
    gluedModule μ a →ₗ[A] M (a l) :=
  LinearMap.proj l ∘ₗ (gluedModule μ a).subtype

namespace IsCartesianFamily

variable {σ : ∀ {b c : J}, (b ⟶ c) → S b →+* S c} {μ : ∀ {b c : J}, (b ⟶ c) → M b →ₗ[A] M c}
  (h : IsCartesianFamily σ μ) {ι : Type*} [Finite ι] (a : ι → J)

include h

/-- The module of compatible families has the given modules as base changes. -/
theorem bijective_liftBaseChange (l : ι) [Module.Flat A (S (a l))] :
    Function.Bijective ((gluedComponent μ a l).liftBaseChange (S (a l))) := by
  classical
  cases nonempty_fintype ι
  let B := S (a l)
  let N := gluedModule μ a
  let c := (gluedComponent μ a l).liftBaseChange B
  choose d i₁ i₂ hd E hE using fun i => h.exists_coproduct (a l) (a i)
  choose e p q he _ _ using fun r : ι × ι => h.exists_coproduct (a r.1) (a r.2)
  let f : (∀ i, M (a i)) →ₗ[A] ∀ r : ι × ι, M (e r) :=
    LinearMap.pi fun r => μ (p r) ∘ₗ LinearMap.proj r.1
  let g : (∀ i, M (a i)) →ₗ[A] ∀ r : ι × ι, M (e r) :=
    LinearMap.pi fun r => μ (q r) ∘ₗ LinearMap.proj r.2
  have hN : N = LinearMap.eqLocus f g := by
    ext x
    refine ⟨fun hx => funext fun r => hx r.1 r.2 _ _, fun hx i j c s t => ?_⟩
    obtain ⟨w, rfl, rfl⟩ := he (i, j) s t
    rw [h.map_comp, h.map_comp]
    exact congrArg (μ w) (congrFun hx (i, j))
  let π (i : ι) : (∀ i, M (a i)) →ₗ[A] M (a i) := LinearMap.proj i
  have hπ (t : B ⊗[A] ∀ i, M (a i)) (i : ι) :
      TensorProduct.piRight A A B _ t i = (π i).lTensor B t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, Pi.add_apply, hx, hy, map_add]
    | tmul b x => rfl
  have key (y : B ⊗[A] N) (i : ι) :
      E i ((π i).lTensor B (N.subtype.lTensor B y)) = μ (i₁ i) (c y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b x =>
      change E i (b ⊗ₜ x.1 i) = μ (i₁ i) (b • x.1 l)
      rw [hE, h.map_smul, x.2 i l (i₂ i) (i₁ i)]
  refine ⟨(injective_iff_map_eq_zero c).2 fun y hy => ?_, fun m => ?_⟩
  · refine Module.Flat.lTensor_preserves_injective_linearMap (M := B) N.subtype
      N.subtype_injective ((TensorProduct.piRight A A B _).injective (funext fun i => ?_))
    rw [hπ, map_zero, map_zero, Pi.zero_apply]
    exact (E i).injective (by rw [key, hy, map_zero, map_zero])
  · let t := (TensorProduct.piRight A A B _).symm fun i => (E i).symm (μ (i₁ i) m)
    have ht (i : ι) : E i ((π i).lTensor B t) = μ (i₁ i) m := by
      rw [← hπ, LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    choose d' j₁ j₂ _ E' hE' using fun r => h.exists_coproduct (a l) (e r)
    have hs (r : ι × ι) (i : ι) (s : a i ⟶ e r) :
        E' r ((μ s).lTensor B ((π i).lTensor B t)) = μ (j₁ r) m := by
      obtain ⟨w, hw₁, hw₂⟩ := hd i (j₁ r) (s ≫ j₂ r)
      have (u : B ⊗[A] M (a i)) : E' r ((μ s).lTensor B u) = μ w (E i u) := by
        induction u using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul b x =>
          rw [LinearMap.lTensor_tmul, hE', hE, h.map_smul, ← h.map_comp, ← h.map_comp,
            ← h.ring_comp, hw₁, hw₂]
      rw [this, ht, ← h.map_comp, hw₁]
    have hfg : t ∈ LinearMap.eqLocus (AlgebraTensorModule.lTensor A B f)
        (AlgebraTensorModule.lTensor A B g) := by
      have hf (k : (∀ i, M (a i)) →ₗ[A] ∀ r : ι × ι, M (e r)) (r : ι × ι) (i : ι)
          (s : a i ⟶ e r) (hk : ∀ x, k x r = μ s (x i)) :
          E' r (TensorProduct.piRight A A B _ (k.lTensor B t) r) = μ (j₁ r) m := by
        rw [← hs r i s]
        refine congrArg (E' r) ?_
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
        | tmul b x => exact congrArg (b ⊗ₜ[A] ·) (hk x)
      exact (TensorProduct.piRight A A B _).injective (funext fun r => (E' r).injective
        ((hf f r r.1 (p r) fun _ => rfl).trans (hf g r r.2 (q r) fun _ => rfl).symm))
    rw [Module.Flat.eqLocus_lTensor_eq, ← hN] at hfg
    obtain ⟨y, hy⟩ := hfg
    replace hy : N.subtype.lTensor B y = t := hy
    obtain ⟨w, hw, -⟩ := hd l (𝟙 _) (𝟙 _)
    refine ⟨y, ?_⟩
    rw [← h.map_id _ m, ← hw, h.map_comp, ← ht, ← hy, key, ← h.map_comp, hw, h.map_id]

variable [∀ i, Module.Flat A (S (a i))]
  (hB : ∀ p : PrimeSpectrum A, ∃ i q, PrimeSpectrum.comap (algebraMap A (S (a i))) q = p)

include hB

omit [∀ b, IsScalarTower A (S b) (M b)] in
/-- Elements that agree wherever they meet a flat cover are equal. -/
theorem eq_of_forall_map_eq {b : J} {y y' : M b}
    (hy : ∀ (i : ι) {c : J}, (a i ⟶ c) → ∀ g : b ⟶ c, μ g y = μ g y') : y = y' := by
  refine sub_eq_zero.1 (eq_zero_of_forall_tmul hB fun i => ?_)
  obtain ⟨d, s, t, -, E, hE⟩ := h.exists_coproduct (a i) b
  refine E.injective ?_
  rw [hE, map_sub, hy i s t, sub_self, smul_zero, map_zero]

/-- **Compatible families on a flat cover have values everywhere.** -/
theorem exists_extension : ∃ m : ∀ b, gluedModule μ a →ₗ[A] M b,
    (∀ i x, m (a i) x = x.1 i) ∧ ∀ {b c : J} (f : b ⟶ c) x, μ f (m b x) = m c x := by
  let a' (b : J) : Option ι → J := fun o => o.elim b a
  let r (b : J) : gluedModule μ (a' b) →ₗ[A] gluedModule μ a :=
    { toFun := fun x => ⟨fun i => x.1 (some i), fun i j => x.2 (some i) (some j)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr (b : J) : Function.Bijective (r b) := bijective_of_forall_lTensor hB fun l => by
    have : Module.Flat A (S (a' b (some l))) := inferInstanceAs (Module.Flat A (S (a l)))
    refine (Function.Bijective.of_comp_iff' (h.bijective_liftBaseChange a l) _).1 ?_
    have e : ((gluedComponent μ a l).liftBaseChange (S (a l))).restrictScalars A ∘ₗ
        (r b).lTensor (S (a l)) = ((gluedComponent μ (a' b) (some l)).liftBaseChange
          (S (a' b (some l)))).restrictScalars A := TensorProduct.ext' fun _ _ => rfl
    change Function.Bijective
      (((gluedComponent μ a l).liftBaseChange (S (a l))).restrictScalars A ∘ₗ
        (r b).lTensor (S (a l)))
    exact e ▸ h.bijective_liftBaseChange (a' b) (some l)
  let m (b : J) : gluedModule μ a →ₗ[A] M b :=
    gluedComponent μ (a' b) none ∘ₗ (LinearEquiv.ofBijective (r b) (hr b)).symm.toLinearMap
  have hm (b : J) (x : gluedModule μ a) (i : ι) {c : J} (f : a i ⟶ c) (g : b ⟶ c) :
      μ f (x.1 i) = μ g (m b x) := by
    obtain ⟨x, rfl⟩ := (hr b).2 x
    have : m b (r b x) = x.1 none := congrArg (gluedComponent μ (a' b) none)
      ((LinearEquiv.ofBijective (r b) (hr b)).symm_apply_apply x)
    rw [this]
    exact x.2 (some i) none f g
  refine ⟨m, fun i x => h.eq_of_forall_map_eq a hB fun j c f g => ?_,
    fun {b c} f x => h.eq_of_forall_map_eq a hB fun j d f' g => ?_⟩
  · rw [← hm _ x j f g, x.2 j i f g]
  · rw [← h.map_comp, ← hm _ x j f', ← hm _ x j f']

end IsCartesianFamily

end LanglandsStatement
