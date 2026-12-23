import Canon.Lemmas.TensorCat.Dual.RelativeProductExistence
import Canon.Lemmas.TensorCat.KongZheng.General.ProjectiveGenerator
import Canon.Lemmas.TensorCat.KongZheng.General.TraceIdeal
import Canon.TensorCat.RelativeDeligne.Sanity

/-!
# Detecting zero objects of a relative Deligne tensor product

Let `T : M × N → P` be a relative Deligne tensor product of finite module categories over a finite
multitensor category `B`.  Every object of `P` is a quotient of some `T (m, n)`.  If `B` is
indecomposable, then for every nonzero object `s` of `B` and projective generators `m₁` of `M` and
`n₁` of `N`, an object of `P` without nonzero morphism from `T (m₁ ⊙ᵣ s, n₁)` is zero.

## Main results

* `TensorCat.IsRelativeDeligneProduct.exists_epi_obj`: quotients of the objects `T (m, n)`.
* `TensorCat.IsRelativeDeligneProduct.isZero_of_forall_eq_zero`: the objects `T (m₁ ⊙ᵣ s, n₁)`
  detect zero objects.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- A right exact functor whose value at a projective generator `Z` has no nonzero morphism to `P`
has no nonzero morphism from any value to `P`. -/
theorem eq_zero_of_projective_detecting (k : Type w) [Field k] {C D : Type*} [Category C]
    [Abelian C] [Linear k C] [Category D] [Preadditive D] {Z : C} [Projective Z]
    (hZ : ∀ X : C, (∀ g : Z ⟶ X, g = 0) → IsZero X) (F : C ⥤ D) [F.Additive]
    [PreservesFiniteColimits F] {P : D} (h : ∀ g : F.obj Z ⟶ P, g = 0) (X : C)
    [Module.Finite k (Z ⟶ X)] (g : F.obj X ⟶ P) : g = 0 := by
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨n, q, hq⟩ := exists_epi_of_projective_detecting k hZ X
  have ht : ∑ i, biproduct.π (fun _ : Fin n => Z) i ≫ biproduct.ι (fun _ => Z) i = 𝟙 _ :=
    biproduct.total
  rw [← cancel_epi (F.map q), comp_zero, ← Category.id_comp (F.map q), ← F.map_id, ← ht,
    F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [F.map_comp, Category.assoc, Category.assoc, h (F.map _ ≫ F.map q ≫ g), comp_zero]

variable {k : Type w} [Field k]
variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type (max u v)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- Every object of a relative Deligne tensor product of finite module categories is a quotient of
an object `T (m, n)`. -/
theorem IsRelativeDeligneProduct.exists_epi_obj [IsFiniteAbelian k B] [IsFiniteAbelian k M]
    [IsFiniteAbelian k N] (hB : Nonempty (RigidCategory B))
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T) (p : P) :
    ∃ (m : M) (n : N) (π : (T.functor.obj m).obj n ⟶ p), Epi π := by
  obtain ⟨P₀, iC, iP, iL, T₀, -, hT₀, hgen₀⟩ :=
    exists_isRelativeDeligneProduct.{w, v, u} hB hM hN
  obtain ⟨e, he, ⟨φ⟩⟩ := hT₀.exists_equivalence hT
  obtain ⟨m, n, π, hπ⟩ := hgen₀ (e.inverse.obj p)
  let q : ((T₀.postcomp e.functor he).functor.obj m).obj n ⟶ p :=
    e.functor.map π ≫ (e.counitIso.app p).hom
  have : Epi q := epi_comp (e.functor.map π) _
  exact ⟨m, n, (((BalancedFunctor.functorIso φ).app m).app n).inv ≫ q, epi_comp _ _⟩

/-- **Detecting zero objects.** Let `T : M × N → P` be a relative Deligne tensor product over an
indecomposable multitensor category and `s` a nonzero object of it. For projective generators `m₁`
and `n₁`, an object without nonzero morphism from `T (m₁ ⊙ᵣ s, n₁)` is zero. -/
theorem IsRelativeDeligneProduct.isZero_of_forall_eq_zero [IsMultitensor k B] [IsFiniteAbelian k B]
    [IsFiniteAbelian k M] [IsFiniteAbelian k N] (hB : MonoidalCategory.IsIndecomposable B)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T) {m₁ : M}
    (hm : Projective m₁) (hm' : ∀ m : M, (∀ g : m₁ ⟶ m, g = 0) → IsZero m) {n₁ : N}
    (hn : Projective n₁) (hn' : ∀ n : N, (∀ g : n₁ ⟶ n, g = 0) → IsZero n) {s : B}
    (hs : ¬ IsZero s) {p : P} (h : ∀ g : (T.functor.obj (m₁ ⊙ᵣ s)).obj n₁ ⟶ p, g = 0) :
    IsZero p := by
  obtain ⟨m, n, π, hπ⟩ := hT.exists_epi_obj (IsMultitensor.rigid (k := k)) hM hN p
  obtain ⟨c, c', f, hf⟩ := exists_epi_tensor_of_isIndecomposable k hB s hs
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst haM
  obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst haN
  have hfinM : ∀ X Y : M, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hfinN : ∀ X Y : N, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hx (x : M) (g : (T.functor.obj (x ⊙ᵣ s)).obj n₁ ⟶ p) : g = 0 := by
    have := (hM.1 s).1
    have := (hM.1 s).2.2
    have := (T.isRightExactBilinear.2 n₁).1
    have := (T.isRightExactBilinear.2 n₁).2.2
    exact eq_zero_of_projective_detecting k hm'
      ((MonoidalRightAction.curriedAction B M).obj s ⋙ T.functor.flip.obj n₁) h x g
  have hy (x : M) (y : N) (g : (T.functor.obj (x ⊙ᵣ s)).obj y ⟶ p) : g = 0 := by
    have := (T.isRightExactBilinear.1 (x ⊙ᵣ s)).1
    have := (T.isRightExactBilinear.1 (x ⊙ᵣ s)).2.2
    exact eq_zero_of_projective_detecting k hn' (T.functor.obj (x ⊙ᵣ s)) (hx x) y g
  -- the object `T (m, n)` is a quotient of `T ((m ⊙ᵣ c) ⊙ᵣ s, c' ⊙ₗ n)`
  have hπ0 : π = 0 := by
    have := (hM.2 m).2.2
    have := (T.isRightExactBilinear.2 n).2.2
    let F := (MonoidalRightAction.curriedAction B M).flip.obj m ⋙ T.functor.flip.obj n
    have : Epi (F.map f) := inferInstance
    let a : (T.functor.obj ((m ⊙ᵣ c) ⊙ᵣ s)).obj (c' ⊙ₗ n) ≅ F.obj (c ⊗ s ⊗ c') :=
      (T.balancing ((m ⊙ᵣ c) ⊙ᵣ s) c' n).symm ≪≫ (T.functor.flip.obj n).mapIso
        ((αᵣ (m ⊙ᵣ c) s c').symm ≪≫ (αᵣ m c (s ⊗ c')).symm)
    let b : F.obj (𝟙_ B) ≅ (T.functor.obj m).obj n := (T.functor.flip.obj n).mapIso (ρᵣ m)
    rw [← cancel_epi b.hom, comp_zero, ← cancel_epi (F.map f), comp_zero, ← cancel_epi a.hom,
      comp_zero]
    exact hy _ _ _
  rw [IsZero.iff_id_eq_zero, ← cancel_epi π, hπ0, zero_comp, comp_zero]

end TensorCat
