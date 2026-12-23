/-
A criterion for a balanced functor of semisimple module categories to be universal.
-/
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.Dual.RelativeComparison
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.ProductHomBijective

/-!
# Recognising a relative Deligne tensor product

A balanced functor `T : M × N → P` into a semisimple category is a relative Deligne tensor
product as soon as every object is a direct summand of a finite sum of objects `T (m, n)` and
the morphisms between those are `Hom (m, m' ⊙ᵣ [n, n'])`.

* `TensorCat.isRelativeDeligneProduct_of_bijective_homMap`: the criterion.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Retract

variable {C : Type*} [Category C] {D : Type*} [Category D] (G : C ⥤ D)

/-- Bijectivity of a functor on morphisms passes to retracts. -/
theorem bijective_map_of_retract {a b x y : C} (i : a ⟶ x) (r : x ⟶ a) (hir : i ≫ r = 𝟙 a)
    (j : b ⟶ y) (s : y ⟶ b) (hjs : j ≫ s = 𝟙 b)
    (h : Function.Bijective (G.map : (x ⟶ y) → _)) :
    Function.Bijective (G.map : (a ⟶ b) → _) := by
  refine ⟨fun f g hfg => ?_, fun φ => ?_⟩
  · have h' : r ≫ f ≫ j = r ≫ g ≫ j := h.1 (by simp [hfg])
    have h'' := congrArg (fun t => i ≫ t ≫ s) h'
    simpa [reassoc_of% hir, hjs] using h''
  · obtain ⟨ψ, hψ⟩ := h.2 (G.map r ≫ φ ≫ G.map j)
    refine ⟨i ≫ ψ ≫ s, ?_⟩
    rw [G.map_comp, G.map_comp, hψ]
    simp only [← G.map_comp_assoc, Category.assoc, hir]
    rw [← G.map_comp, hjs]
    simp

end Retract

variable {k : Type w} [Field k]
variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type (max u v)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- **A criterion for universality.** Let `M` and `N` be finite module categories over a finite
rigid category `B`, `N` semisimple, and let `T : M × N → P` be balanced, `P` locally finite
semisimple. If every morphism space `Hom (T (m, n), T (m', n'))` is `Hom (m, m' ⊙ᵣ [n, n'])`
and every object is a direct summand of a finite sum of objects `T (m, n)`, then `T` is a
relative Deligne tensor product. -/
theorem isRelativeDeligneProduct_of_bijective_homMap [IsFiniteAbelian k B]
    [IsFiniteAbelian k M] [IsFiniteAbelian k N] [IsSemisimple N] [IsLocallyFinite k P]
    [IsSemisimple P] (hB : Nonempty (RigidCategory B))
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    (T : BalancedFunctor k B M N P)
    (hom : ∀ (m m' : M) {n n' : N} (h : InternalHom B n n'),
      Function.Bijective (T.homMap (m := m) (m' := m') h))
    (gen : ∀ p : P, ∃ (l : ℕ) (m : Fin l → M) (n : Fin l → N)
      (i : ∀ a, p ⟶ (T.functor.obj (m a)).obj (n a))
      (r : ∀ a, (T.functor.obj (m a)).obj (n a) ⟶ p), ∑ a, i a ≫ r a = 𝟙 p) :
    IsRelativeDeligneProduct k T := by
  obtain ⟨P₀, _, _, _, T₀, hfin₀, hT₀, hgen₀⟩ :=
    exists_isRelativeDeligneProduct.{w, v, u} hB hM hN
  obtain ⟨aP, haP⟩ := IsLocallyFinite.abelian (k := k) (C := P)
  subst haP
  obtain ⟨a₀, ha₀⟩ := hT₀.abelian
  subst ha₀
  have := hT₀.isEquivalence P
  let G₀ := (T₀.postcompFunctor P).objPreimage T
  let φ : T₀.postcomp G₀.obj G₀.property ≅ T := (T₀.postcompFunctor P).objObjPreimageIso T
  let G : P₀ ⥤ P := G₀.obj
  have : G.Additive := G₀.property.1
  have : PreservesFiniteColimits G := G₀.property.2.2
  have hfinN : ∀ X Y : N, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hih (n n' : N) : Nonempty (InternalHom B n n') := by
    obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
    subst haN
    obtain ⟨r⟩ := hB
    exact nonempty_internalHom_of_isFiniteAbelian hfinN hN n n'
  -- `G` is fully faithful on the universal objects
  have hobj (m m' : M) (n n' : N) : Function.Bijective (G.map :
      ((T₀.functor.obj m).obj n ⟶ (T₀.functor.obj m').obj n') → _) := by
    obtain ⟨h⟩ := hih n n'
    let a := ((BalancedFunctor.functorIso φ).app m).app n
    let b := ((BalancedFunctor.functorIso φ).app m').app n'
    have h₀ := hT₀.bijective_homMap hB hM hN m m' h
    have he : (Iso.homCongr a b ∘ G.map) ∘ T₀.homMap h = T.homMap (m := m) (m' := m') h := by
      funext x
      change a.inv ≫ G.map (T₀.homMap h x) ≫ b.hom = T.homMap h x
      rw [Iso.inv_comp_eq]
      exact T₀.map_homMap φ h x
    have h₁ : Function.Bijective (Iso.homCongr a b ∘ G.map) :=
      (Function.Bijective.of_comp_iff _ h₀).1 (by rw [he]; exact hom m m' h)
    exact ((Iso.homCongr a b).comp_bijective _).1 h₁
  -- every object of the product is a retract of a universal object
  have hretract (p : P₀) : ∃ (m : M) (n : N) (i : p ⟶ (T₀.functor.obj m).obj n)
      (r : (T₀.functor.obj m).obj n ⟶ p), i ≫ r = 𝟙 p := by
    obtain ⟨m, n, π, hπ⟩ := hgen₀ p
    obtain ⟨m₁, n₁, ρ, hρ⟩ := hgen₀ (kernel π)
    let f : (T₀.functor.obj m₁).obj n₁ ⟶ (T₀.functor.obj m).obj n := ρ ≫ kernel.ι π
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k (G.map f)
    obtain ⟨g₀, hg₀⟩ := (hobj m m₁ n n₁).2 g
    have hf : f ≫ g₀ ≫ f = f := (hobj m₁ m n₁ n).1 (by rw [G.map_comp f, G.map_comp g₀, hg₀, hg])
    have hker : kernel.ι π ≫ (𝟙 _ - g₀ ≫ f) = 0 := by
      rw [← cancel_epi ρ, comp_zero, ← Category.assoc]
      change f ≫ (𝟙 _ - g₀ ≫ f) = 0
      rw [Preadditive.comp_sub, Category.comp_id, hf, sub_self]
    let s := (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)).desc
      (CokernelCofork.ofπ (𝟙 _ - g₀ ≫ f) hker)
    have hs : π ≫ s = 𝟙 _ - g₀ ≫ f :=
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)).fac _ WalkingParallelPair.one
    refine ⟨m, n, s, π, ?_⟩
    rw [← cancel_epi π, ← Category.assoc, hs, Category.comp_id, Preadditive.sub_comp,
      Category.id_comp, Category.assoc]
    simp [f]
  have hbij (p q : P₀) : Function.Bijective (G.map : (p ⟶ q) → _) := by
    obtain ⟨m, n, i, r, hir⟩ := hretract p
    obtain ⟨m', n', j, s, hjs⟩ := hretract q
    exact bijective_map_of_retract G i r hir j s hjs (hobj m m' n n')
  have : G.Faithful := ⟨fun {p q} => (hbij p q).1⟩
  have : G.Full := ⟨fun {p q} => (hbij p q).2⟩
  have := Abelian.hasFiniteBiproducts (C := P₀)
  -- and essentially surjective
  have : G.EssSurj := ⟨fun p => by
    obtain ⟨l, m, n, i, r, hir⟩ := gen p
    let x : Fin l → P₀ := fun a => (T₀.functor.obj (m a)).obj (n a)
    let e : ∀ a, G.obj (x a) ≅ (T.functor.obj (m a)).obj (n a) :=
      fun a => ((BalancedFunctor.functorIso φ).app (m a)).app (n a)
    let ι : p ⟶ G.obj (⨁ x) := ∑ a, i a ≫ (e a).inv ≫ G.map (biproduct.ι x a)
    let π : G.obj (⨁ x) ⟶ p := ∑ a, G.map (biproduct.π x a) ≫ (e a).hom ≫ r a
    have hιπ : ι ≫ π = 𝟙 p := by
      simp only [ι, π, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, ← hir]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [← G.map_comp_assoc, biproduct.ι_π_self, CategoryTheory.Functor.map_id,
          Category.id_comp, (e a).inv_hom_id_assoc]
      · intro b _ hb
        rw [← G.map_comp_assoc, biproduct.ι_π_ne _ hb, G.map_zero]
        simp
      · simp
    let E := G.preimage (π ≫ ι)
    have hE : E ≫ E = E := G.map_injective (by simp [E, reassoc_of% hιπ])
    obtain ⟨y, j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split _ E hE
    have hGE : G.map q ≫ G.map j = π ≫ ι := by rw [← G.map_comp, hqj, G.map_preimage]
    refine ⟨y, ⟨⟨G.map j ≫ π, ι ≫ G.map q, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, ← Category.assoc π, ← hGE, Category.assoc, ← G.map_comp, hjq,
        G.map_id, Category.comp_id, ← G.map_comp, hjq, G.map_id]
    · rw [Category.assoc, reassoc_of% hGE, hιπ, Category.comp_id, hιπ]⟩
  have : G.IsEquivalence := { }
  exact (hT₀.postcomp_of_isEquivalence G G₀.property).of_iso φ

end TensorCat
