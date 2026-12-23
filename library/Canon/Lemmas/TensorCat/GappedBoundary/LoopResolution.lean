/-
Resolving morphisms on edges through simple objects.
-/
import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Resolution of edges through simple objects

Let `S : I → C` be a Hom-orthogonal family of objects with scalar endomorphisms in a linear
category. A *resolution* of an object `X` is a finite family of pairs
`π t : X ⟶ S (p t)`, `ι t : S (p t) ⟶ X` with `∑ t, π t ≫ ι t = 𝟙 X`. A bilinear expression in
the two halves of such a pair, summed over a resolution, depends neither on the resolution nor on
the side of an inserted morphism; the same holds on any number of edges at once.

* `TensorCat.GappedBoundary.sum_resolution_dinatural`: one edge.
* `TensorCat.GappedBoundary.sum_resolution_dinatural_pi`: finitely many edges, each in a category
  of its own, for an expression multilinear in the halves.
* `TensorCat.GappedBoundary.sum_sigma_comp_eq_id`: resolutions of the images of the members of
  the family refine the image of a resolution.
-/

universe w v u v' u'

open CategoryTheory

namespace TensorCat.GappedBoundary

section One

variable {k : Type w} [CommSemiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {I : Type*} {S : I → C} {V : Type*} [AddCommMonoid V] [Module k V] {X Y : C}

/-- A morphism between members of the family moves from one half of an expression to the
other. -/
theorem bilinear_comp_swap (o : HomOrthogonal S)
    (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (β : ∀ i, (X ⟶ S i) →ₗ[k] (S i ⟶ Y) →ₗ[k] V) {i j : I} (a : X ⟶ S i) (g : S i ⟶ S j)
    (b : S j ⟶ Y) : β i a (g ≫ b) = β j (a ≫ g) b := by
  rcases eq_or_ne i j with rfl | h
  · obtain ⟨c, rfl⟩ := hs i g
    simp
  · rw [o.eq_zero h g]
    simp

/-- **Dinaturality of the resolution of an edge.** A morphism may be inserted on either side of a
resolution; with the identity this is the independence of the resolution. -/
theorem sum_resolution_dinatural (o : HomOrthogonal S)
    (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (β : ∀ i, (X ⟶ S i) →ₗ[k] (S i ⟶ Y) →ₗ[k] V)
    {T : Type*} [Fintype T] (p : T → I) (π : ∀ t, X ⟶ S (p t)) (ι : ∀ t, S (p t) ⟶ X)
    (hX : ∑ t, π t ≫ ι t = 𝟙 X)
    {T' : Type*} [Fintype T'] (q : T' → I) (π' : ∀ t, Y ⟶ S (q t)) (ι' : ∀ t, S (q t) ⟶ Y)
    (hY : ∑ t, π' t ≫ ι' t = 𝟙 Y) (f : X ⟶ Y) :
    ∑ t, β (p t) (π t) (ι t ≫ f) = ∑ t, β (q t) (f ≫ π' t) (ι' t) := by
  have h1 : ∀ t, ι t ≫ f = ∑ s, (ι t ≫ f ≫ π' s) ≫ ι' s := fun t => by
    simp only [Category.assoc, ← Preadditive.comp_sum, hY, Category.comp_id]
  have h2 : ∀ s, f ≫ π' s = ∑ t, π t ≫ ι t ≫ f ≫ π' s := fun s => by
    simp only [← Category.assoc, ← Preadditive.sum_comp, hX, Category.id_comp]
  calc ∑ t, β (p t) (π t) (ι t ≫ f)
      = ∑ t, ∑ s, β (q s) (π t ≫ ι t ≫ f ≫ π' s) (ι' s) := Finset.sum_congr rfl fun t _ => by
        rw [h1 t, map_sum]
        exact Finset.sum_congr rfl fun s _ => bilinear_comp_swap o hs β _ _ _
    _ = ∑ s, β (q s) (f ≫ π' s) (ι' s) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => by rw [← LinearMap.sum_apply, ← map_sum, ← h2 s]

end One

section Pi

variable {k : Type w} [CommSemiring k] {E : Type*} [Fintype E] [DecidableEq E]
  {𝒞 : E → Type u} [∀ e, Category.{v} (𝒞 e)] [∀ e, Preadditive (𝒞 e)] [∀ e, Linear k (𝒞 e)]
  {I : E → Type*} {S : ∀ e, I e → 𝒞 e} {V : Type*} [AddCommMonoid V] [Module k V]
  {X Y : ∀ e, 𝒞 e}

omit [DecidableEq E] in
/-- Morphisms between members of the families move, on all edges at once, from one half of a
multilinear expression to the other. -/
theorem multilinear_comp_swap (o : ∀ e, HomOrthogonal (S e))
    (hs : ∀ e i (f : S e i ⟶ S e i), ∃ c : k, f = c • 𝟙 (S e i))
    (Φ : ∀ l : (∀ e, I e), MultilinearMap k (fun e => X e ⟶ S e (l e))
      (MultilinearMap k (fun e => S e (l e) ⟶ Y e) V)) {l l' : ∀ e, I e}
    (a : ∀ e, X e ⟶ S e (l e)) (g : ∀ e, S e (l e) ⟶ S e (l' e))
    (b : ∀ e, S e (l' e) ⟶ Y e) :
    Φ l a (fun e => g e ≫ b e) = Φ l' (fun e => a e ≫ g e) b := by
  by_cases h : l = l'
  · subst h
    choose c hc using fun e => hs e _ (g e)
    have h1 : (fun e => g e ≫ b e) = fun e => c e • b e := funext fun e => by
      rw [hc e, Linear.smul_comp, Category.id_comp]
    have h2 : (fun e => a e ≫ g e) = fun e => c e • a e := funext fun e => by
      rw [hc e, Linear.comp_smul, Category.comp_id]
    rw [h1, h2, MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ,
      smul_apply]
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    have hg : g e = 0 := (o e).eq_zero he _
    rw [(Φ l a).map_coord_zero e (by rw [hg, Limits.zero_comp]),
      (Φ l').map_coord_zero e (by rw [hg, Limits.comp_zero])]
    rfl

/-- **Dinaturality of the resolution of finitely many edges.** Morphisms may be inserted on
either side of a simultaneous resolution of all edges. -/
theorem sum_resolution_dinatural_pi (o : ∀ e, HomOrthogonal (S e))
    (hs : ∀ e i (f : S e i ⟶ S e i), ∃ c : k, f = c • 𝟙 (S e i))
    (Φ : ∀ l : (∀ e, I e), MultilinearMap k (fun e => X e ⟶ S e (l e))
      (MultilinearMap k (fun e => S e (l e) ⟶ Y e) V))
    {T : E → Type*} [∀ e, Fintype (T e)] (p : ∀ e, T e → I e) (π : ∀ e t, X e ⟶ S e (p e t))
    (ι : ∀ e t, S e (p e t) ⟶ X e) (hX : ∀ e, ∑ t, π e t ≫ ι e t = 𝟙 (X e))
    {T' : E → Type*} [∀ e, Fintype (T' e)] (q : ∀ e, T' e → I e)
    (π' : ∀ e t, Y e ⟶ S e (q e t)) (ι' : ∀ e t, S e (q e t) ⟶ Y e)
    (hY : ∀ e, ∑ t, π' e t ≫ ι' e t = 𝟙 (Y e)) (f : ∀ e, X e ⟶ Y e) :
    ∑ t : (∀ e, T e), Φ (fun e => p e (t e)) (fun e => π e (t e))
        (fun e => ι e (t e) ≫ f e) =
      ∑ s : (∀ e, T' e), Φ (fun e => q e (s e)) (fun e => f e ≫ π' e (s e))
        (fun e => ι' e (s e)) := by
  have h1 : ∀ t : (∀ e, T e), (fun e => ι e (t e) ≫ f e) =
      fun e => ∑ s, (ι e (t e) ≫ f e ≫ π' e s) ≫ ι' e s := fun t => funext fun e => by
    simp only [Category.assoc, ← Preadditive.comp_sum, hY, Category.comp_id]
  have h2 : ∀ s : (∀ e, T' e), (fun e => f e ≫ π' e (s e)) =
      fun e => ∑ t, π e t ≫ ι e t ≫ f e ≫ π' e (s e) := fun s => funext fun e => by
    simp only [← Category.assoc, ← Preadditive.sum_comp, hX, Category.id_comp]
  calc ∑ t : (∀ e, T e), Φ (fun e => p e (t e)) (fun e => π e (t e))
        (fun e => ι e (t e) ≫ f e)
      = ∑ t : (∀ e, T e), ∑ s : (∀ e, T' e), Φ (fun e => q e (s e))
          (fun e => π e (t e) ≫ ι e (t e) ≫ f e ≫ π' e (s e)) (fun e => ι' e (s e)) :=
        Finset.sum_congr rfl fun t _ => by
          rw [h1 t, MultilinearMap.map_sum]
          exact Finset.sum_congr rfl fun s _ =>
            multilinear_comp_swap o hs Φ _ (fun e => ι e (t e) ≫ f e ≫ π' e (s e)) _
    _ = ∑ s : (∀ e, T' e), Φ (fun e => q e (s e)) (fun e => f e ≫ π' e (s e))
        (fun e => ι' e (s e)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => by
          rw [h2 s, MultilinearMap.map_sum, sum_apply]

end Pi

/-- Resolutions of the images of the members of a resolution, composed with it, resolve the
image. -/
theorem sum_sigma_comp_eq_id {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'}
    [Category.{v'} D] [Preadditive D] (G : C ⥤ D) [G.Additive] {I J : Type*} {S : I → C}
    {R : J → D} {X : C} {T : Type*} [Fintype T] (p : T → I) (π : ∀ t, X ⟶ S (p t))
    (ι : ∀ t, S (p t) ⟶ X) (hX : ∑ t, π t ≫ ι t = 𝟙 X) {U : T → Type*} [∀ t, Fintype (U t)]
    (q : ∀ t, U t → J) (ρ : ∀ t s, G.obj (S (p t)) ⟶ R (q t s))
    (σ : ∀ t s, R (q t s) ⟶ G.obj (S (p t))) (hU : ∀ t, ∑ s, ρ t s ≫ σ t s = 𝟙 _) :
    ∑ x : (Σ t, U t), (G.map (π x.1) ≫ ρ x.1 x.2) ≫ σ x.1 x.2 ≫ G.map (ι x.1) =
      𝟙 (G.obj X) := by
  rw [Fintype.sum_sigma]
  calc ∑ t, ∑ s, (G.map (π t) ≫ ρ t s) ≫ σ t s ≫ G.map (ι t)
      = ∑ t, G.map (π t) ≫ (∑ s, ρ t s ≫ σ t s) ≫ G.map (ι t) :=
        Finset.sum_congr rfl fun t _ => by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = 𝟙 (G.obj X) := by
        simp only [hU, Category.id_comp, ← G.map_comp, ← G.map_sum, hX, G.map_id]

end TensorCat.GappedBoundary
