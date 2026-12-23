import Canon.Lemmas.CategoryTheory.Triangulated.CompactBoundedBelow
import Canon.Lemmas.CategoryTheory.Triangulated.HomologicalColimit

/-!
# Functors that agree on compact objects

The values of a homological functor which keeps coproducts are the colimits of those at compact
objects, if there are compact generators.  So two such functors that agree on compact objects agree
everywhere, with the same natural maps.

## Main results

* `SatakeTheory.MainEquivalence.good_of_preservesCoproducts`: values at compact objects.
* `SatakeTheory.MainEquivalence.exists_iso_of_good`: functors that agree on a class of objects.
* `SatakeTheory.MainEquivalence.comp_eq_of_good`: natural maps are determined by the class.
-/

universe w t v u

open CategoryTheory Limits CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
  CategoryTheory.Triangulated.HomologicalColimit

namespace SatakeTheory.MainEquivalence

section Sums

variable {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [HasCoproducts.{w} 𝒞]
  (H : 𝒞 ⥤ AddCommGrpCat.{t})

/-- Elements of a functor which keeps coproducts are finitely supported. -/
theorem exists_eq_sum_proj [H.Additive] {J : Type w} [PreservesColimitsOfShape (Discrete J) H]
    (Y : J → 𝒞) (x : H.obj (∐ Y)) :
    ∃ s : Finset J, x = ∑ j ∈ s, H.map (CompactLocalizing.proj Y j ≫ Sigma.ι Y j) x := by
  classical
  suffices h : ∃ s : Finset J, ∀ t, s ⊆ t → H.map (sigmaRestrict Y t) x = x by
    obtain ⟨s, hs⟩ := h
    refine ⟨s, (hs s subset_rfl).symm.trans ?_⟩
    rw [sigmaRestrict, Functor.map_sum]
    exact map_sum (AddMonoidHom.mk' (fun f : H.obj (∐ Y) ⟶ H.obj (∐ Y) => f x) fun _ _ => rfl) _ _
  have hx := mem_closure_iUnion_range_of_isColimit
    (isColimitOfPreserves H (colimit.isColimit (Discrete.functor Y))) x
  induction hx using AddSubgroup.closure_induction with
  | mem g hg =>
    obtain ⟨⟨j⟩, y, rfl⟩ := Set.mem_iUnion.1 hg
    refine ⟨{j}, fun t ht => (Functor.map_comp_apply H (Sigma.ι Y j) _ y).symm.trans ?_⟩
    rw [ι_sigmaRestrict_of_mem Y (ht (Finset.mem_singleton_self j))]
    rfl
  | zero => exact ⟨∅, fun t _ => map_zero _⟩
  | add g g' _ _ ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := ih'
    exact ⟨s ∪ s', fun t ht => (map_add _ g g').trans (congrArg₂ (· + ·)
      (hs t (Finset.union_subset_left ht)) (hs' t (Finset.union_subset_right ht)))⟩
  | neg g _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, fun t ht => (map_neg _ g).trans (congrArg Neg.neg (hs t ht))⟩

variable [HasShift 𝒞 ℤ] [HasZeroObject 𝒞] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞]
  [IsTriangulated 𝒞] [LocallySmall.{w} 𝒞] [H.IsHomological]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H]

/-- **Homological functors which keep coproducts** are the colimits of their values at compact
objects. -/
theorem good_of_preservesCoproducts {ι : Type w} {G : ι → 𝒞}
    (hG : ∀ i, factorsFiniteSums.{w} 𝒞 (G i))
    (hgen : ∀ X, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X) (X : 𝒞) :
    Good H (factorsFiniteSums.{w} 𝒞) X :=
  good_of_compact_generators H _ (fun K hK J Y f => by
    obtain ⟨s, hs⟩ := hK Y f
    refine ⟨s, hs.symm.trans ?_⟩
    rw [sigmaRestrict, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).symm) G hG hgen
      (fun J Y x => exists_eq_sum_proj H Y x) X

end Sums

section Extension

variable {𝒞 : Type u} [Category.{v} 𝒞] {K : ObjectProperty 𝒞} {H H' : 𝒞 ⥤ AddCommGrpCat.{t}}
  (h : ∀ X, Good H K X) (h' : ∀ X, Good H' K X)
  (hK : ∀ {A B X : 𝒞}, K A → K B → ∀ (u : A ⟶ X) (v : B ⟶ X),
    ∃ (D : 𝒞) (i : A ⟶ D) (j : B ⟶ D) (w : D ⟶ X), K D ∧ i ≫ w = u ∧ j ≫ w = v)

include h h' hK

/-- **Functors that agree on a class of objects agree**, if their values are the colimits of those
at the class. -/
theorem exists_iso_of_good (Φ : ∀ {C}, K C → (H.obj C ≅ H'.obj C))
    (hΦ : ∀ {C D} (hC : K C) (hD : K D) (f : C ⟶ D),
      H.map f ≫ (Φ hD).hom = (Φ hC).hom ≫ H'.map f) :
    ∃ Ψ : H ≅ H', ∀ {C} (hC : K C), Ψ.hom.app C = (Φ hC).hom := by
  have hΦ' {C D} (hC : K C) (hD : K D) (f : C ⟶ D) (z : H.obj C) :
      (Φ hD).hom (H.map f z) = H'.map f ((Φ hC).hom z) := ConcreteCategory.congr_hom (hΦ hC hD f) z
  -- the value at an element does not depend on its presentation
  have key {X A B : 𝒞} (hA : K A) (hB : K B) (u : A ⟶ X) (v : B ⟶ X) (z : H.obj A) (y : H.obj B)
      (e : H.map u z = H.map v y) : H'.map u ((Φ hA).hom z) = H'.map v ((Φ hB).hom y) := by
    obtain ⟨D, i, j, w, hD, rfl, rfl⟩ := hK hA hB u v
    obtain ⟨E, s, w', hE, rfl, hs⟩ := (h X).2 D w (H.map i z - H.map j y) hD (by
      rw [map_sub, ← Functor.map_comp_apply, ← Functor.map_comp_apply, e, sub_self])
    have h₀ : H'.map s (H'.map i ((Φ hA).hom z) - H'.map j ((Φ hB).hom y)) = 0 := by
      rw [← hΦ' hA hD, ← hΦ' hB hD, ← map_sub, ← hΦ' hD hE, hs, map_zero]
    rw [map_sub, sub_eq_zero] at h₀
    simp only [Functor.map_comp_apply, h₀]
  choose A u z hA hz using fun X => (h X).1
  let ψ (X : 𝒞) : H.obj X →+ H'.obj X :=
    AddMonoidHom.mk' (fun x => H'.map (u X x) ((Φ (hA X x)).hom (z X x))) fun x y => by
      obtain ⟨D, i, j, w, hD, hi, hj⟩ := hK (hA X x) (hA X y) (u X x) (u X y)
      refine (key (hA X (x + y)) hD _ w _ (H.map i (z X x) + H.map j (z X y)) ?_).trans ?_
      · rw [hz, map_add, ← Functor.map_comp_apply, ← Functor.map_comp_apply, hi, hj, hz, hz]
      · rw [map_add, map_add, hΦ' (hA X x) hD, hΦ' (hA X y) hD, ← Functor.map_comp_apply,
          ← Functor.map_comp_apply, hi, hj]
  have hψ {X C : 𝒞} (hC : K C) (v : C ⟶ X) (y : H.obj C) :
      ψ X (H.map v y) = H'.map v ((Φ hC).hom y) := key _ hC _ v _ y (hz X _)
  let α : H ⟶ H' :=
    { app X := AddCommGrpCat.ofHom (ψ X)
      naturality X Y f := ConcreteCategory.hom_ext _ _ fun x => by
        have e : H.map f x = H.map (u X x ≫ f) (z X x) := by rw [Functor.map_comp_apply, hz]
        exact (congrArg (ψ Y) e).trans ((hψ (hA X x) _ _).trans (Functor.map_comp_apply ..)) }
  have (X : 𝒞) : IsIso (α.app X) := (ConcreteCategory.isIso_iff_bijective _).2 <| by
    refine ⟨(injective_iff_map_eq_zero (ψ X)).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨D, s, w, hD, hs, h₀⟩ := (h' X).2 _ (u X x) ((Φ (hA X x)).hom (z X x)) (hA X x) hx
      rw [← hΦ' (hA X x) hD] at h₀
      rw [← hz X x, ← hs, Functor.map_comp_apply,
        (ConcreteCategory.bijective_of_isIso (Φ hD).hom).1 (h₀.trans (map_zero _).symm), map_zero]
    · obtain ⟨C, v, c, hC, rfl⟩ := (h' X).1 y
      obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Φ hC).hom).2 c
      exact ⟨H.map v c, hψ hC v c⟩
  have := NatIso.isIso_of_isIso_app α
  refine ⟨asIso α, fun {C} hC => ConcreteCategory.hom_ext _ _ fun y => ?_⟩
  have h₁ := hψ hC (𝟙 C) y
  rwa [H.map_id, H'.map_id] at h₁

end Extension

/-- **Natural maps are determined by a class of objects** at which their source is good. -/
theorem comp_eq_of_good {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {K : ObjectProperty 𝒞}
    {K' : ObjectProperty 𝒟} {H H' : 𝒞 ⥤ AddCommGrpCat.{t}} {L L' : 𝒟 ⥤ AddCommGrpCat.{t}}
    {Ψ : H ⟶ H'} {Ψ' : L ⟶ L'} {G : 𝒟 ⥤ 𝒞} {τ : G ⋙ H ⟶ L} {τ' : G ⋙ H' ⟶ L'}
    (hH : ∀ X, Good H K X) (hG : ∀ {C X} (_ : K C) (u : C ⟶ G.obj X),
      ∃ (D : 𝒟) (g : C ⟶ G.obj D) (v : D ⟶ X), K' D ∧ g ≫ G.map v = u)
    (h : ∀ {C D}, K C → K' D → ∀ g : C ⟶ G.obj D,
      H.map g ≫ τ.app D ≫ Ψ'.app D = Ψ.app C ≫ H'.map g ≫ τ'.app D) (X : 𝒟) :
    τ.app X ≫ Ψ'.app X = Ψ.app (G.obj X) ≫ τ'.app X := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨C, u, z, hC, rfl⟩ := (hH _).1 x
  obtain ⟨D, g, v, hD, rfl⟩ := hG hC u
  refine ConcreteCategory.congr_hom (?_ : H.map (g ≫ G.map v) ≫ τ.app X ≫ Ψ'.app X =
    H.map (g ≫ G.map v) ≫ Ψ.app (G.obj X) ≫ τ'.app X) z
  have h₁ : H.map (G.map v) ≫ τ.app X = τ.app D ≫ L.map v := τ.naturality v
  have h₂ : H'.map (G.map v) ≫ τ'.app X = τ'.app D ≫ L'.map v := τ'.naturality v
  rw [Ψ.naturality_assoc, H.map_comp, H'.map_comp, Category.assoc, Category.assoc, h₂,
    reassoc_of% h₁, Ψ'.naturality, ← reassoc_of% h hC hD g]

end SatakeTheory.MainEquivalence
