import Canon.Lemmas.MainEquivalence.HighestParts.SummedTensorators
import Canon.Lemmas.SatakeTheory.Existence.SimpleTransformations

/-!
# Functors on a part of a semisimple category

Additive functors on a part of a semisimple category that contains the summands of its objects are
isomorphic if they agree on simple objects.

## Main result

* `MainEquivalence.nonempty_iso_of_simple`
-/

universe w v u v' u'

open CategoryTheory TensorCat

namespace MainEquivalence

/-- **Additive functors on a part of a semisimple category** are isomorphic when their values at
simple objects are, and scalars act in the same way. -/
theorem nonempty_iso_of_simple {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] {P : ObjectProperty C}
    (hP : ∀ {V W : C} (i : W ⟶ V) (r : V ⟶ W), i ≫ r = 𝟙 W → P V → P W) {D : Type u'}
    [Category.{v'} D] [Preadditive D] {F G : P.FullSubcategory ⥤ D} [F.Additive] [G.Additive]
    (h : ∀ V : P.FullSubcategory, Simple V.obj → Nonempty (F.obj V ≅ G.obj V))
    (hs : ∀ (V : P.FullSubcategory) (c : k) (t : F.obj V ⟶ G.obj V),
      F.map (P.homMk (c • 𝟙 V.obj)) ≫ t = t ≫ G.map (P.homMk (c • 𝟙 V.obj))) :
    Nonempty (F ≅ G) := by
  have hfin := IsLocallyFinite.finite_hom (k := k) (C := C)
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  let e (a : {a : SimpleClass C // P a.out}) : P.FullSubcategory := ⟨a.1.out, a.2⟩
  have he (V : P.FullSubcategory) : ∃ (n : ℕ) (p : Fin n → {a : SimpleClass C // P a.out})
      (i : ∀ j, e (p j) ⟶ V) (r : ∀ j, V ⟶ e (p j)), ∑ j, r j ≫ i j = 𝟙 V := by
    obtain ⟨d⟩ := nonempty_decomposition_out k V.obj
    refine ⟨d.n, fun j ↦ ⟨d.idx j, hP (d.ι j) (d.π j) (d.ι_π j) V.2⟩, fun j ↦ P.homMk (d.ι j),
      fun j ↦ P.homMk (d.π j), P.ι.map_injective ?_⟩
    rw [P.ι.map_sum]
    exact d.total
  obtain ⟨a, -⟩ := Functor.exists_iso_of_sums he (fun a ↦ (h (e a) inferInstance).some)
    fun {a b} f ↦ by
      by_cases hab : a = b
      · subst hab
        obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f.hom
        obtain rfl : P.homMk (c • 𝟙 _) = f := P.ι.map_injective hc
        exact hs _ _ _
      · obtain rfl : f = 0 := P.ι.map_injective
          (SimpleClass.homOrthogonal_out.eq_zero (fun h ↦ hab (Subtype.ext h)) f.hom)
        simp
  exact ⟨a⟩

end MainEquivalence
