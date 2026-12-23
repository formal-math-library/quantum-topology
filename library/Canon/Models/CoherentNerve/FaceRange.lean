import Canon.Models.CoherentNerve.Face

universe u

namespace Canon.Models.CoherentNerve

open CategoryTheory SimplicialCategory SSet

variable {J K : Type u} [LinearOrder J] [LinearOrder K]

/-- The chains of paths from `f a` to `f b` whose largest path lies in the image of `f`. -/
def pathsInRange (f : J ↪o K) (a b : SimplicialThickening J) :
    (nerve (SimplicialThickening.mk (f a.as) ⟶ SimplicialThickening.mk (f b.as))).Subcomplex where
  obj _ := {x | (x.obj (Fin.last _)).I ⊆ Set.range f}
  map _ x hx := fun _ hk => hx ((x.map (homOfLE (Fin.le_last _))).hom.1.1 hk)

/-- The image of `Map(a, b) ⟶ Map(f a, f b)` under Mathlib's thickening functor of an order
embedding `f` is the set of chains of paths visiting only the image of `f`. -/
theorem range_thickening_map (f : J ↪o K) (a b : SimplicialThickening J) :
    Subcomplex.range ((SimplicialThickening.functor (f : J →o K)).map a b) =
      pathsInRange f a b := by
  ext d x
  constructor
  · rintro ⟨y, rfl⟩
    rintro _ ⟨k, -, rfl⟩
    exact ⟨k, rfl⟩
  · intro hx
    refine ⟨(nerveMap (pathComapFunctor f a b)).app d x, ?_⟩
    refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext
      (Set.image_preimage_eq_of_subset fun t ht =>
        hx ((x.map (homOfLE (Fin.le_last k))).hom.1.1 ht))) (fun _ _ _ => pathHom_ext _ _)

/-- Mathlib's thickening functor of an order embedding `f` is a monomorphism on every mapping
space: pulling paths back along `f` is a left inverse. -/
theorem mono_thickening_map (f : J ↪o K) (a b : SimplicialThickening J) :
    Mono ((SimplicialThickening.functor (f : J →o K)).map a b) := by
  have h : (SimplicialThickening.functor (f : J →o K)).map a b ≫
      nerveMap (pathComapFunctor f a b) = 𝟙 _ := by
    change nerveMap (SimplicialThickening.functorMap (f : J →o K) a b ⋙
      pathComapFunctor f a b) = _
    rw [functorMap_comp_pathComapFunctor]
    rfl
  exact mono_of_mono_fac h

end Canon.Models.CoherentNerve
