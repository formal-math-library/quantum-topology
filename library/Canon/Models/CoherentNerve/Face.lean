import Canon.Models.CoherentNerve.Cube

universe u

namespace Canon.Models.CoherentNerve

open CategoryTheory SimplicialCategory

variable {J K : Type u} [LinearOrder J] [LinearOrder K]

/-- The pullback of a path from `f a` to `f b` along an order embedding `f`: a path from `a` to
`b`. -/
def pathComap (f : J ↪o K) {a b : J} (p : SimplicialThickening.Path (f a) (f b)) :
    SimplicialThickening.Path a b where
  I := f ⁻¹' p.I
  left := p.left
  right := p.right
  left_le _ hk := f.le_iff_le.1 (p.left_le _ hk)
  le_right _ hk := f.le_iff_le.1 (p.le_right _ hk)

/-- Pulling back paths along an order embedding, as a functor. -/
def pathComapFunctor (f : J ↪o K) (a b : SimplicialThickening J) :
    (SimplicialThickening.mk (f a.as) ⟶ SimplicialThickening.mk (f b.as)) ⥤ (a ⟶ b) where
  obj := pathComap f
  map φ := InducedCategory.homMk (homOfLE (Set.preimage_mono φ.hom.1.1))

/-- Pushing paths forward along an order embedding `f`, then pulling them back, is the identity on
paths from `a` to `b`; no hypothesis on the image of `f`. -/
lemma functorMap_comp_pathComapFunctor (f : J ↪o K) (a b : SimplicialThickening J) :
    SimplicialThickening.functorMap (f : J →o K) a b ⋙ pathComapFunctor f a b = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => SimplicialThickening.Path.ext
    (Set.preimage_image_eq _ f.injective)) (fun _ _ _ => pathHom_ext _ _)

/-- The other composite: pulling back, then pushing forward, is the identity on paths from
`f a` to `f b` when `[f a, f b]` lies in the image of `f`. -/
lemma pathComapFunctor_comp_functorMap (f : J ↪o K) (a b : SimplicialThickening J)
    (hf : ∀ k, f a.as ≤ k → k ≤ f b.as → k ∈ Set.range f) :
    pathComapFunctor f a b ⋙ SimplicialThickening.functorMap (f : J →o K) a b = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun p => SimplicialThickening.Path.ext
    (Set.image_preimage_eq_of_subset fun k hk => hf k (p.left_le k hk) (p.le_right k hk)))
    (fun _ _ _ => pathHom_ext _ _)

/-- The map of mapping spaces `Map(a, b) ⟶ Map(f a, f b)` of Mathlib's thickening functor of an
order embedding `f` is an isomorphism when `[f a, f b]` lies in the image of `f`: the second
observation in the proof of HTT 1.1.5.10. -/
def thickeningFaceIso (f : J ↪o K) (a b : SimplicialThickening J)
    (hf : ∀ k, f a.as ≤ k → k ≤ f b.as → k ∈ Set.range f) :
    sHom a b ≅ sHom (SimplicialThickening.mk (f a.as)) (SimplicialThickening.mk (f b.as)) :=
  nerveIsoOfInverse _ _ (functorMap_comp_pathComapFunctor f a b)
    (pathComapFunctor_comp_functorMap f a b hf)

/-- The isomorphism `thickeningFaceIso` is the map of the thickening functor of `f` on mapping
spaces. -/
lemma thickeningFaceIso_hom (f : J ↪o K) (a b : SimplicialThickening J)
    (hf : ∀ k, f a.as ≤ k → k ≤ f b.as → k ∈ Set.range f) :
    (thickeningFaceIso f a b hf).hom =
      (SimplicialThickening.functor (f : J →o K)).map a b :=
  rfl

/-- For an inner horn `Λ[n, i]` and `a ≤ b` in `[n]` with `(a, b) ≠ (0, n)`, some face `j ≠ i`
contains the whole interval `[a, b]` (HTT, proof of 1.1.5.10). -/
lemma exists_face_of_ne {n : ℕ} {i : Fin (n + 1)} (h0 : 0 < i) (hn : i < Fin.last n)
    {a b : Fin (n + 1)} (hab : ¬ (a = 0 ∧ b = Fin.last n)) :
    ∃ j : Fin (n + 1), j ≠ i ∧ ∀ k, a ≤ k → k ≤ b → k ≠ j := by
  by_cases ha : a = 0
  · have hb : b ≠ Fin.last n := fun hb => hab ⟨ha, hb⟩
    refine ⟨Fin.last n, hn.ne', fun k _ hk => ?_⟩
    exact (lt_of_le_of_lt hk (Fin.lt_last_iff_ne_last.2 hb)).ne
  · refine ⟨0, h0.ne, fun k hk _ => ?_⟩
    exact (lt_of_lt_of_le (Fin.pos_iff_ne_zero.2 ha) hk).ne'

end Canon.Models.CoherentNerve
