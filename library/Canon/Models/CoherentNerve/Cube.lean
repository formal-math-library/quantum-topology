import Mathlib.AlgebraicTopology.SimplicialNerve

universe u

namespace Canon.Models.CoherentNerve

open CategoryTheory SimplicialCategory

variable {J : Type u} [LinearOrder J]

/-- The interior of a path from `i` to `j`: its points strictly between `i` and `j`. -/
def pathInterior {i j : J} (f : SimplicialThickening.Path i j) : Set (Set.Ioo i j) :=
  {t | t.1 ∈ f.I}

/-- The path from `i` to `j` with a given set of interior points. -/
def pathOfInterior {i j : J} (h : i ≤ j) (S : Set (Set.Ioo i j)) :
    SimplicialThickening.Path i j where
  I := {i, j} ∪ Subtype.val '' S
  left := Or.inl (Or.inl rfl)
  right := Or.inl (Or.inr rfl)
  left_le k hk := by
    rcases hk with (rfl | rfl) | ⟨t, -, rfl⟩
    exacts [le_rfl, h, t.2.1.le]
  le_right k hk := by
    rcases hk with (rfl | rfl) | ⟨t, -, rfl⟩
    exacts [h, le_rfl, t.2.2.le]

/-- A point strictly between `i` and `j` lies on `pathOfInterior h S` exactly when it is in
`S`. -/
lemma mem_pathOfInterior {i j : J} (h : i ≤ j) (S : Set (Set.Ioo i j)) (t : Set.Ioo i j) :
    t.1 ∈ (pathOfInterior h S).I ↔ t ∈ S := by
  constructor
  · rintro ((h' | h') | ⟨s, hs, hst⟩)
    · exact absurd h' t.2.1.ne'
    · exact absurd h' t.2.2.ne
    · rwa [← Subtype.ext hst]
  · intro ht
    exact Or.inr ⟨t, ht, rfl⟩

/-- The interior of the path with interior `S` is `S`. -/
lemma pathInterior_pathOfInterior {i j : J} (h : i ≤ j) (S : Set (Set.Ioo i j)) :
    pathInterior (pathOfInterior h S) = S :=
  Set.ext fun t => mem_pathOfInterior h S t

/-- A path is recovered from its interior by adding the end points. -/
lemma pathOfInterior_pathInterior {i j : J} (h : i ≤ j) (f : SimplicialThickening.Path i j) :
    pathOfInterior h (pathInterior f) = f := by
  ext k
  constructor
  · rintro ((rfl | rfl) | ⟨t, ht, rfl⟩)
    exacts [f.left, f.right, ht]
  · intro hk
    rcases (f.left_le k hk).lt_or_eq with hik | rfl
    · rcases (f.le_right k hk).lt_or_eq with hkj | rfl
      · exact Or.inr ⟨⟨k, hik, hkj⟩, hk, rfl⟩
      · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)

/-- Any two morphisms between the same two paths are equal: the category of paths is thin. -/
lemma pathHom_ext {i j : J} {f g : SimplicialThickening.Path i j} (φ ψ : f ⟶ g) : φ = ψ :=
  InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- Taking the interior, as a functor from the category of paths to the power set of
`Set.Ioo i j`. -/
def pathInteriorFunctor (i j : J) :
    SimplicialThickening.Path i j ⥤ Set (Set.Ioo i j) where
  obj := pathInterior
  map {f g} φ := homOfLE fun t ht => φ.hom.1.1 ht

/-- Adding the end points, as a functor from the power set of `Set.Ioo i j` to the category of
paths from `i` to `j`. -/
def pathOfInteriorFunctor {i j : J} (h : i ≤ j) :
    Set (Set.Ioo i j) ⥤ SimplicialThickening.Path i j where
  obj := pathOfInterior h
  map {S T} φ := InducedCategory.homMk (homOfLE (Set.union_subset_union_right _
    (Set.image_mono (leOfHom φ))))

/-- An isomorphism of categories gives an isomorphism of nerves. -/
def nerveIsoOfInverse {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
    (G : D ⥤ C) (h₁ : F ⋙ G = 𝟭 C) (h₂ : G ⋙ F = 𝟭 D) : nerve C ≅ nerve D where
  hom := nerveMap F
  inv := nerveMap G
  hom_inv_id := by
    change nerveMap (F ⋙ G) = _
    rw [h₁]
    rfl
  inv_hom_id := by
    change nerveMap (G ⋙ F) = _
    rw [h₂]
    rfl

/-- The nerve of the category of paths from `i` to `j` (`i ≤ j`) is isomorphic to the nerve of
the power set of `Set.Ioo i j`, the cube of HTT 1.1.5.10. -/
def pathNerveIso {i j : J} (h : i ≤ j) :
    nerve (SimplicialThickening.Path i j) ≅ nerve (Set (Set.Ioo i j)) :=
  nerveIsoOfInverse (pathInteriorFunctor i j) (pathOfInteriorFunctor h)
    (CategoryTheory.Functor.ext (fun (f : SimplicialThickening.Path i j) =>
      pathOfInterior_pathInterior h f) (fun _ _ _ => pathHom_ext _ _))
    (CategoryTheory.Functor.ext (fun (S : Set (Set.Ioo i j)) =>
      pathInterior_pathOfInterior h S) (fun _ _ _ => Subsingleton.elim _ _))

/-- The mapping space from `a` to `b` in Mathlib's simplicial thickening of a linear order
(`a ≤ b`) is the cube on the points strictly between them: HTT 1.1.5.10's identification of
`Map_{ℭ[Δⁿ]}(0, n)` with `(Δ¹)^{1,…,n−1}`. -/
def thickeningHomIso (a b : SimplicialThickening J) (h : a.as ≤ b.as) :
    sHom a b ≅ nerve (Set (Set.Ioo a.as b.as)) :=
  pathNerveIso h

end Canon.Models.CoherentNerve
