import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FramedEmbedding
import Canon.Other.Proofs.HigherCategory.Quasicategory.CoherentNerveMaps
import Mathlib.Topology.Sets.Opens

/-!
# Discs and open subsets of a framed manifold

The open subsets of a space form a coloured operad, a tuple mapping to a set containing its
members disjointly. Adjoined to little discs by the framed embeddings of discs into the open
subsets, its category of operators carries the comparison between an algebra over little discs and
its topological chiral homology on all open subsets.
-/

open CategoryTheory MonoidalCategory Opposite

namespace Canon

/-- A finite tuple of open subsets of a space: an object of the category of operators of the
operad of open subsets.

-/
structure OpenTuple (X : Type) [TopologicalSpace X] where
  /-- The finite pointed set indexing the tuple. -/
  index : SegalGamma
  /-- The members of the tuple. -/
  member : Fin index.card → TopologicalSpace.Opens X

namespace OpenTuple

variable {X : Type} [TopologicalSpace X]

/-- A map of pointed sets is a map of tuples when each member with a target is contained in it
and two members with the same target are disjoint. -/
def IsIncluded (U V : OpenTuple X) (f : U.index ⟶ V.index) : Prop :=
  (∀ i j, f.toFun i = some j → U.member i ≤ V.member j) ∧
    ∀ i i' j, i ≠ i' → f.toFun i = some j → f.toFun i' = some j →
      Disjoint (U.member i) (U.member i')

theorem isIncluded_id (U : OpenTuple X) : IsIncluded U U (𝟙 U.index) :=
  ⟨fun i j h ↦ by obtain rfl : i = j := Option.some.inj h; exact le_rfl,
    fun i i' j hne h h' ↦ absurd ((Option.some.inj h).trans (Option.some.inj h').symm) hne⟩

theorem IsIncluded.comp {U V W : OpenTuple X} {f : U.index ⟶ V.index} {g : V.index ⟶ W.index}
    (hf : IsIncluded U V f) (hg : IsIncluded V W g) : IsIncluded U W (f ≫ g) := by
  refine ⟨fun i j h ↦ ?_, fun i i' j hne h h' ↦ ?_⟩
  · obtain ⟨k, hk, hj⟩ := Option.bind_eq_some_iff.1 h
    exact (hf.1 i k hk).trans (hg.1 k j hj)
  · obtain ⟨k, hk, hj⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨k', hk', hj'⟩ := Option.bind_eq_some_iff.1 h'
    by_cases hkk : k = k'
    · subst hkk
      exact hf.2 i i' k hne hk hk'
    · exact (hg.2 k k' j hkk hj hj').mono (hf.1 i k hk) (hf.1 i' k' hk')

instance : Category (OpenTuple X) where
  Hom U V := {f : U.index ⟶ V.index // IsIncluded U V f}
  id U := ⟨𝟙 U.index, isIncluded_id U⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

end OpenTuple

namespace RectilinearFamily

variable {n : ℕ} {X Y Z : SegalGamma} {l l' : ℕ}

/-- The family of one disc given by the member `i` of a family. -/
def single (f : RectilinearFamily n X Y l) (i : Fin X.card) :
    RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) l where
  map := 𝟙 _
  centre _ := f.centre i
  radius _ := f.radius i
  radius_pos _ s := f.radius_pos i s
  inside _ s _ := by
    by_cases h : f.map.toFun i = none
    · simp [f.centre_of_none i h, f.radius_of_none i h]
    · exact f.inside i s h
  separated a b _ h _ := absurd (Subsingleton.elim (α := Fin 1) a b) h
  centre_of_none _ h := (Option.some_ne_none _ h).elim
  radius_of_none _ h := (Option.some_ne_none _ h).elim
  radius_of_dim_zero h _ := f.radius_of_dim_zero h i

theorem isActive_single (f : RectilinearFamily n X Y l) (i : Fin X.card) :
    (f.single i).IsActive :=
  fun _ ↦ Option.some_ne_none _

theorem single_id (i : Fin X.card) : (id n X l).single i = id n (SegalGamma.mk 1) l :=
  rfl

theorem single_comp (f : RectilinearFamily n X Y l) (g : RectilinearFamily n Y Z l)
    {i : Fin X.card} {j : Fin Y.card} (hi : f.map.toFun i = some j) (hj : g.map.toFun j ≠ none) :
    (f.comp g).single i = (f.single i).comp (g.single j) := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hj
  refine RectilinearFamily.ext (Category.comp_id _).symm (funext fun a ↦ ?_) (funext fun a ↦ ?_)
  · ext1 s
    simp [single, comp, compCentre, hi, hc, CategoryStruct.id]
  · ext1 s
    simp [single, comp, compRadius, hi, hc, CategoryStruct.id]

theorem single_comap (f : RectilinearFamily n X Y l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) (i : Fin X.card) :
    (f.comap u).single i = (f.single i).comap u :=
  rfl

end RectilinearFamily

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An `l`-simplex of the space of maps from a tuple of discs to a tuple of open subsets of `M`
in the simplicial category of operators: a map of pointed sets and, for each open subset, an
operation from the discs over it, that is an `l`-simplex of the space of framed embeddings of their
disjoint union into it.


-/
structure DiscsInOpens (M : FramedSubmanifold n E) (X : SegalGamma) (U : OpenTuple M.carrier)
    (l : ℕ) where
  /-- The map of finite pointed sets. -/
  map : X ⟶ U.index
  /-- The framed embeddings of the discs which have a target. -/
  disc : ∀ i, map.toFun i ≠ none → FramedEmbeddingFamily M 1 l
  inside : ∀ i (h : map.toFun i ≠ none) j, map.toFun i = some j →
    ∀ x s, (disc i h).toFun 0 x s ∈ U.member j
  disjoint : ∀ i i' (h : map.toFun i ≠ none) (h' : map.toFun i' ≠ none), i ≠ i' →
    map.toFun i = map.toFun i' → ∀ x y s, (disc i h).toFun 0 x s ≠ (disc i' h').toFun 0 y s

namespace DiscsInOpens

variable {M : FramedSubmanifold n E} {X Y : SegalGamma} {U V : OpenTuple M.carrier} {l l' : ℕ}

theorem ext {d d' : DiscsInOpens M X U l} (h : d.map = d'.map)
    (hd : ∀ i h₁ h₂, d.disc i h₁ = d'.disc i h₂) : d = d' := by
  obtain ⟨m, e, _, _⟩ := d
  obtain ⟨m', e', _, _⟩ := d'
  obtain rfl : m = m' := h
  obtain rfl : e = e' := funext fun i ↦ funext fun hi ↦ hd i hi hi
  rfl

theorem exists_of_comp_ne_none {Z : SegalGamma} {f : X ⟶ Y} {g : Y ⟶ Z} {i : Fin X.card}
    (h : (f ≫ g).toFun i ≠ none) : ∃ j, f.toFun i = some j ∧ g.toFun j ≠ none := by
  rcases hi : f.toFun i with - | j
  · exact absurd (show (f.toFun i).bind g.toFun = none by rw [hi]; rfl) h
  · exact ⟨j, rfl, fun hj ↦ h (show (f.toFun i).bind g.toFun = none by rw [hi]; exact hj)⟩

theorem isSome_of_comp_ne_none {Z : SegalGamma} {f : X ⟶ Y} {g : Y ⟶ Z} {i : Fin X.card}
    (h : (f ≫ g).toFun i ≠ none) : (f.toFun i).isSome := by
  obtain ⟨j, hj, -⟩ := exists_of_comp_ne_none h
  rw [hj]
  rfl

theorem ne_none_of_comp_ne_none {Z : SegalGamma} {f : X ⟶ Y} {g : Y ⟶ Z} {i : Fin X.card}
    (h : (f ≫ g).toFun i ≠ none) :
    g.toFun ((f.toFun i).get (isSome_of_comp_ne_none h)) ≠ none := by
  obtain ⟨j, hj, hg⟩ := exists_of_comp_ne_none h
  simp only [hj, Option.get_some]
  exact hg

theorem disjoint_precomp (d : DiscsInOpens M Y U l) (f : RectilinearFamily n X Y l)
    {i i' : Fin X.card} (h : (f.map ≫ d.map).toFun i ≠ none)
    (h' : (f.map ≫ d.map).toFun i' ≠ none) (hne : i ≠ i')
    (he : (f.map ≫ d.map).toFun i = (f.map ≫ d.map).toFun i') (x y : Disc n)
    (s : TopologicalSimplex l) :
    ((d.disc ((f.map.toFun i).get (isSome_of_comp_ne_none h)) (ne_none_of_comp_ne_none h)).precomp
      (X := SegalGamma.mk 1) (Y := SegalGamma.mk 1) (f.single i) (f.isActive_single i)).toFun 0 x s ≠
    ((d.disc ((f.map.toFun i').get (isSome_of_comp_ne_none h')) (ne_none_of_comp_ne_none h')).precomp
      (X := SegalGamma.mk 1) (Y := SegalGamma.mk 1) (f.single i') (f.isActive_single i')).toFun
        0 y s := fun heq ↦ by
    obtain ⟨k, hk, -⟩ := exists_of_comp_ne_none h
    obtain ⟨k', hk', -⟩ := exists_of_comp_ne_none h'
    have hkk : d.map.toFun k = d.map.toFun k' := by
      have he' : (f.map.toFun i).bind d.map.toFun = (f.map.toFun i').bind d.map.toFun := he
      simpa [hk, hk'] using he'
    by_cases hk_eq : k = k'
    · subst hk_eq
      have hf : f.map.toFun i = f.map.toFun i' := hk.trans hk'.symm
      change (d.disc _ _).toFun ((f.single i).target (f.isActive_single i) 0) _ s =
        (d.disc _ _).toFun ((f.single i').target (f.isActive_single i') 0) _ s at heq
      simp only [hk, hk', Option.get_some] at heq
      have := (d.disc k _).injective s (a₁ := (0, (f.single i).embed (f.isActive_single i) 0 x s))
        (a₂ := (0, (f.single i').embed (f.isActive_single i') 0 y s)) heq
      have h0 : f.centre i s + f.radius i s • x.1 = f.centre i' s + f.radius i' s • y.1 :=
        congrArg (fun p : Fin 1 × Disc n ↦ (p.2 : EuclideanSpace ℝ (Fin n))) this
      have hsep := f.separated i i' s hne (by rw [hk]; exact Option.some_ne_none _) hf
      have h₁ : dist (f.centre i s) (f.centre i s + f.radius i s • x.1) < f.radius i s := by
        rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos (f.radius_pos i s)]
        nlinarith [f.radius_pos i s, mem_ball_zero_iff.1 x.2]
      have h₂ : dist (f.centre i' s + f.radius i' s • y.1) (f.centre i' s) < f.radius i' s := by
        rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (f.radius_pos i' s)]
        nlinarith [f.radius_pos i' s, mem_ball_zero_iff.1 y.2]
      rw [← h0] at h₂
      linarith [dist_triangle (f.centre i s) (f.centre i s + f.radius i s • x.1) (f.centre i' s)]
    · refine d.disjoint _ _ (ne_none_of_comp_ne_none h) (ne_none_of_comp_ne_none h') ?_ ?_ _ _ s heq
      · simpa [hk, hk'] using hk_eq
      · simpa [hk, hk'] using hkk

theorem disjoint_postcomp (d : DiscsInOpens M X U l) (φ : U ⟶ V) {i i' : Fin X.card}
    (h : (d.map ≫ φ.1).toFun i ≠ none) (h' : (d.map ≫ φ.1).toFun i' ≠ none) (hne : i ≠ i')
    (he : (d.map ≫ φ.1).toFun i = (d.map ≫ φ.1).toFun i') (x y : Disc n)
    (s : TopologicalSimplex l) :
    (d.disc i (Option.isSome_iff_ne_none.1 (isSome_of_comp_ne_none h))).toFun 0 x s ≠
      (d.disc i' (Option.isSome_iff_ne_none.1 (isSome_of_comp_ne_none h'))).toFun 0 y s :=
  fun heq ↦ by
    obtain ⟨k, hk, hkn⟩ := exists_of_comp_ne_none h
    obtain ⟨k', hk', -⟩ := exists_of_comp_ne_none h'
    by_cases hkk : k = k'
    · exact d.disjoint i i' _ _ hne (hk.trans ((congrArg some hkk).trans hk'.symm)) x y s heq
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hkn
      have he' : (d.map.toFun i).bind φ.1.toFun = (d.map.toFun i').bind φ.1.toFun := he
      rw [hk, hk'] at he'
      have hc' : φ.1.toFun k' = some c := he'.symm.trans hc
      exact Set.disjoint_left.1 (TopologicalSpace.Opens.coe_disjoint.2 (φ.2.2 k k' c hkk hc hc'))
        (d.inside i _ k hk x s) (heq ▸ d.inside i' _ k' hk' y s)

/-- Composition with rectilinear embeddings of discs.


-/
noncomputable def precomp (d : DiscsInOpens M Y U l) (f : RectilinearFamily n X Y l) :
    DiscsInOpens M X U l where
  map := f.map ≫ d.map
  disc i h :=
    (d.disc ((f.map.toFun i).get (isSome_of_comp_ne_none h)) (ne_none_of_comp_ne_none h)).precomp
      (X := SegalGamma.mk 1) (Y := SegalGamma.mk 1) (f.single i) (f.isActive_single i)
  inside i h j hj x s := by
    refine d.inside _ (ne_none_of_comp_ne_none h) j ?_ _ s
    obtain ⟨k, hk, hk'⟩ := Option.bind_eq_some_iff.1 hj
    simp only [hk, Option.get_some]
    exact hk'
  disjoint _ _ h h' hne he x y s := disjoint_precomp d f h h' hne he x y s

/-- Composition with a map of tuples of open subsets: the discs stay and their targets are
composed. -/
noncomputable def postcomp (d : DiscsInOpens M X U l) (φ : U ⟶ V) : DiscsInOpens M X V l where
  map := d.map ≫ φ.1
  disc i h := d.disc i (Option.isSome_iff_ne_none.1 (isSome_of_comp_ne_none h))
  inside i h j hj x s := by
    obtain ⟨k, hk, hk'⟩ := Option.bind_eq_some_iff.1 hj
    exact φ.2.1 k j hk' (d.inside i _ k hk x s)
  disjoint _ _ h h' hne he x y s := disjoint_postcomp d φ h h' hne he x y s

/-- The family pulled back along a continuous map of simplices. -/
noncomputable def comap (d : DiscsInOpens M X U l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) : DiscsInOpens M X U l' where
  map := d.map
  disc i h := (d.disc i h).comap u
  inside i h j hj x s := d.inside i h j hj x (u s)
  disjoint i i' h h' hne he x y s := d.disjoint i i' h h' hne he x y (u s)

theorem precomp_id (d : DiscsInOpens M X U l) : d.precomp (RectilinearFamily.id n X l) = d :=
  DiscsInOpens.ext (Category.id_comp _) fun i _ _ ↦
    FramedEmbeddingFamily.precomp_id (X := SegalGamma.mk 1) _

theorem precomp_precomp {Z : SegalGamma} (d : DiscsInOpens M Z U l)
    (g : RectilinearFamily n Y Z l) (f : RectilinearFamily n X Y l) :
    (d.precomp g).precomp f = d.precomp (f.comp g) := by
  refine DiscsInOpens.ext (Category.assoc _ _ _).symm fun i h₁ h₂ ↦ ?_
  obtain ⟨j, hj, hj'⟩ := exists_of_comp_ne_none h₁
  obtain ⟨c, hc, -⟩ := exists_of_comp_ne_none hj'
  have hcomp : (f.comp g).map.toFun i = some c := by
    show (f.map.toFun i).bind g.map.toFun = some c
    rw [hj]
    exact hc
  simp only [precomp, hj, hcomp, hc, Option.get_some]
  rw [FramedEmbeddingFamily.precomp_precomp]
  congr 1
  exact (f.single_comp g hj (by rw [hc]; exact Option.some_ne_none _)).symm

theorem postcomp_id (d : DiscsInOpens M X U l) : d.postcomp (𝟙 U) = d :=
  DiscsInOpens.ext (Category.comp_id _) fun _ _ _ ↦ rfl

theorem postcomp_postcomp {W : OpenTuple M.carrier} (d : DiscsInOpens M X U l) (φ : U ⟶ V)
    (ψ : V ⟶ W) : (d.postcomp φ).postcomp ψ = d.postcomp (φ ≫ ψ) :=
  DiscsInOpens.ext (Category.assoc _ _ _) fun _ _ _ ↦ rfl

theorem precomp_postcomp (d : DiscsInOpens M Y U l) (f : RectilinearFamily n X Y l) (φ : U ⟶ V) :
    (d.precomp f).postcomp φ = (d.postcomp φ).precomp f :=
  DiscsInOpens.ext (Category.assoc _ _ _) fun _ _ _ ↦ rfl

end DiscsInOpens

/-- An object of the category of discs and open subsets of `M`: a family of discs or a tuple of
open subsets. -/
def DiscsAndOpens (M : FramedSubmanifold n E) : Type := SegalGamma ⊕ OpenTuple M.carrier

/-- A family of discs or a tuple of open subsets as an object. -/
def DiscsAndOpens.of {M : FramedSubmanifold n E} (x : SegalGamma ⊕ OpenTuple M.carrier) :
    DiscsAndOpens M := x

/-- The family of discs or tuple of open subsets under an object. -/
def DiscsAndOpens.obj {M : FramedSubmanifold n E} (x : DiscsAndOpens M) :
    SegalGamma ⊕ OpenTuple M.carrier := x

/-- An `l`-simplex of a space of maps in the cylinder over little discs and the operad of open
subsets of `M`: rectilinear families between families of discs, discs in opens from discs to
tuples, maps of tuples between tuples, and nothing from tuples to discs.


-/
inductive DiscsAndOpensHom (M : FramedSubmanifold n E) :
    SegalGamma ⊕ OpenTuple M.carrier → SegalGamma ⊕ OpenTuple M.carrier → ℕ → Type
  | discs {X Y : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l) :
      DiscsAndOpensHom M (.inl X) (.inl Y) l
  | embedding {X : SegalGamma} {U : OpenTuple M.carrier} {l : ℕ} (d : DiscsInOpens M X U l) :
      DiscsAndOpensHom M (.inl X) (.inr U) l
  | opens {U V : OpenTuple M.carrier} {l : ℕ} (φ : U ⟶ V) :
      DiscsAndOpensHom M (.inr U) (.inr V) l

namespace DiscsAndOpensHom

variable {M : FramedSubmanifold n E} {X Y Z W : SegalGamma ⊕ OpenTuple M.carrier} {l l' : ℕ}

/-- The identity of an object. -/
def id (M : FramedSubmanifold n E) :
    ∀ (X : SegalGamma ⊕ OpenTuple M.carrier) (l : ℕ), DiscsAndOpensHom M X X l
  | .inl X, l => .discs (RectilinearFamily.id n X l)
  | .inr U, _ => .opens (𝟙 U)

/-- Composition in the cylinder: the two compositions on the sides and the two actions on the
families of discs in opens. -/
noncomputable def comp : ∀ {X Y Z : SegalGamma ⊕ OpenTuple M.carrier},
    DiscsAndOpensHom M X Y l → DiscsAndOpensHom M Y Z l → DiscsAndOpensHom M X Z l
  | _, _, _, .discs f, .discs g => .discs (f.comp g)
  | _, _, _, .discs f, .embedding d => .embedding (d.precomp f)
  | _, _, _, .embedding d, .opens φ => .embedding (d.postcomp φ)
  | _, _, _, .opens φ, .opens ψ => .opens (φ ≫ ψ)

/-- The pullback along a continuous map of simplices. -/
noncomputable def comap (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    ∀ {X Y : SegalGamma ⊕ OpenTuple M.carrier},
      DiscsAndOpensHom M X Y l → DiscsAndOpensHom M X Y l'
  | _, _, .discs f => .discs (f.comap u)
  | _, _, .embedding d => .embedding (d.comap u)
  | _, _, .opens φ => .opens φ

theorem comap_comp (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (f : DiscsAndOpensHom M X Y l) (g : DiscsAndOpensHom M Y Z l) :
    (f.comp g).comap u = (f.comap u).comp (g.comap u) := by
  cases f <;> cases g
  · exact congrArg DiscsAndOpensHom.discs (RectilinearFamily.comap_comp _ _ u)
  · exact congrArg DiscsAndOpensHom.embedding (DiscsInOpens.ext rfl fun _ _ _ ↦ rfl)
  · exact congrArg DiscsAndOpensHom.embedding (DiscsInOpens.ext rfl fun _ _ _ ↦ rfl)
  · rfl

theorem id_comp (f : DiscsAndOpensHom M X Y l) : (id M X l).comp f = f := by
  cases f <;> simp [comp, id, RectilinearFamily.id_comp, DiscsInOpens.precomp_id]

theorem comp_id (f : DiscsAndOpensHom M X Y l) : f.comp (id M Y l) = f := by
  cases f <;> simp [comp, id, RectilinearFamily.comp_id, DiscsInOpens.postcomp_id]

theorem comp_assoc (f : DiscsAndOpensHom M X Y l) (g : DiscsAndOpensHom M Y Z l)
    (h : DiscsAndOpensHom M Z W l) : (f.comp g).comp h = f.comp (g.comp h) := by
  cases f <;> cases g <;> cases h <;>
    simp [comp, RectilinearFamily.comp_assoc, DiscsInOpens.precomp_precomp,
      DiscsInOpens.postcomp_postcomp, DiscsInOpens.precomp_postcomp]

end DiscsAndOpensHom

namespace DiscsAndOpens

variable {M : FramedSubmanifold n E}

/-- The simplicial set of maps in the cylinder over little discs and open subsets: in each degree
the families over the simplex, with the faces and degeneracies given by restricting them.


-/
noncomputable def homSpace (M : FramedSubmanifold n E) (X Y : SegalGamma ⊕ OpenTuple M.carrier) :
    SSet.{0} where
  obj L := DiscsAndOpensHom M X Y L.unop.len
  map u := ↾DiscsAndOpensHom.comap (TopologicalSimplex.map u.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change DiscsAndOpensHom.comap _ f = f
    rw [unop_id, TopologicalSimplex.map_id]
    cases f <;> rfl
  map_comp u v := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change DiscsAndOpensHom.comap _ f = DiscsAndOpensHom.comap _ (DiscsAndOpensHom.comap _ f)
    rw [unop_comp, TopologicalSimplex.map_comp]
    cases f <;> rfl

theorem comap_id (X : SegalGamma ⊕ OpenTuple M.carrier) {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (DiscsAndOpensHom.id M X l).comap u = DiscsAndOpensHom.id M X l' := by
  cases X <;> rfl

noncomputable instance : EnrichedCategory SSet.{0} (DiscsAndOpens M) where
  Hom X Y := homSpace M X.obj Y.obj
  id X :=
    { app := fun L ↦ ↾fun _ ↦ DiscsAndOpensHom.id M X.obj L.unop.len
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        (comap_id X.obj _).symm }
  comp _ _ _ :=
    { app := fun _ ↦ ↾fun p ↦ DiscsAndOpensHom.comp p.1 p.2
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        (DiscsAndOpensHom.comap_comp _ p.1 p.2).symm }
  id_comp _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    DiscsAndOpensHom.id_comp f)
  comp_id _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    DiscsAndOpensHom.comp_id f)
  assoc _ _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    DiscsAndOpensHom.comp_assoc p.1 p.2.1 p.2.2)

/-- The cylinder (collage) of the framed embeddings of little discs into open subsets of `M`: the
coherent nerve of the category with the families of discs and the tuples of open subsets as
objects, on each of these the category of operators of its operad, from discs to tuples the framed
embeddings, and no maps from tuples to discs.


-/
noncomputable def nerve (M : FramedSubmanifold n E) : SSet.{0} :=
  SimplicialNerve (ForgetEnrichment SSet.{0} (DiscsAndOpens M))

/-- The finite pointed set under an object. -/
def index : SegalGamma ⊕ OpenTuple M.carrier → SegalGamma
  | .inl X => X
  | .inr U => U.index

/-- The map of pointed sets under a simplex of maps. -/
def indexMap : ∀ {X Y : SegalGamma ⊕ OpenTuple M.carrier} {l : ℕ},
    DiscsAndOpensHom M X Y l → (index X ⟶ index Y)
  | _, _, _, .discs f => f.map
  | _, _, _, .embedding d => d.map
  | _, _, _, .opens φ => φ.1

/-- The projection of the cylinder to finite pointed sets, on each side that of the operad.

-/
noncomputable def toGamma (M : FramedSubmanifold n E) :
    CoherentProjection (DiscsAndOpens M) SegalGamma where
  obj X := index X.obj
  map f := indexMap f
  map_restrict u f := by
    cases f <;> rfl
  map_id X L := by
    rcases X with X | U <;> rfl
  map_comp f g := by
    change indexMap (DiscsAndOpensHom.comp f g) = indexMap f ≫ indexMap g
    cases f <;> cases g <;> rfl

/-- The tuples of open subsets inside discs and open subsets. -/
noncomputable def ofOpens (M : FramedSubmanifold n E) :
    CoherentInclusion (DiscsAndOpens M) (OpenTuple M.carrier) where
  obj U := DiscsAndOpens.of (.inr U)
  map φ _ := DiscsAndOpensHom.opens φ
  map_restrict _ _ _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

end DiscsAndOpens

end Canon
