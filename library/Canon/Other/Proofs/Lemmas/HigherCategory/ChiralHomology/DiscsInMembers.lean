import Canon.Other.Proofs.HigherCategory.SimplicialSpace.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscMap
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.TopologicalSimplexZero
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# Discs in framed members

An `l`-simplex of the space of maps from a finite set of discs to a tuple of framed members over
the `a`-simplex is a map of pointed sets, one map of parameters from the `l`-simplex to the
`a`-simplex and for each disc with a target a family of discs lying over it in its member, discs
with one target being disjoint. A member is tame when for every finite set of discs the discs over
one parameter include into all of them by a weak equivalence, as they do for a member over a point.
-/

open CategoryTheory Opposite Set Simplicial

namespace Canon

variable {n l l' : ℕ} {a b : SimplexCategory} {X X' Y Z : SegalGamma}

namespace RectilinearFamily

/-- Two members of a family with one target embed the disc disjointly. -/
theorem single_embed_ne (f : RectilinearFamily n X Y l) {i i' : Fin X.card} (hne : i ≠ i')
    (hi : f.map.toFun i ≠ none) (he : f.map.toFun i = f.map.toFun i') (x y : Disc n)
    (s : TopologicalSimplex l) :
    (f.single i).embed (f.isActive_single i) (0 : Fin 1) x s ≠
      (f.single i').embed (f.isActive_single i') (0 : Fin 1) y s := fun h ↦ by
  have hball : ∀ j (z : Disc n), f.centre j s + f.radius j s • z.1 ∈
      Metric.ball (f.centre j s) (f.radius j s) := fun j z ↦ by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (f.radius_pos j s)]
    exact mul_lt_of_lt_one_right (f.radius_pos j s) (mem_ball_zero_iff.1 z.2)
  have h' : f.centre i s + f.radius i s • x.1 = f.centre i' s + f.radius i' s • y.1 :=
    congrArg Subtype.val h
  refine Set.disjoint_left.1 (Metric.ball_disjoint_ball (f.separated i i' s hne hi he))
    (hball i x) ?_
  rw [h']
  exact hball i' y

end RectilinearFamily

/-- An `l`-simplex of the space of maps from a family of discs to a tuple of framed members over
the `a`-simplex: a map of pointed sets, a family of parameters in the `a`-simplex, the same for
all members, and for each disc with a target a family of discs lying in that member over it,
discs with one target having disjoint images. -/
structure DiscsInMembers (T : Fin Y.card → FramedMember n a) (X : SegalGamma) (l : ℕ) where
  /-- The map of finite pointed sets. -/
  map : X ⟶ Y
  /-- The parameters over which all the discs lie. -/
  base : C(TopologicalSimplex l, TopologicalSimplex a.len)
  /-- The discs which have a target. -/
  disc : ∀ i, map.toFun i ≠ none → DiscMap n l
  inside : ∀ i (h : map.toFun i ≠ none) j, map.toFun i = some j → (disc i h).LiesIn (T j) base
  disjoint : ∀ i i' (h : map.toFun i ≠ none) (h' : map.toFun i' ≠ none), i ≠ i' →
    map.toFun i = map.toFun i' → ∀ x y s, (disc i h).toFun x s ≠ (disc i' h').toFun y s

namespace DiscsInMembers

variable {T : Fin Y.card → FramedMember n a}

theorem ext {d d' : DiscsInMembers T X l} (h : d.map = d'.map) (hb : d.base = d'.base)
    (hd : ∀ i h₁ h₂, d.disc i h₁ = d'.disc i h₂) : d = d' := by
  obtain ⟨m, b, e, _, _⟩ := d
  obtain ⟨m', b', e', _, _⟩ := d'
  obtain rfl : m = m' := h
  obtain rfl : b = b' := hb
  obtain rfl : e = e' := funext fun i ↦ funext fun hi ↦ hd i hi hi
  rfl

/-- Composition with rectilinear embeddings of discs. -/
noncomputable def precomp (d : DiscsInMembers T X l) (f : RectilinearFamily n X' X l) :
    DiscsInMembers T X' l where
  map := f.map ≫ d.map
  base := d.base
  disc i h :=
    (d.disc ((f.map.toFun i).get (DiscsInOpens.isSome_of_comp_ne_none h))
      (DiscsInOpens.ne_none_of_comp_ne_none h)).precomp (f.single i) (f.isActive_single i)
  inside i h j hj := by
    refine (d.inside _ (DiscsInOpens.ne_none_of_comp_ne_none h) j ?_).precomp _ _
    obtain ⟨k, hk, hk'⟩ := Option.bind_eq_some_iff.1 hj
    simp only [hk, Option.get_some]
    exact hk'
  disjoint i i' h h' hne he x y s heq := by
    obtain ⟨k, hk, -⟩ := DiscsInOpens.exists_of_comp_ne_none h
    obtain ⟨k', hk', -⟩ := DiscsInOpens.exists_of_comp_ne_none h'
    have hkk : d.map.toFun k = d.map.toFun k' := by
      have he' : (f.map.toFun i).bind d.map.toFun = (f.map.toFun i').bind d.map.toFun := he
      simpa [hk, hk'] using he'
    simp only [DiscMap.precomp, hk, hk', Option.get_some] at heq
    by_cases hk_eq : k = k'
    · subst hk_eq
      exact f.single_embed_ne hne (by rw [hk]; exact Option.some_ne_none _) (hk.trans hk'.symm)
        x y s ((d.disc k _).injective s heq)
    · exact d.disjoint k k' _ _ hk_eq hkk _ _ s heq

/-- The discs pulled back along a continuous map of simplices. -/
noncomputable def comap (d : DiscsInMembers T X l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) : DiscsInMembers T X l' where
  map := d.map
  base := d.base.comp u
  disc i h := (d.disc i h).comap u
  inside i h j hj := (d.inside i h j hj).comap u
  disjoint i i' h h' hne he x y s := d.disjoint i i' h h' hne he x y (u s)

theorem comap_id (d : DiscsInMembers T X l) : d.comap (ContinuousMap.id _) = d :=
  rfl

theorem precomp_id (d : DiscsInMembers T X l) : d.precomp (RectilinearFamily.id n X l) = d :=
  DiscsInMembers.ext (Category.id_comp _) rfl fun _ _ _ ↦ DiscMap.precomp_id _

theorem precomp_precomp (d : DiscsInMembers T Z l) (g : RectilinearFamily n X Z l)
    (f : RectilinearFamily n X' X l) : (d.precomp g).precomp f = d.precomp (f.comp g) := by
  refine DiscsInMembers.ext (Category.assoc _ _ _).symm rfl fun i h₁ h₂ ↦ ?_
  obtain ⟨j, hj, hj'⟩ := DiscsInOpens.exists_of_comp_ne_none h₁
  obtain ⟨c, hc, -⟩ := DiscsInOpens.exists_of_comp_ne_none hj'
  have hcomp : (f.comp g).map.toFun i = some c := by
    show (f.map.toFun i).bind g.map.toFun = some c
    rw [hj]
    exact hc
  simp only [precomp, hj, hcomp, hc, Option.get_some]
  rw [DiscMap.precomp_precomp]
  congr 1
  exact (f.single_comp g hj (by rw [hc]; exact Option.some_ne_none _)).symm

theorem comap_precomp (d : DiscsInMembers T X l) (f : RectilinearFamily n X' X l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (d.precomp f).comap u = (d.comap u).precomp (f.comap u) :=
  DiscsInMembers.ext rfl rfl fun _ _ _ ↦ rfl

end DiscsInMembers

namespace FramedMember

/-- The space of finite sets of discs in a member, none of them forgotten. -/
noncomputable def discSpace (m : FramedMember n a) (X : SegalGamma) : SSet.{0} where
  obj L := {d : DiscsInMembers (Y := SegalGamma.mk 1) (fun _ ↦ m) X L.unop.len //
    ∀ i, d.map.toFun i ≠ none}
  map u := ↾fun d ↦ ⟨d.1.comap (TopologicalSimplex.map u.unop), d.2⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun d ↦ Subtype.ext <| by
    change d.1.comap _ = d.1
    rw [unop_id, TopologicalSimplex.map_id]
    rfl
  map_comp u v := ConcreteCategory.hom_ext _ _ fun d ↦ Subtype.ext <| by
    change d.1.comap _ = (d.1.comap _).comap _
    rw [unop_comp, TopologicalSimplex.map_comp]
    rfl

/-- The discs lying over one parameter. -/
noncomputable def discsOver (m : FramedMember n a) (X : SegalGamma)
    (p : TopologicalSimplex a.len) : (m.discSpace X).Subcomplex where
  obj _ := {d | d.1.base = ContinuousMap.const _ p}
  map u := fun d (hd : d.1.base = _) ↦ by
    show d.1.base.comp _ = _
    rw [hd]
    rfl

/-- A member is tame when for every finite set of discs and every parameter the discs over that
parameter include into all discs by a weak equivalence. -/
def IsTame (m : FramedMember n a) : Prop :=
  ∀ (k : ℕ) (p : TopologicalSimplex a.len),
    IsWeakEquivalence (m.discsOver (SegalGamma.mk k) p).ι

/-- A member over a point is tame. -/
theorem isTame_of_len_eq_zero (m : FramedMember n a) (ha : a.len = 0) : m.IsTame := by
  intro k p
  have : Subsingleton (TopologicalSimplex a.len) := by
    rw [ha]
    exact @Unique.instSubsingleton _ TopologicalSimplex.uniqueZero
  have htop : m.discsOver (SegalGamma.mk k) p = ⊤ := by
    ext L d
    exact iff_of_true (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _) trivial
  rw [htop]
  exact .of_isIso _

end FramedMember

end Canon
