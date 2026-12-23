/-
The category of formal suspensions of pointed spaces and stable maps.
-/
import Canon.Topology.StableSpace
import Canon.Lemmas.Topology.FormalSuspensionContraction

/-!
# The stable maps of formal suspensions

The formal suspensions `(X, a)` of pointed spaces are the objects of a category whose morphisms
`(X, a) ⟶ (Y, b)` are the stable maps, the elements of `colim_k [Σ^(a + k) X, Σ^(b + k) Y]`.
A stable map is represented by a pointed map `Σ^p X ⟶ Σ^q Y` with `a - p = b - q`, which is
written `Topology.FormalSuspension.StableMap.of p q h f`.  This file describes the stable maps
by these pointed maps.

## Main results

* `Topology.FormalSuspension.StableMap.exists_of_eq_of_le`: every stable map is represented at
  all late stages.
* `Topology.FormalSuspension.StableMap.of_suspension_map`: a pointed map and its suspension
  represent the same stable map.
* `Topology.FormalSuspension.StableMap.of_eq_of_iff`: two pointed maps at one stage represent
  the same stable map exactly when they are homotopic through pointed maps after finitely many
  suspensions.
* `Topology.FormalSuspension.StableMap.of_comp_of`, `of_id_eq_id`: composition and identity at
  one stage.
* `Topology.FormalSuspension.stablyEquivalent_iff_nonempty_iso`: formal suspensions are stably
  homotopy equivalent exactly when they are isomorphic for the stable maps.
* `Topology.FormalSuspension.stablyEquivalent_of_of_id_eq_of_constHom`: a formal suspension
  whose identity is the stable map of a constant map is stably a point.
* `Topology.FormalSuspension.suspendFunctor`, `Topology.FiniteSpectrum.suspendFunctor`: the
  formal suspension `(X, n) ↦ (X, n + m)` as a functor; it is an equivalence of categories.
* `Topology.FormalSuspension.suspensionIso`, `suspensionIso_hom_naturality`: the natural
  isomorphism `(Σ X, n) ≅ (X, n + 1)`.
-/

universe u

open CategoryTheory

namespace PointedTopCat

/-- The constant pointed map to the base point. -/
def constHom (A B : PointedTopCat.{u}) : A ⟶ B :=
  Under.homMk (TopCat.ofHom (ContinuousMap.const _ B.pt)) (by ext ⟨⟩; rfl)

/-- The suspension of the constant map is the constant map. -/
theorem suspension_map_constHom (A B : PointedTopCat.{u}) :
    suspension.map (constHom A B) = constHom (suspension.obj A) (suspension.obj B) := by
  ext q
  induction q using Quot.ind with | mk q => ?_
  exact Quot.sound ⟨.inl rfl, .inl rfl⟩

/-- The iterated suspensions of the constant map are the constant maps. -/
theorem iteratedSuspension_map_constHom (j : ℕ) (A B : PointedTopCat.{u}) :
    (iteratedSuspension j).map (constHom A B) =
      constHom ((iteratedSuspension j).obj A) ((iteratedSuspension j).obj B) := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg suspension.map ih).trans (suspension_map_constHom _ _)

end PointedTopCat

namespace Topology

namespace FormalSuspension

open PointedTopCat (iteratedSuspension suspension homotopic)

variable {E F G : FormalSuspension.{u}}

namespace StableMap

namespace Rep

/-- Every pointed map is homotopic to itself. -/
theorem Homotopic.refl (a : Rep E F) : a.Homotopic a :=
  ⟨a.2, PointedTopCat.congruence_homotopic.equivalence.refl _, rfl⟩

/-- Homotopy of pointed maps at one stage is symmetric. -/
theorem Homotopic.symm {a b : Rep E F} (h : a.Homotopic b) : b.Homotopic a := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨a.2, PointedTopCat.congruence_homotopic.equivalence.symm hg, rfl⟩

/-- Homotopy of pointed maps at one stage is transitive. -/
theorem Homotopic.trans {a b c : Rep E F} (h : a.Homotopic b) (h' : b.Homotopic c) :
    a.Homotopic c := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g', PointedTopCat.congruence_homotopic.equivalence.trans hg hg', rfl⟩

/-- Homotopic pointed maps are at one stage. -/
theorem Homotopic.fst_eq {a b : Rep E F} (h : a.Homotopic b) : b.1 = a.1 := by
  obtain ⟨g, -, rfl⟩ := h
  rfl

/-- Homotopic pointed maps represent the same stable map. -/
theorem Homotopic.mk_eq {a b : Rep E F} (h : a.Homotopic b) :
    (Quot.mk _ a : StableMap E F) = Quot.mk _ b :=
  Quot.sound (r := Rel E F) (Or.inl h)

/-- The `j`-fold suspension of a pointed map `Σ^p X ⟶ Σ^q Y`, as a pointed map
`Σ^(p + j) X ⟶ Σ^(q + j) Y`. -/
theorem iterate_susp_mk (p q : ℕ) (h : E.degree - p = F.degree - q)
    (f : (iteratedSuspension p).obj E.space ⟶ (iteratedSuspension q).obj F.space) (j : ℕ) :
    susp^[j] (⟨⟨(p, q), h⟩, f⟩ : Rep E F) = ⟨⟨(p + j, q + j), by push_cast; omega⟩,
      eqToHom (PointedTopCat.iteratedSuspension_add_obj E.space p j) ≫
        (iteratedSuspension j).map f ≫
          eqToHom (PointedTopCat.iteratedSuspension_add_obj F.space q j).symm⟩ := by
  induction j with
  | zero => exact congrArg (Sigma.mk _) ((Category.id_comp _).trans (Category.comp_id _)).symm
  | succ j ih =>
    refine (Function.iterate_succ_apply' susp j _).trans ((congrArg susp ih).trans
      (congrArg (Sigma.mk _) ?_))
    change suspension.map (eqToHom _ ≫ (iteratedSuspension j).map f ≫ eqToHom _) = _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map,
      eqToHom_map]
    rfl

end Rep

/-- **Pointed maps that represent one stable map.**  Two pointed maps represent the same
stable map exactly when suitable iterated suspensions of them are at one stage and homotopic
through pointed maps. -/
theorem mk_eq_mk_iff (a b : Rep E F) :
    (Quot.mk _ a : StableMap E F) = Quot.mk _ b ↔
      ∃ i j, (Rep.susp^[i] a).Homotopic (Rep.susp^[j] b) := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab =>
      obtain hab | rfl := hab
      · exact ⟨0, 0, hab⟩
      · exact ⟨1, 0, Rep.Homotopic.refl _⟩
    | refl a => exact ⟨0, 0, Rep.Homotopic.refl a⟩
    | symm a b _ ih =>
      obtain ⟨i, j, hij⟩ := ih
      exact ⟨j, i, hij.symm⟩
    | trans a b c _ _ ih ih' =>
      obtain ⟨i, j, hij⟩ := ih
      obtain ⟨j', l, hjl⟩ := ih'
      refine ⟨j' + i, j + l, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply]
      refine (hij.iterate_susp j').trans ?_
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      exact hjl.iterate_susp j
  · rintro ⟨i, j, h⟩
    exact ((mk_iterate_susp a i).symm.trans h.mk_eq).trans (mk_iterate_susp b j)

/-- **Suspension.**  A pointed map `Σ^p X ⟶ Σ^q Y` and its reduced suspension
`Σ^(p + 1) X ⟶ Σ^(q + 1) Y` represent the same stable map. -/
theorem of_suspension_map (p q : ℕ) (h : E.degree - p = F.degree - q)
    (f : (iteratedSuspension p).obj E.space ⟶ (iteratedSuspension q).obj F.space)
    (h' : E.degree - (p + 1 : ℕ) = F.degree - (q + 1 : ℕ)) :
    of (p + 1) (q + 1) h' (suspension.map f) = of p q h f :=
  mk_susp ⟨⟨(p, q), h⟩, f⟩

/-- Pointed maps which are homotopic through pointed maps represent the same stable map. -/
theorem of_eq_of_homotopic (p q : ℕ) (h : E.degree - p = F.degree - q)
    {f g : (iteratedSuspension p).obj E.space ⟶ (iteratedSuspension q).obj F.space}
    (hfg : homotopic f g) : of p q h f = of p q h g :=
  Rep.Homotopic.mk_eq ⟨g, hfg, rfl⟩

/-- **Composition.**  Stable maps represented at one stage are composed by composing the
pointed maps. -/
theorem of_comp_of (p q r : ℕ) (h : E.degree - p = F.degree - q)
    (h' : F.degree - q = G.degree - r)
    (f : (iteratedSuspension p).obj E.space ⟶ (iteratedSuspension q).obj F.space)
    (g : (iteratedSuspension q).obj F.space ⟶ (iteratedSuspension r).obj G.space) :
    of p q h f ≫ of q r h' g = of p r (h.trans h') (f ≫ g) :=
  comp_of_of p q r h h' f g

/-- **Identity.**  The identity of a formal suspension `(X, a)` is represented at every stage
by the identity map of `Σ^p X`. -/
theorem of_id_eq_id (E : FormalSuspension.{u}) (p : ℕ) :
    of p p rfl (𝟙 ((iteratedSuspension p).obj E.space)) = 𝟙 E :=
  of_id E p

/-- Every stable map is represented by a pointed map. -/
theorem exists_of_eq (φ : E ⟶ F) :
    ∃ (p q : ℕ) (h : E.degree - p = F.degree - q)
      (f : (iteratedSuspension p).obj E.space ⟶ (iteratedSuspension q).obj F.space),
      of p q h f = φ := by
  induction φ using Quot.ind with | mk a => ?_
  exact ⟨a.1.1.1, a.1.1.2, a.1.2, a.2, rfl⟩

/-- **Every stable map is represented at all late stages.**  For a stable map
`(X, a) ⟶ (Y, b)` there is a number `N` such that it is represented by a pointed map
`Σ^p X ⟶ Σ^q Y` for all `p ≥ N` and `q` with `a - p = b - q`. -/
theorem exists_of_eq_of_le (φ : E ⟶ F) :
    ∃ N : ℕ, ∀ (p q : ℕ) (h : E.degree - p = F.degree - q), N ≤ p →
      ∃ f : (iteratedSuspension p).obj E.space ⟶ (iteratedSuspension q).obj F.space,
        of p q h f = φ := by
  induction φ using Quot.ind with | mk a => ?_
  refine ⟨a.1.1.1, fun p q h hp => ?_⟩
  have key : ∀ b : Rep E F, b.1.1 = (p, q) → (Quot.mk _ b : StableMap E F) = Quot.mk _ a →
      ∃ f : (iteratedSuspension p).obj E.space ⟶ (iteratedSuspension q).obj F.space,
        of p q h f = Quot.mk _ a := by
    rintro ⟨⟨⟨p', q'⟩, h'⟩, f'⟩ hpq hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
    exact ⟨f', hb⟩
  refine key (Rep.susp^[p - a.1.1.1] a) ?_ (mk_iterate_susp a _)
  rw [Rep.iterate_susp_fst]
  have := a.1.2
  exact Prod.ext (by change a.1.1.1 + (p - a.1.1.1) = p; omega)
    (by change a.1.1.2 + (p - a.1.1.1) = q; omega)

/-- **Equality of stable maps.**  Two pointed maps `Σ^p X ⟶ Σ^q Y` represent the same stable
map exactly when, after finitely many suspensions, they are homotopic through pointed maps. -/
theorem of_eq_of_iff (p q : ℕ) (h : E.degree - p = F.degree - q)
    (f f' : (iteratedSuspension p).obj E.space ⟶ (iteratedSuspension q).obj F.space) :
    of p q h f = of p q h f' ↔
      ∃ j : ℕ, homotopic ((iteratedSuspension j).map f) ((iteratedSuspension j).map f') := by
  refine (mk_eq_mk_iff _ _).trans ⟨?_, ?_⟩
  · rintro ⟨i, j, hij⟩
    have h1 : (p + j, q + j) = (p + i, q + i) :=
      (Rep.iterate_susp_fst _ j).symm.trans
        ((congrArg Subtype.val hij.fst_eq).trans (Rep.iterate_susp_fst _ i))
    have hi : i = j := by
      have h2 : p + j = p + i := congrArg Prod.fst h1
      omega
    subst hi
    rw [Rep.iterate_susp_mk, Rep.iterate_susp_mk] at hij
    obtain ⟨g, hg, hb⟩ := hij
    obtain rfl := eq_of_heq (Sigma.mk.inj hb).2
    exact ⟨i, (PointedTopCat.homotopic_eqToHom_comp_comp_eqToHom_iff _ _ _ _).1 hg⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, j, ?_⟩
    rw [Rep.iterate_susp_mk, Rep.iterate_susp_mk]
    exact ⟨_, (PointedTopCat.homotopic_eqToHom_comp_comp_eqToHom_iff _ _ _ _).2 hj, rfl⟩

end StableMap

/-- **Stable homotopy equivalence is isomorphism.**  Formal suspensions are stably homotopy
equivalent exactly when they are isomorphic in the category of formal suspensions and stable
maps. -/
theorem stablyEquivalent_iff_nonempty_iso (E F : FormalSuspension.{u}) :
    E.StablyEquivalent F ↔ Nonempty (E ≅ F) := by
  constructor
  · rintro ⟨p, q, hd, ⟨e⟩⟩
    let f : (iteratedSuspension p).obj E.space ⟶ (iteratedSuspension q).obj F.space :=
      Under.homMk (TopCat.ofHom e.toFun.1) (by ext ⟨⟩; exact e.toFun.2)
    let g : (iteratedSuspension q).obj F.space ⟶ (iteratedSuspension p).obj E.space :=
      Under.homMk (TopCat.ofHom e.invFun.1) (by ext ⟨⟩; exact e.invFun.2)
    have h1 : homotopic (f ≫ g) (𝟙 _) := e.left_inv
    have h2 : homotopic (g ≫ f) (𝟙 _) := e.right_inv
    exact ⟨⟨StableMap.of p q hd f, StableMap.of q p hd.symm g,
      (StableMap.of_comp_of p q p hd hd.symm f g).trans
        ((StableMap.of_eq_of_homotopic p p _ h1).trans (StableMap.of_id_eq_id E p)),
      (StableMap.of_comp_of q p q hd.symm hd g f).trans
        ((StableMap.of_eq_of_homotopic q q _ h2).trans (StableMap.of_id_eq_id F q))⟩⟩
  · rintro ⟨e⟩
    obtain ⟨N, hN⟩ := StableMap.exists_of_eq_of_le e.hom
    obtain ⟨M, hM⟩ := StableMap.exists_of_eq_of_le e.inv
    obtain ⟨p, q, hd, hp, hq⟩ : ∃ p q : ℕ, E.degree - p = F.degree - q ∧ N ≤ p ∧ M ≤ q :=
      ⟨N + M + (E.degree - F.degree).toNat, N + M + (F.degree - E.degree).toNat,
        by push_cast; omega, by omega, by omega⟩
    obtain ⟨f, hf⟩ := hN p q hd hp
    obtain ⟨g, hg⟩ := hM q p hd.symm hq
    have e1 : StableMap.of p p rfl (f ≫ g) = StableMap.of p p rfl (𝟙 _) :=
      (StableMap.of_comp_of p q p hd hd.symm f g).symm.trans
        ((congrArg₂ (· ≫ ·) hf hg).trans (e.hom_inv_id.trans (StableMap.of_id_eq_id E p).symm))
    have e2 : StableMap.of q q rfl (g ≫ f) = StableMap.of q q rfl (𝟙 _) :=
      (StableMap.of_comp_of q p q hd.symm hd g f).symm.trans
        ((congrArg₂ (· ≫ ·) hg hf).trans (e.inv_hom_id.trans (StableMap.of_id_eq_id F q).symm))
    obtain ⟨j, hj⟩ := (StableMap.of_eq_of_iff p p rfl _ _).1 e1
    obtain ⟨j', hj'⟩ := (StableMap.of_eq_of_iff q q rfl _ _).1 e2
    have h1 := PointedTopCat.homotopic_iteratedSuspension_map_of_le hj (le_max_left j j')
    have h2 := PointedTopCat.homotopic_iteratedSuspension_map_of_le hj' (le_max_right j j')
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h1 h2
    refine ⟨p + max j j', q + max j j', by push_cast; omega, ?_⟩
    rw [PointedTopCat.iteratedSuspension_add_obj, PointedTopCat.iteratedSuspension_add_obj]
    exact ⟨⟨⟨((iteratedSuspension (max j j')).map f).right.hom, PointedTopCat.hom_pt _⟩,
      ⟨((iteratedSuspension (max j j')).map g).right.hom, PointedTopCat.hom_pt _⟩, h1, h2⟩⟩

/-! ### The zero stable map -/

/-- **Only a point has a zero identity.**  If the identity of the formal suspension `(X, a)` is
the stable map of a constant map, then `(X, a)` is stably homotopy equivalent to every formal
suspension of a one-point space. -/
theorem stablyEquivalent_of_of_id_eq_of_constHom {E : FormalSuspension.{u}} (p : ℕ)
    (h : 𝟙 E = StableMap.of p p rfl (PointedTopCat.constHom _ _))
    (P : PointedTopCat.{u}) [Subsingleton P.right] (d : ℤ) : E.StablyEquivalent ⟨P, d⟩ := by
  obtain ⟨j, hj⟩ := (StableMap.of_eq_of_iff p p rfl _ _).1
    ((StableMap.of_id_eq_id E p).trans h)
  rw [CategoryTheory.Functor.map_id, PointedTopCat.iteratedSuspension_map_constHom,
    ← PointedTopCat.iteratedSuspension_add_obj] at hj
  obtain ⟨K, h0, h1, hK⟩ := ContinuousMap.exists_map_of_homotopicOfPairs hj
  have h2 := stablyEquivalent_of_contraction
    ⟨(PointedTopCat.iteratedSuspension (p + j)).obj E.space, E.degree - (p + j : ℕ)⟩ K h0 h1
    (fun t => hK t _ rfl) P d
  have h3 := stablyEquivalent_iteratedSuspension E.space (p + j) (E.degree - (p + j : ℕ))
  rw [sub_add_cancel] at h3
  exact h3.symm.trans h2

/-! ### The formal suspension functor -/

namespace StableMap

/-- A pointed map that represents a stable map `(X, a) ⟶ (Y, b)` represents a stable map
`(X, a + m) ⟶ (Y, b + m)`. -/
def Rep.suspend (m : ℤ) (a : Rep E F) : Rep (E.suspend m) (F.suspend m) :=
  ⟨⟨a.1.1, by have := a.1.2; change E.degree + m - _ = F.degree + m - _; omega⟩, a.2⟩

/-- The formal suspension of a suspended pointed map. -/
theorem Rep.suspend_susp (m : ℤ) (a : Rep E F) : (a.susp).suspend m = (a.suspend m).susp :=
  rfl

/-- The formal suspension of an iterated suspension of a pointed map. -/
theorem Rep.suspend_iterate_susp (m : ℤ) (a : Rep E F) (n : ℕ) :
    (Rep.susp^[n] a).suspend m = Rep.susp^[n] (a.suspend m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-- The formal suspension of a composite of pointed maps at one stage. -/
theorem Rep.suspend_comp (m : ℤ) (a : Rep E F) (b : Rep F G) (h : a.1.1.2 = b.1.1.1) :
    (Rep.comp a b h).suspend m = Rep.comp (a.suspend m) (b.suspend m) h :=
  rfl

/-- Pointed maps that represent one stable map `(X, a) ⟶ (Y, b)` by a single step represent
one stable map `(X, a + m) ⟶ (Y, b + m)`. -/
theorem Rel.suspend (m : ℤ) {a b : Rep E F} (h : Rel E F a b) :
    Rel (E.suspend m) (F.suspend m) (a.suspend m) (b.suspend m) := by
  obtain ⟨g, hg, rfl⟩ | rfl := h
  · exact Or.inl ⟨g, hg, rfl⟩
  · exact Or.inr rfl

end StableMap

/-- The formal suspension functor `(X, n) ↦ (X, n + m)` of the category of formal suspensions
and stable maps, for an integer `m`: a stable map keeps the pointed maps that represent it. -/
def suspendFunctor (m : ℤ) : FormalSuspension.{u} ⥤ FormalSuspension.{u} where
  obj E := E.suspend m
  map {E F} := Quot.map (StableMap.Rep.suspend m) fun _ _ h => StableMap.Rel.suspend m h
  map_id _ := rfl
  map_comp φ ψ := by
    induction φ using Quot.ind with | mk a => ?_
    induction ψ using Quot.ind with | mk b => ?_
    refine congrArg (Quot.mk _) ?_
    rw [StableMap.Rep.suspend_comp]
    exact StableMap.Rep.comp_congr (StableMap.Rep.suspend_iterate_susp m a _)
      (StableMap.Rep.suspend_iterate_susp m b _) _ _

/-- The formal suspension functor sends `(X, n)` to `(X, n + m)`. -/
@[simp]
theorem suspendFunctor_obj (m : ℤ) (E : FormalSuspension.{u}) :
    (suspendFunctor m).obj E = E.suspend m :=
  rfl

/-- The formal suspension functor sends the stable map of a pointed map `Σ^p X ⟶ Σ^q Y` to
the stable map of the same pointed map. -/
theorem suspendFunctor_map_of (m : ℤ) (p q : ℕ) (h : E.degree - p = F.degree - q)
    (h' : (E.suspend m).degree - p = (F.suspend m).degree - q)
    (f : (iteratedSuspension p).obj E.space ⟶ (iteratedSuspension q).obj F.space) :
    (suspendFunctor m).map (StableMap.of p q h f) =
      StableMap.of (E := E.suspend m) (F := F.suspend m) p q h' f :=
  rfl

namespace StableMap

/-- A pointed map that represents a stable map `(X, a + m) ⟶ (Y, b + m)` represents a stable
map `(X, a) ⟶ (Y, b)`. -/
def Rep.unsuspend (m : ℤ) (a : Rep (E.suspend m) (F.suspend m)) : Rep E F :=
  ⟨⟨a.1.1, by have : E.degree + m - _ = F.degree + m - _ := a.1.2; omega⟩, a.2⟩

/-- Pointed maps that represent one stable map `(X, a + m) ⟶ (Y, b + m)` by a single step
represent one stable map `(X, a) ⟶ (Y, b)`. -/
theorem Rel.unsuspend (m : ℤ) {a b : Rep (E.suspend m) (F.suspend m)}
    (h : Rel (E.suspend m) (F.suspend m) a b) : Rel E F (a.unsuspend m) (b.unsuspend m) := by
  obtain ⟨g, hg, rfl⟩ | rfl := h
  · exact Or.inl ⟨g, hg, rfl⟩
  · exact Or.inr rfl

end StableMap

/-- The formal suspension functor is faithful. -/
instance faithful_suspendFunctor (m : ℤ) : (suspendFunctor.{u} m).Faithful where
  map_injective {E F} φ ψ h := by
    have h' := congrArg (Quot.map (StableMap.Rep.unsuspend m)
      fun _ _ h => StableMap.Rel.unsuspend m h) h
    induction φ using Quot.ind with | mk a => ?_
    induction ψ using Quot.ind with | mk b => ?_
    exact h'

/-- The formal suspension functor is full. -/
instance full_suspendFunctor (m : ℤ) : (suspendFunctor.{u} m).Full where
  map_surjective {E F} ψ :=
    ⟨Quot.map (StableMap.Rep.unsuspend m) (fun _ _ h => StableMap.Rel.unsuspend m h) ψ, by
      induction ψ using Quot.ind with | mk a => ?_
      rfl⟩

/-- The formal suspension functor is essentially surjective: `(X, n)` is the formal suspension
of `(X, n - m)`. -/
instance essSurj_suspendFunctor (m : ℤ) : (suspendFunctor.{u} m).EssSurj where
  mem_essImage E := ⟨E.suspend (-m), ⟨eqToIso (by
    rw [suspendFunctor_obj, suspend_suspend, neg_add_cancel, suspend_zero])⟩⟩

/-- The formal suspension functor `(X, n) ↦ (X, n + m)` is an equivalence of the category of
formal suspensions and stable maps with itself. -/
instance isEquivalence_suspendFunctor (m : ℤ) : (suspendFunctor.{u} m).IsEquivalence where

/-- The isomorphism of the formal suspension `(Σ^k X, n)` of the `k`-fold reduced suspension of
a pointed space `X` with the formal suspension `(X, n + k)`: the stable map of the identity of
`Σ^k X`. -/
def iteratedSuspensionIso (X : PointedTopCat.{u}) (k : ℕ) (n : ℤ) :
    (⟨(iteratedSuspension k).obj X, n⟩ : FormalSuspension.{u}) ≅ ⟨X, n + k⟩ where
  hom := StableMap.of (E := ⟨(iteratedSuspension k).obj X, n⟩) (F := ⟨X, n + k⟩) 0 k
    (by push_cast; omega) (𝟙 ((iteratedSuspension k).obj X))
  inv := StableMap.of (E := ⟨X, n + k⟩) (F := ⟨(iteratedSuspension k).obj X, n⟩) k 0
    (by push_cast; omega) (𝟙 ((iteratedSuspension k).obj X))
  hom_inv_id :=
    (StableMap.of_comp_of (E := ⟨(iteratedSuspension k).obj X, n⟩) (F := ⟨X, n + k⟩)
      (G := ⟨(iteratedSuspension k).obj X, n⟩) 0 k 0 (by push_cast; omega) (by push_cast; omega)
      (𝟙 ((iteratedSuspension k).obj X)) (𝟙 ((iteratedSuspension k).obj X))).trans
      ((congrArg (StableMap.of (E := ⟨(iteratedSuspension k).obj X, n⟩)
        (F := ⟨(iteratedSuspension k).obj X, n⟩) 0 0 rfl)
        (Category.comp_id (𝟙 ((iteratedSuspension k).obj X)))).trans
          (StableMap.of_id_eq_id _ 0))
  inv_hom_id :=
    (StableMap.of_comp_of (E := ⟨X, n + k⟩) (F := ⟨(iteratedSuspension k).obj X, n⟩)
      (G := ⟨X, n + k⟩) k 0 k (by push_cast; omega) (by push_cast; omega)
      (𝟙 ((iteratedSuspension k).obj X)) (𝟙 ((iteratedSuspension k).obj X))).trans
      ((congrArg (StableMap.of (E := ⟨X, n + k⟩) (F := ⟨X, n + k⟩) k k rfl)
        (Category.comp_id (𝟙 ((iteratedSuspension k).obj X)))).trans
          (StableMap.of_id_eq_id _ k))

/-- The isomorphism of the formal suspension `(Σ X, n)` of the reduced suspension of a pointed
space `X` with the formal suspension `(X, n + 1)`, the stable map of the identity of `Σ X`. -/
def suspensionIso (X : PointedTopCat.{u}) (n : ℤ) :
    (⟨suspension.obj X, n⟩ : FormalSuspension.{u}) ≅ ⟨X, n + 1⟩ where
  hom := StableMap.of (E := ⟨suspension.obj X, n⟩) (F := ⟨X, n + 1⟩) 0 1
    (by push_cast; omega) (𝟙 (suspension.obj X))
  inv := StableMap.of (E := ⟨X, n + 1⟩) (F := ⟨suspension.obj X, n⟩) 1 0
    (by push_cast; omega) (𝟙 (suspension.obj X))
  hom_inv_id :=
    (StableMap.of_comp_of (E := ⟨suspension.obj X, n⟩) (F := ⟨X, n + 1⟩)
      (G := ⟨suspension.obj X, n⟩) 0 1 0 (by push_cast; omega) (by push_cast; omega)
      (𝟙 (suspension.obj X)) (𝟙 (suspension.obj X))).trans
      ((congrArg (StableMap.of (E := ⟨suspension.obj X, n⟩) (F := ⟨suspension.obj X, n⟩) 0 0 rfl)
        (Category.comp_id (𝟙 (suspension.obj X)))).trans (StableMap.of_id_eq_id _ 0))
  inv_hom_id :=
    (StableMap.of_comp_of (E := ⟨X, n + 1⟩) (F := ⟨suspension.obj X, n⟩)
      (G := ⟨X, n + 1⟩) 1 0 1 (by push_cast; omega) (by push_cast; omega)
      (𝟙 (suspension.obj X)) (𝟙 (suspension.obj X))).trans
      ((congrArg (StableMap.of (E := ⟨X, n + 1⟩) (F := ⟨X, n + 1⟩) 1 1 rfl)
        (Category.comp_id (𝟙 (suspension.obj X)))).trans (StableMap.of_id_eq_id _ 1))

/-- The isomorphisms `(Σ X, n) ≅ (X, n + 1)` are natural in the pointed space `X`: the formal
suspension functor is the reduced suspension of the spaces. -/
theorem suspensionIso_hom_naturality {X Y : PointedTopCat.{u}} (f : X ⟶ Y) (n : ℤ) :
    StableMap.of (E := ⟨suspension.obj X, n⟩) (F := ⟨suspension.obj Y, n⟩) 0 0 rfl
        (suspension.map f) ≫ (suspensionIso Y n).hom =
      (suspensionIso X n).hom ≫
        (suspendFunctor 1).map (StableMap.of (E := ⟨X, n⟩) (F := ⟨Y, n⟩) 0 0 rfl f) := by
  have h1 : (suspendFunctor 1).map (StableMap.of (E := ⟨X, n⟩) (F := ⟨Y, n⟩) 0 0 rfl f) =
      StableMap.of (E := ⟨X, n + 1⟩) (F := ⟨Y, n + 1⟩) 1 1 rfl (suspension.map f) :=
    (StableMap.of_suspension_map (E := ⟨X, n + 1⟩) (F := ⟨Y, n + 1⟩) 0 0 rfl f rfl).symm
  have h2 := StableMap.of_comp_of (E := ⟨suspension.obj X, n⟩) (F := ⟨suspension.obj Y, n⟩)
    (G := ⟨Y, n + 1⟩) 0 0 1 rfl (by push_cast; omega) (suspension.map f)
    (𝟙 (suspension.obj Y))
  have h3 := StableMap.of_comp_of (E := ⟨suspension.obj X, n⟩) (F := ⟨X, n + 1⟩)
    (G := ⟨Y, n + 1⟩) 0 1 1 (by push_cast; omega) rfl (𝟙 (suspension.obj X))
    (suspension.map f)
  exact h2.trans ((congrArg (StableMap.of (E := ⟨suspension.obj X, n⟩) (F := ⟨Y, n + 1⟩) 0 1
    (by push_cast; omega)) ((Category.comp_id (suspension.map f)).trans
      (Category.id_comp (suspension.map f)).symm)).trans (h3.symm.trans
        (congrArg ((suspensionIso X n).hom ≫ ·) h1.symm)))

end FormalSuspension

namespace FiniteSpectrum

/-- The formal suspension functor `(X, n) ↦ (X, n + m)` of the Spanier–Whitehead category. -/
def suspendFunctor (m : ℤ) : FiniteSpectrum.{u} ⥤ FiniteSpectrum.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ FormalSuspension.suspendFunctor m)
    fun P => P.property

/-- The formal suspension functor of the Spanier–Whitehead category is the restriction of the
formal suspension functor of the formal suspensions. -/
theorem suspendFunctor_comp_ι (m : ℤ) :
    suspendFunctor.{u} m ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ FormalSuspension.suspendFunctor m :=
  rfl

/-- The formal suspension functor of the Spanier–Whitehead category is faithful. -/
instance faithful_suspendFunctor (m : ℤ) : (suspendFunctor.{u} m).Faithful :=
  Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ _ _)

/-- The formal suspension functor of the Spanier–Whitehead category is full. -/
instance full_suspendFunctor (m : ℤ) : (suspendFunctor.{u} m).Full :=
  Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)

/-- The formal suspension functor of the Spanier–Whitehead category is essentially
surjective. -/
instance essSurj_suspendFunctor (m : ℤ) : (suspendFunctor.{u} m).EssSurj where
  mem_essImage Q := ⟨⟨Q.obj.suspend (-m), Q.property⟩, ⟨ObjectProperty.isoMk _ (eqToIso (by
    change (Q.obj.suspend (-m)).suspend m = Q.obj
    rw [FormalSuspension.suspend_suspend, neg_add_cancel, FormalSuspension.suspend_zero]))⟩⟩

/-- The formal suspension functor `(X, n) ↦ (X, n + m)` is an equivalence of the
Spanier–Whitehead category with itself. -/
instance isEquivalence_suspendFunctor (m : ℤ) : (suspendFunctor.{u} m).IsEquivalence where

end FiniteSpectrum

end Topology
