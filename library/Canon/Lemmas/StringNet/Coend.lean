/-
Coends of multilinear bimodules over a split semisimple category.
-/
import Canon.Lemmas.Semisimple.Completeness
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Coends over families of objects of a split semisimple category

Let `C` be a `k`-linear category and `E` a finite set.  A *family bimodule* attaches a `k`-module
`T a b` to every pair of families `a b : E → C` of objects, contravariantly in `a` and
covariantly in `b`, the two actions being multilinear in the family of morphisms.  Its *coend*
is the universal module receiving maps `T a a → Q` that do not distinguish the two actions of a
family of morphisms `a → b` on `T b a`.

A family of such maps is a *cowedge* (`StringNet.FamilyBimodule.Cowedge`); no model of the
coend is built here.

When every object of `C` is a finite direct sum of members of a family `S : J → C` of objects
that are pairwise Hom-orthogonal and have only scalar endomorphisms, the coend is the direct sum
of the modules `T (S ∘ l) (S ∘ l)` over the labellings `l : E → J`: the map from this direct sum
to the vertex of a cowedge whose maps span the vertex, and through which the comparison maps
below factor, is bijective (`StringNet.FamilyBimodule.Cowedge.bijective_desc`).  This follows
from three facts:

* `StringNet.FamilyBimodule.toSimples_dinatural`: the comparison maps
  `T a a → ⨁ l, T (S ∘ l) (S ∘ l)` built from direct sum decompositions do not distinguish the
  two actions (so they do not depend on the decompositions either, `toSimples_eq`);
* `StringNet.FamilyBimodule.toSimples_self`: on a family of members of `S` the comparison map
  is the inclusion of the summand;
* `StringNet.FamilyBimodule.Cowedge.desc_toSimples`: every family of maps `T a a → Q` that does
  not distinguish the two actions factors through the comparison maps.

The string-net space of a punctured surface with a cell decomposition is such a coend, with `E`
the set of edges and `T` the tensor product over the faces of the spaces of vectors at the
faces; the labellings are the colourings of the edges by simple objects.
-/

open CategoryTheory

universe w v u

namespace StringNet

/-- A family bimodule over a `k`-linear category `C`, for a finite index set `E`: a `k`-module
`T a b` for every pair of families `a b : E → C` of objects, with an action `lmap` of families of
morphisms `a' e ⟶ a e` (contravariant in the first family) and an action `rmap` of families of
morphisms `b e ⟶ b' e` (covariant in the second family).  Both actions are multilinear in the
family of morphisms, compatible with identities and composition, and commute with each other. -/
structure FamilyBimodule (k : Type*) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] (E : Type*) where
  /-- The module attached to a pair of families of objects. -/
  T : (E → C) → (E → C) → Type w
  /-- Each `T a b` is an additive commutative group. -/
  addCommGroup : ∀ a b, AddCommGroup (T a b)
  /-- Each `T a b` is a `k`-module. -/
  module : ∀ a b, Module k (T a b)
  /-- The action of a family of morphisms on the first family of objects. -/
  lmap : ∀ {a a' : E → C} (b : E → C),
    MultilinearMap k (fun e => (a' e ⟶ a e)) (T a b →ₗ[k] T a' b)
  /-- The action of a family of morphisms on the second family of objects. -/
  rmap : ∀ (a : E → C) {b b' : E → C},
    MultilinearMap k (fun e => (b e ⟶ b' e)) (T a b →ₗ[k] T a b')
  lmap_id : ∀ a b : E → C, lmap b (fun e => 𝟙 (a e)) = LinearMap.id
  lmap_comp : ∀ {a a' a'' : E → C} (b : E → C) (g : ∀ e, a' e ⟶ a e) (g' : ∀ e, a'' e ⟶ a' e),
    lmap b (fun e => g' e ≫ g e) = lmap b g' ∘ₗ lmap b g
  rmap_id : ∀ a b : E → C, rmap a (fun e => 𝟙 (b e)) = LinearMap.id
  rmap_comp : ∀ (a : E → C) {b b' b'' : E → C} (h : ∀ e, b e ⟶ b' e) (h' : ∀ e, b' e ⟶ b'' e),
    rmap a (fun e => h e ≫ h' e) = rmap a h' ∘ₗ rmap a h
  lmap_rmap : ∀ {a a' b b' : E → C} (g : ∀ e, a' e ⟶ a e) (h : ∀ e, b e ⟶ b' e),
    lmap b' g ∘ₗ rmap a h = rmap a' h ∘ₗ lmap b g

variable {k : Type*} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {E : Type*} (B : FamilyBimodule.{w} k C E)

instance (a b : E → C) : AddCommGroup (B.T a b) := B.addCommGroup a b

instance (a b : E → C) : Module k (B.T a b) := B.module a b

namespace FamilyBimodule

/-! ### Cowedges -/

/-- A cowedge of a family bimodule with vertex `Q`: linear maps `T a a → Q` that do not
distinguish the two actions of a family of morphisms `a → b` on `T b a`. -/
structure Cowedge (Q : Type*) [AddCommGroup Q] [Module k Q] where
  /-- The map from the module of the family `a`. -/
  ι : ∀ a : E → C, B.T a a →ₗ[k] Q
  condition : ∀ (a b : E → C) (g : ∀ e, a e ⟶ b e) (x : B.T b a),
    ι a (B.lmap a g x) = ι b (B.rmap b g x)

end FamilyBimodule

/-! ### The coend over a split semisimple category -/

variable [Fintype E] [DecidableEq E] {J : Type*} [DecidableEq J] (S : J → C)

/-- The decomposition of a member of the family `S` with itself as only summand. -/
def selfDecomposition (j : J) : Semisimple.Decomposition S (S j) where
  n := 1
  idx _ := j
  ι _ := 𝟙 (S j)
  π _ := 𝟙 (S j)
  ι_π _ := Category.id_comp _
  ι_π_ne i i' h := absurd (Subsingleton.elim i i') h
  total := by simp

namespace FamilyBimodule

/-- The summand of a labelling `l : E → J` in the direct sum over all labellings. -/
abbrev simpleSummand (l : E → J) : Type w :=
  B.T (fun e => S (l e)) (fun e => S (l e))

/-- The comparison map from `T a a` to the direct sum of the modules of the labellings, built
from direct sum decompositions of the members of the family `a`: an element is restricted to
every choice of one summand of each `a e`, by the inclusion of the summands on the first family
and the projection to them on the second. -/
noncomputable def toSimples {a : E → C} (Da : ∀ e, Semisimple.Decomposition S (a e)) :
    B.T a a →ₗ[k] DirectSum (E → J) (B.simpleSummand S) :=
  ∑ t : ∀ e, Fin (Da e).n,
    DirectSum.lof k (E → J) (B.simpleSummand S) (fun e => (Da e).idx (t e)) ∘ₗ
      B.rmap _ (fun e => (Da e).π (t e)) ∘ₗ B.lmap _ (fun e => (Da e).ι (t e))

/-- The decomposition into simple summands, written out. -/
theorem toSimples_apply {a : E → C} (Da : ∀ e, Semisimple.Decomposition S (a e)) (x : B.T a a) :
    B.toSimples S Da x = ∑ t : ∀ e, Fin (Da e).n,
      DirectSum.lof k (E → J) (B.simpleSummand S) (fun e => (Da e).idx (t e))
        (B.rmap _ (fun e => (Da e).π (t e)) (B.lmap _ (fun e => (Da e).ι (t e)) x)) := by
  simp [toSimples]

omit [DecidableEq E] in
/-- For a family of morphisms between two families of members of `S`, the two actions on an
element give the same element of the direct sum over the labellings: if the labellings agree
the morphisms are scalars, and otherwise one of them is zero. -/
theorem lof_lmap_eq_lof_rmap (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j)) (l l' : E → J)
    (m : ∀ e, S (l e) ⟶ S (l' e)) (y : B.T (fun e => S (l' e)) (fun e => S (l e))) :
    DirectSum.lof k (E → J) (B.simpleSummand S) l (B.lmap _ m y) =
      DirectSum.lof k (E → J) (B.simpleSummand S) l' (B.rmap _ m y) := by
  by_cases h : l = l'
  · subst h
    choose c hc using fun e => hend (l e) (m e)
    obtain rfl : m = fun e => c e • 𝟙 (S (l e)) := funext hc
    rw [MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ, B.lmap_id, B.rmap_id]
  · obtain ⟨e, he⟩ : ∃ e, l e ≠ l' e := by
      by_contra hne
      exact h (funext fun e => not_not.1 fun hh => hne ⟨e, hh⟩)
    have hm : m e = 0 := hS.eq_zero he (m e)
    rw [(B.lmap _).map_coord_zero e hm, (B.rmap _).map_coord_zero e hm]
    simp

/-- **Dinaturality of the comparison maps.**  For a family of morphisms `g : a → b` and an
element `x` of `T b a`, the comparison map of `a` on the first action of `g` on `x` and the
comparison map of `b` on the second action of `g` on `x` agree, whatever decompositions of the
members of `a` and `b` are used. -/
theorem toSimples_dinatural (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j)) {a b : E → C}
    (Da : ∀ e, Semisimple.Decomposition S (a e)) (Db : ∀ e, Semisimple.Decomposition S (b e))
    (g : ∀ e, a e ⟶ b e) (x : B.T b a) :
    B.toSimples S Da (B.lmap a g x) = B.toSimples S Db (B.rmap b g x) := by
  rw [toSimples_apply, toSimples_apply]
  -- the matrix entries of `g` between the summands
  set m : ∀ (e : E) (i : Fin (Da e).n) (j : Fin (Db e).n),
      S ((Da e).idx i) ⟶ S ((Db e).idx j) :=
    fun e i j => (Da e).ι i ≫ g e ≫ (Db e).π j with hm
  have hL : ∀ t : ∀ e, Fin (Da e).n,
      B.rmap _ (fun e => (Da e).π (t e)) (B.lmap _ (fun e => (Da e).ι (t e)) (B.lmap a g x)) =
        ∑ u : ∀ e, Fin (Db e).n, B.lmap _ (fun e => m e (t e) (u e))
          (B.rmap _ (fun e => (Da e).π (t e)) (B.lmap _ (fun e => (Db e).ι (u e)) x)) := by
    intro t
    have h1 : B.lmap _ (fun e => (Da e).ι (t e)) (B.lmap a g x) =
        B.lmap a (fun e => (Da e).ι (t e) ≫ g e) x := by
      rw [B.lmap_comp]; rfl
    have h2 : (fun e => (Da e).ι (t e) ≫ g e) =
        fun e => ∑ j : Fin (Db e).n, m e (t e) j ≫ (Db e).ι j := by
      funext e
      have := (Db e).comp_total ((Da e).ι (t e) ≫ g e)
      simp only [Category.assoc] at this
      simp only [hm, Category.assoc]
      exact this.symm
    rw [h1, h2, MultilinearMap.map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [B.lmap_comp, LinearMap.comp_apply, ← LinearMap.comp_apply (B.rmap _ _) (B.lmap _ _),
      ← B.lmap_rmap, LinearMap.comp_apply]
  have hR : ∀ u : ∀ e, Fin (Db e).n,
      B.rmap _ (fun e => (Db e).π (u e)) (B.lmap _ (fun e => (Db e).ι (u e)) (B.rmap b g x)) =
        ∑ t : ∀ e, Fin (Da e).n, B.rmap _ (fun e => m e (t e) (u e))
          (B.rmap _ (fun e => (Da e).π (t e)) (B.lmap _ (fun e => (Db e).ι (u e)) x)) := by
    intro u
    have h1 : B.rmap _ (fun e => (Db e).π (u e))
        (B.lmap _ (fun e => (Db e).ι (u e)) (B.rmap b g x)) =
        B.rmap _ (fun e => g e ≫ (Db e).π (u e)) (B.lmap _ (fun e => (Db e).ι (u e)) x) := by
      rw [B.rmap_comp, LinearMap.comp_apply, ← LinearMap.comp_apply (B.lmap _ _) (B.rmap _ _),
        B.lmap_rmap, LinearMap.comp_apply]
    have h2 : (fun e => g e ≫ (Db e).π (u e)) =
        fun e => ∑ i : Fin (Da e).n, (Da e).π i ≫ m e i (u e) := by
      funext e
      have := (Da e).total_comp (g e ≫ (Db e).π (u e))
      simp only [hm]
      exact this.symm
    rw [h1, h2, MultilinearMap.map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [B.rmap_comp, LinearMap.comp_apply]
  simp_rw [hL, hR, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
  exact B.lof_lmap_eq_lof_rmap S hS hend _ _ _ _

/-- The comparison map does not depend on the decompositions used to build it. -/
theorem toSimples_eq (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j)) {a : E → C}
    (Da Da' : ∀ e, Semisimple.Decomposition S (a e)) (x : B.T a a) :
    B.toSimples S Da x = B.toSimples S Da' x := by
  have h := B.toSimples_dinatural S hS hend Da Da' (fun e => 𝟙 (a e)) x
  rwa [B.lmap_id, B.rmap_id] at h

/-- On a family of members of `S`, decomposed with themselves as only summands, the comparison
map is the inclusion of the summand of the labelling. -/
theorem toSimples_selfDecomposition (l : E → J) (x : B.simpleSummand S l) :
    B.toSimples S (fun e => selfDecomposition S (l e)) x =
      DirectSum.lof k (E → J) (B.simpleSummand S) l x := by
  have : ∀ e, Unique (Fin (selfDecomposition S (l e)).n) :=
    fun _ => (inferInstance : Unique (Fin 1))
  rw [toSimples_apply, Fintype.sum_unique]
  change DirectSum.lof k (E → J) (B.simpleSummand S) l
    (B.rmap _ (fun e => 𝟙 (S (l e))) (B.lmap _ (fun e => 𝟙 (S (l e))) x)) = _
  rw [B.lmap_id, B.rmap_id]
  rfl

/-- On a family of members of `S` the comparison map is the inclusion of the summand of the
labelling, whatever decompositions are used. -/
theorem toSimples_self (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j)) (l : E → J)
    (D : ∀ e, Semisimple.Decomposition S (S (l e))) (x : B.simpleSummand S l) :
    B.toSimples S D x = DirectSum.lof k (E → J) (B.simpleSummand S) l x := by
  rw [B.toSimples_eq S hS hend D (fun e => selfDecomposition S (l e)),
    B.toSimples_selfDecomposition]

variable {B}

/-- The map from the direct sum over the labellings to the vertex of a cowedge, given on the
summand of `l` by the map of the cowedge at the family of the members `S (l e)`. -/
noncomputable def Cowedge.desc {Q : Type*} [AddCommGroup Q] [Module k Q] (c : B.Cowedge Q) :
    DirectSum (E → J) (B.simpleSummand S) →ₗ[k] Q :=
  DirectSum.toModule k (E → J) Q fun l => c.ι fun e => S (l e)

omit [DecidableEq E] in
/-- The map out of the simple summands restricts on each summand to the leg of the cowedge. -/
theorem Cowedge.desc_lof {Q : Type*} [AddCommGroup Q] [Module k Q] (c : B.Cowedge Q)
    (l : E → J) (x : B.simpleSummand S l) :
    c.desc S (DirectSum.lof k (E → J) (B.simpleSummand S) l x) = c.ι (fun e => S (l e)) x := by
  simp [Cowedge.desc]

/-- **Every cowedge factors through the comparison maps.**  The map of a cowedge at a family
`a` is the comparison map of `a` followed by the map from the direct sum over the labellings:
the identity of each `a e` is the sum of the projections to its summands followed by their
inclusions. -/
theorem Cowedge.desc_toSimples {Q : Type*} [AddCommGroup Q] [Module k Q] (c : B.Cowedge Q)
    {a : E → C} (Da : ∀ e, Semisimple.Decomposition S (a e)) (x : B.T a a) :
    c.desc S (B.toSimples S Da x) = c.ι a x := by
  rw [toSimples_apply, map_sum]
  have h : ∀ t : ∀ e, Fin (Da e).n,
      c.desc S (DirectSum.lof k (E → J) (B.simpleSummand S) (fun e => (Da e).idx (t e))
        (B.rmap _ (fun e => (Da e).π (t e)) (B.lmap _ (fun e => (Da e).ι (t e)) x))) =
      c.ι a (B.lmap a (fun e => (Da e).π (t e) ≫ (Da e).ι (t e)) x) := by
    intro t
    rw [c.desc_lof, ← c.condition, B.lmap_comp, LinearMap.comp_apply]
  simp_rw [h]
  have h1 : (fun e => ∑ j : Fin (Da e).n, (Da e).π j ≫ (Da e).ι j) = fun e => 𝟙 (a e) :=
    funext fun e => (Da e).total
  have h2 : B.lmap a (fun e => ∑ j : Fin (Da e).n, (Da e).π j ≫ (Da e).ι j) =
      ∑ t : ∀ e, Fin (Da e).n, B.lmap a (fun e => (Da e).π (t e) ≫ (Da e).ι (t e)) :=
    MultilinearMap.map_sum _ _
  rw [← map_sum, ← LinearMap.sum_apply, ← h2, h1, B.lmap_id, LinearMap.id_apply]

/-- **The coend of a family bimodule over a split semisimple category.**  Let `c` be a cowedge
whose maps jointly span its vertex `Q` and through which the comparison maps factor, by a
linear map `s`.  Then the map from the direct sum over the labellings `l : E → J` of the
modules `T (S ∘ l) (S ∘ l)` to `Q` is bijective, with inverse `s`. -/
theorem Cowedge.bijective_desc (hS : HomOrthogonal S)
    (hend : ∀ (j : J) (f : S j ⟶ S j), ∃ c : k, f = c • 𝟙 (S j))
    (dec : ∀ X : C, Semisimple.Decomposition S X) {Q : Type*} [AddCommGroup Q] [Module k Q]
    (c : B.Cowedge Q) (hc : ⨆ a, LinearMap.range (c.ι a) = ⊤)
    (s : Q →ₗ[k] DirectSum (E → J) (B.simpleSummand S))
    (hs : ∀ (a : E → C) (x : B.T a a), s (c.ι a x) = B.toSimples S (fun e => dec (a e)) x) :
    Function.Bijective (c.desc S) ∧ s ∘ₗ c.desc S = LinearMap.id ∧
      c.desc S ∘ₗ s = LinearMap.id := by
  have h1 : s ∘ₗ c.desc S = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun l => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [c.desc_lof, hs, B.toSimples_self S hS hend]
  have h2 : c.desc S ∘ₗ s = LinearMap.id := by
    have hle : (⨆ a, LinearMap.range (c.ι a)) ≤ LinearMap.eqLocus (c.desc S ∘ₗ s) LinearMap.id := by
      refine iSup_le fun a => ?_
      rintro _ ⟨x, rfl⟩
      simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.id_apply]
      rw [hs, c.desc_toSimples]
    rw [hc] at hle
    exact LinearMap.ext fun y => hle (Submodule.mem_top (x := y))
  refine ⟨⟨?_, ?_⟩, h1, h2⟩
  · exact Function.LeftInverse.injective fun y => by
      simpa using congrArg (fun f : _ →ₗ[k] _ => f y) h1
  · exact Function.RightInverse.surjective fun y => by
      simpa using congrArg (fun f : _ →ₗ[k] _ => f y) h2

end FamilyBimodule

end StringNet
