/-
The nerve of little discs in two presentations, with the action of isometries.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsMove
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.Links5.Proofs.LittleDiscs.Functor

/-!
# The nerve of little discs in two presentations

The simplicial functor `Links5.LittleDiscs.functor n` is an isomorphism on mapping spaces, so it
gives an isomorphism of the coherent nerves `Canon.LittleDiscs.nerve n` and
`Published5.LittleDiscsOperad n`.  It carries the action of a linear isometry on the one
to that on the other.

## Main definitions and results

* `Links5.LittleDiscs.bijective_toSing`: the functor is bijective on the simplices of the mapping
  spaces.
* `Links5.LittleDiscs.moveFunctor_comp_functor`: it commutes with the action of an isometry.
* `Links5.LittleDiscs.nerveIso n`: the isomorphism of the nerves.
* `Links5.LittleDiscs.moveMap_comp_nerveIso_hom`: it commutes with the action of an isometry.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Operad SimplicialCategory

noncomputable section

namespace Links5.LittleDiscs

open Canon (SegalGamma RectilinearFamily TopologicalSimplex)
open Published5 (LittleDiscs)
open Published5.LittleDiscs (Slot Disc)

variable {n : ℕ}

/-- The index of the disc into which a disc goes. -/
theorem index_slotAt {X Y : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l)
    (t : TopologicalSimplex l) (i : Fin X.card) : (slotAt f t i).index = f.map.toFun i := by
  rcases h : f.map.toFun i with - | j
  · rw [slotAt_of_none h]
    rfl
  · rw [slotAt_of_some h]
    rfl

/-- The little disc of a slot; the unit disc for the base point. -/
def discOf {q : LittleDiscs n} (s : Slot q) : Disc n :=
  Sum.elim (fun _ => Disc.id n) (fun s => s.2) s

/-- The little disc depends continuously on the slot. -/
theorem continuous_discOf (q : LittleDiscs n) : Continuous (discOf : Slot q → Disc n) :=
  continuous_const.sumElim (continuous_sigma fun _ => continuous_id)

/-- The little disc of a slot of a family of embeddings. -/
theorem discOf_slotAt {X Y : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l)
    (t : TopologicalSimplex l) (i : Fin X.card) : discOf (slotAt f t i) = discAt f t i := by
  rcases h : f.map.toFun i with - | j
  · rw [slotAt_of_none h]
    refine LittleDisk.ext ?_ ?_
    · change 1 = f.radius i t
      rw [f.radius_of_none i h]
      rfl
    · change 0 = f.centre i t
      rw [f.centre_of_none i h]
      rfl
  · rw [slotAt_of_some h]
    rfl

/-- A slot is determined by its index and its little disc. -/
theorem slot_ext {q : LittleDiscs n} {s s' : Slot q} (h : s.index = s'.index)
    (h' : discOf s = discOf s') : s = s' := by
  rcases s with u | ⟨j, d⟩ <;> rcases s' with u' | ⟨j', d'⟩
  · rfl
  · exact absurd h.symm (Option.some_ne_none j')
  · exact absurd h (Option.some_ne_none j)
  · obtain rfl : j = j' := Option.some_injective _ h
    obtain rfl : d = d' := h'
    rfl

/-- The slot with a given index and its little disc. -/
theorem eq_inr_of_index {q : LittleDiscs n} {s : Slot q} {j : Fin q.card}
    (h : s.index = some j) : s = Sum.inr ⟨j, discOf s⟩ :=
  slot_ext h rfl

/-- The slot without index. -/
theorem discOf_of_index {q : LittleDiscs n} {s : Slot q} (h : s.index = none) :
    discOf s = Disc.id n := by
  rcases s with u | ⟨j, d⟩
  · rfl
  · exact absurd h (Option.some_ne_none j)

/-- The little discs of a continuous family of morphisms form a continuous family. -/
theorem continuous_discOf_family {p q : LittleDiscs n} {l : ℕ}
    (F : C(TopologicalSimplex l, (p ⟶ q))) (i : Fin p.card) :
    Continuous fun t => discOf ((F t).1 i) :=
  (continuous_discOf q).comp ((Published5.LittleDiscs.continuous_slot i).comp F.continuous)

/-- The family of embeddings of a continuous family of morphisms with constant indices. -/
def ofFamily {X Y : SegalGamma} {l : ℕ}
    (F : C(TopologicalSimplex l, (obj n X ⟶ obj n Y)))
    (α : Fin X.card → Option (Fin Y.card)) (hα : ∀ t i, ((F t).1 i).index = α i) :
    RectilinearFamily n X Y l where
  map := ⟨α⟩
  centre i := ⟨fun t => (discOf ((F t).1 i)).centre,
    LittleDisk.continuous_centre.comp (continuous_discOf_family F i)⟩
  radius i := ⟨fun t => (discOf ((F t).1 i)).radius,
    LittleDisk.continuous_radius.comp (continuous_discOf_family F i)⟩
  radius_pos i t := (discOf ((F t).1 i)).radius_pos
  inside i t _ := by
    rw [add_comm]
    exact (discOf ((F t).1 i)).radius_add_norm_le
  separated i i' t hne h h' := by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
    have ha := (F t).2 i i' j _ _ hne (eq_inr_of_index ((hα t i).trans hj))
      (eq_inr_of_index ((hα t i').trans (h'.symm.trans hj)))
    rw [LittleDisk.apart_iff, ← dist_eq_norm] at ha
    exact ha
  centre_of_none i h := ContinuousMap.ext fun t =>
    congrArg LittleDisk.centre (discOf_of_index ((hα t i).trans h))
  radius_of_none i h := ContinuousMap.ext fun t =>
    congrArg LittleDisk.radius (discOf_of_index ((hα t i).trans h))
  radius_of_dim_zero h i := by
    subst h
    exact ContinuousMap.ext fun t => (discOf ((F t).1 i)).radius_eq_one inferInstance

/-- The functor is bijective on the simplices of the mapping spaces: a singular simplex of the space
of morphisms has constant indices. -/
theorem bijective_toSing (X Y : SegalGamma) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (toSing (n := n) (X := X) (Y := Y) (d := d)) := by
  have t₀ : stdSimplex ℝ (Fin (d.unop.len + 1)) := stdSimplex.vertex 0
  constructor
  · intro f f' h
    have h' : ∀ t i, slotAt f t i = slotAt f' t i := fun t i => by
      have := (familyOf_toSing f t).symm.trans ((congrArg (familyOf · t) h).trans
        (familyOf_toSing f' t))
      exact congrFun (congrArg Subtype.val this) i
    have hd : ∀ t i, discAt f t i = discAt f' t i := fun t i => by
      rw [← discOf_slotAt, ← discOf_slotAt, h' t i]
    refine RectilinearFamily.ext (SegalGamma.Hom.ext (funext fun i => ?_))
      (funext fun i => ContinuousMap.ext fun t => congrArg LittleDisk.centre (hd t i))
      (funext fun i => ContinuousMap.ext fun t => congrArg LittleDisk.radius (hd t i))
    rw [← index_slotAt f t₀, ← index_slotAt f' t₀, h' t₀ i]
  · intro σ
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1
        (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
    have hα : ∀ t i, ((familyOf σ t).1 i).index = ((familyOf σ t₀).1 i).index := fun t i =>
      Slot.index_eq_of_continuous
        ((Published5.LittleDiscs.continuous_slot i).comp (familyOf σ).continuous) t t₀
    refine ⟨ofFamily (familyOf σ) _ hα, familyOf_ext fun t => ?_⟩
    rw [familyOf_toSing]
    refine Subtype.ext (funext fun i => slot_ext ?_ ?_)
    · exact (index_slotAt _ t i).trans (hα t i).symm
    · exact (discOf_slotAt _ t i).trans rfl

variable (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

/-- Moving the discs of a family of embeddings moves the morphisms at the points of the simplex. -/
theorem homAt_moveCentre {X Y : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l)
    (t : TopologicalSimplex l) :
    homAt (f.moveCentre g) t = Published5.LittleDiscs.moveHom g (homAt f t) := by
  refine Subtype.ext (funext fun i => ?_)
  change slotAt (f.moveCentre g) t i = (slotAt f t i).move g
  rcases h : f.map.toFun i with - | j
  · rw [slotAt_of_none h, slotAt_of_none (f := f.moveCentre g) h]
    rfl
  · rw [slotAt_of_some h, slotAt_of_some (f := f.moveCentre g) h]
    rfl

/-- **The action of an isometry on the simplicial category of little discs is the same in both
presentations.** -/
theorem moveFunctor_comp_functor :
    (Canon.LittleDiscs.moveFunctor g).comp SSet.{0} (functor n) =
      (functor n).comp SSet.{0} (Published5.LittleDiscs.moveFunctor g) := by
  refine EnrichedFunctor.ext SSet.{0} (fun _ => rfl) fun X Y => (Category.comp_id _).trans ?_
  ext d f
  refine familyOf_ext fun t => ?_
  exact homAt_moveCentre g f t

/-- The map of nerves that composes a simplex with the functor. -/
def nerveMap (n : ℕ) : Canon.LittleDiscs.nerve n ⟶ Published5.LittleDiscsOperad n :=
  CoherentNerve.mapOfEnriched (functor n)

/-- In every dimension the map of nerves is a bijection. -/
theorem bijective_nerveMap_app (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((nerveMap n).app d) := by
  have hmap : ∀ X Y d, Function.Injective (((functor n).map X Y).app d) :=
    fun X Y d => (bijective_toSing _ _ d).1
  refine ⟨CoherentNerve.comp_injective (G := functor n) ?_ hmap, fun S => ?_⟩
  · rintro ⟨m⟩ ⟨m'⟩ h
    obtain rfl : m = m' := h
    rfl
  · exact CoherentNerve.exists_comp_eq hmap S
      (fun a => ForgetEnrichment.of SSet.{0} (Canon.LittleDiscs.of ⟨(S.obj ⟨a⟩).card⟩))
      (fun _ => rfl) fun a b d s => (bijective_toSing _ _ d).2 _

/-- **The nerves of little discs in the two presentations are isomorphic.** -/
def nerveIso (n : ℕ) : Canon.LittleDiscs.nerve n ≅ Published5.LittleDiscsOperad n :=
  NatIso.ofComponents (fun d => (Equiv.ofBijective _ (bijective_nerveMap_app n d)).toIso)
    fun f => (nerveMap n).naturality f

/-- **The isomorphism of the nerves carries the action of an isometry on the one to that on the
other.** -/
theorem moveMap_comp_nerveIso_hom :
    Canon.LittleDiscs.moveMap g ≫ (nerveIso n).hom =
      (nerveIso n).hom ≫ Published5.LittleDiscs.moveMap g :=
  (CoherentNerve.mapOfEnriched_comp (Canon.LittleDiscs.moveFunctor g) (functor n)).symm.trans
    ((congrArg CoherentNerve.mapOfEnriched (moveFunctor_comp_functor g)).trans
      (CoherentNerve.mapOfEnriched_comp (functor n) (Published5.LittleDiscs.moveFunctor g)))

end Links5.LittleDiscs
