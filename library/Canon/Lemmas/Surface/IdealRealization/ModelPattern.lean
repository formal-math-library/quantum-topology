/-
Tools for side labellings given by explicit formulas: connectedness and the number of cusps.
-/
import Canon.Lemmas.Surface.IdealRealization.SimplyConnected
import Canon.Lemmas.Surface.IdealVertex
import Canon.Surface.IdealTriangulation.Vertex

/-!
# Side labellings given by formulas

A labelling `side : F → Fin 3 → E` of the sides of a family of ideal triangles describes a
surface without boundary when every label is used by exactly two sides.  This file collects what
is needed to check, for a labelling given by explicit formulas, the properties that determine the
surface:

* `Surface.sideLeTwo_of_injOn`, `Surface.IdealRealization.connectedSpace_of_faceLinked`: no label
  is used three times when the faces fall into two kinds on each of which the labelling is
  injective, and the glued space is connected when every face is joined to one face by a chain of
  faces with a common label;
* `Surface.card_quot_eq_of_forall`: the number of classes of a relation is the number of values of
  an invariant which separates the classes.  For `Surface.CornerGlued side` the classes are the
  cusps of the glued space.
-/

open Set

namespace Surface

variable {F E : Type*} {side : F → Fin 3 → E}

/-- No label is used by three sides as soon as the faces fall into two kinds, given by a map to
`Bool`, and two different sides of faces of the same kind never carry the same label. -/
theorem sideLeTwo_of_injOn (kind : F → Bool)
    (h : ∀ p q : F × Fin 3, kind p.1 = kind q.1 → side p.1 p.2 = side q.1 q.2 → p = q) :
    SideLeTwo side := by
  intro p q r hpq hqr
  by_cases h1 : kind p.1 = kind q.1
  · exact Or.inl (h p q h1 hpq)
  · by_cases h2 : kind q.1 = kind r.1
    · exact Or.inr (Or.inl (h q r h2 hqr))
    · refine Or.inr (Or.inr (h p r ?_ (hpq.trans hqr)))
      cases hp : kind p.1 <;> cases hq : kind q.1 <;> cases hr : kind r.1 <;> simp_all

/-- The number of classes of a relation `r` is the number of values of an invariant `c` of `r`
that takes every value and separates the classes. -/
theorem card_quot_eq_of_forall {α ι : Type*} {r : α → α → Prop} (c : α → ι)
    (hc : ∀ a b, r a b → c a = c b) (hsurj : Function.Surjective c)
    (hrel : ∀ a b, c a = c b → Relation.EqvGen r a b) : Nat.card (Quot r) = Nat.card ι := by
  refine Nat.card_congr (Equiv.ofBijective (Quot.lift c hc) ⟨?_, ?_⟩)
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact Quot.eq.2 (hrel a b hab)
  · intro i
    obtain ⟨a, rfl⟩ := hsurj i
    exact ⟨Quot.mk r a, rfl⟩

namespace IdealRealization

/-- The images of two faces with a common label meet: at the midpoint of the common edge. -/
theorem range_mk_inter_range_mk_nonempty {f g : F} (h : FaceLinked side f g) :
    (range (mk side f) ∩ range (mk side g)).Nonempty := by
  obtain ⟨k, l, hkl⟩ := h
  by_cases hne : (f, k) = (g, l)
  · obtain rfl : f = g := congrArg Prod.fst hne
    exact ⟨mk side f centre, ⟨centre, rfl⟩, ⟨centre, rfl⟩⟩
  · exact ⟨mk side f (sideMidpoint k), ⟨_, rfl⟩,
      ⟨IdealTriangulation.sideSwap l k (sideMidpoint k),
        (mk_eq_mk_of_glued (sideGlued_sideSwap hne hkl (sideMidpoint_add_two k))).symm⟩⟩

/-- The glued space is connected when every face is joined to one face `f₀` by a chain of faces
in which consecutive faces have sides with the same label. -/
theorem connectedSpace_of_faceLinked (f₀ : F)
    (h : ∀ f, Relation.ReflTransGen (FaceLinked side) f f₀) :
    ConnectedSpace (IdealRealization side) := by
  have hcov : (⋃ f, range (mk side f)) = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨f, x, rfl⟩ := exists_rep z
    exact mem_iUnion.2 ⟨f, x, rfl⟩
  have hpre : IsPreconnected (⋃ f, range (mk side f)) := by
    refine IsPreconnected.iUnion_of_reflTransGen
      (fun f => (isPreconnected_range (continuous_mk side f))) fun f g => ?_
    have hmono : FaceLinked side ≤
        fun a b => (range (mk side a) ∩ range (mk side b)).Nonempty :=
      fun a b hab => range_mk_inter_range_mk_nonempty hab
    have h1 : Relation.ReflTransGen
        (fun a b => (range (mk side a) ∩ range (mk side b)).Nonempty) f f₀ :=
      Relation.ReflTransGen.mono hmono f f₀ (h f)
    have h2 : Relation.ReflTransGen
        (fun a b => (range (mk side a) ∩ range (mk side b)).Nonempty) f₀ g := by
      have h3 := Relation.reflTransGen_swap.2 (Relation.ReflTransGen.mono hmono g f₀ (h g))
      refine Relation.ReflTransGen.mono (fun a b hab => ?_) f₀ g h3
      have hab' : (range (mk side b) ∩ range (mk side a)).Nonempty := hab
      rwa [inter_comm] at hab'
    exact h1.trans h2
  rw [hcov] at hpre
  exact { toPreconnectedSpace := ⟨hpre⟩, toNonempty := ⟨mk side f₀ centre⟩ }

end IdealRealization

end Surface
