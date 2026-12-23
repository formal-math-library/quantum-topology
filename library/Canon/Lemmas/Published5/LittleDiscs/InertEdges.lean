/-
Edges of little discs over inert maps.
-/
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.InfinityCat.CoCartesianUlift
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.Published5.LittleDiscs.Simplices

/-!
# Edges of little discs over inert maps

A morphism of little discs over an inert map of pointed sets forgets some discs and embeds each
other one alone in a disc.  Growing these discs to unit discs joins it to the morphism that forgets
the same discs and keeps the others.  So its edge is coCartesian: in the ∞-operad of little discs
the inert edges are all edges over inert maps.

## Main results

* `Links5.LittleDiscs.isCoCartesianEdge_of_isInert`
* `Links5.LittleDiscs.isInertEdgeOver_liftProj_iff`
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory
open CoherentNerve InfinityCat

noncomputable section

namespace Links5.LittleDiscs

open Published5 (LittleDiscs LittleDiscsOperad)
open Published5.LittleDiscs (Disc IsApart Slot indexFunctor isConstantOnEdges_indexFunctor)

variable {n : ℕ} {p q r : LittleDiscs n}

/-- The little disc `d` on its way from the unit disc. -/
def shrink (d : Disc n) (t : unitInterval) : Disc n where
  radius := 1 - t + t * d.radius
  centre := (t : ℝ) • d.centre
  radius_pos := by
    rcases eq_or_lt_of_le t.2.2 with h | h
    · rw [h]
      linarith [d.radius_pos]
    · nlinarith [mul_nonneg t.2.1 d.radius_pos.le]
  radius_add_norm_le := by
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    nlinarith [mul_le_mul_of_nonneg_left d.radius_add_norm_le t.2.1]
  radius_eq_one h := by
    rw [d.radius_eq_one h]
    ring

/-- Every little disc is joined to the unit disc. -/
theorem joined_id (d : Disc n) : Joined (Disc.id n) d := by
  refine ⟨⟨⟨shrink d, Operad.LittleDisk.continuous_iff.2 ⟨?_, ?_⟩⟩, ?_, ?_⟩⟩
  · exact (continuous_const.sub continuous_subtype_val).add
      (continuous_subtype_val.mul continuous_const)
  · exact continuous_subtype_val.smul continuous_const
  · exact Operad.LittleDisk.ext (by simp [shrink, Disc.id]) (by simp [shrink, Disc.id])
  · exact Operad.LittleDisk.ext (by simp [shrink]) (by simp [shrink])

section Along

variable (α : Fin p.card → Option (Fin q.card))
  (hα : ∀ i i' j, α i = some j → α i' = some j → i = i') (d : Fin p.card → Disc n)

/-- What a morphism with the map of pointed sets `α` and the little discs `d` does with a disc. -/
def slotAlong (i : Fin p.card) : Slot q :=
  (α i).elim (Sum.inl PUnit.unit) fun j => Sum.inr ⟨j, d i⟩

/-- A disc that goes to the base point. -/
theorem slotAlong_of_none {i : Fin p.card} (h : α i = none) :
    slotAlong α d i = Sum.inl PUnit.unit := by
  rw [slotAlong, h]
  rfl

/-- A disc that goes into the disc with the index `j`. -/
theorem slotAlong_of_some {i : Fin p.card} {j : Fin q.card} (h : α i = some j) :
    slotAlong α d i = Sum.inr ⟨j, d i⟩ := by
  rw [slotAlong, h]
  rfl

/-- The index of the disc into which a disc goes. -/
theorem index_slotAlong (i : Fin p.card) : (slotAlong α d i).index = α i := by
  rcases h : α i with _ | j
  · rw [slotAlong_of_none α d h]
    rfl
  · rw [slotAlong_of_some α d h]
    rfl

variable {α} in
/-- The morphism with the little discs `d` over a map of pointed sets that identifies no two
points. -/
def along : p ⟶ q :=
  ⟨slotAlong α d, fun i i' j _ _ hne h h' => absurd (hα i i' j
    ((index_slotAlong α d i).symm.trans (congrArg Slot.index h))
    ((index_slotAlong α d i').symm.trans (congrArg Slot.index h'))) hne⟩

/-- The morphism depends continuously on the little discs. -/
theorem continuous_along : Continuous fun d : Fin p.card → Disc n => (along hα d : p ⟶ q) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  rcases h : α i with _ | j
  · exact continuous_const.congr fun d => (slotAlong_of_none α d h).symm
  · have hc : Continuous fun d : Fin p.card → Disc n => (Sum.inr ⟨j, d i⟩ : Slot q) :=
      continuous_inr.comp (continuous_sigmaMk.comp (continuous_apply i))
    exact hc.congr fun d => (slotAlong_of_some α d h).symm

/-- Morphisms over one map with different little discs are joined. -/
theorem joined_along : Joined (along hα (fun _ => Disc.id n) : p ⟶ q) (along hα d) :=
  (show Joined (fun _ => Disc.id n) d from ⟨Path.pi fun i => (joined_id (d i)).somePath⟩).map
    (continuous_along α hα)

end Along

/-- A morphism over a map that identifies no two points is determined by its little discs. -/
theorem exists_eq_along (f : p ⟶ q)
    (hα : ∀ i i' j, (f.1 i).index = some j → (f.1 i').index = some j → i = i') :
    ∃ d, f = along hα d := by
  have h : ∀ i, ∃ d : Disc n, ∀ j c, f.1 i = Sum.inr ⟨j, c⟩ → c = d := fun i => by
    rcases f.1 i with u | ⟨j, c⟩
    · exact ⟨Disc.id n, fun _ _ h => absurd h Sum.inl_ne_inr⟩
    · exact ⟨c, fun j' c' h => by
        obtain ⟨-, h⟩ := Sigma.mk.inj (Sum.inr.inj h)
        exact (eq_of_heq h).symm⟩
  choose d hd using h
  refine ⟨d, Subtype.ext (funext fun i => ?_)⟩
  change f.1 i = slotAlong (fun i => (f.1 i).index) d i
  rcases hi : f.1 i with u | ⟨j, c⟩
  · exact (slotAlong_of_none (fun i => (f.1 i).index) d (congrArg Slot.index hi)).symm
  · rw [slotAlong_of_some (fun i => (f.1 i).index) d (congrArg Slot.index hi), hd i j c hi]

/-- The morphism that forgets the discs that an inert map sends to the base point, and keeps the
others, is strictly coCartesian. -/
theorem isStrictlyCoCartesian_along {α : Fin p.card → Option (Fin q.card)}
    (hα : ∀ i i' j, α i = some j → α i' = some j → i = i') {s : Fin q.card → Fin p.card}
    (hs : ∀ j, α (s j) = some j) :
    IsStrictlyCoCartesian (indexFunctor n) (along hα (fun _ => Disc.id n) : p ⟶ q) := by
  let e : p ⟶ q := along hα fun _ => Disc.id n
  have hsi : ∀ (i i' : Fin q.card) (j : Fin p.card), some (s i) = some j → some (s i') = some j →
      i = i' := fun i i' j h h' => Option.some_injective _ ((hs i).symm.trans
        ((congrArg α (Option.some_injective _ (h.trans h'.symm))).trans (hs i')))
  let f : q ⟶ p := along (α := fun j => some (s j)) hsi fun _ => Disc.id n
  have hfe : f ≫ e = 𝟙 q := Subtype.ext (funext fun j =>
    (Slot.id_comp (p := p) (q := q) e.1 (s j)).trans
      (slotAlong_of_some α (fun _ => Disc.id n) (hs j)))
  intro r β d x hx
  refine ⟨sComp (constSimplex f d) x, ⟨?_, ?_⟩, fun y hy => ?_⟩
  · have h := (over_constSimplex (indexFunctor n) f d).sComp hx
    rwa [← Category.assoc, ← Functor.map_comp, hfe, CategoryTheory.Functor.map_id,
      Category.id_comp] at h
  · refine familyOf_ext fun t => ?_
    rw [familyOf_sComp, familyOf_sComp, familyOf_constSimplex, familyOf_constSimplex]
    refine Subtype.ext (funext fun i => ?_)
    have hi : ((familyOf x t).1 i).index = (α i).bind β :=
      (congrFun (index_familyOf hx t) i).trans
        (congrArg (fun a => a.bind β) (index_slotAlong α (fun _ => Disc.id n) i))
    change Slot.comp (slotAlong α (fun _ => Disc.id n) i) (f ≫ familyOf x t).1 = _
    rcases h : α i with _ | j
    · rw [slotAlong_of_none α _ h]
      rw [h] at hi
      rcases hx' : (familyOf x t).1 i with u | ⟨k, c⟩
      · rfl
      · rw [hx'] at hi
        exact absurd hi (Option.some_ne_none k)
    · obtain rfl : i = s j := hα i (s j) j h (hs j)
      rw [slotAlong_of_some α _ h]
      exact (Slot.id_comp (p := q) (q := r) (f ≫ familyOf x t).1 j).trans
        (Slot.id_comp (p := p) (q := r) (familyOf x t).1 (s j))
  · rw [← hy.2]
    refine Eq.trans ?_ (sComp_assoc (constSimplex f d) (constSimplex e d) y)
    rw [sComp_constSimplex, hfe, constSimplex_id, sId_comp]

/-- **An edge of little discs over an inert map is coCartesian.** -/
theorem isCoCartesianEdge_of_isInert (f : p ⟶ q) (hf : FinPtd.IsInert ((indexFunctor n).map f)) :
    IsCoCartesianEdge (LittleDiscsOperad.proj n)
      ((ofNerve (LittleDiscs n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have : ∀ a b : LittleDiscs n, SSet.KanComplex (sHom a b) := fun a b =>
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  choose s hs hu using show ∀ j : Fin q.card, ∃! i, (f.1 i).index = some j from hf
  have hα : ∀ i i' j, (f.1 i).index = some j → (f.1 i').index = some j → i = i' :=
    fun i i' j h h' => (hu j i h).trans (hu j i' h').symm
  obtain ⟨d, hd⟩ := exists_eq_along f hα
  let e : p ⟶ q := along hα fun _ => Disc.id n
  have hid : ∀ (j j' k : Fin q.card), some j = some k → some j' = some k → j = j' :=
    fun _ _ _ h h' => Option.some_injective _ (h.trans h'.symm)
  let g : q ⟶ q := along (α := some) hid fun j => d (s j)
  have hfe : e ≫ g = f := by
    rw [hd]
    refine Subtype.ext (funext fun i => ?_)
    change Slot.comp (slotAlong (fun i => (f.1 i).index) (fun _ => Disc.id n) i) g.1 =
      slotAlong (fun i => (f.1 i).index) d i
    rcases h : (f.1 i).index with _ | j
    · rw [slotAlong_of_none _ _ h, slotAlong_of_none _ _ h]
      rfl
    · rw [slotAlong_of_some _ _ h, slotAlong_of_some _ _ h, hα i (s j) j h (hs j)]
      exact Slot.id_comp (p := q) (q := q) g.1 j
  obtain ⟨γ, hγ, hγ'⟩ := (FactorizationHomology.exists_edge_toSSet_iff_joined
    (TopCat.of (q ⟶ q)) _ _).2 (joined_along (q := q) some hid fun j => d (s j))
  have h := (isStrictlyCoCartesian_along hα hs).isHomotopyCoCartesian_comp (indexFunctor n)
    (isConstantOnEdges_indexFunctor n) g (𝟙 q)
    γ (hγ.trans (homEquiv'_eq (𝟙 q)).symm)
    ((hγ'.trans (homEquiv'_eq g).symm).trans (congrArg _ (Category.comp_id g).symm))
    γ (hγ.trans (homEquiv'_eq (𝟙 q)).symm)
    ((hγ'.trans (homEquiv'_eq g).symm).trans (congrArg _ (Category.id_comp g).symm))
  rw [hfe] at h
  exact isCoCartesianEdge_ofNerve_app_mk₁_of_isHomotopyCoCartesian _
    (isConstantOnEdges_indexFunctor n) (LittleDiscsOperad.proj n) (fun _ _ => rfl) _ h

/-- **In the ∞-operad of little discs the inert edges are all edges over inert maps.** -/
theorem isInertEdgeOver_liftProj_iff (e : (LittleDiscsOperad.lift.{u} n) _⦋1⦌) :
    IsInertEdgeOver (LittleDiscsOperad.liftProj.{u} n) e ↔
      NFin.IsInertEdge ((LittleDiscsOperad.liftProj.{u} n).app _ e) := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨e⟩ := e
  obtain ⟨p, q, f, rfl⟩ : ∃ (p q : LittleDiscs n) (f : p ⟶ q),
      e = (ofNerve (LittleDiscs n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, eq_ofOrderFunctor_mk₁ e⟩
  refine isCoCartesianEdge_uliftFunctor NFin.liftIso.{u} (isCoCartesianEdge_of_isInert f ?_)
  have hp : (LittleDiscsOperad.proj n).app (op ⦋1⦌)
      ((ofNerve (LittleDiscs n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        (ComposableArrows.mk₁ f ⋙ indexFunctor n : ComposableArrows _ 1) :=
    toNerveApp_ofOrderFunctor (isConstantOnEdges_indexFunctor n) 1 (ComposableArrows.mk₁ f)
  change FinPtd.IsInert (ComposableArrows.hom ((LittleDiscsOperad.proj n).app (op ⦋1⦌) _ ⋙
    LittleCubesOperad.liftFinPtd.{u} : ComposableArrows FinPtd.{u} 1)) at h
  rw [hp] at h
  exact h

end Links5.LittleDiscs
