import Canon.Lemmas.Lyubashenko.CTangleCap
import Canon.Lemmas.Tangle.Ribbon.WordClass
import Canon.Lyubashenko.Proofs.ClassDiagram
import Canon.Lyubashenko.Proofs.Contraction.LinkValue
import Canon.Lyubashenko.Proofs.Contraction.SlabEvents

/-!
# The diagram of a cut tangle

A word of slabs whose class is a tangle `T_L` of a framed link, put above the minima of the cuts,
is drawn as a closed diagram of the link once every minimum is followed by two opposite crossings
of its two ends.  These crossings change neither the class nor the contraction, so the
contraction of the word is that of the link.

## Main definitions

* `Lyubashenko.Contraction.cupSlabs`: the minima under the cuts.
* `Lyubashenko.Contraction.padCups`: opposite crossings above every minimum.
* `Lyubashenko.Contraction.sliceOfSlab`: the slice that is read as a slab.

## Main results

* `Lyubashenko.Contraction.linkVal_eq_zv_of_isCutTangle`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits Autonomous
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open TangleB (tripleOfEuclid)
open TangleB.RibbonCat (sig genClass)

noncomputable section

namespace Lyubashenko.Contraction

/-- The minima under the cuts, the last pair first. -/
def cupSlabs : ℕ → List (WordCat.Slab sig)
  | 0 => []
  | m + 1 => cupSlabs m ++ [⟨[], .cup false, cutWord m⟩]

theorem isPath_cupSlabs : ∀ m, WordCat.IsPath [] (cupSlabs m) (cutWord m)
  | 0 => rfl
  | m + 1 => (isPath_cupSlabs m).append ⟨rfl, rfl⟩

/-- The events of the minima under the cuts. -/
theorem map_evOfSlab_cupSlabs : ∀ m,
    (cupSlabs m).map evOfSlab = List.replicate m (.cup 0 false)
  | 0 => rfl
  | m + 1 => by simp [cupSlabs, map_evOfSlab_cupSlabs m, evOfSlab, List.replicate_succ']

/-- A class followed by a minimum on its left is the minimum beside the class. -/
theorem comp_cup_beside (G : TangleB.FramedHom.Stacking) {v : List Bool}
    (f : TangleB.FramedHom [] v) :
    G.comp f (G.tensor (TangleB.FramedHom.strands [])
      (G.tensor (TangleB.FramedHom.cup false) (TangleB.FramedHom.strands v))) =
        G.tensor (u := []) (TangleB.FramedHom.cup false) f := by
  conv_rhs => rw [← G.strands_comp (TangleB.FramedHom.cup false), ← G.comp_strands f,
    G.tensor_comp, G.strands_nil_tensor]
  rw [G.strands_nil_tensor]

/-- The class of the minima under the cuts is the morphism of the little arcs. -/
theorem wordClass_cupSlabs : ∀ m,
    TangleB.FramedHom.stacking.wordClass _ (isPath_cupSlabs m) = cutCups m
  | 0 => rfl
  | m + 1 => by
    set G := TangleB.FramedHom.stacking
    set x : WordCat.Slab sig := ⟨[], .cup false, cutWord m⟩
    refine (G.wordClass_append (isPath_cupSlabs m)
      (show WordCat.IsPath (cutWord m) [x] (cutWord (m + 1)) from ⟨rfl, rfl⟩)).trans ?_
    rw [wordClass_cupSlabs m]
    refine (congrArg (G.comp (cutCups m)) (G.wordClass_singleton x ⟨rfl, rfl⟩)).trans ?_
    refine Eq.trans ?_ (Category.id_comp (X := TangleB.FT.of []) (Y := TangleB.FT.of _)
      (G.tensor (u := []) (TangleB.FramedHom.cup false) (cutCups m))).symm
    exact comp_cup_beside G (cutCups m)

/-- Every minimum is followed by two opposite crossings of its two ends. -/
def padCups : List (WordCat.Slab sig) → List (WordCat.Slab sig)
  | [] => []
  | ⟨l, .cup s, r⟩ :: W => ⟨l, .cup s, r⟩ :: ⟨l, .box (true, s, !s), r⟩ ::
      ⟨l, .box (false, !s, s), r⟩ :: padCups W
  | x :: W => x :: padCups W

theorem isPath_padCups : ∀ {W : List (WordCat.Slab sig)} {v w : List Bool},
    WordCat.IsPath v W w → WordCat.IsPath v (padCups W) w
  | [], _, _, h => h
  | ⟨_, .cup _, _⟩ :: _, _, _, ⟨e, h⟩ =>
    ⟨e, rfl, rfl, isPath_padCups h⟩
  | ⟨_, .box _, _⟩ :: _, _, _, ⟨e, h⟩ => ⟨e, isPath_padCups h⟩
  | ⟨_, .cap _, _⟩ :: _, _, _, ⟨e, h⟩ => ⟨e, isPath_padCups h⟩

/-- The added crossings keep the class. -/
theorem wordClass_padCups : ∀ {W : List (WordCat.Slab sig)} {v w : List Bool}
    (h : WordCat.IsPath v W w),
    TangleB.FramedHom.stacking.wordClass (padCups W) (isPath_padCups h) =
      TangleB.FramedHom.stacking.wordClass W h
  | [], _, _, _ => rfl
  | ⟨_, .box _, _⟩ :: _, _, _, ⟨rfl, h⟩ =>
    congrArg (TangleB.FramedHom.stacking.comp _) (wordClass_padCups h)
  | ⟨_, .cap _, _⟩ :: _, _, _, ⟨rfl, h⟩ =>
    congrArg (TangleB.FramedHom.stacking.comp _) (wordClass_padCups h)
  | ⟨l, .cup s, r⟩ :: W, _, _, ⟨rfl, h⟩ => by
    refine congrArg (TangleB.FramedHom.stacking.comp _) ?_
    set G := TangleB.FramedHom.stacking
    show G.comp (G.tensor (TangleB.FramedHom.strands l)
        (G.tensor (TangleB.FramedHom.crossing true s (!s)) (TangleB.FramedHom.strands r)))
      (G.comp (G.tensor (TangleB.FramedHom.strands l)
        (G.tensor (TangleB.FramedHom.crossing false (!s) s) (TangleB.FramedHom.strands r)))
          (G.wordClass (padCups W) (isPath_padCups h))) = _
    rw [← G.comp_assoc, ← G.tensor_comp, ← G.tensor_comp,
      show G.comp (TangleB.FramedHom.crossing true s (!s))
        (TangleB.FramedHom.crossing false (!s) s) = _ from G.crossing_inv true s (!s),
      G.strands_comp, G.strands_comp, G.tensor_strands, G.tensor_strands]
    exact (G.strands_comp _).trans (wordClass_padCups h)

/-- The slice that is read as the slab, a letter that runs downwards standing for an end that
points downwards. -/
def sliceOfSlab : WordCat.Slab sig → Slice Unit (NoCoupon Unit)
  | ⟨l, g, r⟩ => ⟨l.map fun b => ((), !b), match g with
    | .box (p, s, t) => .crossing ((), !s) ((), !t) p
    | .cup s => .cup ((), !s)
    | .cap s => .cap ((), s), r.map fun b => ((), !b)⟩

@[simp] theorem slabOfSlice_sliceOfSlab : ∀ x, slabOfSlice (sliceOfSlab x) = x
  | ⟨l, .box (p, s, t), r⟩ | ⟨l, .cup s, r⟩ | ⟨l, .cap s, r⟩ => by
    simp [sliceOfSlab, slabOfSlice, genOfGenerator, downs, Function.comp_def]

theorem src_sliceOfSlab : ∀ x, (sliceOfSlab x).src = x.src.map fun b => ((), !b)
  | ⟨l, .box (p, s, t), r⟩ | ⟨l, .cup s, r⟩ | ⟨l, .cap s, r⟩ => by
    simp [sliceOfSlab, Slice.src, Generator.src, WordCat.Slab.src, WordCat.Gen.dom,
      TangleEnd.flip]

theorem tgt_sliceOfSlab : ∀ x, (sliceOfSlab x).tgt = x.tgt.map fun b => ((), !b)
  | ⟨l, .box (p, s, t), r⟩ | ⟨l, .cup s, r⟩ | ⟨l, .cap s, r⟩ => by
    simp [sliceOfSlab, Slice.tgt, Generator.tgt, WordCat.Slab.tgt, WordCat.Gen.cod,
      TangleEnd.flip]

theorem isPath_sliceOfSlab : ∀ {W : List (WordCat.Slab sig)} {v w : List Bool},
    WordCat.IsPath v W w →
      SlicedTangle.IsPath (v.map fun b => ((), !b)) (W.map sliceOfSlab) (w.map fun b => ((), !b))
  | [], _, _, h => congrArg _ h
  | x :: W, _, _, ⟨rfl, h⟩ =>
    ⟨src_sliceOfSlab x, by rw [tgt_sliceOfSlab]; exact isPath_sliceOfSlab h⟩

/-- The events of the slices with every strand reversed are the events of the slabs. -/
theorem evOf_redirect_sliceOfSlab : ∀ x,
    evOf ((sliceOfSlab x).redirect (κ' := Unit) _root_.id fun _ => true) = evOfSlab x
  | ⟨l, .box (p, s, t), r⟩ | ⟨l, .cup s, r⟩ | ⟨l, .cap s, r⟩ => by
    simp [sliceOfSlab, Slice.redirect, Generator.redirect, redirectEnd, evOf, evOfSlab]

/-- With the crossings added, from every minimum a strand climbs to a crossing. -/
theorem cupsReachCrossings_padCups : ∀ W : List (WordCat.Slab sig),
    UnorientedWord.CupsReachCrossings
      (((padCups W).map sliceOfSlab).map (·.forgetDirections)) := by
  intro W
  induction W with
  | nil => intro v l r u e; simp [padCups] at e
  | cons x W ih =>
    obtain ⟨l₀, g, r₀⟩ := x
    intro v l r u e
    cases g with
    | box g =>
      obtain ⟨p, s, t⟩ := g
      rcases v with _ | ⟨a, v⟩
      · simp [padCups, sliceOfSlab, Slice.forgetDirections, Generator.forgetDirections] at e
      · exact ih v l r u (List.cons.inj e).2
    | cap s =>
      rcases v with _ | ⟨a, v⟩
      · simp [padCups, sliceOfSlab, Slice.forgetDirections, Generator.forgetDirections] at e
      · exact ih v l r u (List.cons.inj e).2
    | cup s =>
      simp only [padCups, sliceOfSlab, List.map_cons, Slice.forgetDirections,
        Generator.forgetDirections, List.length_map] at e
      rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;>
        simp only [List.nil_append, List.cons_append, List.cons.injEq,
          UnorientedSlice.mk.injEq, reduceCtorEq, and_false, false_and] at e
      · obtain ⟨⟨rfl, -⟩, rfl⟩ := e
        exact Or.inl (by simp [UnorientedWord.Reaches])
      · exact ih v l r u e.2.2.2

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- The added crossings keep the contraction. -/
theorem sim_padCups : ∀ {W : List (WordCat.Slab sig)} {D : List Bool},
    Valid ((padCups W).map evOfSlab) D → Sim j α D ((padCups W).map evOfSlab) (W.map evOfSlab)
  | [], _, h => Sim.refl h
  | ⟨_, .box _, _⟩ :: _, _, h => Sim.cons _ h fun _ => sim_padCups
  | ⟨_, .cap _, _⟩ :: _, _, h => Sim.cons _ h fun _ => sim_padCups
  | ⟨l, .cup s, r⟩ :: W, _, h => Sim.cons _ h fun D ⟨hk, hk', hV⟩ => by
    have hs : swapAt (swapAt D l.length) l.length = D := by
      refine List.ext_getElem? fun n => ?_
      rw [getElem?_swapAt _ _ _ (by rwa [Canon.SlicedTangle.length_swapAt]),
        getElem?_swapAt _ _ _ hk, Equiv.swap_apply_self]
    rw [hs] at hV
    exact (sim_crossingPair true hk hV).trans (sim_padCups hV)

/-- A diagram of a link, whatever the directions of its strands, has the contraction of the
link. -/
theorem linkVal_eq_of_representsFramed (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    {L : SpatialFramedLink} {d : SlicedTangle Unit (NoCoupon Unit) [] []}
    (h : d.linkDiagram.RepresentsFramed L) : linkVal j α L = zv j α (evs d.slices) [] := by
  obtain ⟨d', hd', rfl⟩ := SlicedTangle.exists_isNumberedDiagram h
  simp only [SlicedTangle.colourStrands, evs_colourStrands]
  exact linkVal_eq hj hα hd'.isComponentLabelled hd'.representsFramed

/-- **The contraction of a cut tangle.** The word of a tangle of a link, put above the minima of
the cuts, has the contraction of the link read in Euclidean space and in period one. -/
theorem linkVal_eq_zv_of_isCutTangle (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    {m : ℕ} {f : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []}
    {K : Knot.FramedLink (ℝ × ℝ × ℝ) m} (hf : IsCutTangle f K)
    {W : List (WordCat.Slab sig)} (h : WordCat.IsPath (cutWord m) W [])
    (hW : (TangleB.FramedHom.stacking.wordClass W h : TangleB.FT.of (cutWord m) ⟶ TangleB.FT.of []) =
      f) :
    linkVal j α (K.mapLinear tripleOfEuclid.symm).toPeriodOneFramed =
      zv j α ((cupSlabs m ++ W).map evOfSlab) [] := by
  obtain ⟨P, hP, hK⟩ := hf.exists_isMember_equivalent
  set W' := cupSlabs m ++ W with hW'
  have h₀ : WordCat.IsPath [] W' [] := (isPath_cupSlabs m).append h
  let d : SlicedTangle Unit (NoCoupon Unit) [] [] :=
    ⟨(padCups W').map sliceOfSlab, isPath_sliceOfSlab (isPath_padCups h₀)⟩
  have hd : d.slices.map slabOfSlice = padCups W' := by simp [d, Function.comp_def]
  have hclass : TangleB.FramedHom.stacking.wordClass W' h₀ = cutCups m ≫ f := by
    refine (TangleB.FramedHom.stacking.wordClass_append (isPath_cupSlabs m) h).trans ?_
    rw [wordClass_cupSlabs, hW]
    rfl
  have hrep := representsFramed_of_isClassOf d (cupsReachCrossings_padCups W')
    (hd.symm ▸ isPath_padCups h₀ : WordCat.IsPath [] (d.slices.map slabOfSlice) [])
    (P := P) (by
      rw [TangleB.FramedHom.stacking.wordClass_congr hd _ (isPath_padCups h₀),
        wordClass_padCups h₀, hclass]
      exact hP) hK
  rw [linkVal_eq_of_representsFramed hj hα hrep,
    ← zv_evs_redirect hj hα _root_.id (fun _ => true) d]
  have he : evs (d.redirect (κ' := Unit) _root_.id fun _ => true).slices =
      (padCups W').map evOfSlab := by
    simp [d, evs, SlicedTangle.redirect, Function.comp_def, evOf_redirect_sliceOfSlab]
  rw [he]
  exact (sim_padCups (valid_evOfSlab (isPath_padCups h₀))).zv_eq [] rfl
    fun _ hn => absurd hn (Nat.not_lt_zero _)

end Lyubashenko.Contraction
