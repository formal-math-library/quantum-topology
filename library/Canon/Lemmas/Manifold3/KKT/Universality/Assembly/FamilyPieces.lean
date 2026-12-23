/-
The pieces of the manifolds of an alternating sum of Y-graphs.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Reduction
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.MemberFraming

/-!
# The pieces of the manifolds of an alternating sum

Every manifold of the alternating sum is cut into a piece for each member, the piece of its
neighbourhood, and the rest.  The identifications of the pieces of subfamilies in the same state
are the transfers, defined on the piece of the neighbourhood of the member or of the complement of
the supports.  Forms on the manifolds which these identifications carry into each other make a
family in pieces.

## Main definitions and results

* `Manifold3.KKT.GluedFamily`: the manifolds with their gluing maps and the supports.
* `Manifold3.KKT.exists_gluedFamily`: they exist.
* `Manifold3.KKT.GluedFamily.toSplitFamily`: the family in pieces of forms.
* `Manifold3.KKT.GluedFamily.framing_change`: the identifications carry framings into each other.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

open Manifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → V₃ → M.carrier} {U O : Fin d → Set M.carrier}

/-- The manifolds of an alternating sum with their gluing maps, disjoint open sets, one for each
member, and compact supports in them containing the solid tori. -/
structure GluedFamily (κ : ∀ i, Fin (S i).numEdges × Bool → V₃ → M.carrier)
    (O : Fin d → Set M.carrier) where
  /-- The manifold of a subfamily. -/
  manifold : Finset (Fin d) → BordismB.ClosedOrientedManifold 3
  /-- Its gluing maps. -/
  gluing : ∀ s, ParallelGluing M.orientation (memberTubes κ) (memberSet S s)
    (manifold s).orientation
  /-- The support of a member. -/
  support : Fin d → Set M.carrier
  /-- The open sets are open. -/
  isOpen_nbhd : ∀ i, IsOpen (O i)
  /-- They are disjoint. -/
  disjoint_nbhd : Pairwise fun i j => Disjoint (O i) (O j)
  /-- The supports are compact. -/
  isCompact_support : ∀ i, IsCompact (support i)
  /-- The supports lie in the open sets. -/
  support_subset : ∀ i, support i ⊆ O i
  /-- The closed solid tori lie in the supports. -/
  tube_mem : ∀ (p : memberCores S) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → memberTubes κ p (t, w) ∈ support p.1

/-- **The family exists** for supports of the members and any open sets between the supports and
the neighbourhoods, and carries turned framings for every framing of the neighbourhoods. -/
theorem exists_gluedFamily {W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3}
    (hW : ∀ s, Nonempty (W s).carrier) (hY : ∀ i, (S i).IsYGraph)
    {K : Fin d → Set M.carrier} (hK : ∀ i, IsMemberSupport (S i) (U i) (κ i) (K i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hsurg : ∀ s : Finset (Fin d), Clasper.IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation)
    (hO : ∀ i, IsOpen (O i)) (hKO : ∀ i, K i ⊆ O i) (hOU : ∀ i, O i ⊆ U i) :
    ∃ P : GluedFamily κ O, P.manifold = W ∧ P.support = K ∧
      ∀ (τ : (p : M.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (V : Set M.carrier), IsOpen V →
      (∀ i, U i ⊆ V) →
      IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) V →
      (∀ x ∈ V, _root_.Orientation.map (Fin (finrank ℝ E₃)) (τ x)
        ((Orientation.euclidean 3).toFun 0) = M.orientation.toFun x) →
      ∃ D : MemberTurns κ U τ, D.support = P.support := by
  have hG := fun s => exists_memberGluing (κ := κ) (N := W s) (hsurg s)
  exact ⟨⟨W, fun s => (hG s).some, K, hO, fun i j hij => (hU hij).mono (hOU i) (hOU j),
    fun i => (hK i).spec.2.1, hKO, fun p t w hw => (hK p.1).spec.2.2.2 p.2 t w hw⟩, rfl, rfl,
    fun τ V hV hUV hτ hpos => exists_memberTurns hY hK (fun i => ⟨W {i}, hG {i}⟩) hV hUV hτ hpos⟩

namespace GluedFamily

variable (P : GluedFamily κ O)

/-- The piece of a member, or of the rest. -/
def piece (s : Finset (Fin d)) : Option (Fin d) → Set (P.manifold s).carrier
  | some i => (P.gluing s).piece (O i)
  | none => (⋃ i, (P.gluing s).piece (O i))ᶜ

/-- An open set of the old manifold on whose piece the identification is defined. -/
def placeOpen : Option (Fin d) → Set M.carrier
  | some i => O i
  | none => (⋃ i, P.support i)ᶜ

/-- It is open. -/
theorem isOpen_placeOpen : ∀ o, IsOpen (P.placeOpen o)
  | some i => P.isOpen_nbhd i
  | none => (isCompact_iUnion P.isCompact_support).isClosed.isOpen_compl

/-- Subfamilies in the same state have the same members at the supports meeting the open set. -/
theorem same_or_disjoint {o : Option (Fin d)} {s t : Finset (Fin d)} (h : SameState o s t)
    (j : Fin d) : (j ∈ s ↔ j ∈ t) ∨ Disjoint (P.placeOpen o) (P.support j) := by
  rcases o with _ | i
  · exact Or.inr (disjoint_compl_left.mono_right (subset_iUnion P.support j))
  · rcases eq_or_ne i j with rfl | hij
    · exact Or.inl (h i rfl)
    · exact Or.inr ((P.disjoint_nbhd hij).mono_right (P.support_subset j))

/-- Subfamilies in the same state differ in no core in the open set. -/
theorem disjoint_coresOn {o : Option (Fin d)} {s t : Finset (Fin d)} (h : SameState o s t) :
    Disjoint (P.placeOpen o) (coresOn (memberTubes κ)
      (memberSet S s \ memberSet S t ∪ memberSet S t \ memberSet S s)) := by
  rw [Set.disjoint_right]
  intro x hx hxO
  obtain ⟨p, hp, θ, rfl⟩ := mem_coresOn.1 hx
  simp only [mem_union, Set.mem_sdiff, mem_memberSet] at hp
  rcases P.same_or_disjoint h p.1 with h' | h'
  · tauto
  · exact Set.disjoint_left.1 h' hxO (P.tube_mem p θ 0 (by simp))

/-- The identification of two pieces in the same state. -/
def change (s t : Finset (Fin d)) (o : Option (Fin d)) (h : SameState o s t) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) (P.manifold s).carrier (P.manifold t).carrier ∞ :=
  (P.gluing s).transferDiffeo (P.gluing t) (P.disjoint_coresOn h) (P.isOpen_placeOpen o)

/-- The rest consists of the images of the points outside all neighbourhoods. -/
theorem mem_piece_none {s : Finset (Fin d)} {y : (P.manifold s).carrier} :
    y ∈ P.piece s none ↔ ∃ x, (∀ i, x ∉ O i) ∧ (P.gluing s).map x = y := by
  have hcore : ∀ (p : memberCores S) (θ : ℝ), memberTubes κ p (θ, 0) ∈ O p.1 := fun p θ =>
    P.support_subset _ (P.tube_mem p θ 0 (by simp))
  constructor
  · intro hy
    simp only [piece, mem_compl_iff, mem_iUnion, not_exists] at hy
    rcases (P.gluing s).cover y with ⟨x, hx, rfl⟩ | ⟨p, hp, θ, rfl⟩
    · exact ⟨x, fun i hi => hy i ((P.gluing s).map_mem_piece hi hx), rfl⟩
    · exact absurd (Or.inr ⟨p, hp, range_subset_iff.2 (hcore p), θ, rfl⟩) (hy p.1)
  · rintro ⟨x, hx, rfl⟩
    simp only [piece, mem_compl_iff, mem_iUnion, not_exists]
    have hxc : x ∉ coresOn (memberTubes κ) (memberSet S s) := fun hc => by
      obtain ⟨p, -, θ, rfl⟩ := mem_coresOn.1 hc
      exact hx p.1 (hcore p θ)
    rintro i (⟨x', hx', e⟩ | ⟨p, hp, -, θ, e⟩)
    · exact hx i ((P.gluing s).injOn_map hx'.2 hxc e ▸ hx'.1)
    · exact (P.gluing s).tube_notMem p hp θ (e ▸ mem_image_of_mem _ hxc)

/-- The identification is defined on the piece. -/
theorem piece_subset_source (s t : Finset (Fin d)) (o : Option (Fin d)) (h : SameState o s t) :
    P.piece s o ⊆ (P.change s t o h).source := by
  rcases o with _ | i
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := P.mem_piece_none.1 hy
    refine (P.gluing s).map_mem_piece (fun hK => ?_) fun hc => ?_
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hK
      exact hx i (P.support_subset i hi)
    · obtain ⟨p, -, θ, rfl⟩ := mem_coresOn.1 hc
      exact hx p.1 (P.support_subset _ (P.tube_mem p θ 0 (by simp)))
  · exact Subset.rfl

/-- The identification carries the piece onto the piece. -/
theorem image_piece (s t : Finset (Fin d)) (o : Option (Fin d)) (h : SameState o s t) :
    P.change s t o h '' P.piece s o = P.piece t o := by
  rcases o with _ | i
  · ext y
    constructor
    · rintro ⟨_, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := P.mem_piece_none.1 hy
      refine P.mem_piece_none.2 ⟨x, hx, ((P.gluing s).transfer_map (P.gluing t) fun hc => ?_).symm⟩
      obtain ⟨p, -, θ, rfl⟩ := mem_coresOn.1 hc
      exact hx p.1 (P.support_subset _ (P.tube_mem p θ 0 (by simp)))
    · intro hy
      obtain ⟨x, hx, rfl⟩ := P.mem_piece_none.1 hy
      refine ⟨(P.gluing s).map x, P.mem_piece_none.2 ⟨x, hx, rfl⟩,
        (P.gluing s).transfer_map (P.gluing t) fun hc => ?_⟩
      obtain ⟨p, -, θ, rfl⟩ := mem_coresOn.1 hc
      exact hx p.1 (P.support_subset _ (P.tube_mem p θ 0 (by simp)))
  · exact (P.change s t (some i) h).toPartialEquiv.image_source_eq_target

/-- The identification preserves orientation. -/
theorem preservesAt_change (s t : Finset (Fin d)) (o : Option (Fin d)) (h : SameState o s t) :
    ∀ y ∈ (P.change s t o h).source,
      (P.manifold s).orientation.PreservesAt (P.manifold t).orientation (P.change s t o h) y :=
  fun _ hy => (P.gluing s).preservesAt_transfer (P.gluing t) (P.disjoint_coresOn h)
    (P.isOpen_placeOpen o) hy

/-- **The family in pieces** of forms on the manifolds which the identifications carry into each
other. -/
def toSplitFamily (η : ∀ s, (q : (P.manifold s).carrier × (P.manifold s).carrier) →
      TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : ∀ s t o o' h h', ∀ x ∈ P.piece s o, ∀ y ∈ P.piece s o', x ≠ y → ∀ a b : E₃ × E₃,
      η t (P.change s t o h x, P.change s t o' h' y)
        ![(mfderiv (𝓡 3) (𝓡 3) (P.change s t o h) x a.1,
            mfderiv (𝓡 3) (𝓡 3) (P.change s t o' h') y a.2),
          (mfderiv (𝓡 3) (𝓡 3) (P.change s t o h) x b.1,
            mfderiv (𝓡 3) (𝓡 3) (P.change s t o' h') y b.2)] =
        η s (x, y) ![a, b]) :
    SplitFamily d where
  manifold := P.manifold
  form := η
  piece := P.piece
  measurableSet_piece s o := by
    borelize (P.manifold s).carrier
    rcases o with _ | i
    · exact (isOpen_iUnion fun i => (P.gluing s).isOpen_piece (P.isOpen_nbhd i)).measurableSet.compl
    · exact ((P.gluing s).isOpen_piece (P.isOpen_nbhd i)).measurableSet
  disjoint_piece s := by
    rintro (_ | i) (_ | j) hne
    · exact absurd rfl hne
    · exact disjoint_compl_left.mono_right (subset_iUnion (fun i => (P.gluing s).piece (O i)) j)
    · exact disjoint_compl_right.mono_left (subset_iUnion (fun i => (P.gluing s).piece (O i)) i)
    · exact (P.gluing s).disjoint_piece (P.disjoint_nbhd fun e => hne (congrArg some e))
  iUnion_piece s := by
    refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
    by_cases hy : ∃ i, y ∈ (P.gluing s).piece (O i)
    · obtain ⟨i, hi⟩ := hy
      exact ⟨some i, hi⟩
    · exact ⟨none, fun h => hy (mem_iUnion.1 h)⟩
  change := P.change
  piece_subset_source := P.piece_subset_source
  image_piece := P.image_piece
  preservesAt := P.preservesAt_change
  form_change := hη

variable {τ : (p : M.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (D : MemberTurns κ U τ)
  (hD : D.support = P.support) (hU : Pairwise fun i j => Disjoint (U i) (U j))

include hD hU in
/-- The identifications carry the framings into each other. -/
theorem framing_change (s t : Finset (Fin d)) (o : Option (Fin d)) (h : SameState o s t)
    {y : (P.manifold s).carrier} (hy : y ∈ (P.change s t o h).source) (v : E₃) :
    (mfderiv (𝓡 3) (𝓡 3) (P.change s t o h) y (D.framing (P.gluing s) y v) : E₃) =
      D.framing (P.gluing t) (P.change s t o h y) v :=
  D.framing_transfer (P.gluing s) hU (P.gluing t) (P.isOpen_placeOpen o)
    (fun j => hD ▸ P.same_or_disjoint h j) hy v

/-- **Propagators in pieces**: propagators of framings which the identifications carry into each
other, with framing numbers whose alternating sum vanishes. -/
theorem exists_splitPropagators (η : ∀ s, (q : (P.manifold s).carrier × (P.manifold s).carrier) →
      TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : ∀ s t o o' h h', ∀ x ∈ P.piece s o, ∀ y ∈ P.piece s o', x ≠ y → ∀ a b : E₃ × E₃,
      η t (P.change s t o h x, P.change s t o' h' y)
        ![(mfderiv (𝓡 3) (𝓡 3) (P.change s t o h) x a.1,
            mfderiv (𝓡 3) (𝓡 3) (P.change s t o' h') y a.2),
          (mfderiv (𝓡 3) (𝓡 3) (P.change s t o h) x b.1,
            mfderiv (𝓡 3) (𝓡 3) (P.change s t o' h') y b.2)] =
        η s (x, y) ![a, b])
    (e : E₃ → M.carrier) (r : ℝ)
    (hprop : ∀ s, IsPropagator (P.manifold s).orientation ((P.gluing s).map ∘ e) r
      (D.framing (P.gluing s)) (η s))
    (number : Finset (Fin d) → ℝ)
    (hnum : ∀ s, IsAsymptoticFramingNumber (P.manifold s).orientation ((P.gluing s).map ∘ e) r
      (D.framing (P.gluing s)) (number s))
    (hsum : 2 ≤ d → ∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card * number s = 0) :
    ∃ Q : SplitPropagators d, Q.toSplitFamily = P.toSplitFamily η hη ∧
      ∀ s, Q.manifold s = P.manifold s :=
  ⟨⟨P.toSplitFamily η hη, number, fun s => ⟨_, r, _, hprop s, hnum s⟩, hsum⟩, rfl, fun _ => rfl⟩

end GluedFamily

end Manifold3.KKT

end
