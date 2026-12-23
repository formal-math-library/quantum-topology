/-
The groups of the pieces and of their classes off the middle discs of a banded list.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BandedRetraction
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CutPieceTree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceClasses
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceRetraction
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Basic

/-!
# The groups off the middle discs

Off the middle discs a path between components of the list is homotopic to one in its first
component.  So the group of a part of the complement is that of a component, the group of a part of
a colour is that of a class of the sides of a component, and both inject.  Parts at components
that are balls have trivial groups.

## Main results

* `LowDimensionalTopology.DiscDatum.pi1Image_piece`, `joinedIn_compl_iff`, `exists_piece_or_bot`.
* `LowDimensionalTopology.DiscDatum.classPoint_mem`, `pi1Image_class`, `joinedIn_colour_iff`.
* `LowDimensionalTopology.DiscDatum.exists_class_or_bot`.
-/

open Set Function Topology Metric
open Path.Homotopic.Quotient renaming mk → qmk
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList sortLabels mem_sortLabels mem_tetraList)
open NormalSurfaces.Haken (componentList memberFace mem_componentList_iff mem_of_mem_componentList
  mem_componentList_space_iff sharesLabel_iff)
open Canon (Piece)
open Canon.CharacterVariety (pi1Image)
open AbstractSimplicialComplex (closedFace convex_closedFace)

noncomputable section

namespace LowDimensionalTopology

section Paths

variable {Z M : Type} [TopologicalSpace Z] [TopologicalSpace M] {x₀ : M}

/-- The group of a set read at the other end of a path in it. -/
theorem pi1Image_eq_of_path {W : Set M} {x y : M} (hx : x ∈ W) (hy : y ∈ W) (q : Path x₀ x)
    (η : Path x y) (hη : ∀ t, η t ∈ W) :
    pi1Image W ⟨x, hx⟩ q = pi1Image W ⟨y, hy⟩ (q.trans η) := by
  rw [← stabilizer_of hx q, ← stabilizer_of hy (q.trans η)]
  exact congrArg _ (Piece.of_eq_of_iff.2 ⟨η, hη, (Path.Homotopic.Quotient.mk_trans _ _).symm⟩)

/-- Without loops that are not null the group of a set is trivial. -/
theorem pi1Image_eq_bot_of_null {W : Set M} {x : M} (hx : x ∈ W) (γ : Path x₀ x)
    (h : ∀ l : Path x x, (∀ t, l t ∈ W) → l.Homotopic (Path.refl x)) :
    pi1Image W ⟨x, hx⟩ γ = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  obtain ⟨l, hl, e⟩ := (mem_pi1Image_iff hx γ).1 hg
  rw [Path.Homotopic.Quotient.eq.2 (h l hl), Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl] at e
  have e' := congrArg (fun u => u.trans (qmk γ).symm) e
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at e'
  exact inv_eq_one.1 e'

/-- A map has the group of a set when loops lift both ways up to homotopy. -/
theorem pi1Image_eq_range_of_lifts {W : Set M} (f : C(Z, M)) (z : Z) (hz : f z ∈ W)
    (γ : Path x₀ (f z))
    (hpush : ∀ l : Path z z, ∃ η : Path (f z) (f z),
      (∀ t, η t ∈ W) ∧ (l.map f.continuous).Homotopic η)
    (hlift : ∀ η : Path (f z) (f z), (∀ t, η t ∈ W) →
      ∃ l : Path z z, η.Homotopic (l.map f.continuous)) :
    pi1Image W ⟨f z, hz⟩ γ = (pathHom f z γ).range := by
  rw [pi1Image, pathHom, MonoidHom.range_comp, MonoidHom.range_comp]
  refine congrArg (Subgroup.map _) (le_antisymm ?_ ?_)
  · rintro _ ⟨p, rfl⟩
    obtain ⟨η, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨l, hl⟩ := hlift (η.map continuous_subtype_val) fun t => (η t).2
    exact ⟨qmk l, (Path.Homotopic.Quotient.eq.2 hl).symm⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨η, hη, hl⟩ := hpush l
    let η' : Path (⟨f z, hz⟩ : W) ⟨f z, hz⟩ :=
      ⟨⟨fun t => ⟨η t, hη t⟩, by fun_prop⟩, Subtype.ext η.source, Subtype.ext η.target⟩
    exact ⟨qmk η', (Path.Homotopic.Quotient.eq.2 hl).symm⟩

/-- Loops known by their images make the loops read along a path inject. -/
theorem injective_pathHom (f : C(Z, M)) (z : Z) (γ : Path x₀ (f z))
    (h : ∀ l l' : Path z z, (l.map f.continuous).Homotopic (l'.map f.continuous) →
      l.Homotopic l') : Injective (pathHom f z γ) := by
  refine (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.injective.comp fun p q hpq => ?_
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨l', rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  exact Path.Homotopic.Quotient.eq.2 (h l l' (Path.Homotopic.Quotient.exact hpq))

/-- Being known by the image passes along a path of the source. -/
theorem homotopic_of_map_homotopic {f : C(Z, M)} {a z : Z} (w : Path a z)
    (h : ∀ l l' : Path a a, (l.map f.continuous).Homotopic (l'.map f.continuous) →
      l.Homotopic l')
    {l l' : Path z z} (hl : (l.map f.continuous).Homotopic (l'.map f.continuous)) :
    l.Homotopic l' := by
  have h' := h ((w.trans l).trans w.symm) ((w.trans l').trans w.symm) (by
    rw [Path.map_trans, Path.map_trans, Path.map_trans, Path.map_trans]
    exact ((Path.Homotopic.refl _).hcomp hl).hcomp (Path.Homotopic.refl _))
  rw [← Path.Homotopic.Quotient.eq] at h' ⊢
  have e := congrArg (fun u => (qmk w).symm.trans (u.trans (qmk w))) h'
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at e
  rwa [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.refl_trans] at e

/-- A path with coordinates in a part, as a path of the part. -/
def pathInto {E : Type} [TopologicalSpace E] {S T : Set E} {p q : S} (η : Path p q)
    (h : ∀ t, (η t : E) ∈ T) (a b : T) (ha : (p : E) = a) (hb : (q : E) = b) : Path a b where
  toFun t := ⟨(η t : E), h t⟩
  source' := Subtype.ext ((congrArg Subtype.val η.source).trans ha)
  target' := Subtype.ext ((congrArg Subtype.val η.target).trans hb)

end Paths

namespace DiscDatum

variable {D : DiscDatum} (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)

/-- The point of a class in the banded space. -/
abbrev classPoint {r : List ℕ} (hr : r ∈ tetraList D.1) {v : ℕ}
    (hv : SameMember (pieceOf D r).sides v v) : tetrahedraSpace (bandedList D) :=
  pieceToBanded hP hr ((pieceOf D r).classToSpace v ((pieceOf D r).classVertex hv))

/-- A class in the banded space. -/
abbrev classMap {r : List ℕ} (hr : r ∈ tetraList D.1) (v : ℕ) :
    C(classSpace D.1.1 (sideList (pieceAt D r)) v, tetrahedraSpace (bandedList D)) :=
  (pieceToBanded hP hr).comp ((pieceOf D r).classToSpace v)

section Components

variable {r : List ℕ}
include hP

/-- A point of a component is a point of the list. -/
theorem piece_subset_list (hr : r ∈ tetraList D.1) :
    (tetrahedraSpace (pieceAt D r) : Set (Fin (D.1.1 + 1) → ℝ)) ⊆ tetrahedraSpace D.1 :=
  (NormalSurfaces.Haken.tetrahedraSpace_componentList_subset
    (d := (D.1.1, tetraList D.1)) hr).trans (tetrahedraSpace_tetraList hP).subset

/-- A component is path connected. -/
theorem pathConnectedSpace_pieceAt (hr : r ∈ tetraList D.1) :
    PathConnectedSpace (tetrahedraSpace (pieceAt D r)) := by
  set d : ℕ × List (List ℕ) := (D.1.1, tetraList D.1)
  have hd := NormalSurfaces.Haken.ne_nil_and_le_of_isTetrahedronList
    (isTetrahedronList_tetraList hP)
  have hface : ∀ {m}, m ∈ d.2 → IsPathConnected (closedFace (memberFace d m)) := fun {m} hm =>
    (convex_closedFace _).isPathConnected (NormalSurfaces.Haken.nonempty_closedFace hd hm)
  have hsub : ∀ {m}, m ∈ (pieceAt D r).2 → closedFace (memberFace d m) ⊆
      (tetrahedraSpace (pieceAt D r) : Set (Fin (D.1.1 + 1) → ℝ)) := fun {m} hm x hx =>
    mem_componentList_space_iff.2 ⟨m, hm, hx⟩
  have hrr : r ∈ (pieceAt D r).2 := (mem_componentList_iff (d := d) hr).2 .refl
  obtain ⟨x₁, hx₁⟩ := (hface (show r ∈ d.2 from hr)).nonempty
  refine isPathConnected_iff_pathConnectedSpace.1 ⟨x₁, hsub hrr hx₁, fun {y} hy => ?_⟩
  obtain ⟨m, hm, hym⟩ := mem_componentList_space_iff.1 hy
  have hrel := (mem_componentList_iff (d := d) hr).1 hm
  clear hy
  induction hrel generalizing y with
  | refl => exact ((hface hr).joinedIn _ hx₁ _ hym).mono (hsub hm)
  | @tail b c hrb hbc ih =>
    have hb : b ∈ (pieceAt D r).2 := (mem_componentList_iff (d := d) hr).2 hrb
    have hbd : b ∈ d.2 := mem_of_mem_componentList (d := d) hr hb
    obtain ⟨v, hvb, hvc⟩ := sharesLabel_iff.1 hbc.2
    let v' : Fin (D.1.1 + 1) := ⟨v, Nat.lt_succ_of_le ((hd b hbd).2 v hvb)⟩
    have hmem : ∀ l : List ℕ, v ∈ l →
        (Pi.single v' (1 : ℝ) : Fin (D.1.1 + 1) → ℝ) ∈ closedFace (memberFace d l) := fun l hl =>
      ⟨single_mem_stdSimplex ℝ v', fun i hi => Pi.single_eq_of_ne
        (fun h : i = v' => hi (by simp [memberFace, h, v', hl])) _⟩
    exact (ih hb (hmem b hvb)).trans (((hface hbc.1).joinedIn _ (hmem c hvc) _ hym).mono (hsub hm))

/-- A path of the list from a component stays in it. -/
theorem mem_piece_of_path (hr : r ∈ tetraList D.1) {x y : tetrahedraSpace (bandedList D)}
    (hx : x.1 ∈ tetrahedraSpace (pieceAt D r)) (η : Path x y)
    (hη : ∀ t, (η t).1 ∈ tetrahedraSpace D.1) (t : unitInterval) :
    (η t).1 ∈ tetrahedraSpace (pieceAt D r) := by
  have hpre : IsPreconnected (range fun s => (η s).1) :=
    isPreconnected_range (by fun_prop)
  have hsub : (range fun s => (η s).1) ⊆ tetrahedraSpace (D.1.1, tetraList D.1) := by
    rintro _ ⟨s, rfl⟩
    exact (tetrahedraSpace_tetraList hP).symm ▸ hη s
  have h : (η t).1 ∈ connectedComponentIn
      (tetrahedraSpace (D.1.1, tetraList D.1) : Set (Fin (D.1.1 + 1) → ℝ)) x.1 :=
    hpre.subset_connectedComponentIn ⟨0, congrArg Subtype.val η.source⟩ hsub ⟨t, rfl⟩
  rw [NormalSurfaces.Haken.connectedComponentIn_eq (d := (D.1.1, tetraList D.1))
    (NormalSurfaces.Haken.ne_nil_and_le_of_isTetrahedronList (isTetrahedronList_tetraList hP))
    hr hx] at h
  exact h

omit hP in
/-- Components with a common point have the same first member. -/
theorem eq_of_mem_piece {r' : List ℕ} (hr : r ∈ componentStarts (D.1.1, tetraList D.1))
    (hr' : r' ∈ componentStarts (D.1.1, tetraList D.1)) {p : Fin (D.1.1 + 1) → ℝ}
    (hp : p ∈ tetrahedraSpace (pieceAt D r)) (hp' : p ∈ tetrahedraSpace (pieceAt D r')) :
    r = r' := by
  have hrT := mem_of_mem_componentStarts hr
  have hrT' := mem_of_mem_componentStarts hr'
  obtain ⟨m, hm, hpm⟩ := mem_componentList_space_iff.1 hp'
  have hmr := NormalSurfaces.Haken.mem_componentList_of_mem_closedFace hrT
    (mem_of_mem_componentList hrT' hm) hp hpm
  have he := (componentList_eq_of_mem hrT hmr).symm.trans (componentList_eq_of_mem hrT' hm)
  have h1 := of_decide_eq_true (List.mem_filter.1 hr).2
  have h2 := of_decide_eq_true (List.mem_filter.1 hr').2
  rw [he] at h1
  exact Option.some_inj.1 (h1.symm.trans h2)

/-- A point of the list lies in the component of a first member. -/
theorem exists_start {p : Fin (D.1.1 + 1) → ℝ} (hp : p ∈ tetrahedraSpace D.1) :
    ∃ r ∈ componentStarts (D.1.1, tetraList D.1), p ∈ tetrahedraSpace (pieceAt D r) := by
  obtain ⟨l, hl, -, hpl⟩ := NormalSurfaces.Haken.exists_mem_componentsList
    (d := (D.1.1, tetraList D.1)) ((tetrahedraSpace_tetraList hP).symm ▸ hp)
  obtain ⟨r, hr, he⟩ := exists_componentStart_eq hl
  refine ⟨r, hr, ?_⟩
  rw [mem_componentList_space_iff] at hpl ⊢
  obtain ⟨m, hm, hx⟩ := hpl
  exact ⟨m, (congrArg Prod.snd he).symm ▸ hm, hx⟩

include hB

/-- **Components inject.** -/
theorem homotopic_of_map_pieceToBanded (hr : r ∈ tetraList D.1)
    {x : tetrahedraSpace (pieceAt D r)} {l l' : Path x x}
    (h : (l.map (pieceToBanded hP hr).continuous).Homotopic
      (l'.map (pieceToBanded hP hr).continuous)) : l.Homotopic l' := by
  classical
  -- the members of the list over the component
  let L : List (List ℕ) :=
    D.1.2.filter fun k => decide (sortLabels D.1.1 k ∈ (pieceAt D r).2)
  have hL : ∀ {k}, k ∈ L ↔ k ∈ D.1.2 ∧ sortLabels D.1.1 k ∈ (pieceAt D r).2 := fun {k} => by
    simp [L]
  have hcl : ∀ m ∈ D.1.2, ∀ m' ∈ L, NormalSurfaces.Haken.sharesLabel m m' = true → m ∈ L := by
    intro m hm m' hm' hs
    obtain ⟨hm'P, hm'r⟩ := hL.1 hm'
    obtain ⟨v, hv, hv'⟩ := sharesLabel_iff.1 hs
    exact hL.2 ⟨hm, mem_pieceAt_of_label hr hm'r (mem_tetraList.2 ⟨m, hm, rfl⟩)
      ((mem_sortLabels_of_mem hP hm'P).2 hv') ((mem_sortLabels_of_mem hP hm).2 hv)⟩
  have hface : ∀ k ∈ D.1.2, memberFace (D.1.1, tetraList D.1) (sortLabels D.1.1 k) =
      memberFace (D.1.1, L) k := fun k hk => by
    ext v
    simp [memberFace, mem_sortLabels_of_mem hP hk]
  have hset : (tetrahedraSpace (pieceAt D r) : Set (Fin (D.1.1 + 1) → ℝ)) =
      tetrahedraSpace (D.1.1, L) := by
    ext p
    rw [mem_componentList_space_iff, NormalSurfaces.Haken.mem_tetrahedraSpace_iff (d := (D.1.1, L))]
    constructor
    · rintro ⟨m, hm, hpm⟩
      obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 (mem_of_mem_componentList (d := (D.1.1, _)) hr hm)
      exact ⟨k, hL.2 ⟨hk, hm⟩, hface k hk ▸ hpm⟩
    · rintro ⟨k, hk, hpk⟩
      exact ⟨_, (hL.1 hk).2, (hface k (hL.1 hk).1).symm ▸ hpk⟩
  let φ : tetrahedraSpace (pieceAt D r) ≃ₜ tetrahedraSpace (D.1.1, L) := Homeomorph.setCongr hset
  -- a label of the component
  obtain ⟨k, hk, hkr⟩ := mem_tetraList.1 hr
  have hkL : k ∈ L := hL.2 ⟨hk, hkr ▸ (mem_componentList_iff (d := (D.1.1, _)) hr).2 .refl⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil k fun e => by simpa [e] using (hP k hk).1
  have hale : a ≤ D.1.1 := ((hP k hk).2.2 a ha).2
  have haL : SameMember (D.1.1, L) a a := ⟨hale, hale, k, hkL, ha, ha⟩
  have := pathConnectedSpace_pieceAt hP hr
  let w := (PathConnectedSpace.somePath (φ.symm (labelVertex haL)) x).map φ.continuous
  have h' := homotopic_of_map_homotopic
    (f := ⟨_, continuous_inclusion (tetrahedraSpace_subset (c := banded D.1 D.2.1) (L := L)
      (exists_superset_banded (e := (D.1.1, L)) fun m hm => (hL.1 hm).1))⟩)
    (w.cast (φ.apply_symm_apply _).symm rfl)
    (fun γ δ => homotopic_of_homotopic_banded
      (NormalSurfaces.Haken.isTetraListTest_of_isTetrahedronList hP) hB (L := L)
      (fun m hm => (hL.1 hm).1) hcl (ha := haL) (hb' := haL) γ δ)
    (l := l.map φ.continuous) (l' := l'.map φ.continuous) h
  exact h'.map ⟨φ.symm, φ.symm.continuous⟩

variable {A : Set (tetrahedraSpace (bandedList D))}
  (hA : ∀ i z s s', prismMap hP hB (i, z, s) ∈ A → prismMap hP hB (i, z, s') ∈ A)
include hA

/-- A path off the middle discs from a component to the list is one in the component. -/
theorem exists_path_piece (hr : r ∈ tetraList D.1) {x y : tetrahedraSpace (bandedList D)}
    (hx : x.1 ∈ tetrahedraSpace (pieceAt D r)) (hy : y.1 ∈ tetrahedraSpace D.1) (γ : Path x y)
    (hγ : ∀ t, γ t ∈ A \ (middleCut hP hB).surface) :
    ∃ η : Path x y, (∀ t, η t ∈ A ∧ (η t).1 ∈ tetrahedraSpace (pieceAt D r)) ∧
      γ.Homotopic η := by
  obtain ⟨η, hη, h⟩ := exists_path_list hP hB hA (piece_subset_list hP hr hx) hy γ hγ
  exact ⟨η, fun t => ⟨(hη t).1, mem_piece_of_path hP hr hx η (fun s => (hη s).2) t⟩, h⟩

/-- In a component that is a ball a part has no group. -/
theorem pi1Image_eq_bot_of_ball (hr : r ∈ tetraList D.1)
    (e : tetrahedraSpace (pieceAt D r) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {W : Set (tetrahedraSpace (bandedList D))} (hW : W ⊆ A \ (middleCut hP hB).surface)
    {x₀ x : tetrahedraSpace (bandedList D)} (hx : x ∈ W)
    (hxr : x.1 ∈ tetrahedraSpace (pieceAt D r)) (q : Path x₀ x) :
    pi1Image W ⟨x, hx⟩ q = ⊥ := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have := e.contractibleSpace
  have hsc := SimplyConnectedSpace.ofContractible (tetrahedraSpace (pieceAt D r))
  refine pi1Image_eq_bot_of_null hx q fun l hl => ?_
  obtain ⟨η, hη, hlη⟩ := exists_path_piece hP hB hA hr hxr (piece_subset_list hP hr hxr)
    l fun t => hW (hl t)
  exact hlη.trans ((@SimplyConnectedSpace.paths_homotopic _ _ hsc _ _
    (pathInto η (fun t => (hη t).2) ⟨x.1, hxr⟩ ⟨x.1, hxr⟩ rfl rfl) (Path.refl _)).map
      (pieceToBanded hP hr))

end Components

variable {x₀ : tetrahedraSpace (bandedList D)}

include hB in
/-- **The group of a part off the middle discs is the group of its component**, which injects. -/
theorem pi1Image_piece {r : List ℕ} (hr : r ∈ tetraList D.1) (x : tetrahedraSpace (pieceAt D r))
    (hx : pieceToBanded hP hr x ∈ (middleCut hP hB).surfaceᶜ)
    (γ : Path x₀ (pieceToBanded hP hr x)) :
    pi1Image (middleCut hP hB).surfaceᶜ ⟨_, hx⟩ γ = (pathHom (pieceToBanded hP hr) x γ).range ∧
      Injective (pathHom (pieceToBanded hP hr) x γ) := by
  refine ⟨pi1Image_eq_range_of_lifts (pieceToBanded hP hr) x hx γ
    (fun l => ⟨l.map (pieceToBanded hP hr).continuous, fun t => mem_compl fun h =>
      middleCut_surface_disjoint hP hB h (piece_subset_list hP hr (l t).2),
      Path.Homotopic.refl _⟩) fun η hη => ?_,
    injective_pathHom _ x γ fun l l' => homotopic_of_map_pieceToBanded hP hB hr⟩
  obtain ⟨η', hη', h⟩ := exists_path_piece hP hB (A := univ) (fun _ _ _ _ _ => mem_univ _) hr x.2
    (piece_subset_list hP hr x.2) η fun t => ⟨trivial, notMem_of_mem_compl (hη t)⟩
  exact ⟨pathInto η' (fun t => (hη' t).2) x x rfl rfl, h⟩

/-- **Parts off the middle discs are joined exactly in one component.** -/
theorem joinedIn_compl_iff {r r' : List ℕ} (hr : r ∈ componentStarts (D.1.1, tetraList D.1))
    (hr' : r' ∈ componentStarts (D.1.1, tetraList D.1)) (h₁ : r ∈ tetraList D.1)
    (h₂ : r' ∈ tetraList D.1) (x : tetrahedraSpace (pieceAt D r))
    (x' : tetrahedraSpace (pieceAt D r')) :
    JoinedIn (middleCut hP hB).surfaceᶜ (pieceToBanded hP h₁ x) (pieceToBanded hP h₂ x') ↔
      r = r' := by
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨η, hη, -⟩ := exists_path_piece hP hB (A := univ) (fun _ _ _ _ _ => mem_univ _) h₁ x.2
      (piece_subset_list hP h₂ x'.2) γ fun t => ⟨trivial, notMem_of_mem_compl (hγ t)⟩
    have h' := (hη 1).2
    rw [η.target] at h'
    exact eq_of_mem_piece hr hr' h' x'.2
  · rintro rfl
    have := pathConnectedSpace_pieceAt hP h₁
    let γ := PathConnectedSpace.somePath x x'
    exact ⟨γ.map (pieceToBanded hP h₁).continuous,
      fun t => mem_compl fun h => middleCut_surface_disjoint hP hB h
        (piece_subset_list hP h₁ (γ t).2)⟩

/-- **A part with a group is at a component that is no ball.** -/
theorem exists_piece_or_bot
    (hball : ∀ r ∈ componentStarts (D.1.1, tetraList D.1), isBallLike (pieceAt D r) = true →
      Nonempty (tetrahedraSpace (pieceAt D r) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {x : tetrahedraSpace (bandedList D)} (hx : x ∈ (middleCut hP hB).surfaceᶜ) (q : Path x₀ x)
    (hne : pi1Image (middleCut hP hB).surfaceᶜ ⟨x, hx⟩ q ≠ ⊥) :
    ∃ r ∈ componentStarts (D.1.1, tetraList D.1), isBallLike (pieceAt D r) = false ∧
      ∃ (hr : r ∈ tetraList D.1) (p : tetrahedraSpace (pieceAt D r)),
        JoinedIn (middleCut hP hB).surfaceᶜ x (pieceToBanded hP hr p) := by
  obtain ⟨y, -, hyP, hxy⟩ := exists_joinedIn_list hP hB (A := univ) (fun _ _ _ _ _ => mem_univ _)
    (x := x) ⟨trivial, notMem_of_mem_compl hx⟩
  obtain ⟨r, hr, hyr⟩ := exists_start hP hyP
  refine ⟨r, hr, ?_, mem_of_mem_componentStarts hr, ⟨y.1, hyr⟩,
    hxy.mono fun z hz => mem_compl hz.2⟩
  by_contra hb
  obtain ⟨e⟩ := hball r hr (by simpa using hb)
  obtain ⟨η, hη⟩ := hxy
  have hy : y ∈ (middleCut hP hB).surfaceᶜ :=
    mem_compl fun h => middleCut_surface_disjoint hP hB h hyP
  refine hne ?_
  rw [pi1Image_eq_of_path hx hy q η fun t => mem_compl (hη t).2]
  exact pi1Image_eq_bot_of_ball hP hB (A := univ) (fun _ _ _ _ _ => mem_univ _)
    (mem_of_mem_componentStarts hr) e (fun z hz => ⟨trivial, notMem_of_mem_compl hz⟩) hy
    hyr _

section Classes

variable {r : List ℕ}

include hB

/-- **The point of a class is in its colour off the middle discs.** -/
theorem classPoint_mem (hr : r ∈ tetraList D.1) {v : ℕ}
    (hv : SameMember (pieceOf D r).sides v v) {b : Fin (colourComponents D).length}
    (hb : (colours D).getD v 0 = b) :
    classPoint hP hr hv ∈ colourSet D b \ (middleCut hP hB).surface := by
  refine ⟨stepPath_mem_colourSet hP hB hr hv hb (s := 0) ?_, fun h =>
    middleCut_surface_disjoint hP hB h (piece_subset_list hP hr
      ((pieceOf D r).classToSpace v ((pieceOf D r).classVertex hv)).2)⟩
  rw [(stepPath (c := (pieceOf D r).sides) hv).source]
  rfl

variable (hinv : ∀ b {i z s s'}, prismMap hP hB (i, z, s) ∈ colourSet D b →
    prismMap hP hB (i, z, s') ∈ colourSet D b)
include hinv

omit hinv in
/-- A loop of a class is one of its colour off the middle discs. -/
theorem exists_push_class (hr : r ∈ tetraList D.1) {v : ℕ}
    (hv : SameMember (pieceOf D r).sides v v) {b : Fin (colourComponents D).length}
    (hb : (colours D).getD v 0 = b)
    (l : Path ((pieceOf D r).classVertex hv) ((pieceOf D r).classVertex hv)) :
    ∃ η : Path (classPoint hP hr hv) (classPoint hP hr hv),
      (∀ t, η t ∈ colourSet D b \ (middleCut hP hB).surface) ∧
        (l.map (classMap hP hr v).continuous).Homotopic η := by
  obtain ⟨η, h, hη⟩ := exists_homotopic_in_colour hP hB hr (hx := hv) (hy := hv) hb
    (l.map (classInclusion D.1.1 (sideList (pieceAt D r)) v).continuous)
  let j : C(tetrahedraSpace (pieceOf D r).sides, tetrahedraSpace (bandedList D)) :=
    (pieceToBanded hP hr).comp (pieceOf D r).sideInclusion
  exact ⟨η.map j.continuous, fun t => ⟨hη t _ rfl, fun ht =>
    middleCut_surface_disjoint hP hB ht
      (piece_subset_list hP hr ((pieceOf D r).sideInclusion (η t)).2)⟩, h.map j⟩

/-- A loop of a colour off the middle discs is one of a class. -/
theorem exists_lift_class (hr : r ∈ tetraList D.1) (hx : IsPiece (pieceOf D r)) {v : ℕ}
    (hv : SameMember (pieceOf D r).sides v v) {b : Fin (colourComponents D).length}
    (η : Path (classPoint hP hr hv) (classPoint hP hr hv))
    (hη : ∀ t, η t ∈ colourSet D b \ (middleCut hP hB).surface) :
    ∃ l : Path ((pieceOf D r).classVertex hv) ((pieceOf D r).classVertex hv),
      η.Homotopic (l.map (classMap hP hr v).continuous) := by
  have hpt := ((pieceOf D r).classToSpace v ((pieceOf D r).classVertex hv)).2
  obtain ⟨η', hη', h⟩ := exists_path_piece hP hB (fun i z s s' h => hinv b h) hr
    hpt (piece_subset_list hP hr hpt) η hη
  let η₁ : Path (labelVertex hv) (labelVertex hv) := pathInto η'
    (fun t => mem_sides_of_mem_bandedSides hP hB hr (hη' t).2 (hη' t).1.1) _ _ rfl rfl
  have hcls : ∀ t, (η' t).1 ∈ classSpace D.1.1 (sideList (pieceAt D r)) v := fun t =>
    (mem_classSpace_iff hx.isSignedSurface hv (η₁ t)).2 ⟨(η₁.subpath 0 t).cast η₁.source.symm rfl⟩
  exact ⟨pathInto η' hcls _ _ rfl rfl, h⟩

omit hinv in
/-- A class injects. -/
theorem homotopic_of_map_classMap (hr : r ∈ tetraList D.1) (hx : IsPiece (pieceOf D r))
    {v : ℕ} (hv : SameMember (pieceOf D r).sides v v)
    {l l' : Path ((pieceOf D r).classVertex hv) ((pieceOf D r).classVertex hv)}
    (h : (l.map (classMap hP hr v).continuous).Homotopic
      (l'.map (classMap hP hr v).continuous)) : l.Homotopic l' := by
  let z := (pieceOf D r).classVertex hv
  have h₁ : (l.map ((pieceOf D r).classToSpace v).continuous).Homotopic
      (l'.map ((pieceOf D r).classToSpace v).continuous) :=
    homotopic_of_map_pieceToBanded hP hB hr (by
      rw [Path.map_map, Path.map_map]
      exact h)
  let g : C(classSpace D.1.1 (sideList (pieceAt D r)) v,
      Canon.manifoldBoundary 3 (pieceOf D r).space) :=
    ⟨fun p => hx.boundaryEquiv.symm (classInclusion D.1.1 (sideList (pieceAt D r)) v p),
      by fun_prop⟩
  have h₂ : (l.map g.continuous).Homotopic (l'.map g.continuous) :=
    Path.Homotopic.Quotient.exact
      (hx.isPi1Injective (g z) (a₁ := qmk (l.map g.continuous)) (a₂ := qmk (l'.map g.continuous))
        (Path.Homotopic.Quotient.eq.2 h₁))
  obtain ⟨ρ, hρ, -⟩ := exists_classRetraction hx.isSignedSurface hv z
  let j : C(Canon.manifoldBoundary 3 (pieceOf D r).space,
      classSpace D.1.1 (sideList (pieceAt D r)) v) :=
    ρ.comp ⟨hx.boundaryEquiv, hx.boundaryEquiv.continuous⟩
  have hj : ∀ p, j (g p) = p := fun p =>
    (congrArg ρ (hx.boundaryEquiv.apply_symm_apply _)).trans (hρ p)
  have he : ∀ m : Path z z,
      ((m.map g.continuous).map j.continuous).cast (hj z).symm (hj z).symm = m := fun m =>
    Path.ext (funext fun t => hj (m t))
  have h₃ := (h₂.map j).pathCast (hj z).symm (hj z).symm
  rwa [he, he] at h₃

/-- **The group of a part of a colour is that of a class**, which injects. -/
theorem pi1Image_class (hr : r ∈ tetraList D.1) (hx : IsPiece (pieceOf D r))
    {v : ℕ} (hv : SameMember (pieceOf D r).sides v v) {b : Fin (colourComponents D).length}
    (hb : (colours D).getD v 0 = b)
    (hmem : classPoint hP hr hv ∈ colourSet D b \ (middleCut hP hB).surface)
    (γ : Path x₀ (classPoint hP hr hv)) :
    pi1Image (colourSet D b \ (middleCut hP hB).surface) ⟨_, hmem⟩ γ =
        (pathHom (classMap hP hr v) ((pieceOf D r).classVertex hv) γ).range ∧
      Injective (pathHom (classMap hP hr v) ((pieceOf D r).classVertex hv) γ) :=
  ⟨pi1Image_eq_range_of_lifts (classMap hP hr v) ((pieceOf D r).classVertex hv) hmem γ
    (exists_push_class hP hB hr hv hb) (exists_lift_class hP hB hinv hr hx hv),
    injective_pathHom (classMap hP hr v) ((pieceOf D r).classVertex hv) γ
      fun _ _ h => homotopic_of_map_classMap hP hB hr hx hv h⟩

/-- **Parts of a colour are joined exactly in one class.** -/
theorem joinedIn_colour_iff {r' : List ℕ} (hr : r ∈ componentStarts (D.1.1, tetraList D.1))
    (hr' : r' ∈ componentStarts (D.1.1, tetraList D.1)) (h₁ : r ∈ tetraList D.1)
    (h₂ : r' ∈ tetraList D.1) {v v' : ℕ} (hv : SameMember (pieceOf D r).sides v v)
    (hv' : SameMember (pieceOf D r').sides v' v') {b : Fin (colourComponents D).length}
    (hb : (colours D).getD v 0 = b) :
    JoinedIn (colourSet D b \ (middleCut hP hB).surface) (classPoint hP h₁ hv)
        (classPoint hP h₂ hv') ↔
      r = r' ∧ ∃ l, isWalk (pieceOf D r).sides v v' l := by
  have hpt := ((pieceOf D r).classToSpace v ((pieceOf D r).classVertex hv)).2
  have hpt' := ((pieceOf D r').classToSpace v' ((pieceOf D r').classVertex hv')).2
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨η, hη, -⟩ := exists_path_piece hP hB (fun i z s s' h => hinv b h) h₁
      hpt (piece_subset_list hP h₂ hpt') γ hγ
    have h' := (hη 1).2
    rw [η.target] at h'
    obtain rfl : r = r' := eq_of_mem_piece hr hr' h' hpt'
    exact ⟨rfl, (joined_iff_exists_walk hv hv').1 ⟨pathInto η
      (fun t => mem_sides_of_mem_bandedSides hP hB h₁ (hη t).2 (hη t).1.1) _ _ rfl rfl⟩⟩
  · rintro ⟨rfl, hl⟩
    obtain ⟨γ⟩ := (joined_iff_exists_walk hv hv').2 hl
    obtain ⟨η, -, hη⟩ := exists_homotopic_in_colour hP hB h₁ (hx := hv) (hy := hv') hb γ
    exact ⟨η.map ((pieceToBanded hP h₁).comp (pieceOf D r).sideInclusion).continuous,
      fun t => ⟨hη t _ rfl, fun ht => middleCut_surface_disjoint hP hB ht
        (piece_subset_list hP h₁ ((pieceOf D r).sideInclusion (η t)).2)⟩⟩

/-- **A part of a colour with a group is at a class of a component that is no ball.** -/
theorem exists_class_or_bot
    (hball : ∀ r ∈ componentStarts (D.1.1, tetraList D.1), isBallLike (pieceAt D r) = true →
      Nonempty (tetrahedraSpace (pieceAt D r) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {b : Fin (colourComponents D).length} {x : tetrahedraSpace (bandedList D)}
    (hx : x ∈ colourSet D b \ (middleCut hP hB).surface) (q : Path x₀ x)
    (hne : pi1Image (colourSet D b \ (middleCut hP hB).surface) ⟨x, hx⟩ q ≠ ⊥) :
    ∃ r ∈ componentStarts (D.1.1, tetraList D.1), isBallLike (pieceAt D r) = false ∧
      ∃ (hr : r ∈ tetraList D.1) (v : ℕ) (hv : SameMember (pieceOf D r).sides v v),
        (colours D).getD v 0 = b ∧
        JoinedIn (colourSet D b \ (middleCut hP hB).surface) x (classPoint hP hr hv) := by
  obtain ⟨y, hyA, hyP, hxy⟩ := exists_joinedIn_list hP hB (fun i z s s' h => hinv b h) hx
  obtain ⟨r, hr, hyr⟩ := exists_start hP hyP
  have hrT := mem_of_mem_componentStarts hr
  obtain ⟨η, hη⟩ := hxy
  have hy : y ∈ colourSet D b \ (middleCut hP hB).surface := η.target ▸ hη 1
  have hball' : isBallLike (pieceAt D r) = false := by
    by_contra hb
    obtain ⟨e⟩ := hball r hr (by simpa using hb)
    refine hne ?_
    rw [pi1Image_eq_of_path hx hy q η hη]
    exact pi1Image_eq_bot_of_ball hP hB (fun i z s s' h => hinv b h) hrT e subset_rfl hy hyr _
  let Y : Fin (D.1.1 + 1) → ℝ := y.1
  have hYs : Y ∈ tetrahedraSpace (D.1.1, sideList (pieceAt D r)) :=
    mem_sides_of_mem_bandedSides hP hB hrT hyr hyA.1
  -- a label of the point
  obtain ⟨u, hu, hyu, hsupp⟩ := exists_closedFace_of_mem hYs
  obtain ⟨u', hu', hyu', hsupp'⟩ :=
    exists_closedFace_of_mem (show Y ∈ tetrahedraSpace (D.1.1, sideList (bandedList D)) from hyA.1)
  obtain ⟨w, hw⟩ := exists_ne_zero_of_mem_closedFace (d := (D.1.1, sideList (pieceAt D r))) hyu
  have hwle : (w : ℕ) ≤ D.1.1 := Nat.le_of_lt_succ w.2
  have hv : SameMember (pieceOf D r).sides w w :=
    ⟨hwle, hwle, u, hu, hsupp w hw, hsupp w hw⟩
  refine ⟨r, hr, hball', hrT, w, hv, hyA.2 w hw, JoinedIn.trans ⟨η, hη⟩ ?_⟩
  -- the segment to it
  let p : Fin (D.1.1 + 1) → ℝ := Pi.single w 1
  have hp : ∀ {L : List (List ℕ)} {m : List ℕ}, (w : ℕ) ∈ m →
      p ∈ closedFace (memberFace (D.1.1, L) m) := fun {L m} hm =>
    ⟨single_mem_stdSimplex ℝ w, fun i hi => Pi.single_eq_of_ne
      (fun h : i = w => hi (by simp [memberFace, h, hm])) _⟩
  let P' : unitInterval → Fin (D.1.1 + 1) → ℝ := fun t => (1 - (t : ℝ)) • Y + (t : ℝ) • p
  have hseg : ∀ t, P' t ∈ tetrahedraSpace (pieceAt D r) ∧
      P' t ∈ tetrahedraSpace (D.1.1, sideList (bandedList D)) ∧
      ∀ i, P' t i ≠ 0 → Y i ≠ 0 := fun t => by
    have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    obtain ⟨k, hk, huk⟩ := exists_superset_of_mem_sideList hu
    refine ⟨closedFace_subset_piece hk huk
        (convex_closedFace _ hyu (hp (hsupp w hw)) h1 t.2.1 (by ring)),
      NormalSurfaces.Haken.mem_tetrahedraSpace_iff.2 ⟨u', hu', convex_closedFace _ hyu'
        (hp (hsupp' w hw)) h1 t.2.1 (by ring)⟩, fun i hi h0 => ?_⟩
    by_cases h : i = w
    · exact hw (h ▸ h0)
    · exact hi (by simp [P', p, h0, h])
  let s : C(unitInterval, tetrahedraSpace (bandedList D)) :=
    ⟨fun t => ⟨P' t, piece_subset_bandedList hP hrT (hseg t).1⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  refine ⟨⟨s, Subtype.ext ?_, Subtype.ext ?_⟩, fun t => ⟨⟨(hseg t).2.1,
    fun i hi => hyA.2 i ((hseg t).2.2 i hi)⟩, fun ht => middleCut_surface_disjoint hP hB ht
      (piece_subset_list hP hrT (hseg t).1)⟩⟩
  · show P' 0 = Y
    funext i
    simp [P']
  · show P' 1 = NormalSurfaces.Conjugacy.labelPoint D.1.1 w
    funext i
    by_cases h : i = w
    · simp [P', p, h, NormalSurfaces.Conjugacy.labelPoint]
    · simp [P', p, h, Fin.val_ne_iff.2 h, NormalSurfaces.Conjugacy.labelPoint]

end Classes

end DiscDatum

end LowDimensionalTopology

end
