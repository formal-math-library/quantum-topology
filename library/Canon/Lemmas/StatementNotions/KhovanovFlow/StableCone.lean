/-
Stably contractible mapping cones.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.ConeSequence
import Canon.Lemmas.Topology.CollapseStable
import Canon.Lemmas.Topology.StableCofibreExact

/-!
# Stably contractible mapping cones

A pointed space is stably contractible if it is stably homotopy equivalent to a point.  The mapping
cone of a pointed map of compact Hausdorff spaces that is a stable isomorphism is stably
contractible, and then the two spaces are stably homotopy equivalent.  For a map of cofibre
sequences, if the mapping cones of two of the maps are stably contractible, so is the third.

## Main definitions

* `StatementNotions.KhovanovFlow.StablyContractible X`: `X` is stably homotopy equivalent to a point.

## Main results

* `StatementNotions.KhovanovFlow.stablyContractible_cone`: the cone of a stable isomorphism.
* `StatementNotions.KhovanovFlow.StablyContractible.stablyEquivalent`: the ends of a map with a
  stably contractible mapping cone are stably homotopy equivalent.
* `StatementNotions.KhovanovFlow.stablyContractible_cone_of_isCofibreSequence`: a map of cofibre
  sequences.
-/

universe u

open Set Topology unitInterval CategoryTheory Topology.MappingCone
open PointedTopCat (suspension iteratedSuspension constHom homotopic)
open Topology.FormalSuspension

namespace StatementNotions.KhovanovFlow

variable {X Y : PointedTopCat.{u}}

/-- A pointed space is stably contractible if it is stably homotopy equivalent to a point. -/
def StablyContractible (X : PointedTopCat.{u}) : Prop :=
  FormalSuspension.StablyEquivalent ⟨X, 0⟩ ⟨PointedTopCat.of PUnit.{u + 1} PUnit.unit, 0⟩

instance : Subsingleton (PointedTopCat.of PUnit.{u + 1} PUnit.unit).right :=
  inferInstanceAs (Subsingleton PUnit)

/-- The composite of a pointed map and the inclusion of its target in its mapping cone is homotopic
to the constant map. -/
theorem homotopic_comp_coneIncl (f : X ⟶ Y) : homotopic (f ≫ coneIncl f) (constHom X (cone f)) := by
  refine ContinuousMap.homotopicOfPairs_of_map
    ⟨fun p : I × X.right => cell f.right.hom X.pt Y.pt (p.2, p.1),
      continuous_cell.comp (continuous_snd.prodMk continuous_fst)⟩
    (fun x => cell_zero x) (fun x => cell_one x) fun t z hz => ?_
  rw [Set.mem_singleton_iff] at hz ⊢
  subst hz
  exact cell_pt t

/-- The composite of the projection of the mapping cone of `f` and of the suspension of `f` is
homotopic to the constant map. -/
theorem homotopic_coneProj_comp (f : X ⟶ Y) :
    homotopic (coneProj f ≫ suspension.map f) (constHom (cone f) (suspension.obj Y)) := by
  have hq : Continuous (fun p : Y.right × I => (Quot.mk _ p : (suspension.obj Y).right)) :=
    continuous_quot_mk
  have hpt : ∀ t : I, (Quot.mk _ (Y.pt, t) : (suspension.obj Y).right) = (suspension.obj Y).pt :=
    fun t => (PointedTopCat.suspension_mk_eq_pt_iff Y _).2 (Or.inl rfl)
  have h1 : ∀ y : Y.right, (Quot.mk _ (y, 1) : (suspension.obj Y).right) = (suspension.obj Y).pt :=
    fun y => (PointedTopCat.suspension_mk_eq_pt_iff Y _).2 (Or.inr (Or.inr rfl))
  let a : C(X.right × I, C(I, (suspension.obj Y).right)) :=
    ContinuousMap.curry ⟨fun p => Quot.mk _ (f.right.hom p.1.1, max p.1.2 p.2), hq.comp
      ((f.right.hom.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).max continuous_snd))⟩
  let b : C(Y.right, C(I, (suspension.obj Y).right)) :=
    ContinuousMap.curry ⟨fun p => Quot.mk _ p, hq⟩
  have hK := continuous_lift (g := f.right.hom) (x₀ := X.pt) (y₀ := Y.pt) a.continuous b.continuous
    (fun x => ContinuousMap.ext fun s => by
      change (Quot.mk _ (f.right.hom x, max 0 s) : (suspension.obj Y).right) = Quot.mk _ (_, s)
      rw [max_eq_right unitInterval.nonneg'])
    (fun x => ContinuousMap.ext fun s => by
      change (Quot.mk _ (f.right.hom x, max 1 s) : (suspension.obj Y).right) = Quot.mk _ (_, s)
      rw [max_eq_left unitInterval.le_one', h1, hpt])
    (fun t => ContinuousMap.ext fun s => by
      change (Quot.mk _ (f.right.hom X.pt, max t s) : (suspension.obj Y).right) = Quot.mk _ (_, s)
      rw [PointedTopCat.hom_pt, hpt, hpt])
  refine ContinuousMap.homotopicOfPairs_of_map ((ContinuousMap.uncurry ⟨_, hK⟩).comp
    ⟨fun p : I × (cone f).right => (p.2, p.1), continuous_swap⟩) (fun z => ?_) (fun z => ?_)
    fun t z hz => ?_
  · induction z using MappingCone.ind with
    | hcell p =>
      change (Quot.mk _ (f.right.hom p.1, max p.2 0) : (suspension.obj Y).right) =
        Quot.mk _ (f.right.hom p.1, p.2)
      rw [max_eq_left unitInterval.nonneg']
    | hincl y =>
      exact ((PointedTopCat.suspension_mk_eq_pt_iff Y _).2 (Or.inr (Or.inl rfl))).trans
        (PointedTopCat.hom_pt (suspension.map f)).symm
  · induction z using MappingCone.ind with
    | hcell p =>
      change (Quot.mk _ (f.right.hom p.1, max p.2 1) : (suspension.obj Y).right) = _
      rw [max_eq_right (unitInterval.le_one' (t := p.2))]
      exact h1 _
    | hincl y => exact h1 y
  · rw [Set.mem_singleton_iff] at hz ⊢
    subst hz
    exact hpt t

/-- The constant map followed by a stable map is represented by constant maps. -/
theorem exists_of_constHom_comp {Z : PointedTopCat.{u}} {F : FormalSuspension.{u}}
    (ψ : (⟨Y, 0⟩ : FormalSuspension) ⟶ F) : ∃ (p q : ℕ) (h : (0 : ℤ) - p = F.degree - q),
      StableMap.of (E := ⟨Z, 0⟩) (F := ⟨Y, 0⟩) 0 0 rfl (constHom Z Y) ≫ ψ =
        StableMap.of (E := ⟨Z, 0⟩) (F := F) p q h (constHom _ _) := by
  obtain ⟨p, q, h, g, rfl⟩ := StableMap.exists_of_eq ψ
  refine ⟨p, q, h, ?_⟩
  rw [← StableMap.of_iteratedSuspension_map (constHom Z Y) 0 p,
    PointedTopCat.iteratedSuspension_map_constHom]
  refine (StableMap.of_comp_of (E := ⟨Z, 0⟩) (F := ⟨Y, 0⟩) (G := F) p p q rfl h _ g).trans
    (congrArg (StableMap.of (E := ⟨Z, 0⟩) (F := F) p q h) ?_)
  ext z
  exact PointedTopCat.hom_pt g

/-- **The mapping cone of a stable isomorphism.**  The mapping cone of a pointed map of compact
Hausdorff spaces that is a stable isomorphism is stably contractible. -/
theorem stablyContractible_cone (f : X ⟶ Y) [CompactSpace X.right] [CompactSpace Y.right]
    [T2Space X.right] [T2Space Y.right] (hX : Cofibred ({X.pt} : Set X.right))
    [IsIso (StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 0 0 rfl f)] :
    StablyContractible (cone f) := by
  have hs := isCofibreSequence_coneIncl f hX
  have hcomp : ∀ {U V W : PointedTopCat.{u}} (a : U ⟶ V) (b : V ⟶ W),
      StableMap.of (E := ⟨U, 0⟩) (F := ⟨V, 0⟩) 0 0 rfl a ≫
        StableMap.of (E := ⟨V, 0⟩) (F := ⟨W, 0⟩) 0 0 rfl b =
      StableMap.of (E := ⟨U, 0⟩) (F := ⟨W, 0⟩) 0 0 rfl (a ≫ b) := fun {U V W} a b =>
    StableMap.of_comp_of (E := ⟨U, 0⟩) (F := ⟨V, 0⟩) (G := ⟨W, 0⟩) 0 0 0 rfl rfl a b
  -- the inclusion of the target is zero
  have h1 : StableMap.of (E := ⟨Y, 0⟩) (F := ⟨cone f, 0⟩) 0 0 rfl (coneIncl f) =
      StableMap.of (E := ⟨Y, 0⟩) (F := ⟨cone f, 0⟩) 0 0 rfl (constHom Y (cone f)) := by
    rw [← cancel_epi (StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 0 0 rfl f), hcomp, hcomp]
    exact StableMap.of_eq_of_homotopic (E := ⟨X, 0⟩) (F := ⟨cone f, 0⟩) 0 0 rfl
      (homotopic_comp_coneIncl f)
  -- so the identity of the mapping cone factors through the suspension of the source
  obtain ⟨ψ, hψ⟩ := StableMap.exists_comp_eq_of_comp_eq_constHom hs (n := 0) (F := ⟨cone f, 0⟩) 0 0
    rfl (𝟙 (cone f)) ((hcomp _ _).trans h1)
  -- the suspension of a stable isomorphism is one
  have h2 : IsIso (StableMap.of (E := ⟨suspension.obj X, 0⟩) (F := ⟨suspension.obj Y, 0⟩) 0 0 rfl
      (suspension.map f)) := by
    have e := suspensionIso_hom_naturality f 0
    refine (isIso_comp_right_iff _ (suspensionIso Y 0).hom).1 ?_
    rw [e]
    exact IsIso.comp_isIso' inferInstance (Functor.map_isIso (suspendFunctor 1)
      (StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 0 0 rfl f))
  have h3 : StableMap.of (E := ⟨cone f, 0⟩) (F := ⟨suspension.obj X, 0⟩) 0 0 rfl (coneProj f) =
      StableMap.of (E := ⟨cone f, 0⟩) (F := ⟨suspension.obj X, 0⟩) 0 0 rfl
        (constHom (cone f) (suspension.obj X)) := by
    rw [← cancel_mono (StableMap.of (E := ⟨suspension.obj X, 0⟩) (F := ⟨suspension.obj Y, 0⟩) 0 0
      rfl (suspension.map f)), hcomp, hcomp]
    refine (StableMap.of_eq_of_homotopic (E := ⟨cone f, 0⟩) (F := ⟨suspension.obj Y, 0⟩) 0 0 rfl
      (homotopic_coneProj_comp f)).trans (congrArg (StableMap.of (E := ⟨cone f, 0⟩)
        (F := ⟨suspension.obj Y, 0⟩) 0 0 rfl) ?_)
    ext z
    exact (PointedTopCat.hom_pt (suspension.map f)).symm
  obtain ⟨p, q, h, hpq⟩ := exists_of_constHom_comp (Z := cone f) ψ
  obtain rfl : p = q := by
    have h' : (0 : ℤ) - p = 0 - q := h
    omega
  refine stablyEquivalent_of_of_id_eq_of_constHom p ?_ _ _
  rw [← hpq, ← h3, hψ]
  exact (StableMap.of_id_eq_id (⟨cone f, 0⟩ : FormalSuspension) 0).symm

/-- **A stably contractible mapping cone.**  If the mapping cone of a pointed map `f : X → Y` of
compact Hausdorff spaces is stably contractible, then `X` and `Y` are stably homotopy
equivalent. -/
theorem StablyContractible.stablyEquivalent {f : X ⟶ Y} [CompactSpace X.right]
    [CompactSpace Y.right] [T2Space X.right] [T2Space Y.right]
    (hX : Cofibred ({X.pt} : Set X.right)) (h : StablyContractible (cone f)) (d : ℤ) :
    FormalSuspension.StablyEquivalent ⟨X, d⟩ ⟨Y, d⟩ := by
  have h1 := (isCofibreSequence_coneIncl f hX).stablyEquivalent_collapse_suspend h (d - 1)
  have h2 := (stablyEquivalent_suspension X (d - 1)).symm.trans h1
  rwa [sub_add_cancel] at h2

/-- The middle space of a cofibre sequence is stably contractible if the two others are. -/
theorem StablyContractible.of_isCofibreSequence {P Q R : PointedTopCat.{u}} {i : P ⟶ Q} {c : Q ⟶ R}
    (h : IsCofibreSequence i.right.hom c.right.hom) (hP : StablyContractible P)
    (hR : StablyContractible R) : StablyContractible Q := by
  obtain ⟨m, K, hK0, hK1, hKb⟩ := exists_contraction_of_stablyEquivalent hP
  obtain ⟨i', c', h'⟩ := h.exists_iteratedSuspension m
  have h1 := stablyEquivalent_collapse_of_contraction i' h'.isEmbedding h'.map_pt h'.cofibred c'
    h'.isCollapse h'.collapse_pt K hK0 hK1 hKb (-m)
  have h2 := ((stablyEquivalent_iteratedSuspension Q m (-m)).symm.trans h1).trans
    (stablyEquivalent_iteratedSuspension R m (-m))
  rw [neg_add_cancel] at h2
  exact h2.trans hR

/-- **A map of cofibre sequences.**  For a map of cofibre sequences of compact Hausdorff spaces, if
the mapping cone of the first map is stably contractible and the third map is a stable isomorphism,
then the mapping cone of the second map is stably contractible. -/
theorem stablyContractible_cone_of_isCofibreSequence {P Q R P' Q' R' : PointedTopCat.{u}}
    {i : P ⟶ Q} {c : Q ⟶ R} {i' : P' ⟶ Q'} {c' : Q' ⟶ R'}
    [CompactSpace P.right] [T2Space P.right] [CompactSpace P'.right] [T2Space P'.right]
    [CompactSpace Q.right] [T2Space Q.right] [CompactSpace Q'.right] [T2Space Q'.right]
    [CompactSpace R.right] [T2Space R.right] [CompactSpace R'.right] [T2Space R'.right]
    (hc : IsCofibreSequence i.right.hom c.right.hom)
    (hc' : IsCofibreSequence i'.right.hom c'.right.hom) (hR : Cofibred ({R.pt} : Set R.right))
    (f : P ⟶ P') (g : Q ⟶ Q') (k : R ⟶ R') (h : i ≫ g = f ≫ i') (h' : c ≫ k = g ≫ c')
    (hf : StablyContractible (cone f))
    [IsIso (StableMap.of (E := ⟨R, 0⟩) (F := ⟨R', 0⟩) 0 0 rfl k)] :
    StablyContractible (cone g) :=
  hf.of_isCofibreSequence (isCofibreSequence_coneMap hc hc' f g k h h')
    (stablyContractible_cone k hR)

/-- A homotopy equivalence of pointed spaces is a stable isomorphism. -/
theorem isIso_of_homotopic {f : X ⟶ Y} {g : Y ⟶ X} (h : homotopic (f ≫ g) (𝟙 X))
    (h' : homotopic (g ≫ f) (𝟙 Y)) :
    IsIso (StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 0 0 rfl f) := by
  refine ⟨StableMap.of (E := ⟨Y, 0⟩) (F := ⟨X, 0⟩) 0 0 rfl g, ?_, ?_⟩
  · exact (StableMap.of_comp_of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) (G := ⟨X, 0⟩) 0 0 0 rfl rfl f g).trans
      ((StableMap.of_eq_of_homotopic (E := ⟨X, 0⟩) (F := ⟨X, 0⟩) 0 0 rfl h).trans
        (StableMap.of_id_eq_id (⟨X, 0⟩ : FormalSuspension) 0))
  · exact (StableMap.of_comp_of (E := ⟨Y, 0⟩) (F := ⟨X, 0⟩) (G := ⟨Y, 0⟩) 0 0 0 rfl rfl g f).trans
      ((StableMap.of_eq_of_homotopic (E := ⟨Y, 0⟩) (F := ⟨Y, 0⟩) 0 0 rfl h').trans
        (StableMap.of_id_eq_id (⟨Y, 0⟩ : FormalSuspension) 0))

end StatementNotions.KhovanovFlow
