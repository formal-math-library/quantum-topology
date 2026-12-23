/-
The reduced suspension of a cofibre sequence of pointed spaces is a cofibre sequence.
-/
import Canon.Lemmas.Topology.CollapseStable
import Canon.Lemmas.Topology.CofibredCube
import Canon.Lemmas.Topology.FormalSuspensionContraction

/-!
# Suspensions of cofibre sequences

A cofibre sequence of pointed spaces consists of an embedding `i : P → Q` with a cofibred image
and a collapse `c : Q → R` of this image, both preserving the base points.  The reduced
suspensions of `i` and `c` form a cofibre sequence again.  So the theorem on a cofibre
sequence with a contractible total space holds as soon as the total space is stably
contractible, that is, stably homotopy equivalent to a one-point space: one suspends the
sequence until the space is contractible.

## Main definitions

* `PointedTopCat.suspendMap f hf`: the reduced suspension of a map of pointed spaces that may
  lie in different universes.
* `Topology.IsCofibreSequence i c`: the maps `i` and `c` form a cofibre sequence.

## Main results

* `Topology.IsCofibreSequence.suspend`, `Topology.IsCofibreSequence.exists_iteratedSuspension`:
  suspensions of cofibre sequences are cofibre sequences.
* `Topology.IsCofibreSequence.stablyEquivalent_collapse_suspend`: if `Q` is stably
  contractible, then `(R, d)` and `(P, d + 1)` are stably equivalent.
-/

universe u v w

open unitInterval Set Topology ContinuousMap CategoryTheory

namespace Topology

section General

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- The product of a quotient map and the identity map of a locally compact space is a
quotient map. -/
theorem isQuotientMap_prodMap_id {f : X → Y} (hf : IsQuotientMap f) (T : Type*)
    [TopologicalSpace T] [LocallyCompactSpace T] :
    IsQuotientMap (Prod.map f (id : T → T)) := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s =>
    ⟨fun hs => ?_, fun hs => hs.preimage (hf.continuous.prodMap continuous_id)⟩,
    hf.surjective.prodMap Function.surjective_id⟩
  have h : Continuous fun p : Y × T => p ∈ s :=
    hf.continuous_lift_prod_left (continuous_Prop.2 hs)
  exact continuous_Prop.1 h

end General

end Topology

namespace PointedTopCat

variable {P : PointedTopCat.{w}} {Q : PointedTopCat.{u}} {R : PointedTopCat.{v}}

/-- The reduced suspension of a map of pointed spaces: the point `[x, s]` goes to
`[f x, s]`. -/
def suspendMap (f : C(P.right, Q.right)) (hf : f P.pt = Q.pt) :
    C((suspension.obj P).right, (suspension.obj Q).right) :=
  ⟨Quot.map (Prod.map f id) fun p q hpq =>
      ⟨hpq.1.imp (fun (e : p.1 = P.pt) => show f p.1 = Q.pt by rw [e, hf]) _root_.id,
        hpq.2.imp (fun (e : q.1 = P.pt) => show f q.1 = Q.pt by rw [e, hf]) _root_.id⟩,
    continuous_quot_map _ (f.continuous.prodMap continuous_id)⟩

/-- The reduced suspension of a map of pointed spaces preserves the base points. -/
theorem suspendMap_pt (f : C(P.right, Q.right)) (hf : f P.pt = Q.pt) :
    suspendMap f hf (suspension.obj P).pt = (suspension.obj Q).pt := by
  change (Quot.mk _ (f P.pt, (0 : I)) : (suspension.obj Q).right) = Quot.mk _ (Q.pt, 0)
  rw [hf]

/-- The set of the points of `X × [0, 1]` that are collapsed to the base point of the reduced
suspension of `X` is closed if the base point of `X` is closed. -/
theorem isClosed_setOf_suspensionCollapsed (X : PointedTopCat.{u})
    (hX : IsClosed ({X.pt} : Set X.right)) :
    IsClosed {p : X.right × I | SuspensionCollapsed X.pt p} := by
  have e : {p : X.right × I | SuspensionCollapsed X.pt p} =
      Prod.fst ⁻¹' {X.pt} ∪ (Prod.snd ⁻¹' {0} ∪ Prod.snd ⁻¹' {1}) := by
    ext p
    rfl
  rw [e]
  exact (hX.preimage continuous_fst).union
    ((isClosed_singleton.preimage continuous_snd).union
      (isClosed_singleton.preimage continuous_snd))

/-- The projection of `X × [0, 1]` onto the reduced suspension of `X` is a collapse of the set
of the collapsed points. -/
theorem isCollapse_suspension_mk (X : PointedTopCat.{u}) :
    Topology.IsCollapse {p : X.right × I | SuspensionCollapsed X.pt p}
      (Quot.mk _ : X.right × I → (suspension.obj X).right) :=
  ⟨isQuotientMap_quot_mk, fun p q => suspension_mk_eq_mk_iff X p q⟩

/-- The projection of `X × [0, 1]` onto the reduced suspension of `X` is a closed map if the
base point of `X` is closed. -/
theorem isClosedMap_suspension_mk (X : PointedTopCat.{u})
    (hX : IsClosed ({X.pt} : Set X.right)) :
    IsClosedMap (Quot.mk _ : X.right × I → (suspension.obj X).right) := by
  intro D hD
  have hq := isCollapse_suspension_mk X
  refine hq.1.isClosed_preimage.1 ?_
  by_cases hDW : ∃ d ∈ D, SuspensionCollapsed X.pt d
  · obtain ⟨d, hd, hdW⟩ := hDW
    have e : (Quot.mk _ : X.right × I → (suspension.obj X).right) ⁻¹' (Quot.mk _ '' D) =
        D ∪ {p : X.right × I | SuspensionCollapsed X.pt p} := by
      ext p
      constructor
      · rintro ⟨d', hd', h⟩
        rcases (hq.2 d' p).1 h with rfl | ⟨-, hp⟩
        · exact Or.inl hd'
        · exact Or.inr hp
      · rintro (hp | hp)
        · exact ⟨p, hp, rfl⟩
        · exact ⟨d, hd, (hq.2 d p).2 (Or.inr ⟨hdW, hp⟩)⟩
    rw [e]
    exact hD.union (isClosed_setOf_suspensionCollapsed X hX)
  · have e : (Quot.mk _ : X.right × I → (suspension.obj X).right) ⁻¹' (Quot.mk _ '' D) = D := by
      ext p
      constructor
      · rintro ⟨d', hd', h⟩
        rcases (hq.2 d' p).1 h with rfl | ⟨hd'W, -⟩
        · exact hd'
        · exact absurd ⟨d', hd', hd'W⟩ hDW
      · exact fun hp => ⟨p, hp, rfl⟩
    rw [e]
    exact hD

/-- The base point of the reduced suspension of `X` is closed if the base point of `X` is
closed. -/
theorem isClosed_suspension_pt (X : PointedTopCat.{u}) (hX : IsClosed ({X.pt} : Set X.right)) :
    IsClosed ({(suspension.obj X).pt} : Set (suspension.obj X).right) := by
  have e : (Quot.mk _ : X.right × I → (suspension.obj X).right) ⁻¹' {(suspension.obj X).pt} =
      {p : X.right × I | SuspensionCollapsed X.pt p} := by
    ext p
    exact suspension_mk_eq_pt_iff X p
  have h : IsClosed ((Quot.mk _ : X.right × I → (suspension.obj X).right) ⁻¹'
      {(suspension.obj X).pt}) := e ▸ isClosed_setOf_suspensionCollapsed X hX
  exact (isCollapse_suspension_mk X).1.isClosed_preimage.1 h

end PointedTopCat

namespace Topology

variable {P : PointedTopCat.{w}} {Q : PointedTopCat.{u}} {R : PointedTopCat.{v}}

open PointedTopCat (suspension SuspensionCollapsed suspendMap iteratedSuspension)

/-- The maps `i : P → Q` and `c : Q → R` of pointed spaces form a *cofibre sequence*: the map
`i` is an embedding with a cofibred image, the map `c` is a collapse of the image of `i`, so
that `R` is the quotient `Q / P`, both maps preserve the base points, and the base point of `Q`
is closed. -/
structure IsCofibreSequence (i : C(P.right, Q.right)) (c : C(Q.right, R.right)) : Prop where
  /-- The first map is an embedding. -/
  isEmbedding : IsEmbedding i
  /-- The first map preserves the base points. -/
  map_pt : i P.pt = Q.pt
  /-- The image of the first map is cofibred. -/
  cofibred : Cofibred (range i)
  /-- The second map is a collapse of the image of the first. -/
  isCollapse : IsCollapse (range i) c
  /-- The second map preserves the base points. -/
  collapse_pt : c Q.pt = R.pt
  /-- The base point of the middle space is closed. -/
  isClosed_pt : IsClosed ({Q.pt} : Set Q.right)

namespace IsCofibreSequence

variable {i : C(P.right, Q.right)} {c : C(Q.right, R.right)}

/-- The reduced suspension of the first map of a cofibre sequence is injective. -/
theorem injective_suspendMap (h : IsCofibreSequence i c) :
    Function.Injective (suspendMap i h.map_pt) := by
  intro a b hab
  induction a using Quot.ind with
  | mk p =>
    induction b using Quot.ind with
    | mk q =>
      obtain ⟨x, s⟩ := p
      obtain ⟨y, t⟩ := q
      have key : ∀ (z : P.right) (r : I), SuspensionCollapsed Q.pt (i z, r) →
          SuspensionCollapsed P.pt (z, r) := by
        rintro z r (hz | hz)
        · exact Or.inl (h.isEmbedding.injective ((hz : i z = Q.pt).trans h.map_pt.symm))
        · exact Or.inr hz
      rcases (PointedTopCat.suspension_mk_eq_mk_iff Q (i x, s) (i y, t)).1 hab with e | ⟨e1, e2⟩
      · have hx : x = y := h.isEmbedding.injective (congrArg Prod.fst e)
        have hs : s = t := congrArg Prod.snd e
        rw [hx, hs]
      · exact Quot.sound ⟨key x s e1, key y t e2⟩

/-- The reduced suspension of the first map of a cofibre sequence is a closed embedding. -/
theorem isClosedEmbedding_suspendMap (h : IsCofibreSequence i c) :
    IsClosedEmbedding (suspendMap i h.map_pt) := by
  refine .of_continuous_injective_isClosedMap (suspendMap i h.map_pt).continuous
    h.injective_suspendMap fun D hD => ?_
  have hi : IsClosedEmbedding i := ⟨h.isEmbedding, h.cofibred.isClosed⟩
  have e : suspendMap i h.map_pt '' D =
      (Quot.mk _ : Q.right × I → (suspension.obj Q).right) ''
        (Prod.map i id '' ((Quot.mk _ : P.right × I → (suspension.obj P).right) ⁻¹' D)) := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      induction a using Quot.ind with
      | mk p => exact ⟨_, ⟨p, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, hp, rfl⟩
  rw [e]
  exact PointedTopCat.isClosedMap_suspension_mk Q h.isClosed_pt _
    ((hi.prodMap IsClosedEmbedding.id).isClosedMap _ (hD.preimage continuous_quot_mk))

/-- The image of the reduced suspension of the first map of a cofibre sequence is
cofibred. -/
theorem cofibred_range_suspendMap (h : IsCofibreSequence i c) :
    Cofibred (range (suspendMap i h.map_pt)) := by
  have hB : Cofibred ((univ : Set Q.right) ×ˢ ({0, 1} : Set I) ∪ range i ×ˢ (univ : Set I)) :=
    h.cofibred.prod cofibred_endpoints
  have hW : {p : Q.right × I | SuspensionCollapsed Q.pt p} ⊆
      (univ : Set Q.right) ×ˢ ({0, 1} : Set I) ∪ range i ×ˢ (univ : Set I) := by
    rintro ⟨y, s⟩ (hy | hs | hs)
    · exact Or.inr ⟨⟨P.pt, h.map_pt.trans (hy : y = Q.pt).symm⟩, mem_univ _⟩
    · exact Or.inl ⟨mem_univ _, Or.inl hs⟩
    · exact Or.inl ⟨mem_univ _, Or.inr hs⟩
  have key := hB.image_of_isCollapse hW (PointedTopCat.isCollapse_suspension_mk Q)
  have e : range (suspendMap i h.map_pt) =
      (Quot.mk _ : Q.right × I → (suspension.obj Q).right) ''
        ((univ : Set Q.right) ×ˢ ({0, 1} : Set I) ∪ range i ×ˢ (univ : Set I)) := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      induction a using Quot.ind with
      | mk p => exact ⟨(i p.1, p.2), Or.inr ⟨⟨p.1, rfl⟩, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨y, s⟩, hys | ⟨⟨x, rfl⟩, -⟩, rfl⟩
      · refine ⟨(suspension.obj P).pt, (PointedTopCat.suspendMap_pt i h.map_pt).trans ?_⟩
        refine ((PointedTopCat.suspension_mk_eq_pt_iff Q (y, s)).2 ?_).symm
        rcases hys.2 with hs | hs
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr hs)
      · exact ⟨Quot.mk _ (x, s), rfl⟩
  rw [e]
  exact key

/-- The reduced suspension of the second map of a cofibre sequence is a collapse of the image
of the reduced suspension of the first map. -/
theorem isCollapse_suspendMap (h : IsCofibreSequence i c) :
    IsCollapse (range (suspendMap i h.map_pt)) (suspendMap c h.collapse_pt) := by
  have hq : IsQuotientMap (suspendMap c h.collapse_pt) := by
    have h1 : IsQuotientMap ((Quot.mk _ : R.right × I → (suspension.obj R).right) ∘
        Prod.map c (id : I → I)) :=
      (PointedTopCat.isCollapse_suspension_mk R).1.comp (isQuotientMap_prodMap_id h.isCollapse.1 I)
    exact IsQuotientMap.of_comp (f := (Quot.mk _ : Q.right × I → (suspension.obj Q).right))
      continuous_quot_mk (suspendMap c h.collapse_pt).continuous h1
  have hmem : ∀ (y : Q.right) (s : I), SuspensionCollapsed R.pt (c y, s) →
      (Quot.mk _ (y, s) : (suspension.obj Q).right) ∈ range (suspendMap i h.map_pt) := by
    rintro y s (hy | hs)
    · have hy' : y ∈ range i :=
        h.isCollapse.mem_of_eq ⟨P.pt, h.map_pt⟩ ((hy : c y = R.pt).trans h.collapse_pt.symm)
      obtain ⟨x, rfl⟩ := hy'
      exact ⟨Quot.mk _ (x, s), rfl⟩
    · refine ⟨(suspension.obj P).pt, (PointedTopCat.suspendMap_pt i h.map_pt).trans ?_⟩
      exact ((PointedTopCat.suspension_mk_eq_pt_iff Q (y, s)).2 (Or.inr hs)).symm
  refine ⟨hq, fun a b => ⟨fun hab => ?_, ?_⟩⟩
  · induction a using Quot.ind with
    | mk p =>
      induction b using Quot.ind with
      | mk q =>
        obtain ⟨y, s⟩ := p
        obtain ⟨y', s'⟩ := q
        rcases (PointedTopCat.suspension_mk_eq_mk_iff R (c y, s) (c y', s')).1 hab with
          e | ⟨e1, e2⟩
        · have hs : s = s' := congrArg Prod.snd e
          subst hs
          rcases (h.isCollapse.2 y y').1 (congrArg Prod.fst e) with rfl | ⟨⟨x, rfl⟩, ⟨x', rfl⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨Quot.mk _ (x, s), rfl⟩, ⟨Quot.mk _ (x', s), rfl⟩⟩
        · exact Or.inr ⟨hmem y s e1, hmem y' s' e2⟩
  · rintro (rfl | ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩)
    · rfl
    · have key : ∀ z : (suspension.obj P).right,
          suspendMap c h.collapse_pt (suspendMap i h.map_pt z) = (suspension.obj R).pt := by
        intro z
        induction z using Quot.ind with
        | mk p =>
          refine (PointedTopCat.suspension_mk_eq_pt_iff R (c (i p.1), p.2)).2 (Or.inl ?_)
          exact (h.isCollapse.eq_of_mem ⟨p.1, rfl⟩ ⟨P.pt, h.map_pt⟩).trans h.collapse_pt
      rw [key, key]

/-- **The suspension of a cofibre sequence.**  The reduced suspensions of the two maps of a
cofibre sequence of pointed spaces form a cofibre sequence. -/
theorem suspend (h : IsCofibreSequence i c) :
    IsCofibreSequence (suspendMap i h.map_pt) (suspendMap c h.collapse_pt) where
  isEmbedding := h.isClosedEmbedding_suspendMap.isEmbedding
  map_pt := PointedTopCat.suspendMap_pt i h.map_pt
  cofibred := h.cofibred_range_suspendMap
  isCollapse := h.isCollapse_suspendMap
  collapse_pt := PointedTopCat.suspendMap_pt c h.collapse_pt
  isClosed_pt := PointedTopCat.isClosed_suspension_pt Q h.isClosed_pt

/-- The iterated reduced suspensions of the spaces of a cofibre sequence form a cofibre
sequence. -/
theorem exists_iteratedSuspension (h : IsCofibreSequence i c) (m : ℕ) :
    ∃ (i' : C(((iteratedSuspension m).obj P).right, ((iteratedSuspension m).obj Q).right))
      (c' : C(((iteratedSuspension m).obj Q).right, ((iteratedSuspension m).obj R).right)),
      IsCofibreSequence i' c' := by
  induction m with
  | zero => exact ⟨i, c, h⟩
  | succ m ih =>
    obtain ⟨i', c', h'⟩ := ih
    exact ⟨suspendMap i' h'.map_pt, suspendMap c' h'.collapse_pt, h'.suspend⟩

end IsCofibreSequence

namespace FormalSuspension

universe t

/-- A pointed space one of whose formal suspensions is stably homotopy equivalent to a formal
suspension of a one-point space has an iterated reduced suspension that is contracted to its
base point by a homotopy fixing the base point. -/
theorem exists_contraction_of_stablyEquivalent {X : PointedTopCat.{u}} {T : PointedTopCat.{t}}
    [Subsingleton T.right] {a b : ℤ} (h : StablyEquivalent ⟨X, a⟩ ⟨T, b⟩) :
    ∃ (m : ℕ) (K : C(I × ((iteratedSuspension m).obj X).right,
        ((iteratedSuspension m).obj X).right)),
      (∀ x, K (0, x) = x) ∧ (∀ x, K (1, x) = ((iteratedSuspension m).obj X).pt) ∧
        ∀ s, K (s, ((iteratedSuspension m).obj X).pt) = ((iteratedSuspension m).obj X).pt := by
  obtain ⟨p, q, -, ⟨e⟩⟩ := h
  have hT := PointedTopCat.subsingleton_iteratedSuspension T q
  obtain ⟨H, hH0, hH1, hHb⟩ := ContinuousMap.exists_map_of_homotopicOfPairs e.left_inv
  refine ⟨p, ⟨fun z => H (σ z.1, z.2), by fun_prop⟩, fun x => ?_, fun x => ?_, fun s => ?_⟩
  · change H (σ 0, x) = x
    rw [unitInterval.symm_zero, hH1]
    rfl
  · change H (σ 1, x) = _
    rw [unitInterval.symm_one, hH0]
    change e.invFun.1 (e.toFun.1 x) = _
    rw [Subsingleton.elim (e.toFun.1 x) ((iteratedSuspension q).obj T).pt]
    exact e.invFun.2
  · exact hHb (σ s) _ rfl

end FormalSuspension

namespace IsCofibreSequence

universe t

open FormalSuspension

variable {i : C(P.right, Q.right)} {c : C(Q.right, R.right)} {T : PointedTopCat.{t}}
  [Subsingleton T.right] {a b : ℤ}

/-- **The total space is stably contractible.**  In a cofibre sequence `P → Q → R` of pointed
spaces, if a formal suspension of `Q` is stably homotopy equivalent to a formal suspension of a
one-point space, then `(R, d)` and `(P, d + 1)` are stably homotopy equivalent. -/
theorem stablyEquivalent_collapse_suspend (h : IsCofibreSequence i c)
    (hQ : StablyEquivalent ⟨Q, a⟩ ⟨T, b⟩) (d : ℤ) : StablyEquivalent ⟨R, d⟩ ⟨P, d + 1⟩ := by
  obtain ⟨m, K, hK0, hK1, hKb⟩ := exists_contraction_of_stablyEquivalent hQ
  obtain ⟨i', c', h'⟩ := h.exists_iteratedSuspension m
  have key := stablyEquivalent_collapse_suspend_of_contraction i' h'.isEmbedding h'.map_pt
    h'.cofibred c' h'.isCollapse h'.collapse_pt K hK0 hK1 hKb (d - m)
  have e := (stablyEquivalent_iteratedSuspension R m (d - m)).symm.trans
    (key.trans (stablyEquivalent_iteratedSuspension P m (d - m + 1)))
  rwa [sub_add_cancel, show d - (m : ℤ) + 1 + m = d + 1 by ring] at e

end IsCofibreSequence

end Topology
