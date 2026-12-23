import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledTargetReaching
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.KinkPiece
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.KinkPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MoveStates
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.NewCircle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SignRigidity

/-!
# A first move through cuts

Two diagrams that differ by a first move are cut along one arc diagram into pieces that agree
outside one hole, where a crossingless piece becomes a kink. Then the formal map of the move is,
up to homotopy and one sign, the map of the two cuts given by a homotopy equivalence at the hole,
of degree one or minus one.

## Main results

* `Canon.BarNatan.Cut.exists_homotopic_map_kink`.
-/

noncomputable section

namespace Canon.BarNatan.Cobordism

/-- A renamed birth turned upside down is the renamed cap. -/
theorem flip_cupOn_comp_relabel {n : ℕ} (S : Smoothing n) {T : Smoothing n}
    (ψ : (S.addCircles Unit).Circle ≃ T.Circle) (hm : T.matching = (S.addCircles Unit).matching) :
    ((cupOn S Unit).comp (relabel ψ hm)).flip = (relabel ψ.symm hm.symm).comp (capOff S Unit) := by
  rw [flip_comp, flip_relabel, flip_flip]

end Canon.BarNatan.Cobordism

namespace Canon.LinkHomology.ReidemeisterOneData

open BarNatan UnorientedVirtualTangleDiagram Sum

variable {D D' : LinkDiagram} (M : ReidemeisterOneData D D')
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}

/-- Where the loop is cut off, the old circles and the loop are the circles of the diagram with
the curl. -/
theorem exists_loopEquiv (hB : ∀ c, c ∈ B ↔ M.old c ∈ B')
    (hcut : M.crossing ∈ B' ↔ (M.s : ℕ) % 2 = 1) :
    ∃ ψ : ((stateSmoothing hD B).addCircles Unit).Circle ≃ (stateSmoothing hD' B').Circle,
      (∀ p, ψ (inl (closedCircleOf hD B p)) = closedCircleOf hD' B' (M.curlPoint p)) ∧
        ψ (inr ()) = closedCircleOf hD' B' M.loopPoint := by
  have H := M.curlCircles hB
  let f : (stateSmoothing hD B).Circle ⊕ Unit → (stateSmoothing hD' B').Circle :=
    Sum.elim (fun c => closedCircleOf hD' B'
      (M.curlPoint (Function.surjInv (closedCircleOf_surjective hD) c)))
      fun _ => closedCircleOf hD' B' M.loopPoint
  have hf : ∀ p, f (inl (closedCircleOf hD B p)) = closedCircleOf hD' B' (M.curlPoint p) :=
    fun p => (closedCircleOf_eq_iff hD' _ _).2 ((H.agree _ _).2 ((closedCircleOf_eq_iff hD _ _).1
      (Function.surjInv_eq (closedCircleOf_surjective hD) _)))
  refine ⟨Equiv.ofBijective f ⟨?_, fun X => ?_⟩, hf, rfl⟩
  · rintro (C | ⟨⟩) (C' | ⟨⟩) e
    · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
      obtain ⟨q, rfl⟩ := closedCircleOf_surjective hD C'
      exact congrArg inl ((closedCircleOf_eq_iff hD _ _).2 ((H.agree p q).1
        ((closedCircleOf_eq_iff hD' _ _).1 ((hf p).symm.trans (e.trans (hf q))))))
    · obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
      exact absurd ((closedCircleOf_eq_iff hD' _ _).1 ((hf p).symm.trans e)) (H.ne_loop hcut p)
    · obtain ⟨q, rfl⟩ := closedCircleOf_surjective hD C'
      exact absurd ((closedCircleOf_eq_iff hD' _ _).1 ((hf q).symm.trans e.symm))
        (H.ne_loop hcut q)
    · rfl
  · obtain ⟨q, rfl⟩ := closedCircleOf_surjective hD' X
    rcases H.cases q with ⟨p, hp⟩ | hq
    · exact ⟨inl (closedCircleOf hD B p), (hf p).trans ((closedCircleOf_eq_iff hD' _ _).2 hp.symm)⟩
    · exact ⟨inr (), (closedCircleOf_eq_iff hD' _ _).2 hq.symm⟩

variable (k : Type*) [CommRing k]
  {ψ : ((stateSmoothing hD B).addCircles Unit).Circle ≃ (stateSmoothing hD' B').Circle}
  (hψ : ∀ p, ψ (inl (closedCircleOf hD B p)) = closedCircleOf hD' B' (M.curlPoint p))
  (hψ' : ψ (inr ()) = closedCircleOf hD' B' M.loopPoint)

include hψ in
/-- The links of the old points follow the renaming. -/
theorem curlLink_iff (C : (stateSmoothing hD B).Circle) (X : (stateSmoothing hD' B').Circle) :
    (∃ p q, q = M.curlPoint p ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = X) ↔
      ψ (inl C) = X := by
  constructor
  · rintro ⟨p, _, rfl, rfl, rfl⟩
    exact hψ p
  · rintro rfl
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact ⟨p, _, rfl, rfl, (hψ p).symm⟩

include hψ in
/-- The links of the old points alone span the birth of the loop. -/
theorem pointSurface_curl :
    pointSurface k hD hD' B B' (fun p q => q = M.curlPoint p) =
      UndottedCob.ofCobordism ((Cobordism.cupOn (stateSmoothing hD B) Unit).comp
          (Cobordism.relabel ψ (Cobordism.matching_eq_of_isEmpty _ _)))
        ((Cobordism.isUndotted_cupOn _ Unit).comp (UndottedCob.isUndotted_relabel _ _)) := by
  refine Subtype.ext (congrArg (localClass _) ?_)
  refine Cobordism.spanned_eq_cupOn_relabel _ ψ _ (fun C X =>
    (M.curlLink_iff hD hD' hψ C X).trans Iff.rfl) _ fun a => ?_
  rcases a with a | a | a
  · rfl
  · simp only [Sum.elim_inr, Sum.elim_inl]
    exact Finset.card_eq_zero.2
      (Finset.filter_eq_empty_iff.2 fun q hq => absurd hq (Finset.notMem_empty q))
  · exact a.elim0

include hψ hψ' in
open CategoryTheory in
/-- Where the `0`-smoothing cuts off the loop, the formal entry is the punctured torus less the
split, on the renamed circles. -/
theorem exists_torus_sub_split (hs : (M.s : ℕ) % 2 = 0) (hB : ∀ c, c ∈ B ↔ M.old c ∈ B') :
    ∃ C : (stateSmoothing hD B).Circle,
      pointSurface k hD hD' B B' (fun p q => q = M.curlPoint p) {M.loopPoint} -
        pointSurface k hD hD' B B' (fun p q => q = M.curlPoint p ∨
          (q = M.loopPoint ∧ markedCircle (M.curlPoint p) B' =
            markedCircle (.inl (D'.opposite (M.crossing, M.s))) B')) =
      (UndottedCob.ofCobordism (X := (⟨stateSmoothing hD B⟩ : UndottedCob k 0))
            (Y := ⟨(stateSmoothing hD B).addCircles Unit⟩)
          ((Cobordism.cupOn (stateSmoothing hD B) Unit).addTube (inr (inl (inr ())))
            (inr (inl (inr ()))))
          (Cobordism.isUndotted_addTube (Cobordism.isUndotted_cupOn _ Unit) _ _) -
        UndottedCob.ofCobordism (Cobordism.splitAt (stateSmoothing hD B) (inl C))
          (Cobordism.isUndotted_splitAt _ _)) ≫
        UndottedCob.ofCobordism (Y := (⟨stateSmoothing hD' B'⟩ : UndottedCob k 0))
          (Cobordism.relabel ψ (Cobordism.matching_eq_of_isEmpty _ _))
          (UndottedCob.isUndotted_relabel _ _) := by
  classical
  obtain ⟨p₀, hp₀⟩ := M.exists_strand hs
  refine ⟨closedCircleOf hD B p₀, ?_⟩
  refine Eq.trans ?_ (Preadditive.sub_comp _ _ _).symm
  let L : (stateSmoothing hD B).Circle → (stateSmoothing hD' B').Circle → Prop := fun C X =>
    ∃ p q, q = M.curlPoint p ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = X
  have hW : ∀ h : Atom (stateSmoothing hD B) (stateSmoothing hD' B') → ℕ, (∀ a, h a = 0) →
      Cobordism.spanned L h = (Cobordism.cupOn (stateSmoothing hD B) Unit).comp
        (Cobordism.relabel ψ (Cobordism.matching_eq_of_isEmpty _ _)) := fun h hh =>
    Cobordism.spanned_eq_cupOn_relabel L ψ _ (M.curlLink_iff hD hD' hψ) h hh
  let top : Atom (stateSmoothing hD B) (stateSmoothing hD' B') :=
    inr (inl (closedCircleOf hD' B' M.loopPoint))
  have htop : atomMap (S' := stateSmoothing hD B) (T' := (stateSmoothing hD B).addCircles Unit)
      (S := stateSmoothing hD B) (T := stateSmoothing hD' B') id ψ id (inr (inl (inr ()))) =
        top := by
    simp [top, atomMap, hψ']
  congr 1
  · refine (Subtype.ext (congrArg (localClass _) ?_)).trans
      (UndottedCob.ofCobordism_comp _ _ _ _).symm
    rw [Cobordism.addTube_comp_relabel, htop, ← hW (fun _ => 0) fun _ => rfl,
      Cobordism.spanned_addTube_self]
    congr 1
    funext a
    rcases a with a | a | a
    · simp [top]
    · by_cases ha : a = closedCircleOf hD' B' M.loopPoint
      · subst ha
        simp [top]
        exact Finset.card_eq_one.2 ⟨M.loopPoint,
          Finset.filter_eq_self.2 fun q hq => by rw [Finset.mem_singleton.1 hq]⟩
      · simp [top, ha]
        exact Finset.filter_eq_empty_iff.2 fun q hq h =>
          ha (h.symm.trans (by rw [Finset.mem_singleton.1 hq]))
    · exact a.elim0
  · refine (Subtype.ext (congrArg (localClass _) ?_)).trans
      (UndottedCob.ofCobordism_comp _ _ _ _).symm
    show _ = ((Cobordism.cupOn _ Unit).addTube _ _).comp _
    rw [Cobordism.addTube_comp_relabel, htop, ← hW (fun _ => 0) fun _ => rfl]
    refine Eq.trans ?_ (Cobordism.spanned_addTube L (fun _ => 0) ?_).symm
    · congr 1
      · funext C X
        refine propext ⟨?_, ?_⟩
        · rintro ⟨p, q, rfl | ⟨rfl, hp⟩, rfl, rfl⟩
          · exact .inl ⟨p, _, rfl, rfl, rfl⟩
          · refine .inr ⟨(closedCircleOf_eq_iff hD _ _).2 ?_, rfl⟩
            exact ((M.curlCircles hB).agree _ _).1 (hp.trans (hp₀ B'))
        · rintro (⟨p, q, h, rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨p, q, .inl h, rfl, rfl⟩
          · exact ⟨p₀, _, .inr ⟨rfl, (hp₀ B').symm⟩, rfl, rfl⟩
      · funext a
        rcases a with a | a | a
        · rfl
        · simp only [Sum.elim_inr, Sum.elim_inl]
          exact Finset.card_eq_zero.2
            (Finset.filter_eq_empty_iff.2 fun q hq => absurd hq (Finset.notMem_empty q))
        · exact a.elim0
    · intro e
      have h := Cobordism.label_eq_of_mem_linkClass L
        (G := Sum.elim inl (Sum.elim ψ.symm Fin.elim0))
        (fun C X hX => (Equiv.eq_symm_apply _).2 ((M.curlLink_iff hD hD' hψ C X).1 hX))
        ((Cobordism.linkClass_eq_iff L).1 e)
      have h' : ψ.symm (closedCircleOf hD' B' M.loopPoint) = inr () :=
        (Equiv.symm_apply_eq _).2 hψ'.symm
      simp [h'] at h

end Canon.LinkHomology.ReidemeisterOneData

namespace Canon.BarNatan.Cut

open CategoryTheory UnorientedVirtualTangleDiagram VirtualTangleDiagram LinkHomology Sum

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) {i₀ : Fin d}
  (hsame : ∀ i, i ≠ i₀ → T i = T' i) (M : ReidemeisterOneData D D')
  {z : Fin (T' i₀).numCrossings}
  {e : Fin (T i₀).numCrossings → Fin (T' i₀).numCrossings}
  (hk : (T' i₀).IsKink z M.s)
  (he : (T' i₀).IsErasure {z} (T i₀).toUnorientedVirtualTangleDiagram e)
  {σ : Finset (Fin (T' i₀).numCrossings)} (hsub : σ ⊆ {z})
  (hσ : z ∈ σ ↔ (M.s : ℕ) % 2 = 1)
  (hdeg : (σ.card : ℤ) - (T' i₀).numNegative = -(T i₀).numNegative)
  (hold : ∀ i (h : i ≠ i₀) x, M.old (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
    finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)
  (hz : c'.crossing ⟨i₀, z⟩ = M.crossing)
  {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
  (hπsame : ∀ i (h : i ≠ i₀), π i = castSpot (hsame i h))
  (hπ : ∀ q o, stateComponent (hT' i₀) σ q = Smoothing.endComponent o →
    stateComponent (hT i₀) ∅ (π i₀ q) = Smoothing.endComponent o)
  (hfollow : ∀ B, c.FollowsPoints c' hT B π M.curlPoint)
  [IsEmpty (Fin (T i₀).numCrossings)]
  [IsEmpty (stateSmoothing (hT i₀) (∅ : Finset (Fin (T i₀).numCrossings))).Circle]

include hsub hσ hold hz in
/-- The loop state: the old crossings keep their smoothings and the curl cuts off the loop. -/
theorem loopState_mem (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    (∀ a, a ∈ c.state B ↔ M.old a ∈ c'.state (moveState hsame B σ)) ∧
      (M.crossing ∈ c'.state (moveState hsame B σ) ↔ (M.s : ℕ) % 2 = 1) := by
  have hne : ∀ a, M.old a ≠ c'.crossing ⟨i₀, z⟩ := fun a h => by
    have := congrArg Fin.val (h.trans hz)
    simp [ReidemeisterOneData.old, ReidemeisterOneData.crossing] at this
    omega
  have hinj : Function.Injective M.old :=
    (Fin.cast_injective _).comp (Fin.castSucc_injective _)
  constructor <;> rw [c.state_moveState hsame c' hold B σ]
  · intro a
    refine Iff.trans ?_ Finset.mem_union.symm
    rw [or_iff_left]
    · exact hinj.mem_finset_image.symm
    intro h
    obtain ⟨z', hz', e'⟩ := Finset.mem_image.1 h
    obtain rfl := Finset.mem_singleton.1 (hsub hz')
    exact hne a e'.symm
  · refine Iff.trans Finset.mem_union ?_
    rw [or_iff_right, ← hz]
    · exact ((Function.Injective.mem_finset_image fun u v h =>
        eq_of_heq (Sigma.mk.inj (c'.crossing.injective h)).2).trans hσ)
    · intro h
      obtain ⟨a, -, e'⟩ := Finset.mem_image.1 h
      exact hne a (e'.trans hz.symm)

include hk he hsub hσ hπsame hπ in
/-- The data of each piece at the loop state: nothing at the hole of the move, renamed circles
elsewhere. -/
theorem exists_hole_data {r : ℤ} (x : TensorLayer ℤ T hT r) (i : Fin d) :
    let Bx := fun j => summandState (x.1 j)
    let By := fun j => summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 j)
    ∃ (g : (ArcCode.stateFamily c.pieces hT Bx i).Circle →
        (ArcCode.stateFamily c'.pieces hT' By i).Circle)
      (hmg : (ArcCode.stateFamily c'.pieces hT' By i).matching =
        (ArcCode.stateFamily c.pieces hT Bx i).matching),
      (∀ w, (∃ κ, Smoothing.Component.rename g hmg κ = stateComponent (hT' i) (By i) w) →
        Smoothing.Component.rename g hmg (stateComponent (hT i) (Bx i) (π i w)) =
          stateComponent (hT' i) (By i) w) ∧
      Function.Injective g ∧ (∀ X, X ∈ Set.range g ↔ i ≠ i₀) ∧
      (i ≠ i₀ → ∃ θ : (ArcCode.stateFamily c.pieces hT Bx i).Circle ≃
          (ArcCode.stateFamily c'.pieces hT' By i).Circle, g = θ ∧
        HomologicalComplex.homEntry (sameMap T T' hT hT' i) (x.1 i)
            ((moveSummand (hT' := hT') hsame x σ hdeg).1 i) =
          (UndottedCob.relabelIso θ hmg).hom ∧
        HomologicalComplex.homEntry (sameMap T' T hT' hT i)
            ((moveSummand (hT' := hT') hsame x σ hdeg).1 i) (x.1 i) =
          (UndottedCob.relabelIso θ hmg).inv) := by
  intro Bx By
  set y := moveSummand (hT' := hT') hsame x σ hdeg
  rcases eq_or_ne i i₀ with rfl | h
  · have hx : Bx i = ∅ := Finset.eq_empty_of_isEmpty _
    have hy : By i = σ := summandState_moveSummand_self hsame x _ _
    have h₀ : IsEmpty (stateSmoothing (hT i) (Bx i)).Circle := by rwa [hx]
    have hm : (stateSmoothing (hT' i) (By i)).matching =
        (stateSmoothing (hT i) (Bx i)).matching := by
      rw [hy, hx]
      exact (loopState_circles (hT' i) (hT i) hk he hsub hσ).2
    refine ⟨fun u => h₀.elim u, hm, fun w hw => ?_, fun u => h₀.elim u,
      fun X => ⟨fun hX => hX.elim fun u _ => h₀.elim u, fun h => absurd rfl h⟩,
      fun h => absurd rfl h⟩
    obtain ⟨κ, hκ⟩ := hw
    induction κ using Quot.ind with
    | mk u =>
      rcases u with u | o
      · exact h₀.elim u
      · have hw' : stateComponent (hT' i) (By i) w = Smoothing.endComponent o := hκ.symm
        have key : stateComponent (hT i) (Bx i) (π i w) = Smoothing.endComponent o := by
          revert hw'
          rw [hy, hx]
          exact hπ w o
        rw [key]
        exact hκ
  · obtain ⟨θ, hm, hq, hθ, hθ'⟩ := (homEntry_eqToHom (hsame i h) (hT i) (hT' i)
      (show (T i).bracket ℤ (hT i) = (T' i).bracket ℤ (hT' i) by simp only [hsame i h])
      (x.1 i) (y.1 i)).2 (summandState_moveSummand_of_ne hsame x _ _ h)
    refine ⟨θ, hm, fun w _ => ?_, θ.injective, fun X => iff_of_true (θ.surjective X) h,
      fun _ => ⟨θ, rfl, ?_, ?_⟩⟩
    · rw [hπsame i h]
      refine Eq.trans ?_ (hq w)
      generalize stateComponent (hT i) (Bx i) (castSpot (hsame i h) w) = κ
      induction κ using Quot.ind with
      | mk u => rcases u with u | u <;> rfl
    · rw [sameMap, dif_pos (hsame i h)]
      exact hθ
    · rw [sameMap, dif_pos (hsame i h).symm]
      exact hθ'

include hk he hsub hσ hz hfollow in
/-- Filled renamed products beside a disc on the loop are the birth of the loop. -/
theorem fillCobordism_components_eq_birth {r : ℤ} (x : TensorLayer ℤ T hT r)
    (f : ∀ i, Cobordism (ArcCode.stateFamily c.pieces hT (fun j => summandState (x.1 j)) i)
      (ArcCode.stateFamily c'.pieces hT'
        (fun j => summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 j)) i))
    (g : ∀ i, (ArcCode.stateFamily c.pieces hT (fun j => summandState (x.1 j)) i).Circle →
      (ArcCode.stateFamily c'.pieces hT'
        (fun j => summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 j)) i).Circle)
    (hmg : ∀ i, (ArcCode.stateFamily c'.pieces hT'
        (fun j => summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 j)) i).matching =
      (ArcCode.stateFamily c.pieces hT (fun j => summandState (x.1 j)) i).matching)
    (hoff : ∀ i w, (∃ κ, Smoothing.Component.rename (g i) (hmg i) κ =
        stateComponent (hT' i) (summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 i)) w) →
      Smoothing.Component.rename (g i) (hmg i)
          (stateComponent (hT i) (summandState (x.1 i)) (π i w)) =
        stateComponent (hT' i) (summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 i)) w)
    (hinj : ∀ i, Function.Injective (g i)) (hrange : ∀ i X, X ∈ Set.range (g i) ↔ i ≠ i₀)
    (hf : ∀ i, (f i).components = (Cobordism.idComponents _).map
        (ComponentData.map (atomMap
          (S := ArcCode.stateFamily c.pieces hT (fun j => summandState (x.1 j)) i)
          (T := ArcCode.stateFamily c'.pieces hT'
            (fun j => summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 j)) i)
          id (g i) id)) +
      ({X | X ∉ Set.range (g i)} : Finset (ArcCode.stateFamily c'.pieces hT'
        (fun j => summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 j)) i).Circle).val.map
        fun X => ⟨{inr (inl X)}, 1, 0⟩)
    {ψ : ((stateSmoothing hD (c.state fun j => summandState (x.1 j))).addCircles Unit).Circle ≃
      (stateSmoothing hD' (c'.state fun j =>
        summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 j))).Circle}
    (hψ : ∀ p, ψ (inl (closedCircleOf hD _ p)) = closedCircleOf hD' _ (M.curlPoint p))
    (hψ' : ψ (inr ()) = closedCircleOf hD' _ M.loopPoint) :
    (A.fillCobordism f).components.map (ComponentData.map
        (atomMap (S := stateSmoothing hD (c.state fun j => summandState (x.1 j)))
          (T := stateSmoothing hD' (c'.state fun j =>
            summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 j)))
          (c.circleEquiv hT hD fun j => summandState (x.1 j))
          (c'.circleEquiv hT' hD' fun j =>
            summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 j)) id)) =
      ((Cobordism.cupOn (stateSmoothing hD (c.state fun j => summandState (x.1 j))) Unit).comp
        (Cobordism.relabel ψ (Cobordism.matching_eq_of_isEmpty _ _))).components := by
  let By := fun j => summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 j)
  have hyz : By i₀ = σ := summandState_moveSummand_self hsame x _ _
  obtain ⟨K, hK⟩ := hk.exists_smallCircle (hT' i₀) (B := By i₀) (by rw [hyz]; exact hσ)
  have : Subsingleton (stateSmoothing (hT' i₀) (By i₀)).Circle := by
    rw [hyz]
    exact (loopState_circles (hT' i₀) (hT i₀) hk he hsub hσ).1
  have hloop : closedCircleOf hD' (c'.state By) M.loopPoint =
      c'.circleEquiv hT' hD' By (inl ⟨i₀, K⟩) := by
    rw [← c'.closedCircleOf_crossing_slot hT' hD' By i₀ z M.s hK, hz]
    rfl
  have hsurj : ∀ p, c.injectCircle c' hT hT' hD hD' g hmg (closedCircleOf hD _ p) =
      closedCircleOf hD' (c'.state By) (M.curlPoint p) := fun p => by
    refine c.injectCircle_closedCircleOf c' hT hT' hD hD' (hfollow _) g hmg hoff p
      ((c.mem_range_injectCircle_iff c' hT hT' hD hD' g hmg hrange K _).2 fun e => ?_)
    exact absurd (ψ.injective ((hψ p).trans (e.trans (hloop.symm.trans hψ'.symm)))) inl_ne_inr
  have hG : c.injectCircle c' hT hT' hD hD' g hmg = ψ ∘ inl := funext fun C => by
    obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
    exact (hsurj p).trans (hψ p).symm
  rw [c.fillCobordism_components_inject c' hT hT' hD hD' g hmg hinj f hf,
    Cobordism.cupOn_comp_relabel_components, hG]
  congr 1
  rw [show ({X | X ∉ Set.range (ψ ∘ inl)} : Finset (stateSmoothing hD' (c'.state By)).Circle) =
    {ψ (inr ())} from ?_]
  · rfl
  · ext X
    obtain ⟨X, rfl⟩ := ψ.surjective X
    rcases X with C | ⟨⟩ <;> simp [Set.mem_range]

include hk he hsub hσ hold hz hπsame hπ hfollow in
/-- A birth of the loop at the hole gives its birth in the diagrams, up to sign. -/
theorem exists_map_entry_birth (E : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀))
    (hE : ∀ r (i : (T i₀).Layer r) (j : (T' i₀).Layer r), j.1 = σ →
      ∀ g : (stateSmoothing (hT i₀) i.1).Circle → (stateSmoothing (hT' i₀) j.1).Circle,
      ∃ (f : Cobordism (stateSmoothing (hT i₀) i.1) (stateSmoothing (hT' i₀) j.1))
        (hf : f.IsUndotted),
        f.components = (Cobordism.idComponents (stateSmoothing (hT i₀) i.1)).map
            (ComponentData.map (atomMap (S := stateSmoothing (hT i₀) i.1)
              (T := stateSmoothing (hT' i₀) j.1) id g id)) +
          (Finset.univ : Finset (stateSmoothing (hT' i₀) j.1).Circle).val.map
            (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
        (E.f r i j : (⟨stateSmoothing (hT i₀) i.1⟩ : UndottedCob ℤ _) ⟶
          ⟨stateSmoothing (hT' i₀) j.1⟩) = UndottedCob.ofCobordism f hf)
    {r : ℤ} (x : TensorLayer ℤ T hT r) :
    ∃ m : ℕ, (c.map c' hD hD' (slotFamily i₀ E)).f r (c.layerEquiv hT r x)
        (c'.layerEquiv hT' r (moveSummand hsame x σ hdeg)) =
      ((-1) ^ m : ℤ) • pointSurface ℤ hD hD' _ _ (fun p q => q = M.curlPoint p) := by
  let y := moveSummand (hT' := hT') hsame x σ hdeg
  have hper := fun i => c.exists_hole_data c' hsame M hk he hsub hσ hdeg hπsame hπ x i
  choose g hmg hoff hinj hrange hθ using hper
  have hF : ∀ i,
      ∃ (F : Cobordism (ArcCode.stateFamily c.pieces hT (fun j => summandState (x.1 j)) i)
      (ArcCode.stateFamily c'.pieces hT' (fun j => summandState (y.1 j)) i)) (hF : F.IsUndotted),
      F.components = (Cobordism.idComponents _).map (ComponentData.map (atomMap
          (S := ArcCode.stateFamily c.pieces hT (fun j => summandState (x.1 j)) i)
          (T := ArcCode.stateFamily c'.pieces hT' (fun j => summandState (y.1 j)) i)
          id (g i) id)) +
        ({X | X ∉ Set.range (g i)} : Finset (ArcCode.stateFamily c'.pieces hT'
          (fun j => summandState (y.1 j)) i).Circle).val.map (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
      HomologicalComplex.homEntry (slotFamily i₀ E i) (x.1 i) (y.1 i) =
        UndottedCob.ofCobordism F hF := by
    intro i
    rcases eq_or_ne i i₀ with rfl | h
    · obtain ⟨F, hF, hFc, hFe⟩ := hE _ _ _ (summandState_moveSummand_self hsame x _ _) (g i)
      refine ⟨F, hF, hFc.trans ?_, ?_⟩
      · refine congrArg (fun u => _ + Multiset.map _ (Finset.val u))
          (Finset.eq_univ_of_forall fun X => ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun hX => (hrange i X).1 hX rfl
      · rw [slotFamily_self]
        exact (congrFun (congrFun (HomologicalComplex.degreeMatrix_self E _) _) _).trans hFe
    · obtain ⟨θ, hg, he₁, -⟩ := hθ i h
      refine ⟨Cobordism.relabel θ (hmg i), UndottedCob.isUndotted_relabel _ _, ?_, ?_⟩
      · rw [show ({X | X ∉ Set.range (g i)} : Finset (ArcCode.stateFamily c'.pieces hT'
          (fun j => summandState (y.1 j)) i).Circle) = ∅ from
          Finset.filter_eq_empty_iff.2 fun X _ => not_not.2 ((hrange i X).2 h),
          Finset.empty_val, Multiset.map_zero, add_zero, Cobordism.relabel_components, hg]
      · rw [slotFamily_of_ne h]
        exact he₁
  choose F hF hFc hFe using hF
  obtain ⟨m, G, hG, hcomp, hmap⟩ := c.exists_map_entry_fill c' hD hD' (slotFamily i₀ E) x y F hF hFe
  refine ⟨m, hmap.trans (congrArg _ ?_)⟩
  obtain ⟨hB, hcut⟩ := c.loopState_mem c' hsame M hsub hσ hold hz fun j => summandState (x.1 j)
  obtain ⟨ψ, hψ, hψ'⟩ := M.exists_loopEquiv hD hD' (B' := c'.state fun j => summandState (y.1 j))
    hB hcut
  refine Eq.trans ?_ (M.pointSurface_curl hD hD' ℤ hψ).symm
  refine Subtype.ext (congrArg (localClass _) (Cobordism.ext ?_))
  rw [hcomp]
  exact c.fillCobordism_components_eq_birth c' hD hD' hsame M hk he hsub hσ hdeg hz
    hfollow x F g hmg hoff hinj hrange hFc hψ hψ'

include hk he hsub hσ hold hz hπsame hπ hfollow in
/-- A cap of the loop at the hole gives its cap in the diagrams, up to sign. -/
theorem exists_map_entry_cap (E : (T' i₀).bracket ℤ (hT' i₀) ⟶ (T i₀).bracket ℤ (hT i₀))
    (hE : ∀ r (i : (T' i₀).Layer r) (j : (T i₀).Layer r), i.1 = σ →
      ∀ g : (stateSmoothing (hT i₀) j.1).Circle → (stateSmoothing (hT' i₀) i.1).Circle,
      ∃ (f : Cobordism (stateSmoothing (hT' i₀) i.1) (stateSmoothing (hT i₀) j.1))
        (hf : f.IsUndotted),
        f.flip.components = (Cobordism.idComponents (stateSmoothing (hT i₀) j.1)).map
            (ComponentData.map (atomMap (S := stateSmoothing (hT i₀) j.1)
              (T := stateSmoothing (hT' i₀) i.1) id g id)) +
          (Finset.univ : Finset (stateSmoothing (hT' i₀) i.1).Circle).val.map
            (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
        (E.f r i j : (⟨stateSmoothing (hT' i₀) i.1⟩ : UndottedCob ℤ _) ⟶
          ⟨stateSmoothing (hT i₀) j.1⟩) = UndottedCob.ofCobordism f hf)
    {r : ℤ} (x : TensorLayer ℤ T hT r)
    {ψ : ((stateSmoothing hD (c.state fun j => summandState (x.1 j))).addCircles Unit).Circle ≃
      (stateSmoothing hD' (c'.state fun j =>
        summandState ((moveSummand (hT' := hT') hsame x σ hdeg).1 j))).Circle}
    (hψ : ∀ p, ψ (inl (closedCircleOf hD _ p)) = closedCircleOf hD' _ (M.curlPoint p))
    (hψ' : ψ (inr ()) = closedCircleOf hD' _ M.loopPoint) :
    ∃ m : ℕ, (c'.map c hD' hD (slotFamily i₀ E)).f r
        (c'.layerEquiv hT' r (moveSummand hsame x σ hdeg)) (c.layerEquiv hT r x) =
      ((-1) ^ m : ℤ) • UndottedCob.ofCobordism
        ((Cobordism.relabel ψ.symm (Cobordism.matching_eq_of_isEmpty _ _)).comp
          (Cobordism.capOff (stateSmoothing hD (c.state fun j => summandState (x.1 j))) Unit))
        ((UndottedCob.isUndotted_relabel _ _).comp (Cobordism.isUndotted_capOff _ Unit)) := by
  let y := moveSummand (hT' := hT') hsame x σ hdeg
  have hper := fun i => c.exists_hole_data c' hsame M hk he hsub hσ hdeg hπsame hπ x i
  choose g hmg hoff hinj hrange hθ using hper
  have hF : ∀ i,
      ∃ (F : Cobordism (ArcCode.stateFamily c'.pieces hT' (fun j => summandState (y.1 j)) i)
      (ArcCode.stateFamily c.pieces hT (fun j => summandState (x.1 j)) i)) (hF : F.IsUndotted),
      F.flip.components = (Cobordism.idComponents _).map (ComponentData.map (atomMap
          (S := ArcCode.stateFamily c.pieces hT (fun j => summandState (x.1 j)) i)
          (T := ArcCode.stateFamily c'.pieces hT' (fun j => summandState (y.1 j)) i)
          id (g i) id)) +
        ({X | X ∉ Set.range (g i)} : Finset (ArcCode.stateFamily c'.pieces hT'
          (fun j => summandState (y.1 j)) i).Circle).val.map (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
      HomologicalComplex.homEntry (slotFamily i₀ E i) (y.1 i) (x.1 i) =
        UndottedCob.ofCobordism F hF := by
    intro i
    rcases eq_or_ne i i₀ with rfl | h
    · obtain ⟨F, hF, hFc, hFe⟩ := hE _ _ _ (summandState_moveSummand_self hsame x _ _) (g i)
      refine ⟨F, hF, hFc.trans ?_, ?_⟩
      · refine congrArg (fun u => _ + Multiset.map _ (Finset.val u))
          (Finset.eq_univ_of_forall fun X => ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun hX => (hrange i X).1 hX rfl
      · rw [slotFamily_self]
        exact (congrFun (congrFun (HomologicalComplex.degreeMatrix_self E _) _) _).trans hFe
    · obtain ⟨θ, hg, -, he₂⟩ := hθ i h
      refine ⟨Cobordism.relabel θ.symm (hmg i).symm, UndottedCob.isUndotted_relabel _ _, ?_, ?_⟩
      · rw [show ({X | X ∉ Set.range (g i)} : Finset (ArcCode.stateFamily c'.pieces hT'
          (fun j => summandState (y.1 j)) i).Circle) = ∅ from
          Finset.filter_eq_empty_iff.2 fun X _ => not_not.2 ((hrange i X).2 h),
          Finset.empty_val, Multiset.map_zero, add_zero, Cobordism.flip_relabel,
          Cobordism.relabel_components, hg]
        rfl
      · rw [slotFamily_of_ne h]
        exact he₂
  choose F hF hFc hFe using hF
  obtain ⟨m, G, hG, hcomp, hmap⟩ := c'.exists_map_entry_fill c hD' hD (slotFamily i₀ E) y x F hF hFe
  refine ⟨m, hmap.trans (congrArg _ (Subtype.ext (congrArg (localClass _) ?_)))⟩
  have hflip := Cobordism.flip_cupOn_comp_relabel
    (stateSmoothing hD (c.state fun j => summandState (x.1 j))) ψ
    (Cobordism.matching_eq_of_isEmpty _ _)
  refine Eq.trans ?_ hflip
  refine Cobordism.ext ?_
  rw [Cobordism.flip_components, ← c.fillCobordism_components_eq_birth c' hD hD' hsame M hk he hsub
    hσ hdeg hz hfollow x (fun i => (F i).flip) g hmg hoff hinj hrange hFc hψ hψ',
    hcomp, ← ArcCode.flip_fillCobordism, Cobordism.flip_components, Multiset.map_map,
        Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, ComponentData.map_map]
  congr 1
  funext a
  rcases a with a | a | a <;> rfl

include hold hz in
omit [IsEmpty (stateSmoothing (hT i₀) (∅ : Finset (Fin (T i₀).numCrossings))).Circle] in
/-- The loop state of the diagram with the curl. -/
theorem state_loopState (hσ' : σ = if (M.s : ℕ) % 2 = 1 then {z} else ∅)
    (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    ((M.s : ℕ) % 2 = 0 → c'.state (moveState hsame B σ) = (c.state B).image M.old) ∧
      ((M.s : ℕ) % 2 = 1 →
        c'.state (moveState hsame B σ) = insert M.crossing ((c.state B).image M.old)) := by
  subst hσ'
  refine ⟨fun hs => (c.state_moveState hsame c' hold B _).trans ?_,
    fun hs => (c.state_moveState hsame c' hold B _).trans ?_⟩
  · rw [if_neg (by omega)]
    exact (congrArg (_ ∪ ·) (Finset.image_empty _)).trans (Finset.union_empty _)
  · rw [if_pos hs]
    exact (congrArg (_ ∪ ·) ((Finset.image_singleton _ _).trans (congrArg _ hz))).trans
      ((Finset.union_comm _ _).trans (Finset.insert_eq _ _).symm)

include hsame in
omit [IsEmpty (stateSmoothing (hT i₀) (∅ : Finset (Fin (T i₀).numCrossings))).Circle] in
/-- The maps of the hole reach the loop state only. -/
theorem map_kink_entry_eq_zero (E : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀))
    (hE0 : ∀ r (i : (T i₀).Layer r) (j : (T' i₀).Layer r), j.1 ≠ σ → E.f r i j = 0)
    {r : ℤ} (x : TensorLayer ℤ T hT r) (B : (VirtualTangleDiagram.ofLinkDiagram D').Layer r)
    (h : B ≠ c'.layerEquiv hT' r (moveSummand hsame x σ hdeg)) :
    (c.map c' hD hD' (slotFamily i₀ E)).f r (c.layerEquiv hT r x) B = 0 := by
  classical
  obtain ⟨y, rfl⟩ := (c'.layerEquiv (R := ℤ) hT' r).surjective B
  refine c.map_slot_entry_eq_zero hsame c' hD hD' E x y (or_iff_not_imp_left.2 fun hoff => ?_)
  simp only [not_exists, not_not] at hoff
  by_cases hfst : (x.1 i₀).1 = (y.1 i₀).1
  swap
  · exact HomologicalComplex.homEntry_of_ne _ hfst
  have hne : summandState (y.1 i₀) ≠ σ := fun e => h (congrArg _ (Subtype.ext (funext fun i =>
    summandState_injective (by
      rcases eq_or_ne i i₀ with rfl | hi
      · rw [e, summandState_moveSummand_self]
      · rw [hoff i hi, summandState_moveSummand_of_ne hsame x _ _ hi]))))
  revert hne
  generalize y.1 i₀ = w at hfst ⊢
  generalize x.1 i₀ = v at hfst ⊢
  obtain ⟨u, U⟩ := v
  obtain ⟨u', U'⟩ := w
  subst hfst
  intro hne
  rw [HomologicalComplex.homEntry, HomologicalComplex.degreeMatrix_self]
  exact hE0 _ U U' hne

include hsame in
omit [IsEmpty (stateSmoothing (hT i₀) (∅ : Finset (Fin (T i₀).numCrossings))).Circle] in
/-- Back from the loop state the maps of the hole reach the old state only. -/
theorem map_unkink_entry_eq_zero (E : (T' i₀).bracket ℤ (hT' i₀) ⟶ (T i₀).bracket ℤ (hT i₀))
    {r : ℤ} (x : TensorLayer ℤ T hT r) (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
    (h : B ≠ c.layerEquiv hT r x) :
    (c'.map c hD' hD (slotFamily i₀ E)).f r
      (c'.layerEquiv hT' r (moveSummand hsame x σ hdeg)) B = 0 := by
  classical
  obtain ⟨x', rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective B
  refine c'.map_slot_entry_eq_zero (fun i hi => (hsame i hi).symm) c hD' hD E _ x' (.inl ?_)
  by_contra hoff
  simp only [not_exists, not_not] at hoff
  refine h (congrArg _ (Subtype.ext (funext fun i => summandState_injective ?_)))
  rcases eq_or_ne i i₀ with rfl | hi
  · exact Subsingleton.elim _ _
  · rw [hoff i hi, summandState_moveSummand_of_ne hsame x _ _ hi, castState, castState,
      Finset.map_map]
    convert Finset.map_refl using 2
    ext a
    simp

omit hdeg in
include hk he hold hz hπsame hfollow in
/-- **A first move through cuts.** The formal map of a first move that respects two cuts is, up to
homotopy and one sign, their map of a homotopy equivalence at the hole of the move, whose degree
is one where the `1`-smoothing cuts off the loop and minus one otherwise. -/
theorem exists_homotopic_map_kink
    (hσ' : σ = if (M.s : ℕ) % 2 = 1 then {z} else ∅)
    (hπ' : ∀ q o, stateComponent (hT' i₀) σ q = Smoothing.endComponent o →
      stateComponent (hT i₀) ∅ (π i₀ q) = Smoothing.endComponent o)
    (hsign : ∀ x, (T i₀).isPositive x = (T' i₀).isPositive (e x))
    {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    (hφ : (ReidemeisterMove.one M).IsFormalMoveMap ℤ hD hD' φ) :
    ∃ E : HomotopyEquiv ((T i₀).bracket ℤ (hT i₀)) ((T' i₀).bracket ℤ (hT' i₀)),
      IsHomogeneousMap (if (M.s : ℕ) % 2 = 1 then 1 else -1) E.hom ∧
      IsHomogeneousMap (if (M.s : ℕ) % 2 = 1 then -1 else 1) E.inv ∧
      (Nonempty (Homotopy φ (c.map c' hD hD' (slotFamily i₀ E.hom))) ∨
        Nonempty (Homotopy φ (-c.map c' hD hD' (slotFamily i₀ E.hom)))) := by
  classical
  have hsub : σ ⊆ {z} := by rw [hσ']; split_ifs <;> simp
  have hσ : z ∈ σ ↔ (M.s : ℕ) % 2 = 1 := by rw [hσ']; split_ifs with h <;> simp [h]
  have hn := numNegative_of_isErasure he hsign
  rw [Finset.filter_singleton, isPositive_of_isKink hk] at hn
  have hdeg : (σ.card : ℤ) - (T' i₀).numNegative = -(T i₀).numNegative := by
    rcases Nat.mod_two_eq_zero_or_one (M.s : ℕ) with hs | hs <;> simp [hσ', hs] at hn ⊢ <;> omega
  let τ : ∀ r, (VirtualTangleDiagram.ofLinkDiagram D).Layer r →
      (VirtualTangleDiagram.ofLinkDiagram D').Layer r := fun r B =>
    c'.layerEquiv (R := ℤ) hT' r (moveSummand hsame ((c.layerEquiv hT r).symm B) σ hdeg)
  suffices key : ∃ E : HomotopyEquiv ((T i₀).bracket ℤ (hT i₀)) ((T' i₀).bracket ℤ (hT' i₀)),
      IsHomogeneousMap (if (M.s : ℕ) % 2 = 1 then 1 else -1) E.hom ∧
      IsHomogeneousMap (if (M.s : ℕ) % 2 = 1 then -1 else 1) E.inv ∧
      ∀ r B, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        φ.f r B (τ r B) ≫ (c'.map c hD' hD (slotFamily i₀ E.inv)).f r (τ r B) B = s • 𝟙 _ by
    obtain ⟨E, hE₁, hE₂, hdiag⟩ := key
    refine ⟨E, hE₁, hE₂, ?_⟩
    set u := c.map c' hD hD' (slotFamily i₀ E.hom)
    set v := c'.map c hD' hD (slotFamily i₀ E.inv)
    have hφ0 : ∀ r B B', B' ≠ τ r B → φ.f r B B' = 0 := fun r B B' h => by
      obtain ⟨x, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective B
      have hτ : τ r (c.layerEquiv hT r x) = c'.layerEquiv hT' r (moveSummand hsame x σ hdeg) := by
        simp [τ]
      have hne : layerState B' ≠ c'.state (moveState hsame (fun i => summandState (x.1 i)) σ) :=
        fun e => h (Subtype.ext (by rw [hτ]; exact e))
      obtain ⟨heven, hodd⟩ := c.state_loopState c' hsame M hold hz hσ'
        fun i => summandState (x.1 i)
      refine (hφ r _ B').trans ?_
      rcases Nat.mod_two_eq_zero_or_one (M.s : ℕ) with hs | hs
      · exact (if_pos hs).trans (if_neg fun e => hne (e.trans (heven hs).symm))
      · exact (if_neg (by omega)).trans (if_neg fun e => hne (e.trans (hodd hs).symm))
    have hone : φ ≫ v = 𝟙 _ ∨ φ ≫ v = -𝟙 _ := by
      refine eq_or_eq_neg_of_entries hD (φ ≫ v) (𝟙 _) (fun r => Equiv.refl _)
        (fun r B => Iso.refl _) (fun r B => ?_) (fun r B B' h => ?_) (fun r B => ?_)
        (fun r B B' h => ?_)
      · exact Mat_.id_apply_self _ _
      · exact Mat_.id_apply_of_ne _ _ _ (Ne.symm h)
      · obtain ⟨s, hs, he'⟩ := hdiag r B
        have := (entry_comp (φ.f r) (v.f r) B (τ r B) B (hφ0 r B)).trans he'
        rcases hs with rfl | rfl
        · exact .inl (this.trans (one_smul ℤ _))
        · exact .inr (this.trans (neg_one_smul ℤ _))
      · refine (entry_comp (φ.f r) (v.f r) B (τ r B) B' (hφ0 r B)).trans ?_
        obtain ⟨x, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective B
        have hτ : τ r (c.layerEquiv hT r x) =
            c'.layerEquiv hT' r (moveSummand hsame x σ hdeg) := by simp [τ]
        rw [hτ, show v.f r (c'.layerEquiv hT' r (moveSummand hsame x σ hdeg)) B' = 0 from
          c.map_unkink_entry_eq_zero c' hD hD' hsame hdeg E.inv x B' h]
        exact Limits.comp_zero
    obtain ⟨hvu⟩ : Nonempty (Homotopy (v ≫ u) (𝟙 _)) :=
      c.nonempty_homotopy_map_slot_inv c' hD hD' hsame E
    have hφu : Homotopy φ ((φ ≫ v) ≫ u) :=
      ((Homotopy.ofEq (Category.comp_id φ).symm).trans (hvu.symm.compLeft φ)).trans
        (Homotopy.ofEq (Category.assoc _ _ _).symm)
    rcases hone with h | h <;> rw [h] at hφu
    · exact .inl ⟨hφu.trans (Homotopy.ofEq (Category.id_comp u))⟩
    · exact .inr ⟨hφu.trans (Homotopy.ofEq (by rw [Preadditive.neg_comp, Category.id_comp]))⟩
  have hsgn : ∀ m : ℕ, ((-1) ^ m : ℤ) = 1 ∨ ((-1) ^ m : ℤ) = -1 := neg_one_pow_eq_or ℤ
  rcases Nat.mod_two_eq_zero_or_one (M.s : ℕ) with hs | hs
  · obtain ⟨E, hE₁, hE₂, hentry⟩ :=
      exists_kinkPiece_equiv_even (R := ℤ) (hT' i₀) (hT i₀) hk hs he hsign
    refine ⟨E, by simpa [hs] using hE₁, by simpa [hs] using hE₂, fun r B => ?_⟩
    obtain ⟨x, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective B
    have hτ : τ r (c.layerEquiv hT r x) = c'.layerEquiv hT' r (moveSummand hsame x σ hdeg) := by
      simp [τ]
    rw [hτ]
    obtain ⟨hB, hcut⟩ := c.loopState_mem c' hsame M hsub hσ hold hz fun j => summandState (x.1 j)
    obtain ⟨ψ, hψ, hψ'⟩ := M.exists_loopEquiv hD hD'
      (B' := layerState (c'.layerEquiv hT' r (moveSummand hsame x σ hdeg))) hB hcut
    obtain ⟨C, hC⟩ := M.exists_torus_sub_split hD hD' ℤ hψ hψ' hs hB
    obtain ⟨m, hm⟩ := c.exists_map_entry_cap c' hD hD' hsame M hk he hsub hσ hdeg hold hz hπsame
      hπ' hfollow E.inv (fun r i j h g => (hentry r i j).2 (h.trans (by simp [hσ', hs])) g) x hψ hψ'
    refine ⟨(-1) ^ m, hsgn m, ?_⟩
    have hfe : φ.f r (c.layerEquiv hT r x) (c'.layerEquiv hT' r (moveSummand hsame x σ hdeg)) =
        _ := (hφ r _ _).trans ((if_pos hs).trans ((if_pos
          ((c.state_loopState c' hsame M hold hz hσ' _).1 hs)).trans hC))
    rw [hfe, hm]
    refine (Preadditive.comp_zsmul _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans ?_))
    refine Eq.trans ?_ (UndottedCob.torus_sub_split_capOff _ (inl C))
    refine congrArg (_ ≫ ·) ?_
    refine (UndottedCob.ofCobordism_comp _ _ _ _).trans (Subtype.ext (congrArg (localClass _) ?_))
    refine (Cobordism.assoc _ _ _).symm.trans
      (Eq.trans (congrArg (fun u => Cobordism.comp u _) ?_) (Cobordism.id_comp _))
    refine (Cobordism.relabel_comp_relabel _ _ _ _).trans ?_
    refine Eq.trans ?_ (Cobordism.relabel_refl (n := 0) (hm := rfl) _)
    congr 1
    exact ψ.self_trans_symm
  · obtain ⟨E, hE₁, hE₂, hid, hentry⟩ :=
      exists_kinkPiece_equiv_odd (R := ℤ) (hT' i₀) (hT i₀) hk hs he hsign
    refine ⟨E, by simpa [hs] using hE₁, by simpa [hs] using hE₂, fun r B => ?_⟩
    obtain ⟨x, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective B
    have hτ : τ r (c.layerEquiv hT r x) = c'.layerEquiv hT' r (moveSummand hsame x σ hdeg) := by
      simp [τ]
    rw [hτ]
    obtain ⟨m, hm⟩ := c.exists_map_entry_birth c' hD hD' hsame M hk he hsub hσ hdeg hold hz hπsame
      hπ' hfollow E.hom (fun r i j h g => (hentry r i j).2 (h.trans (by simp [hσ', hs])) g) x
    have huv : c.map c' hD hD' (slotFamily i₀ E.hom) ≫ c'.map c hD' hD (slotFamily i₀ E.inv) =
        𝟙 _ := by
      rw [c.map_slot_comp c' c hD hD' hD hsame (fun i hi => (hsame i hi).symm), hid,
        slotFamily_id, map_id]
    have h1 := (entry_comp ((c.map c' hD hD' (slotFamily i₀ E.hom)).f r) _ _
      (c'.layerEquiv hT' r (moveSummand hsame x σ hdeg)) _ fun B' hB' =>
        c.map_kink_entry_eq_zero c' hD hD' hsame hdeg E.hom
          (fun r i j h => (hentry r i j).1 fun e => h (e.trans (by simp [hσ', hs]))) x B'
              hB').symm.trans
      ((congrFun (congrFun (congrArg (fun f => HomologicalComplex.Hom.f f r) huv)
        (c.layerEquiv hT r x)) (c.layerEquiv hT r x)).trans (Mat_.id_apply_self _ _))
    refine ⟨(-1) ^ m, hsgn m, ?_⟩
    have hfe : φ.f r (c.layerEquiv hT r x) (c'.layerEquiv hT' r (moveSummand hsame x σ hdeg)) =
        pointSurface ℤ hD hD' _ _ (fun p q => q = M.curlPoint p) :=
      (hφ r _ _).trans ((if_neg (by omega)).trans
        (if_pos ((c.state_loopState c' hsame M hold hz hσ' _).2 hs)))
    rw [hm] at h1
    replace h1 := (Preadditive.zsmul_comp _ _ _).symm.trans h1
    rw [hfe]
    rcases hsgn m with h | h <;> rw [h] at h1 ⊢
    · exact ((one_smul ℤ _).symm.trans h1).trans (one_smul ℤ _).symm
    · rw [neg_one_smul] at h1 ⊢
      exact neg_eq_iff_eq_neg.1 h1

end Canon.BarNatan.Cut

end
