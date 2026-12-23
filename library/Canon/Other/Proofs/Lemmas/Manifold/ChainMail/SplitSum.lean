import Canon.Other.Proofs.Lemmas.Knot.CircleFraming
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Empty
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.GluingExtension
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SelfPair
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SplitPair
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique

/-!
# Presentations of manifolds glued along spheres

Two presented manifolds glued along a sphere are presented by the split union of the links, and
gluing a presented manifold to itself along a sphere adds a split unknot framed zero, as it does
to the three-sphere. Hence three pieces, the third a sphere, joined through the middle one by
`k + 2` spheres present the split union of the links of the first two and of `k` such unknots.

## Main results

* `exists_presents_isGlued`: three pieces joined through the middle one;
* `exists_presents_isGlued_two`: a piece and a sphere;
* `exists_isGlued_self`: one piece glued to itself along spheres.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

open Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Discs in homeomorphic connected manifolds correspond under an oriented homeomorphism. -/
theorem AreOrientedHomeomorphic.exists_homeomorph_discs (H : HandleStraightens 0)
    {P R : ClosedOrientedManifold 3} [ConnectedSpace P.carrier]
    (h : AreOrientedHomeomorphic P.orientation R.orientation) {k : Type} [Finite k]
    (i : k → E3 → P.carrier) (j : k → E3 → R.carrier) (hi : ∀ s, IsOpenEmbedding (i s))
    (hj : ∀ s, IsOpenEmbedding (j s))
    (hor : ∀ s,
      IsTopologicallyOrientationPreserving (standardOrientation 3) P.orientation (i s) ∧
          IsTopologicallyOrientationPreserving (standardOrientation 3) R.orientation (j s) ∨
        IsTopologicallyOrientationPreserving (standardOrientation 3) (-P.orientation) (i s) ∧
          IsTopologicallyOrientationPreserving (standardOrientation 3) (-R.orientation) (j s))
    (hdi : Pairwise fun s t => Disjoint (i s '' closedBall 0 1) (i t '' closedBall 0 1))
    (hdj : Pairwise fun s t => Disjoint (j s '' closedBall 0 1) (j t '' closedBall 0 1)) :
    ∃ e : P.carrier ≃ₜ R.carrier,
      IsTopologicallyOrientationPreserving P.orientation R.orientation e ∧
      ∀ s v, ‖v‖ ≤ 1 → e (i s v) = j s v := by
  obtain ⟨f, hf⟩ := h
  have hfn : IsTopologicallyOrientationPreserving (-R.orientation) (-P.orientation) f.symm :=
    isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨f.symm.continuous, fun x => (hf.homeomorph_symm.at x).neg⟩
  obtain ⟨g, hg, hgd⟩ := exists_homeomorph_eqOn_discs H P.orientation i (fun s => f.symm ∘ j s) hi
    (fun s => f.symm.isOpenEmbedding.comp (hj s))
    (fun s => (hor s).imp (fun h => ⟨h.1, hf.homeomorph_symm.homeomorph_comp h.2⟩)
      fun h => ⟨h.1, hfn.homeomorph_comp h.2⟩)
    hdi fun s t hst => by
      show Disjoint ((f.symm ∘ j s) '' _) ((f.symm ∘ j t) '' _)
      rw [image_comp, image_comp, disjoint_image_iff f.symm.injective]
      exact hdj hst
  refine ⟨g.trans f, hf.homeomorph_trans hg, fun s v hv => ?_⟩
  show f (g (i s v)) = _
  rw [show g (i s v) = f.symm (j s v) from hgd s (mem_closedBall_zero_iff.2 hv),
    f.apply_symm_apply]

namespace SphereGluingData

variable {ι : Type} {L A B : SpatialFramedLink}

/-- Two presented pieces glued along any two discs are presented by the split union of the
links. -/
theorem exists_isGluedBy_of_isSplitUnion (H : HandleStraightens 0) {D : SphereGluingData ι Unit}
    (hne : D.piece () true ≠ D.piece () false) (h : A.IsSplitUnion B L)
    {P Q : ClosedOrientedManifold 3} (hA : A.IsSurgeryPresentation P.orientation)
    (hB : B.IsSurgeryPresentation Q.orientation)
    (hP : AreOrientedHomeomorphic P.orientation (D.part (D.piece () true)).orientation)
    (hQ : AreOrientedHomeomorphic Q.orientation (D.part (D.piece () false)).orientation) :
    ∃ N : ClosedOrientedManifold 3, L.IsSurgeryPresentation N.orientation ∧
      ∃ (q : ι → Option {a // a ∉ range (D.piece ())}) (f : ∀ a, (D.part a).carrier →
          ((q a).elim N fun a => D.part a.1).carrier),
        (∀ b, q (D.piece () b) = none) ∧ (∀ a ha, q a = some ⟨a, ha⟩) ∧
        D.IsGluedBy (fun c : Option {a // a ∉ range (D.piece ())} => c.elim N fun a => D.part a.1)
          q f := by
  obtain ⟨N, i, j, hi, hj, oi, oj, -, -, hN, hL⟩ := h.exists_isGlued_pair hA hB
  have := hA.connectedSpace
  have := hB.connectedSpace
  obtain ⟨e₁, he₁, hd₁⟩ := hP.exists_homeomorph_discs H (k := Unit) (fun _ => i)
    (fun _ => D.disc () true) (fun _ => hi) (fun _ => D.isOpenEmbedding () true)
    (fun _ => .inl ⟨oi, D.orientation_true ()⟩) Subsingleton.pairwise Subsingleton.pairwise
  obtain ⟨e₂, he₂, hd₂⟩ := hQ.exists_homeomorph_discs H (k := Unit) (fun _ => j)
    (fun _ => D.disc () false) (fun _ => hj) (fun _ => D.isOpenEmbedding () false)
    (fun _ => .inr ⟨oj, D.orientation_false ()⟩) Subsingleton.pairwise Subsingleton.pairwise
  refine ⟨N, hL, hN.extend (φ := D.piece ())
    (by rintro (_ | _) (_ | _) e <;> first | rfl | exact absurd e hne | exact absurd e.symm hne)
    (fun | true => e₁ | false => e₂) (fun | true => he₁ | false => he₂) ?_⟩
  rintro ⟨⟩ (_ | _) v hv
  · exact congrArg (Sigma.mk _) (hd₂ () v hv)
  · exact congrArg (Sigma.mk _) (hd₁ () v hv)

/-- A presented piece glued to itself along any two discs is presented by the link and one more
split unknot framed zero. -/
theorem exists_isGlued_self_one (H : HandleStraightens 0) (D : SphereGluingData Unit Unit)
    {M : ClosedOrientedManifold 3} (hM : L.IsSurgeryPresentation M.orientation)
    (hD : AreOrientedHomeomorphic M.orientation (D.part ()).orientation) :
    ∃ L', L.IsSplitUnion CircleFraming.flatUnknot L' ∧
      ∃ N, D.IsGlued N ∧ L'.IsSurgeryPresentation N.orientation := by
  obtain ⟨C, hC, hW⟩ := exists_isGlued_circleTimesSphere
  set S := C.part () with hS
  have hflat : CircleFraming.flatUnknot.IsSurgeryPresentation
      CircleSurgery.circleTimesSphereManifold.orientation := by
    refine ⟨_, SpatialFramedLink.isIsotopicUnoriented_refl _, ?_⟩
    rw [show CircleFraming.flatUnknot.framingNumber = fun _ => 0 from
      funext CircleFraming.framingNumber_flatUnknot]
    exact CircleSurgery.isIntegralSurgery_unlink_one_zero
  obtain ⟨L', hL'⟩ := L.exists_isSplitUnion CircleFraming.flatUnknot
  refine ⟨L', hL', ?_⟩
  let L₀ : SpatialFramedLink :=
    { toLink := Link.unlink 0, framing := fun i => i.elim0, isFraming := fun i => i.elim0 }
  -- a disc of the piece and one of the sphere off the two discs of the sphere
  have := hM.connectedSpace
  obtain ⟨i, hi, -, oi⟩ := exists_disc_subset M.orientation isOpen_univ
    (mem_univ (Classical.arbitrary M.carrier))
  obtain ⟨x, hx⟩ : (C.interior () : Set S.carrier).Nonempty := by
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3))).2 zero_le_one
    rw [mem_sphere_zero_iff_norm] at hv
    have : C.discIn () true v ∈ C.exterior := mem_exterior_iff.2 fun s b w hw e => by
      obtain ⟨-, -, rfl⟩ := eq_of_discIn_eq hv.le hw.le e
      exact hw.ne hv
    exact (closure_nonempty_iff.1 ⟨_, exterior_subset_closure this⟩).elim fun z hz => ⟨z.2, hz⟩
  obtain ⟨j, hj, hjU, oj⟩ := exists_disc_subset (-S.orientation) (C.interior ()).isOpen hx
  have hjd : ∀ b, Disjoint (j '' closedBall 0 1) (C.disc () b '' closedBall 0 1) := fun b =>
    disjoint_left.2 fun y ⟨v, _, hy⟩ ⟨w, hw, hyw⟩ =>
      notMem_interior_of_eq_discIn (D := C) (s := ()) (b := b) (mem_closedBall_zero_iff.1 hw)
        (congrArg (Sigma.mk ()) hyw.symm) (hy ▸ hjU (mem_range_self v))
  have hCd : ∀ b c, b ≠ c → Disjoint (C.disc () b '' closedBall 0 1)
      (C.disc () c '' closedBall 0 1) := fun b c hbc =>
    (disjoint_image_iff
      (sigma_mk_injective (β := fun a => (C.part a).carrier))).1
        (C.disjoint (i := ((), b)) (j := ((), c))
      (by simpa using hbc))
  -- the piece and the sphere, joined by one pair and the sphere joined to itself by the other
  let T : SphereGluingData Bool Bool :=
    { part := fun | true => M | false => S
      piece := fun | true, b => b | false, _ => false
      disc := fun | true, true => i | true, false => j | false, b => C.disc () b
      isOpenEmbedding := fun
        | true, true => hi | true, false => hj | false, b => C.isOpenEmbedding () b
      orientation_true := fun | true => oi | false => C.orientation_true ()
      orientation_false := fun | true => oj | false => C.orientation_false ()
      disjoint := fun u w huw => by
        rcases u with ⟨_ | _, b⟩ <;> rcases w with ⟨_ | _, c⟩
        · exact (disjoint_image_iff sigma_mk_injective).2
            (hCd b c fun e => huw (congrArg (Prod.mk false) e))
        · cases c
          · exact (disjoint_image_iff sigma_mk_injective).2 (hjd b).symm
          · exact disjoint_left.2 fun z ⟨y, _, hy⟩ ⟨y', _, hy'⟩ =>
              Bool.false_ne_true (congrArg Sigma.fst (hy.trans hy'.symm))
        · cases b
          · exact (disjoint_image_iff sigma_mk_injective).2 (hjd c)
          · exact disjoint_left.2 fun z ⟨y, _, hy⟩ ⟨y', _, hy'⟩ =>
              Bool.false_ne_true (congrArg Sigma.fst (hy'.trans hy.symm))
        · exact disjoint_left.2 fun z ⟨y, _, hy⟩ ⟨y', _, hy'⟩ =>
            huw (Prod.ext rfl (congrArg Sigma.fst (hy.trans hy'.symm))) }
  -- first the sphere to itself
  obtain ⟨q, f, hq, hq', hf⟩ := hW.extend
    (D := T.comap (fun _ : Unit => false) (Function.injective_of_subsingleton _))
    (φ := fun _ : Unit => false) (Function.injective_of_subsingleton _)
    (fun _ => Homeomorph.refl _) (fun _ => isTopologicallyOrientationPreserving_of_mdifferentiable
      mdifferentiable_id (isOrientationPreserving_id _)) (fun _ _ _ _ => rfl)
  have hl : Injective fun _ : Unit => true := Function.injective_of_subsingleton _
  have hdisj : ∀ (_ _ : Unit), false ≠ true := fun _ _ => Bool.false_ne_true
  have hcover : ∀ s : Bool, s ∈ range (fun _ : Unit => false) ∨ s ∈ range fun _ : Unit => true :=
    fun s => by cases s <;> simp
  have ht : true ∉ range fun _ : Unit => false := by simp
  obtain ⟨N, hN, q₁, f₁, hq₁, -, hf₁⟩ :=
    exists_isGluedBy_of_isSplitUnion H (D := hf.induced (l := fun _ : Unit => true) hl hdisj)
      (show q true ≠ q false by rw [hq' true ht, hq ()]; exact Option.some_ne_none _) hL' hM hflat
      (show AreOrientedHomeomorphic M.orientation ((q true).elim
          CircleSurgery.circleTimesSphereManifold fun a => T.part a.1).orientation by
        rw [hq' true ht]; exact AreOrientedHomeomorphic.refl _)
      (show AreOrientedHomeomorphic _ ((q false).elim
          CircleSurgery.circleTimesSphereManifold fun a => T.part a.1).orientation by
        rw [hq ()]; exact AreOrientedHomeomorphic.refl _)
  have hTN : T.IsGlued N := hf.isGlued_of_induced hl hdisj hcover <| hf₁.isGlued none fun
    | none => rfl
    | some ⟨none, hc⟩ => absurd ⟨false, hq ()⟩ hc
    | some ⟨some ⟨true, _⟩, hc⟩ => absurd ⟨true, hq' true ht⟩ hc
    | some ⟨some ⟨false, hc⟩, _⟩ => absurd ⟨(), rfl⟩ hc
  -- then the piece to the sphere, which does nothing to it
  obtain ⟨N₁, hN₁, q₂, f₂, -, -, hf₂⟩ :=
    exists_isGluedBy_of_isSplitUnion H
      (D := T.comap (fun _ : Unit => true) (Function.injective_of_subsingleton _))
      (Q := orientedSphereThree)
      (show true ≠ false from Bool.noConfusion)
      (SpatialFramedLink.isSplitUnion_of_numComponents_eq_zero (E := L₀) rfl L) hM
      (SpatialFramedLink.isSurgeryPresentation_of_numComponents_eq_zero (L := L₀) rfl :
        L₀.IsSurgeryPresentation orientedSphereThree.orientation)
      (AreOrientedHomeomorphic.refl _) hC.symm
  obtain ⟨g, hg⟩ := hf₂.isGlued none fun
    | none => rfl
    | some ⟨b, hb⟩ => absurd ⟨b, rfl⟩ hb
  have hl' : Injective fun _ : Unit => false := Function.injective_of_subsingleton _
  have hdisj' : ∀ (_ _ : Unit), true ≠ false := fun _ _ => Bool.noConfusion
  have hcover' : ∀ s : Bool, s ∈ range (fun _ : Unit => true) ∨ s ∈ range fun _ : Unit => false :=
    fun s => by cases s <;> simp
  have hE := hg.isGlued_induced (l := fun _ : Unit => false) hl' hdisj' hcover' hTN
  set E₂ := hg.induced (l := fun _ : Unit => false) hl' hdisj'
  have := hN₁.connectedSpace
  obtain ⟨e, he, hed⟩ := ((hN₁.areOrientedHomeomorphic hM).trans hD).exists_homeomorph_discs H
    (k := Bool) (fun b => E₂.disc () b) (fun b => D.disc () b)
    (fun b => E₂.isOpenEmbedding () b) (fun b => D.isOpenEmbedding () b)
    (fun
      | true => .inl ⟨E₂.orientation_true (), D.orientation_true ()⟩
      | false => .inr ⟨E₂.orientation_false (), D.orientation_false ()⟩)
    (fun b c hbc => (disjoint_image_iff
        (sigma_mk_injective (β := fun a => (E₂.part a).carrier) (i := ()))).1
      (E₂.disjoint (i := ((), b)) (j := ((), c)) (by simpa using hbc)))
    fun b c hbc => (disjoint_image_iff
        (sigma_mk_injective (β := fun a => (D.part a).carrier) (i := ()))).1
      (D.disjoint (i := ((), b)) (j := ((), c)) (by simpa using hbc))
  obtain ⟨q₃, f₃, -, -, hf₃⟩ := hE.extend (D := D) (φ := id) injective_id (fun _ => e) (fun _ => he)
    fun _ b v hv => congrArg (Sigma.mk ()) (hed b v hv)
  exact ⟨N, hf₃.isGlued none fun
    | none => rfl
    | some ⟨c, hc⟩ => absurd ⟨c, rfl⟩ hc, hN⟩

/-- A presented piece glued to itself along spheres is presented by the link and as many split
unknots framed zero. -/
theorem exists_isGlued_self (H : HandleStraightens 0) (n : ℕ) :
    ∀ {τ : Type} [Finite τ] (D : SphereGluingData Unit τ) {L : SpatialFramedLink}
      {M : ClosedOrientedManifold 3}, L.IsSurgeryPresentation M.orientation →
      AreOrientedHomeomorphic M.orientation (D.part ()).orientation → Nat.card τ = n →
      ∃ Q : ℕ → SpatialFramedLink, Q 0 = L ∧
        (∀ i < n, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
        ∃ N, D.IsGlued N ∧ (Q n).IsSurgeryPresentation N.orientation := by
  induction n with
  | zero =>
    intro τ _ D L M hM hD hτ
    obtain ⟨e, he⟩ := hD
    have hτ' : IsEmpty τ := Finite.card_eq_zero_iff.1 hτ
    have hext : ∀ x : D.Parts, x ∈ D.exterior := fun x =>
      mem_exterior_iff.2 fun s => isEmptyElim s
    have hinj : Injective (D.gluingMap (fun _ : Unit => M) (fun _ => ()) fun _ => e.symm) :=
      Injective.sigma_map (fun _ _ _ => rfl) fun _ => e.symm.injective
    refine ⟨fun _ => L, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), M,
      ⟨fun _ => e.symm, ?_, ?_, fun x _ y _ => ?_, fun a => ?_⟩, hM⟩
    · exact (continuous_sigma (f := D.gluingMap (fun _ : Unit => M) (fun _ => ()) fun _ => e.symm)
        fun _ => continuous_sigmaMk.comp e.symm.continuous).continuousOn
    · rintro ⟨_, w⟩ -
      exact ⟨⟨(), e w⟩, hext _, congrArg (Sigma.mk ()) (e.symm_apply_apply w)⟩
    · exact ⟨fun h => .inl (hinj h), fun h => h.elim (fun h => congrArg _ h)
        fun ⟨s, _⟩ => isEmptyElim s⟩
    · refine isTopologicallyOrientationPreserving_iff_forall_at.2
        ⟨e.symm.continuous.comp continuous_subtype_val, fun x => ?_⟩
      exact (isTopologicallyOrientationPreservingAt_restrict_iff (f := e.symm) x).2
        (he.homeomorph_symm.at _)
  | succ n ih =>
    intro τ _ D L M hM hD hτ
    obtain ⟨s₀⟩ : Nonempty τ := (Nat.card_pos_iff.1 (hτ ▸ n.succ_pos)).1
    obtain ⟨L₁, hL₁, N₁, ⟨f, hf⟩, hN₁⟩ := exists_isGlued_self_one H
      (D.comap (fun _ : Unit => s₀) (Function.injective_of_subsingleton _)) hM hD
    have hdisj : ∀ (_ : Unit) (t : {s // s ≠ s₀}), s₀ ≠ t := fun _ t => t.2.symm
    have hcard : Nat.card {s // s ≠ s₀} = n := by
      classical
      have := Finite.card_option (α := {s // s ≠ s₀})
      rw [Nat.card_congr (Equiv.optionSubtypeNe s₀)] at this
      omega
    obtain ⟨Q, hQ0, hQ, N, hN, hQn⟩ := ih
      (hf.induced (l := Subtype.val) Subtype.val_injective hdisj) hN₁
      (AreOrientedHomeomorphic.refl _) hcard
    refine ⟨fun i => Nat.casesOn i L Q, rfl, fun i hi => ?_, N,
      hf.isGlued_of_induced Subtype.val_injective hdisj (fun s => ?_) hN, hQn⟩
    · cases i with
      | zero => show L.IsSplitUnion _ (Q 0); rw [hQ0]; exact hL₁
      | succ i => exact hQ i (Nat.lt_of_succ_lt_succ hi)
    · exact (eq_or_ne s s₀).imp (fun h => ⟨(), h.symm⟩) fun h => ⟨⟨s, h⟩, rfl⟩

/-- Three pieces, the last a sphere, with one pair joining the first to the middle one and one
the last to the middle one: the manifold glued from all the pairs is presented by the split union
of the links of the first two and a split unknot framed zero for each further pair. -/
theorem exists_presents_isGlued (H : HandleStraightens 0) {σ : Type} [Finite σ]
    (D : SphereGluingData (Fin 3) σ) {s₀ s₂ : σ} (h₀ : D.piece s₀ true = 0)
    (h₀' : D.piece s₀ false = 1) (h₂ : D.piece s₂ true = 1) (h₂' : D.piece s₂ false = 2)
    (hA : A.IsSurgeryPresentation (D.part 0).orientation)
    (hB : B.IsSurgeryPresentation (D.part 1).orientation)
    (hS : AreOrientedHomeomorphic (D.part 2).orientation (ManifoldOrientation.sphere 3))
    {N : ClosedOrientedManifold 3} (hN : D.IsGlued N) :
    ∃ Q : ℕ → SpatialFramedLink, A.IsSplitUnion B (Q 0) ∧
      (∀ i < Nat.card σ - 2, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
      ∀ M : ClosedOrientedManifold 3, (Q (Nat.card σ - 2)).IsSurgeryPresentation M.orientation →
        AreOrientedHomeomorphic M.orientation N.orientation := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := A.exists_isSplitUnion B
  -- the first and the middle piece
  obtain ⟨N₁, hN₁, q, f, hq, hq', hf⟩ := exists_isGluedBy_of_isSplitUnion H
    (D := D.comap (fun _ : Unit => s₀) (Function.injective_of_subsingleton _))
    (show D.piece s₀ true ≠ D.piece s₀ false by rw [h₀, h₀']; decide) hQ₀ hA hB
    (show AreOrientedHomeomorphic _ (D.part (D.piece s₀ true)).orientation by
      rw [h₀]; exact AreOrientedHomeomorphic.refl _)
    (show AreOrientedHomeomorphic _ (D.part (D.piece s₀ false)).orientation by
      rw [h₀']; exact AreOrientedHomeomorphic.refl _)
  have h21 : (2 : Fin 3) ∉ range (D.piece s₀) := by
    rintro ⟨_ | _, hb⟩
    · exact absurd (h₀'.symm.trans hb) (by decide)
    · exact absurd (h₀.symm.trans hb) (by decide)
  have hs : s₂ ≠ s₀ := fun e => by rw [e, h₀] at h₂; exact absurd h₂ (by decide)
  have hl : Injective (Subtype.val : {s // s ≠ s₀} → σ) := Subtype.val_injective
  have hdisj : ∀ (_ : Unit) (t : {s // s ≠ s₀}), s₀ ≠ t := fun _ t => t.2.symm
  set E₁ := hf.induced (l := Subtype.val) hl hdisj
  let t₂ : {s // s ≠ s₀} := ⟨s₂, hs⟩
  have ht : E₁.piece t₂ true = none := by
    show q (D.piece s₂ true) = _
    rw [h₂, ← h₀']
    exact hq false
  have ht' : E₁.piece t₂ false = some ⟨2, h21⟩ := by
    show q (D.piece s₂ false) = _
    rw [h₂']
    exact hq' 2 h21
  -- the sphere
  let L₀ : SpatialFramedLink :=
    { toLink := Link.unlink 0, framing := fun i => i.elim0, isFraming := fun i => i.elim0 }
  obtain ⟨N₂, hN₂, q₂, f₂, -, -, hf₂⟩ := exists_isGluedBy_of_isSplitUnion H
    (D := E₁.comap (fun _ : Unit => t₂) (Function.injective_of_subsingleton _))
    (Q := orientedSphereThree)
    (show E₁.piece t₂ true ≠ E₁.piece t₂ false by
      rw [ht, ht']; exact (Option.some_ne_none _).symm)
    (SpatialFramedLink.isSplitUnion_of_numComponents_eq_zero (E := L₀) rfl Q₀) hN₁
    (SpatialFramedLink.isSurgeryPresentation_of_numComponents_eq_zero (L := L₀) rfl :
      L₀.IsSurgeryPresentation orientedSphereThree.orientation)
    (show AreOrientedHomeomorphic _ (E₁.part (E₁.piece t₂ true)).orientation by
      rw [ht]; exact AreOrientedHomeomorphic.refl _)
    (show AreOrientedHomeomorphic _ (E₁.part (E₁.piece t₂ false)).orientation by
      rw [ht']; exact hS.symm)
  obtain ⟨g, hg⟩ := hf₂.isGlued none fun
    | none => rfl
    | some ⟨none, hc⟩ => absurd ⟨true, ht⟩ hc
    | some ⟨some ⟨a, ha⟩, hc⟩ => by
        fin_cases a
        · exact absurd ⟨true, h₀⟩ ha
        · exact absurd ⟨false, h₀'⟩ ha
        · exact absurd ⟨false, ht'⟩ hc
  -- the further pairs
  have hl' : Injective (Subtype.val : {t // t ≠ t₂} → {s // s ≠ s₀}) := Subtype.val_injective
  have hdisj' : ∀ (_ : Unit) (t : {t // t ≠ t₂}), t₂ ≠ t := fun _ t => t.2.symm
  have hne : ∀ {α : Type} [Finite α] (a : α), Nat.card {x // x ≠ a} + 1 = Nat.card α :=
    fun {α} _ a => by rw [← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe a)]
  obtain ⟨Q, hQ0, hQ, N', hN', hQn⟩ :=
    exists_isGlued_self H (Nat.card σ - 2) (hg.induced (l := Subtype.val) hl' hdisj') hN₂
      (AreOrientedHomeomorphic.refl _) (by have := hne s₀; have := hne t₂; omega)
  refine ⟨Q, hQ0.symm ▸ hQ₀, hQ, fun M hM => ?_⟩
  have hcov : ∀ {α : Type} (a : α) (x : α), x ∈ range (fun _ : Unit => a) ∨
      x ∈ range (Subtype.val : {y // y ≠ a} → α) := fun a x =>
    (eq_or_ne x a).imp (fun h => ⟨(), h.symm⟩) fun h => ⟨⟨x, h⟩, rfl⟩
  exact (hM.areOrientedHomeomorphic hQn).trans
    ((hf.isGlued_of_induced hl hdisj (hcov s₀)
      (hg.isGlued_of_induced hl' hdisj' (hcov t₂) hN')).areOrientedHomeomorphic hN)

/-- Two pieces, the second a sphere, with one pair joining them: the manifold glued from all the
pairs is presented by the link of the first and a split unknot framed zero for each further
pair. -/
theorem exists_presents_isGlued_two (H : HandleStraightens 0) {σ : Type} [Finite σ]
    (D : SphereGluingData (Fin 2) σ) {s₂ : σ} (h₂ : D.piece s₂ true = 0)
    (h₂' : D.piece s₂ false = 1) {P : ClosedOrientedManifold 3}
    (hA : A.IsSurgeryPresentation P.orientation)
    (hP : AreOrientedHomeomorphic P.orientation (D.part 0).orientation)
    (hS : AreOrientedHomeomorphic (D.part 1).orientation (ManifoldOrientation.sphere 3))
    {N : ClosedOrientedManifold 3} (hN : D.IsGlued N) :
    ∃ Q : ℕ → SpatialFramedLink, Q 0 = A ∧
      (∀ i < Nat.card σ - 1, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
      ∀ M : ClosedOrientedManifold 3, (Q (Nat.card σ - 1)).IsSurgeryPresentation M.orientation →
        AreOrientedHomeomorphic M.orientation N.orientation := by
  classical
  let L₀ : SpatialFramedLink :=
    { toLink := Link.unlink 0, framing := fun i => i.elim0, isFraming := fun i => i.elim0 }
  obtain ⟨N₁, hN₁, q, f, -, -, hf⟩ := exists_isGluedBy_of_isSplitUnion H
    (D := D.comap (fun _ : Unit => s₂) (Function.injective_of_subsingleton _))
    (Q := orientedSphereThree)
    (show D.piece s₂ true ≠ D.piece s₂ false by rw [h₂, h₂']; decide)
    (SpatialFramedLink.isSplitUnion_of_numComponents_eq_zero (E := L₀) rfl A) hA
    (SpatialFramedLink.isSurgeryPresentation_of_numComponents_eq_zero (L := L₀) rfl :
      L₀.IsSurgeryPresentation orientedSphereThree.orientation)
    (show AreOrientedHomeomorphic _ (D.part (D.piece s₂ true)).orientation by rw [h₂]; exact hP)
    (show AreOrientedHomeomorphic _ (D.part (D.piece s₂ false)).orientation by
      rw [h₂']; exact hS.symm)
  obtain ⟨g, hg⟩ := hf.isGlued none fun
    | none => rfl
    | some ⟨a, ha⟩ => by
        fin_cases a
        · exact absurd ⟨true, h₂⟩ ha
        · exact absurd ⟨false, h₂'⟩ ha
  have hl : Injective (Subtype.val : {s // s ≠ s₂} → σ) := Subtype.val_injective
  have hdisj : ∀ (_ : Unit) (t : {s // s ≠ s₂}), s₂ ≠ t := fun _ t => t.2.symm
  have hcard : Nat.card {s // s ≠ s₂} + 1 = Nat.card σ := by
    rw [← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe s₂)]
  obtain ⟨Q, hQ0, hQ, N', hN', hQn⟩ :=
    exists_isGlued_self H (Nat.card σ - 1) (hg.induced (l := Subtype.val) hl hdisj) hN₁
      (AreOrientedHomeomorphic.refl _) (by omega)
  refine ⟨Q, hQ0, hQ, fun M hM => (hM.areOrientedHomeomorphic hQn).trans
    ((hg.isGlued_of_induced hl hdisj (fun s => ?_) hN').areOrientedHomeomorphic hN)⟩
  exact (eq_or_ne s s₂).imp (fun h => ⟨(), h.symm⟩) fun h => ⟨⟨s, h⟩, rfl⟩

end SphereGluingData

end Canon
