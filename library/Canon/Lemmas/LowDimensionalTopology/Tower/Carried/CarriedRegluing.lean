/-
Tight regluings of carried coordinates are carried.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.LeastCarried

/-!
# Tight regluings keep coordinates carried

In the lift of a regluing every segment gets a component of the lifted coordinates: a kept segment
its own, a copy that of the twin of a curve where its component of copies ends.  As that component
ends at one curve and its twin ends a kept layer, the value is one along chords, round points and
on both sides of a face when the regluing is tight, and translations commute with it.  So the
surface of a tight regluing refines the coordinates, and is carried with them.

## Main results

* `LowDimensionalTopology.Tower.Carried.exists_segmentClass`: the components of the segments.
* `LowDimensionalTopology.Tower.Carried.isRegluingStable_isCarriedState`: the class is stable.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken
  NormalSurfaces.Haken.Naming NormalSurfaces.Haken.Naming.Regluing

namespace LowDimensionalTopology.Tower.Carried

section Components

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2} {R : N.Regluing u}

/-- The regions of a component of a layer lie in one component. -/
theorem flagSetoid_of_componentSetoid {ℓ : Bool} {p q : CellFlag x × ℕ}
    (h : R.componentSetoid ℓ p q) :
    flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) p.1 q.1 := by
  induction h with
  | rel p q h =>
    rcases h with h | ⟨r, j, -, -, rfl, rfl⟩
    exacts [flagSetoid_of_patchSetoid h, Setoid.refl' _ _]
  | refl p => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

end Components

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  (hκ : ∀ f, κ f * κ (g.partner f) = 1) {N : Naming g hx} {u : τ → Fin 4 → ZMod 2}
  (R : N.Regluing u)

/-- Translations keep the components of a lifted layer. -/
theorem componentSetoid_translate {ℓ : Bool} {p q : CellFlag (liftCoordinates G x) × ℕ}
    (h : (R.lift hκ).componentSetoid ℓ p q) (k : G) :
    (R.lift hκ).componentSetoid ℓ (translateRegion k p) (translateRegion k q) := by
  induction h with
  | rel p q h =>
    refine Relation.EqvGen.rel _ _ ?_
    rcases h with h | ⟨r, j, hr, hn, rfl, rfl⟩
    · exact Or.inl (N.patchSetoid_translate hκ k h)
    · exact Or.inr ⟨translateRegion k r, j, (N.isTrace_translate hκ k r).2 hr, hn, rfl, rfl⟩
  | refl p => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- **The components of the segments** of a tight lifted regluing: one along chords, round the
points and on both sides of a face, and translated with them. -/
theorem exists_segmentClass (hT : (R.lift hκ).IsTight) :
    ∃ θ : Bool × CellFlag (liftCoordinates G x) × ℕ → CellFlag (liftCoordinates G x),
      let S := flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
        ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
      (∀ a b, (R.lift hκ).chordSetoid a b → S (θ a) (θ b)) ∧
      (∀ n, S (θ ((R.lift hκ).nodeSeg n))
        (θ ((R.lift hκ).nodeSeg ((R.lift hκ).sidePerm n)))) ∧
      (∀ n, S (θ ((R.lift hκ).nodeSeg n))
        (θ ((R.lift hκ).nodeSeg ((R.lift hκ).sheetPerm n)))) ∧
      ∀ k ℓ r, S (θ (ℓ, translateRegion k r)) (Haken.translate k (θ (ℓ, r))) := by
  classical
  set M := N.lift hκ
  set L := R.lift hκ
  set S := flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
  let E : CellFlag (liftCoordinates G x) × ℕ → CellFlag (liftCoordinates G x) × ℕ → Prop :=
    fun r q => M.IsTrace q.1 q.2 ∧ jumpsIn (L.mem true) q ∧
      L.componentSetoid true r (traceSide q (presentSide (L.mem true) q))
  let θ : Bool × CellFlag (liftCoordinates G x) × ℕ → CellFlag (liftCoordinates G x) := fun a =>
    if h : a.1 = true ∧ ∃ q, E a.2 q then (M.twin h.2.choose).1 else a.2.1
  have hend : ∀ {r q}, E r q → S (θ (true, r)) (M.twin q).1 := fun {r q} hq => by
    have h : (true, r).1 = true ∧ ∃ q, E (true, r).2 q := ⟨rfl, q, hq⟩
    simp only [θ, dif_pos h]
    obtain ⟨hp, hj, hc⟩ := h.2.choose_spec
    exact flagSetoid_of_traceSetoid (M.twin_traceSetoid (hT.copy_boundary _ _ hp hq.1 hj hq.2.1
      (Setoid.trans' _ (Setoid.symm' _ hc) hq.2.2)))
  have hnone : ∀ {r}, (¬ ∃ q, E r q) → θ (true, r) = r.1 := fun {r} h =>
    dif_neg fun e => h e.2
  have hfalse : ∀ r, θ (false, r) = r.1 := fun r => dif_neg fun e => Bool.false_ne_true e.1
  have hcomp : ∀ ℓ {r s}, L.componentSetoid ℓ r s → S (θ (ℓ, r)) (θ (ℓ, s)) := fun ℓ {r s} h => by
    cases ℓ
    · rw [hfalse, hfalse]
      exact flagSetoid_of_componentSetoid h
    by_cases hr : ∃ q, E r q
    · obtain ⟨q, hq⟩ := hr
      exact Setoid.trans' _ (hend hq) (Setoid.symm' _
        (hend ⟨hq.1, hq.2.1, Setoid.trans' _ (Setoid.symm' _ h) hq.2.2⟩))
    · have hs : ¬ ∃ q, E s q := fun ⟨q, hq⟩ =>
        hr ⟨q, hq.1, hq.2.1, Setoid.trans' _ h hq.2.2⟩
      rw [hnone hr, hnone hs]
      exact flagSetoid_of_componentSetoid h
  -- where a layer ends its segment has the component of the twin, for a copy, or of the end
  have hside : ∀ ℓ p, M.IsTrace p.1 p.2 → jumpsIn (L.mem ℓ) p →
      S (θ (ℓ, traceSide p (presentSide (L.mem ℓ) p))) (if ℓ then (M.twin p).1 else p.1) :=
    fun ℓ p hp hj => by
      cases ℓ
      · rw [hfalse, if_neg Bool.false_ne_true]
        exact Setoid.refl' _ _
      · rw [if_pos rfl]
        exact hend ⟨hp, hj, Setoid.refl' _ _⟩
  refine ⟨θ, fun a b h => ?_, fun n => hcomp n.1.1 (Relation.EqvGen.rel _ _ (Or.inl ?_)),
    fun n => hcomp n.1.1 (Relation.EqvGen.rel _ _ (Or.inl ?_)), fun k ℓ r => ?_⟩
  · induction h with
    | rel a b h =>
      rcases h with ⟨rfl, hc, ha, hb⟩ | ⟨hh, rfl, -⟩ | ⟨p, hc, hj, hj', ha, hb⟩
      · obtain ⟨ℓ, φ, v⟩ := a
        refine hcomp ℓ (Relation.EqvGen.rel _ _ (Or.inr ⟨(φ, v), decide (v % 2 = 1),
          isTrace_of_crossesSide (a := 1) (b := 2) hc, fun e => e (ha.trans hb.symm), ?_, ?_⟩))
        exacts [(traceSide_lower φ v).symm, (traceSide_upper φ v).symm]
      · obtain ⟨ℓ, φ, v⟩ := a
        dsimp only at hh
        subst hh
        exact hcomp ℓ (Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel
          (φ, flagHeight M.arc φ) _ (Or.inl ⟨(surrounds_self φ M.piece M.arc).2, rfl⟩))))
      · obtain ⟨ℓ, a⟩ := a
        obtain ⟨ℓ', b⟩ := b
        dsimp only at hj hj' ha hb
        subst ha hb
        have hp : M.IsTrace p.1 p.2 := isTrace_of_crossesSide (a := 1) (b := 2) hc
        refine Setoid.trans' _ (hside ℓ p hp hj)
          (Setoid.trans' _ ?_ (Setoid.symm' _ (hside ℓ' _ (M.isTrace_twin hp) hj')))
        cases ℓ <;> cases ℓ' <;> simp only [if_true, Bool.false_eq_true, if_false]
        · exact (flagSetoid_of_componentSetoid (hT.kept_twins p hp hj hj') :)
        · rw [M.twin_twin hp]
        · exact Setoid.refl' _ _
        · exact absurd (L.layer_unique (M.isTrace_twin hp) (hT.copy_twin p hp hj) hj')
            Bool.false_ne_true
    | refl a => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  · show M.patchSetoid (n.1.2, flagHeight M.point n.1.2)
      (n.1.2.sideFlip, flagHeight M.point n.1.2.sideFlip)
    rw [(M.flagHeight_piece_sideFlip n.1.2).2]
    exact Relation.EqvGen.rel _ _
      (Or.inr (Or.inl ⟨(surrounds_self n.1.2 M.piece M.point).2, rfl⟩))
  · show M.patchSetoid (n.1.2, flagHeight M.point n.1.2)
      ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) n.1.2, flagHeight M.point
        ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) n.1.2))
    rw [(M.flagHeight_arc_sheetFlip n.1.2).2]
    exact Relation.EqvGen.rel _ _
      (Or.inr (Or.inr ⟨(surrounds_self n.1.2 M.arc M.point).2, rfl⟩))
  · cases ℓ
    · rw [hfalse, hfalse]
      exact Setoid.refl' _ _
    have hmove : ∀ (k : G) {r q}, E r q → E (translateRegion k r) (translateRegion k q) :=
      fun k {r q} hq => ⟨(N.isTrace_translate hκ k q).2 hq.1, hq.2.1,
        componentSetoid_translate hκ R hq.2.2 k⟩
    by_cases hr : ∃ q, E r q
    · obtain ⟨q, hq⟩ := hr
      refine Setoid.trans' _ (hend (hmove k hq)) ?_
      rw [N.twin_translate hκ]
      exact flagSetoid_translate hκ (hx := hx) k (Setoid.symm' S (hend hq))
    · have hkr : ¬ ∃ q, E (translateRegion k r) q := fun ⟨q, hq⟩ => hr ⟨translateRegion k⁻¹ q, by
        simpa only [translateRegion_inv_translateRegion] using hmove k⁻¹ hq⟩
      rw [hnone hr, hnone hkr]
      exact Setoid.refl' _ _

/-- **The class of carried states holds the tight regluings of carried coordinates.** -/
theorem isRegluingStable_isCarriedState {n : ℕ} {g : TetrahedralGluing (Fin n)}
    {κ : Fin n × Fin 4 → G} {x : Fin n × Fin 10 → ℕ}
    {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
    (hκ : IsEdgePlaced g κ) {𝒦 : Set (Subgroup G)} {Λ : Subgroup G} (hΛ : Λ ∈ 𝒦)
    (hC : IsCarried (endPerm x) (sidePerm x) (g.sheetPerm hx)
      (fun φ => κ (φ.tetrahedron, φ.face)) Λ) :
    IsRegluingStable hκ (IsCarriedState κ 𝒦) hx := by
  intro N v _ R e he hT _ M Q E hplace hside hsheet hend _
  refine ⟨Λ, hΛ, ?_⟩
  have hm := hκ.mul_partner
  set L := R.lift hm
  obtain ⟨θ, hchord, hθside, hθsheet, hθ⟩ := exists_segmentClass hm R hT
  obtain ⟨e', he', hover, -⟩ := he.exists_lift hm
  set S := flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hm).sheetPerm (lift_matching hm hx))
  let ψ : R.Node → CellFlag (liftCoordinates G x) := fun m =>
    θ (L.nodeSeg (R.liftNode hm m 1))
  -- the component of a lifted point is that of a flag of the coordinates
  have hval : ∀ m t, S (θ (L.nodeSeg (R.liftNode hm m t)))
      (liftFlag (flagBelow (ψ m)) (t * (ψ m).tetrahedron.2)) := fun m t => by
    have e : translateRegion t (L.nodeSeg (R.liftNode hm m 1)).2 =
        (L.nodeSeg (R.liftNode hm m t)).2 := by
      refine Prod.ext ?_ ?_
      · show Haken.translate t (liftFlag m.1.2 1) = liftFlag m.1.2 t
        exact eq_of_flagBelow rfl (mul_one t)
      · show flagHeight (N.lift hm).point (liftFlag m.1.2 1) =
          flagHeight (N.lift hm).point (liftFlag m.1.2 t)
        exact (N.flagHeight_translate hm t 2 (liftFlag m.1.2 1)).symm.trans
          (congrArg (flagHeight (N.lift hm).point) (eq_of_flagBelow rfl (mul_one t)))
    have h := hθ t m.1.1 (L.nodeSeg (R.liftNode hm m 1)).2
    rw [e] at h
    exact h
  have hlift : ∀ m m' t t', S (θ (L.nodeSeg (R.liftNode hm m t)))
      (θ (L.nodeSeg (R.liftNode hm m' t'))) →
      liftSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) (fun φ => κ (φ.tetrahedron, φ.face))
        (flagBelow (ψ m), t * (ψ m).tetrahedron.2)
        (flagBelow (ψ m'), t' * (ψ m').tetrahedron.2) := fun m m' t t' h =>
    (liftSetoid_iff hm hx _ _ _ _).2
      (Setoid.trans' _ (Setoid.symm' _ (hval m t)) (Setoid.trans' _ h (hval m' t')))
  have hends : ∀ m t, e' (R.liftNode hm m t) = R.liftNode hm (e m) t := fun m t => by
    rw [R.eq_liftNode hm (e' (R.liftNode hm m t)), hover,
      (IsPairing.face_eq L he' (R.liftNode hm m t)).1]
    rfl
  have : Finite R.Node := R.finite_node
  have : Finite Q.Crossing := Finite.of_equiv _ E
  refine hC.of_map (fun c => flagBelow (ψ (E.symm c))) (fun c => (ψ (E.symm c)).tetrahedron.2)
    (fun c t => ?_) (fun c t => ?_) fun c t => ?_
  all_goals obtain ⟨m, rfl⟩ := E.surjective c
  · simp only [hend, symm_apply_apply]
    refine hlift m (e m) t t ?_
    rw [← hends]
    exact hchord _ _ (he'.chord _)
  · simp only [hside, symm_apply_apply]
    refine hlift m (R.sidePerm m) t t ?_
    have := hθside (R.liftNode hm m t)
    rwa [show L.sidePerm (R.liftNode hm m t) = R.liftNode hm (R.sidePerm m) t from
      Subtype.ext (Prod.ext rfl (sidePerm_liftFlag m.1.2 t))] at this
  · simp only [hsheet, symm_apply_apply, (hplace m).1, (hplace m).2]
    refine hlift m (R.sheetPerm m) t _ ?_
    have := hθsheet (R.liftNode hm m t)
    rwa [show L.sheetPerm (R.liftNode hm m t) =
        R.liftNode hm (R.sheetPerm m) (t * κ (m.1.2.tetrahedron, m.1.2.face)) from
      Subtype.ext (Prod.ext rfl (sheetPerm_liftFlag hm hx m.1.2 t))] at this

end LowDimensionalTopology.Tower.Carried
