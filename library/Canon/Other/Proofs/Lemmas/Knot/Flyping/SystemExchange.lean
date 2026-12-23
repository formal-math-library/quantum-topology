import Canon.Other.Proofs.Lemmas.Knot.Flyping.ChainExchange
import Canon.Other.Proofs.Lemmas.Knot.Flyping.SystemCode

/-!
# Exchange of systems

When the code parts of two systems lie in one noncrossing system, in the same order along the
edges, the two systems have one row count by rigidity, so their codes are flype-related.

## Main definitions and results

* `Canon.Flyping.ArcSystem.MarkedCopy`: the marked arcs of one system as arcs of another.
* `Canon.Flyping.ArcSystem.flypeEquiv_of_copies`
-/

open Function Finset

namespace Canon.Flyping

open scoped Classical

variable {C : Type} {F : Frame C}

namespace ArcSystem

/-- The marked arcs of a system as arcs of another, in the same order along the edges, the
bands being bands there. -/
structure MarkedCopy (S : ArcSystem F) (u : S.FaceItem → Bool) (W : ArcSystem F) where
  /-- The item that a marked item becomes. -/
  toFun : {p // u p = true} → W.FaceItem
  injective : Injective toFun
  band : ∀ c, S.band c = true → W.band c = true
  map_faceMate : ∀ (p : {p // u p = true}) (h : u (S.faceMate p.1) = true),
    toFun ⟨S.faceMate p.1, h⟩ = W.faceMate (toFun p)
  map_eventFlip : ∀ (v : S.Event) (h : u (.inr v) = true) (h' : u (.inr (S.eventFlip v)) = true),
    ∃ v', toFun ⟨.inr v, h⟩ = .inr v' ∧ toFun ⟨.inr (S.eventFlip v), h'⟩ = .inr (W.eventFlip v')
  map_endpoint : ∀ (p : S.Endpoint) (h : u (.inl p) = true), ∃ q, toFun ⟨.inl p, h⟩ = .inl q
  blackCorner_map : ∀ p, W.blackCorner (toFun p) = S.blackCorner p.1
  map_lt : ∀ (p q : S.Endpoint) (hp : u (.inl p) = true) (hq : u (.inl q) = true)
    (p' q' : W.Endpoint), toFun ⟨.inl p, hp⟩ = .inl p' → toFun ⟨.inl q, hq⟩ = .inl q' →
      p.1 = q.1 → ((p.2 : ℕ) < q.2 ↔ (p'.2 : ℕ) < q'.2)

namespace MarkedCopy

variable {S W : ArcSystem F} {u : S.FaceItem → Bool} (f : S.MarkedCopy u W)

/-- The marks of the copy. -/
noncomputable def marks : W.FaceItem → Bool :=
  fun q => decide (∃ p, f.toFun p = q)

theorem marks_map (p : {p // u p = true}) : f.marks (f.toFun p) = true :=
  decide_eq_true ⟨p, rfl⟩

theorem exists_map_of_marks {q : W.FaceItem} (h : f.marks q = true) : ∃ p, f.toFun p = q := by
  simpa [marks] using h

variable (hu : S.IsArcLabel u)
include hu

theorem exists_map_eventFlip {p : {p // u p = true}} {v : W.Event} (hp : f.toFun p = .inr v) :
    ∃ p' : {p // u p = true}, f.toFun p' = .inr (W.eventFlip v) ∧ S.arcOf p'.1 = S.arcOf p.1 := by
  obtain ⟨e | w, h⟩ := p
  · obtain ⟨q, hq⟩ := f.map_endpoint e h
    rw [hq] at hp
    cases hp
  · obtain ⟨v', hv, hv'⟩ := f.map_eventFlip w h ((hu.2 w).trans h)
    obtain rfl : v' = v := Sum.inr_injective (hv.symm.trans hp)
    exact ⟨_, hv', S.arcOf_eventFlip w⟩

theorem exists_map_faceMate (p : {p // u p = true}) :
    ∃ p' : {p // u p = true}, f.toFun p' = W.faceMate (f.toFun p) ∧
      S.arcOf p'.1 = S.arcOf p.1 :=
  ⟨_, f.map_faceMate p ((hu.1 p.1).trans p.2), S.arcOf_faceMate p.1⟩

theorem isArcLabel_marks : W.IsArcLabel f.marks := by
  have h₁ : ∀ q, f.marks q = true → f.marks (W.faceMate q) = true := fun q hq => by
    obtain ⟨p, rfl⟩ := f.exists_map_of_marks hq
    obtain ⟨p', hp', -⟩ := f.exists_map_faceMate hu p
    exact decide_eq_true ⟨p', hp'⟩
  have h₂ : ∀ v, f.marks (.inr v) = true → f.marks (.inr (W.eventFlip v)) = true := fun v hv => by
    obtain ⟨p, hp⟩ := f.exists_map_of_marks hv
    obtain ⟨p', hp', -⟩ := f.exists_map_eventFlip hu hp
    exact decide_eq_true ⟨p', hp'⟩
  exact ⟨fun q => Bool.eq_iff_iff.2 ⟨fun h => W.faceMate_mate q ▸ h₁ _ h, h₁ q⟩,
    fun v => Bool.eq_iff_iff.2 ⟨fun h => W.eventFlip_eventFlip v ▸ h₂ _ h, h₂ v⟩⟩

theorem arcOf_map_iff (p q : {p // u p = true}) :
    W.arcOf (f.toFun p) = W.arcOf (f.toFun q) ↔ S.arcOf p.1 = S.arcOf q.1 := by
  constructor
  · intro h
    let g : W.FaceItem → Option S.Arc := fun x =>
      if hx : ∃ p, f.toFun p = x then some (S.arcOf hx.choose.1) else none
    have hg : ∀ p, g (f.toFun p) = some (S.arcOf p.1) := fun p => by
      have hx : ∃ p', f.toFun p' = f.toFun p := ⟨p, rfl⟩
      simp only [g, hx, dite_true]
      rw [f.injective hx.choose_spec]
    have := W.eq_of_arcOf_eq g (fun x => ?_) (fun v => ?_) h
    · rwa [hg, hg, Option.some.injEq] at this
    · by_cases hx : ∃ p, f.toFun p = x
      · obtain ⟨p, rfl⟩ := hx
        obtain ⟨p', hp', hpa⟩ := f.exists_map_faceMate hu p
        rw [← hp', hg, hg, hpa]
      · have hx' : ¬∃ p, f.toFun p = W.faceMate x := fun ⟨p, hp⟩ => hx <| by
          obtain ⟨p', hp', -⟩ := f.exists_map_faceMate hu p
          exact ⟨p', by rw [hp', hp, W.faceMate_mate]⟩
        simp only [g, hx, hx', dite_false]
    · by_cases hx : ∃ p, f.toFun p = .inr v
      · obtain ⟨p, hp⟩ := hx
        obtain ⟨p', hp', hpa⟩ := f.exists_map_eventFlip hu hp
        rw [← hp', ← hp, hg, hg, hpa]
      · have hx' : ¬∃ p, f.toFun p = .inr (W.eventFlip v) := fun ⟨p, hp⟩ => hx <| by
          obtain ⟨p', hp', -⟩ := f.exists_map_eventFlip hu hp
          exact ⟨p', by rw [hp', W.eventFlip_eventFlip]⟩
        simp only [g, hx, hx', dite_false]
  · intro h
    let g : S.FaceItem → Option W.Arc := fun x =>
      if hx : u x = true then some (W.arcOf (f.toFun ⟨x, hx⟩)) else none
    have hg : ∀ p : {p // u p = true}, g p.1 = some (W.arcOf (f.toFun p)) := fun p => by
      simp [g, p.2]
    have := S.eq_of_arcOf_eq g (fun x => ?_) (fun v => ?_) h
    · rwa [hg, hg, Option.some.injEq] at this
    · by_cases hx : u x = true
      · have hx' : u (S.faceMate x) = true := (hu.1 x).trans hx
        simp only [g, hx, hx', dite_true, f.map_faceMate ⟨x, hx⟩, arcOf_faceMate]
      · simp only [g, hx, hu.1, Bool.false_eq_true, dite_false]
    · by_cases hx : u (.inr v) = true
      · have hx' : u (.inr (S.eventFlip v)) = true := (hu.2 v).trans hx
        obtain ⟨v', hv, hv'⟩ := f.map_eventFlip v hx hx'
        simp only [g, hx, hx', dite_true, hv, hv', arcOf_eventFlip]
      · simp only [g, hx, hu.2, Bool.false_eq_true, dite_false]

theorem row_map (p : {p // u p = true}) : W.row (W.arcOf (f.toFun p)) = S.row (S.arcOf p.1) := by
  funext r
  refine congrArg (Nat.cast : ℕ → ZMod 2) (Nat.card_congr (Equiv.symm ?_))
  refine Equiv.ofBijective (fun x => ⟨f.toFun ⟨x.1, (hu.eq S x.2.1).trans p.2⟩,
    (f.arcOf_map_iff hu ⟨x.1, (hu.eq S x.2.1).trans p.2⟩ p).2 x.2.1,
    (f.blackCorner_map ⟨x.1, _⟩).symm ▸ x.2.2⟩) ⟨fun x y h => ?_, fun y => ?_⟩
  · exact Subtype.ext (congrArg (fun z : {p // u p = true} => z.1)
      (f.injective (congrArg Subtype.val h)))
  · obtain ⟨q, hq, hr⟩ := y
    obtain ⟨q, rfl⟩ := f.exists_map_of_marks
      (((f.isArcLabel_marks hu).eq W hq).trans (f.marks_map p))
    exact ⟨⟨q.1, (f.arcOf_map_iff hu q p).1 hq, f.blackCorner_map q ▸ hr⟩, rfl⟩

omit hu in
theorem faceParity_marks [Fintype C] (γ : C → Bool) (r : F.BlackFace) :
    W.faceParity f.marks γ r = S.faceParity u γ r := by
  simp only [faceParity]
  congr 1
  simp only [sum_boole, filter_filter]
  refine congrArg (Nat.cast : ℕ → ZMod 2) (Eq.symm ?_)
  refine card_bij (fun x hx => f.toFun ⟨x, (mem_filter.1 hx).2.2⟩) (fun x hx => ?_)
    (fun x _ y _ h => congrArg Subtype.val (f.injective h)) fun y hy => ?_
  · simp only [mem_filter, mem_univ, true_and, f.marks_map, f.blackCorner_map, and_true] at hx ⊢
    exact hx.1
  · simp only [mem_filter, mem_univ, true_and] at hy
    obtain ⟨x, rfl⟩ := f.exists_map_of_marks hy.2
    exact ⟨x.1, by simpa [f.blackCorner_map, x.2] using hy.1, rfl⟩

variable [Fintype C]

/-- The marked part of the chain goes over with its rows. -/
theorem exists_chainEquiv (ub : C → Bool) (hub : ∀ c, ub c = true → S.band c = true) :
    ∃ Ψ : S.Marked u ub ≃ W.Marked f.marks ub,
      (∀ x, Ψ ((S.chain.restrict _ (isLabel_halfLabel hu ub)).turn x) =
        (W.chain.restrict _ (isLabel_halfLabel (f.isArcLabel_marks hu) ub)).turn (Ψ x)) ∧
      (∀ x, Ψ ((S.chain.restrict _ (isLabel_halfLabel hu ub)).link x) =
        (W.chain.restrict _ (isLabel_halfLabel (f.isArcLabel_marks hu) ub)).link (Ψ x)) ∧
      (∀ x, Ψ ((S.chain.restrict _ (isLabel_halfLabel hu ub)).across x) =
        (W.chain.restrict _ (isLabel_halfLabel (f.isArcLabel_marks hu) ub)).across (Ψ x)) ∧
      ∀ x, W.halfRow (Ψ x).1.1 = S.halfRow x.1.1 := by
  let m : S.MarkedEnd u → W.MarkedEnd f.marks := fun p =>
    ⟨(f.map_endpoint p.1 p.2).choose,
      (f.map_endpoint p.1 p.2).choose_spec ▸ f.marks_map ⟨.inl p.1, p.2⟩⟩
  have hm : ∀ p : S.MarkedEnd u, f.toFun ⟨.inl p.1, p.2⟩ = .inl (m p).1 := fun p =>
    (f.map_endpoint p.1 p.2).choose_spec
  have hmb : Bijective m := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have h' := f.injective ((hm p).trans (h ▸ (hm q).symm))
      exact Subtype.ext (Sum.inl_injective (congrArg (fun z : {p // u p = true} => z.1) h'))
    · obtain ⟨⟨p | v, hp⟩, hpq⟩ := f.exists_map_of_marks q.2
      · exact ⟨⟨p, hp⟩, Subtype.ext (Sum.inl_injective ((hm ⟨p, hp⟩).symm.trans hpq))⟩
      · obtain ⟨v', hv, -⟩ := f.map_eventFlip v hp ((hu.2 v).trans hp)
        exact absurd (hv.symm.trans hpq) Sum.inr_ne_inl
  have hedge : ∀ p, (m p).1.1 = p.1.1 := fun p => by
    have := f.blackCorner_map ⟨.inl p.1, p.2⟩
    rw [hm] at this
    exact this
  have hb : ∀ c, (S.band c && ub c) = (W.band c && ub c) := fun c => by
    cases h : ub c
    · simp
    · simp [hub c h, f.band c (hub c h)]
  obtain ⟨Ψ, h₁, h₂, h₃, h₄⟩ := exists_marksEquiv hu (f.isArcLabel_marks hu) hb f.toFun
    f.map_faceMate f.map_eventFlip (Equiv.ofBijective m hmb) hm hedge
    fun p q h => f.map_lt p.1 q.1 p.2 q.2 _ _ (hm p) (hm q) h
  exact ⟨Ψ, h₁, h₂, h₃, h₄ (fun p => S.row (S.arcOf p)) (fun p => W.row (W.arcOf p)) F.crossingRow
    fun p => by
      show W.row (W.arcOf (.inl (m p).1)) = _
      rw [← hm, f.row_map hu]⟩

end MarkedCopy

variable [Fintype C] {S S' W : ArcSystem F}

/-- **Exchange of systems.** Two systems with copies of their code parts in one noncrossing
system have flype-related codes, if that of the first is planar, connected and reduced. -/
theorem flypeEquiv_of_copies (hF : F.IsSpherical) (hFr : F.IsReduced) (hW : W.IsNonCrossing)
    (f : S.MarkedCopy S.systemArc W) (f' : S'.MarkedCopy S'.systemArc W)
    {P P' : Type} [Fintype P] [Fintype P'] (V : S.PiecePotential P) (V' : S'.PiecePotential P')
    {A A' : Type} [Fintype A] [Fintype A'] {G : Frame A} {G' : Frame A'} (hG : S.IsCodeFrame G)
    (hG' : S'.IsCodeFrame G') (hp : G.code.IsPlanar) (hc : G.code.IsConnected)
    (hr : G.code.IsReduced) : G.code.FlypeEquiv G'.code := by
  obtain ⟨η, hη⟩ := W.exists_isOrientation hF hW (f.isArcLabel_marks S.isArcLabel_systemArc)
    (ub := S.band) f.band fun r => (f.faceParity_marks _ r).trans (faceParity_systemArc V hFr r)
  obtain ⟨η', hη'⟩ := W.exists_isOrientation hF hW (f'.isArcLabel_marks S'.isArcLabel_systemArc)
    (ub := S'.band) f'.band fun r => (f'.faceParity_marks _ r).trans (faceParity_systemArc V' hFr r)
  obtain ⟨Ψ, t₁, l₁, a₁, r₁⟩ :=
    f.exists_chainEquiv S.isArcLabel_systemArc S.band fun _ h => h
  obtain ⟨Ψ', t₂, l₂, a₂, r₂⟩ :=
    f'.exists_chainEquiv S'.isArcLabel_systemArc S'.band fun _ h => h
  obtain ⟨e, he⟩ := hG
  obtain ⟨e', he'⟩ := hG'
  have hcard : ∀ {T : ArcSystem F} {Q : Type} [Fintype Q] (_ : T.PiecePotential Q)
      {w : W.FaceItem → Bool} {ub : C → Bool} (Φ : T.Marked T.systemArc T.band ≃ W.Marked w ub),
      (∀ x, W.halfRow (Φ x).1.1 = T.halfRow x.1.1) → ∀ k,
      Nat.card {x : {h // W.IsSystemHalf h = true} //
        halfLabel w ub x.1 = true ∧ W.halfRow x.1 = k} = 4 * Nat.card {c // F.crossingRow c = k} :=
    fun {T Q _} V {w ub} Φ hΦ k => by
      rw [← card_halfRow_eq V hFr k]
      exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
        (Φ.subtypeEquiv fun x => by rw [hΦ]).symm)
  refine ArcChain.flypeEquiv_of_marks _ _ hη hη'
    (cls := fun x => W.halfRow x.1) (isLabel_halfLabel ?_ _)
    (fun x y h => W.exists_isJump_of_halfRow_eq hF hW x y h)
    (fun k => (hcard V Ψ r₁ k).trans (hcard V' Ψ' r₂ k).symm)
    (he.map Ψ t₁ l₁ a₁) (he'.map Ψ' t₂ l₂ a₂) hp hc hr
  exact ⟨fun p => by simp only [arcOf_faceMate], fun v => by simp only [arcOf_eventFlip]⟩

end ArcSystem

end Canon.Flyping
