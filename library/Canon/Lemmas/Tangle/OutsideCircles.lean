import Canon.Lemmas.Tangle.ResolveSemantics

/-!
# The curves of a resolution of a tangle code closed up by an outside diagram

Let `D` be a tangle code with end points `P`, let `Z` be a further set of darts with a system of
arcs `ε`, and let `Γ` be a pairing of `P ⊕ Z`: an outside diagram, whose arcs are `ε` and which
is attached to `D` and closed up by `Γ`.  The closed curves of a resolution `s` of `D`, together
with the closed curves that the pairing of the end points by the curves of `s` and the arcs `ε`
form with `Γ`, are as many as the closed components of `D` without crossings together with the
closed curves made of the arcs of `D`, the arcs `ε`, the arcs of the resolution at the crossings
and `Γ`.  For `Z` empty this is `TangleB.RawPD.numCircles_add_numCircles`.

## Main results

* `TemperleyLiebB.Joinable.map`, `TemperleyLiebB.pairPoints_map`,
  `TemperleyLiebB.foldl_joinStep_map`: a run of joins carried along an injection of the points,
  with any pairing of the points outside its range.
* `TangleB.RawPD.numCircles_add_numCircles_outside`: the closed curves of a resolution closed up by
  an outside diagram.
-/

namespace TemperleyLiebB

variable {W W' : Type*}

/-- The points of the image of a list of pairs under a map are the images of its points. -/
theorem pairPoints_map (e : W → W') (L : List (W × W)) :
    pairPoints (L.map (Prod.map e e)) = e '' pairPoints L := by
  ext w
  constructor
  · rintro ⟨y', hy', hw⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
    rcases hw with rfl | rfl
    · exact ⟨y.1, ⟨y, hy, Or.inl rfl⟩, rfl⟩
    · exact ⟨y.2, ⟨y, hy, Or.inr rfl⟩, rfl⟩
  · rintro ⟨x, ⟨y, hy, hx⟩, rfl⟩
    exact ⟨Prod.map e e y, List.mem_map_of_mem hy, hx.imp (congrArg e) (congrArg e)⟩

/-- A list of pairs that may be joined in turn may still be joined after an injection of the
points. -/
theorem Joinable.map {e : W → W'} (he : Function.Injective e) :
    ∀ {L : List (W × W)} {A : Set W}, Joinable A L → Joinable (e '' A) (L.map (Prod.map e e))
  | [], _, _ => trivial
  | y :: L, A, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨fun ⟨x, hx, hxy⟩ => h1 (he hxy ▸ hx), fun ⟨x, hx, hxy⟩ => h2 (he hxy ▸ hx),
      he.ne h3, ?_⟩
    have h5 := Joinable.map he h4
    rwa [Set.image_insert_eq, Set.image_insert_eq] at h5

variable [DecidableEq W] [DecidableEq W']

/-- **A run of joins carried along an injection.**  Let `e` be an injection of the points into a
larger set, and let `σ'` be a map of the larger set that extends `σ` along `e` and maps the
points outside the range of `e` to such points.  Joining the images of the pairs of a list in
turn, starting from `σ'`, gives the map that extends along `e` the result of joining the pairs,
starting from `σ`, and is `σ'` outside the range of `e`; the two runs count the same loops. -/
theorem foldl_joinStep_map {e : W → W'} (he : Function.Injective e) (L : List (W × W)) :
    ∀ (σ : W → W) (σ' : W' → W') (n : ℕ), (∀ w, σ' (e w) = e (σ w)) →
      (∀ w', w' ∉ Set.range e → σ' w' ∉ Set.range e) →
      (∀ w, ((L.map (Prod.map e e)).foldl joinStep (σ', n)).1 (e w) =
          e ((L.foldl joinStep (σ, n)).1 w)) ∧
        (∀ w', w' ∉ Set.range e → ((L.map (Prod.map e e)).foldl joinStep (σ', n)).1 w' = σ' w') ∧
        ((L.map (Prod.map e e)).foldl joinStep (σ', n)).2 = (L.foldl joinStep (σ, n)).2 := by
  induction L with
  | nil => exact fun σ σ' n h _ => ⟨h, fun _ _ => rfl, rfl⟩
  | cons y L ih =>
    intro σ σ' n h hout
    have hin : ∀ w, splice σ' (e y.1) (e y.2) (e w) = e (splice σ y.1 y.2 w) := by
      intro w
      unfold splice
      simp only [h, he.eq_iff]
      split_ifs <;> rfl
    have hsp : ∀ w', w' ∉ Set.range e → splice σ' (e y.1) (e y.2) w' = σ' w' := fun w' hw' =>
      splice_of_ne (fun hh => hw' ⟨_, hh.symm⟩) (fun hh => hw' ⟨_, hh.symm⟩)
        (fun hh => hout w' hw' ⟨_, hh.symm⟩) (fun hh => hout w' hw' ⟨_, hh.symm⟩)
    have hn : (if σ' (e y.1) = e y.2 then n + 1 else n) = if σ y.1 = y.2 then n + 1 else n := by
      simp only [h, he.eq_iff]
    obtain ⟨k1, k2, k3⟩ := ih (splice σ y.1 y.2) (splice σ' (e y.1) (e y.2))
      (if σ y.1 = y.2 then n + 1 else n) hin
      (fun w' hw' => by rw [hsp w' hw']; exact hout w' hw')
    have e1 : ((y :: L).map (Prod.map e e)).foldl joinStep (σ', n) =
        (L.map (Prod.map e e)).foldl joinStep
          (splice σ' (e y.1) (e y.2), if σ y.1 = y.2 then n + 1 else n) := by
      rw [← hn]
      rfl
    have e2 : (y :: L).foldl joinStep (σ, n) =
        L.foldl joinStep (splice σ y.1 y.2, if σ y.1 = y.2 then n + 1 else n) := rfl
    rw [e1, e2]
    exact ⟨k1, fun w' hw' => (k2 w' hw').trans (hsp w' hw'), k3⟩

end TemperleyLiebB

namespace TangleB

namespace RawPD

open Equiv

variable {a b : ℕ} (D : RawPD a b)

/-- The arcs of a tangle code together with the arcs `ε` of a second system of darts `Z`, on
the darts at the crossings, the end points and the darts of `Z`. -/
def outsideEdge {Z : Type*} (ε : Z → Z) :
    (D.Crossing × ZMod 4) ⊕ ((Fin a ⊕ Fin b) ⊕ Z) → (D.Crossing × ZMod 4) ⊕ ((Fin a ⊕ Fin b) ⊕ Z) :=
  fun w => Equiv.sumAssoc _ _ _ (Sum.map D.edge ε ((Equiv.sumAssoc _ _ _).symm w))

/-- The arcs `outsideEdge` at a dart of the tangle code are the arcs of the code. -/
theorem outsideEdge_sumAssoc_inl {Z : Type*} (ε : Z → Z) (d : D.Dart) :
    D.outsideEdge ε (Equiv.sumAssoc _ _ _ (Sum.inl d)) =
      Equiv.sumAssoc _ _ _ (Sum.inl (D.edge d)) := by
  unfold outsideEdge
  rw [Equiv.symm_apply_apply]
  rfl

/-- The arcs `outsideEdge` form a pairing when the arcs `ε` do. -/
theorem outsideEdge_outsideEdge {Z : Type*} {ε : Z → Z} (hε : ∀ z, ε (ε z) = z)
    (w : (D.Crossing × ZMod 4) ⊕ ((Fin a ⊕ Fin b) ⊕ Z)) :
    D.outsideEdge ε (D.outsideEdge ε w) = w := by
  obtain ⟨v, rfl⟩ := (Equiv.sumAssoc _ _ _).surjective w
  unfold outsideEdge
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases v with d | z
  · exact congrArg (fun d => Equiv.sumAssoc _ _ _ (Sum.inl d)) (D.edge_edge d)
  · exact congrArg (fun z => Equiv.sumAssoc _ _ _ (Sum.inr z)) (hε z)

/-- The two ends of an arc of `outsideEdge` are different darts when this holds for `ε`. -/
theorem outsideEdge_ne {Z : Type*} {ε : Z → Z} (hεf : ∀ z, ε z ≠ z)
    (w : (D.Crossing × ZMod 4) ⊕ ((Fin a ⊕ Fin b) ⊕ Z)) : D.outsideEdge ε w ≠ w := by
  obtain ⟨v, rfl⟩ := (Equiv.sumAssoc _ _ _).surjective w
  unfold outsideEdge
  rw [Equiv.symm_apply_apply]
  intro h
  have h' := (Equiv.sumAssoc _ _ _).injective h
  rcases v with d | z
  · exact D.edge_ne d (Sum.inl_injective h')
  · exact hεf z (Sum.inr_injective h')

/-- **The closed curves of a resolution closed up by an outside diagram.** -/
theorem numCircles_add_numCircles_outside (s : D.State) {Z : Type*} [Finite Z]
    {ε : Z → Z} (hε : ∀ z, ε (ε z) = z) (hεf : ∀ z, ε z ≠ z)
    {Γ : (Fin a ⊕ Fin b) ⊕ Z → (Fin a ⊕ Fin b) ⊕ Z} (hΓ : ∀ w, Γ (Γ w) = w)
    (hΓf : ∀ w, Γ w ≠ w) :
    D.numCircles s + StateCircles.numCircles (Sum.map (D.partner s) ε) Γ =
      D.loops + StateCircles.numCircles (D.outsideEdge ε) (Sum.map (D.smooth s) Γ) := by
  classical
  have : Fintype Z := Fintype.ofFinite Z
  -- the darts of the code among all the darts
  set ι : D.Dart → (D.Crossing × ZMod 4) ⊕ ((Fin a ⊕ Fin b) ⊕ Z) :=
    fun d => Equiv.sumAssoc _ _ _ (Sum.inl d)
  have hιinj : Function.Injective ι := fun d d' h =>
    Sum.inl_injective ((Equiv.sumAssoc _ _ _).injective h)
  have hrange : ∀ w, w ∉ Set.range ι ↔ ∃ z, w = Sum.inr (Sum.inr z) := by
    intro w
    constructor
    · intro hw
      rcases w with x | p | z
      · exact (hw ⟨Sum.inl x, rfl⟩).elim
      · exact (hw ⟨Sum.inr p, rfl⟩).elim
      · exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩ ⟨d, hd⟩
      rcases d with x | p <;> cases hd
  -- the permutations
  set εP : Perm Z := Function.Involutive.toPerm ε hε
  set ΓP : Perm ((Fin a ⊕ Fin b) ⊕ Z) := Function.Involutive.toPerm Γ hΓ
  set σ : Perm ((D.Crossing × ZMod 4) ⊕ ((Fin a ⊕ Fin b) ⊕ Z)) :=
    Function.Involutive.toPerm (D.outsideEdge ε) (D.outsideEdge_outsideEdge hε)
  have hpair : TemperleyLiebB.IsPairing (⇑σ)
      (∅ : Set ((D.Crossing × ZMod 4) ⊕ ((Fin a ⊕ Fin b) ⊕ Z))) :=
    ⟨D.outsideEdge_outsideEdge hε, fun w =>
      ⟨fun h => (D.outsideEdge_ne hεf w h).elim, fun h => h.elim⟩⟩
  -- the joins of the resolution among all the darts
  have hjoin : TemperleyLiebB.Joinable
      (∅ : Set ((D.Crossing × ZMod 4) ⊕ ((Fin a ⊕ Fin b) ⊕ Z)))
      ((D.joins s).map (Prod.map ι ι)) := by
    have h := TemperleyLiebB.Joinable.map hιinj (D.joinable_joins s)
    rwa [Set.image_empty] at h
  have hpts : TemperleyLiebB.pairPoints ((D.joins s).map (Prod.map ι ι)) =
      Set.range
        (Sum.inl : D.Crossing × ZMod 4 → (D.Crossing × ZMod 4) ⊕ ((Fin a ⊕ Fin b) ⊕ Z)) := by
    rw [TemperleyLiebB.pairPoints_map, D.pairPoints_joins, ← Set.range_comp]
    rfl
  obtain ⟨f1, f2, f3⟩ := TemperleyLiebB.foldl_joinStep_map hιinj (D.joins s) D.edge
    (⇑σ) D.loops (fun d => D.outsideEdge_sumAssoc_inl ε d)
    (fun w hw => by
      obtain ⟨z, rfl⟩ := (hrange w).1 hw
      exact (hrange _).2 ⟨ε z, rfl⟩)
  have key := TemperleyLiebB.card_cycles_foldl_joinStep_of_agree ((D.joins s).map (Prod.map ι ι)) σ
    (Perm.sumCongr (D.smoothPerm s) ΓP) D.loops ∅ hpair hjoin
    (fun y' hy' => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
      obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨rfl, congrArg Sum.inl (D.smooth_involutive s _)⟩
      · exact ⟨rfl, congrArg Sum.inl (D.smooth_involutive s _)⟩)
    (Perm.sumCongr 1 ΓP)
    (fun w hw => by
      rw [hpts] at hw
      obtain ⟨x, rfl⟩ := hw
      rfl)
    (fun w hw => by
      rw [hpts] at hw
      rcases w with x | q
      · exact (hw ⟨x, rfl⟩).elim
      · rfl)
    (Perm.sumCongr 1 (Perm.sumCongr (D.partnerPerm s) εP))
    (fun w => by
      rcases w with x | p | z
      · exact ((f1 (Sum.inl x)).trans (congrArg ι (D.resolve_inl s x))).symm
      · exact ((f1 (Sum.inr p)).trans (congrArg ι (D.resolve_inr s p))).symm
      · exact (f2 _ ((hrange _).2 ⟨z, rfl⟩)).symm)
  -- the counts
  have e1 : Perm.sumCongr (1 : Perm (D.Crossing × ZMod 4)) ΓP *
      Perm.sumCongr 1 (Perm.sumCongr (D.partnerPerm s) εP) =
      Perm.sumCongr 1 (ΓP * Perm.sumCongr (D.partnerPerm s) εP) := by
    ext w
    rcases w with x | p <;> rfl
  have hc : Fintype.card (D.Crossing × ZMod 4) = 4 * D.numCrossings := by
    simp [Crossing, Fintype.card_prod, ZMod.card, Nat.mul_comm]
  have h1 := Diagram.numCycles_mul_eq (α := Perm.sumCongr (D.partnerPerm s) εP) (τ := ΓP)
    (fun w => by
      rcases w with p | z
      · exact congrArg Sum.inl (D.partner_partner s p)
      · exact congrArg Sum.inr (hε z))
    (fun w hw => by
      rcases w with p | z
      · exact D.partner_ne s p (Sum.inl_injective hw)
      · exact hεf z (Sum.inr_injective hw))
    hΓ hΓf
  have h2 := Diagram.numCycles_mul_eq (α := σ) (τ := Perm.sumCongr (D.smoothPerm s) ΓP)
    (D.outsideEdge_outsideEdge hε) (D.outsideEdge_ne hεf)
    (fun w => by
      rcases w with x | q
      · exact congrArg Sum.inl (D.smooth_involutive s x)
      · exact congrArg Sum.inr (hΓ q))
    (fun w hw => by
      rcases w with x | q
      · exact D.smooth_ne_self s x (Sum.inl_injective hw)
      · exact hΓf q (Sum.inr_injective hw))
  have e3 : StateCircles.numCircles (⇑(Perm.sumCongr (D.partnerPerm s) εP)) (⇑ΓP) =
      StateCircles.numCircles (Sum.map (D.partner s) ε) Γ := rfl
  have e4 : StateCircles.numCircles (⇑σ) (⇑(Perm.sumCongr (D.smoothPerm s) ΓP)) =
      StateCircles.numCircles (D.outsideEdge ε) (Sum.map (D.smooth s) Γ) := rfl
  rw [e1, ← Diagram.numCycles_eq_natCard, ← Diagram.numCycles_eq_natCard,
    Diagram.numCycles_sumCongr, Diagram.numCycles_one, hc, h1, h2, e3, e4, f3, List.length_map,
    D.length_joins] at key
  have e5 : ((D.joins s).foldl TemperleyLiebB.joinStep (D.edge, D.loops)).2 = D.numCircles s := rfl
  rw [e5] at key
  omega

end RawPD

end TangleB
