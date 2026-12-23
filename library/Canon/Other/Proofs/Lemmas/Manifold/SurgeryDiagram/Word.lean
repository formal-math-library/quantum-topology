import Canon.Other.Proofs.Lemmas.Braid.Labelled.Conjugation
import Canon.Other.Proofs.Lemmas.Braid.Closure.SplitCurl
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Labels
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AlgebraicallySplit
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgeryCode
import Canon.Other.Proofs.Lemmas.QuantumInvariant.WordMeridian

/-!
# A braid word to read a surgery diagram from

The surgery diagram of a closed braid needs on every component a letter at which it is over, and
its value is read more easily where every strand has a crossing under others. A blow-up gives a
presentation on at least two strands, and cancelling pairs at one end of a word with both signs at
every place give each strand such letters.

## Main result

* `Canon.SurgeryDiagram.exists_surgeryWord`: the word, coloured by the components of its closed
  link, with its numbered diagram.
-/

noncomputable section

open Canon.BraidGroup

namespace Canon.SurgeryDiagram

variable {n m : ℕ}

/-- At every listed place two cancelling pairs, one of each sign. -/
def quadruples (l : List (Fin n)) : List (Fin n × Bool) :=
  l.flatMap fun i => [(i, true), (i, false), (i, false), (i, true)]

theorem ofWord_quadruples_append : ∀ (l : List (Fin n)) (w : List (Fin n × Bool)),
    ofWord (n := n + 1) (quadruples l ++ w) = ofWord (n := n + 1) w
  | [], _ => rfl
  | i :: l, w => by
    show ofWord (n := n + 1)
      ((i, true) :: (i, false) :: (i, false) :: (i, true) :: (quadruples l ++ w)) = _
    rw [ofWord_cons, ofWord_cons, ofWord_cons, ofWord_cons, ofWord_quadruples_append l w]
    simp

theorem topColours_quadruples {κ : Type*} (c : Fin (n + 1) → κ) :
    ∀ l : List (Fin n), BraidWord.topColours (n := n) c (quadruples l) = c
  | [] => rfl
  | i :: l => by
    show BraidWord.topColours (n := n) c
      ((i, true) :: (i, false) :: (i, false) :: (i, true) :: quadruples l) = _
    simp only [BraidWord.topColours_cons, BraidWord.coloursAbove, Function.comp_assoc]
    simpa [Function.comp_def] using topColours_quadruples c l

/-- The colours of the strands that are over and under at a letter inside a word. -/
theorem exists_colourAt_letter (c : Fin (n + 1) → Fin m) (a b : List (Fin n × Bool))
    (x : Fin n × Bool) (v : BraidWord (n + 1)) (hv : v = a ++ x :: b) :
    ∃ t, BraidSurgery.colourAt v c (t, BraidSurgery.overPos v t) =
        BraidWord.topColours (n := n) c a (bif x.2 then x.1.castSucc else x.1.succ) ∧
      BraidSurgery.colourAt v c (t, BraidSurgery.underPos v t) =
        BraidWord.topColours (n := n) c a (bif x.2 then x.1.succ else x.1.castSucc) := by
  subst hv
  exact ⟨⟨a.length, by simp⟩, by simp [BraidSurgery.colourAt, BraidSurgery.overPos],
    by simp [BraidSurgery.colourAt, BraidSurgery.underPos]⟩

/-- Behind both pairs at every place each strand is over somewhere and under somewhere. -/
theorem exists_colourAt_quadruples (hn : 0 < n) (c : Fin (n + 1) → Fin m) {l : List (Fin n)}
    (hl : ∀ i, i ∈ l) (w : List (Fin n × Bool)) (v : BraidWord (n + 1))
    (hv : v = quadruples l ++ w) (p : Fin (n + 1)) :
    (∃ t, BraidSurgery.colourAt v c (t, BraidSurgery.overPos v t) = c p) ∧
      ∃ t, BraidSurgery.colourAt v c (t, BraidSurgery.underPos v t) = c p := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, p = i.castSucc ∨ p = i.succ := by
    rcases Fin.eq_castSucc_or_eq_last p with ⟨i, rfl⟩ | rfl
    · exact ⟨i, .inl rfl⟩
    · exact ⟨⟨n - 1, by omega⟩, .inr (Fin.ext (by simp; omega))⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.1 (hl i)
  have h₁ := topColours_quadruples c l₁
  have h₂ : BraidWord.topColours (n := n) c (quadruples l₁ ++ [(i, true), (i, false)]) = c := by
    rw [BraidWord.topColours_append', h₁]
    show c ∘ Equiv.swap i.castSucc i.succ ∘ Equiv.swap i.castSucc i.succ = c
    simp [Function.comp_def]
  obtain ⟨t, ht, ht'⟩ := exists_colourAt_letter c (quadruples l₁)
    ([(i, false), (i, false), (i, true)] ++ quadruples l₂ ++ w) (i, true) v
    (by simp [hv, quadruples])
  obtain ⟨s, hs, hs'⟩ := exists_colourAt_letter c (quadruples l₁ ++ [(i, true), (i, false)])
    ([(i, true)] ++ quadruples l₂ ++ w) (i, false) v (by simp [hv, quadruples])
  rw [h₁] at ht ht'
  rw [h₂] at hs hs'
  rcases hi with rfl | rfl
  exacts [⟨⟨t, ht⟩, s, hs'⟩, ⟨⟨s, hs⟩, t, ht'⟩]

theorem topColours_injective {κ : Type*} : ∀ (v : BraidWord (n + 1)) {c : Fin (n + 1) → κ},
    Function.Injective c → Function.Injective (BraidWord.topColours c v)
  | [], _, hc => hc
  | _ :: v, _, hc => topColours_injective v (hc.comp (Equiv.injective _))

/-- The place after `k` steps from the bottom is that of the same strand. -/
theorem iterate_flow (v : BraidWord (n + 1)) (q : Fin (n + 1)) (h0 : 0 < v.length) :
    ∀ k, k < v.length → (((BraidSurgery.flow v)^[k] (⟨0, h0⟩, q)).1 : ℕ) = k ∧
      BraidWord.topColours id (v.take k) ((BraidSurgery.flow v)^[k] (⟨0, h0⟩, q)).2 = q
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hk => by
    obtain ⟨h₁, h₂⟩ := iterate_flow v q h0 k (by omega)
    rw [Function.iterate_succ_apply']
    generalize (BraidSurgery.flow v)^[k] (⟨0, h0⟩, q) = y at h₁ h₂ ⊢
    obtain ⟨t, x⟩ := y
    dsimp only at h₁ h₂
    subst h₁
    refine ⟨?_, ?_⟩
    · have := t.neZero
      simp [BraidSurgery.flow, Fin.val_add, Nat.mod_eq_of_lt hk]
    · rw [List.take_succ_eq_append_getElem t.2, BraidWord.topColours_append']
      show BraidWord.coloursAbove _ (v.get t).1 (BraidSurgery.exchange v t x) = q
      simpa [BraidWord.coloursAbove, BraidSurgery.exchange] using h₂

/-- A connected closed oriented manifold is presented by the closed link of a word on at least two
strands, framed by the blackboard. Read from the other side and coloured by the components of
that link it closes up to a numbered diagram, every component is over at some letter
and every strand is under at some letter on its way up. -/
theorem exists_surgeryWord (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ (n : ℕ) (w v : BraidWord (n + 1)) (hg : w.closedLink.IsGeneric)
      (c : Fin (n + 1) → Fin (w.closedLink.blackboard hg.immersed).numComponents)
      (hc : BraidWord.topColours c v = c) (N : ClosedOrientedManifold 3),
      0 < n ∧ v = w.map (Prod.map Fin.rev _root_.id) ∧ c = w.componentAt ∘ Fin.rev ∧
      (w.closedLink.blackboard hg.immersed).IsSurgeryPresentation N.orientation ∧
      AreOrientedHomeomorphic M.orientation N.orientation ∧
      IsLabelledClosure (ofWord w) (w.closedLink.blackboard hg.immersed) w.componentAt ∧
      (SlicedTangle.closeUp (BraidWord.cutClosure
        (Coupon := SlicedTangle.NoCoupon (Fin (w.closedLink.blackboard hg.immersed).numComponents))
        c v hc)).IsNumberedDiagram ∧
      (∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p.rev q.rev) ∧
      (∀ i, ∃ t, BraidSurgery.colourAt v c (t, BraidSurgery.overPos v t) = i) ∧
      ∀ q, ∃ t : Fin v.length, (BraidSurgery.flow v)^[t] (⟨0, t.pos⟩, q) =
        (t, BraidSurgery.underPos v t) := by
  obtain ⟨N, hN, f₀, _, _, hf₀, -⟩ := exists_isSurgeryEquivalent_orientedSphereThree M
  obtain ⟨L, hL⟩ := hN.exists_isSurgeryPresentation
  have hMN : AreOrientedHomeomorphic M.orientation N.orientation := ⟨f₀, hf₀⟩
  obtain ⟨B, -, ⟨A, B₀, hLA, hAB, hB₀B⟩, -⟩ := L.exists_isBlowUp_linkingMatrix 1
  obtain ⟨k, β, hβ⟩ := A.exists_framedClosure
  obtain ⟨f, hf⟩ := isFramedClosure_iff_exists_isLabelledClosure.1 hβ
  obtain ⟨o, B', f', hB, hf', -, -, -⟩ := hAB.exists_isLabelledClosure hf
  obtain ⟨N', hN'⟩ := B'.exists_isSurgeryPresentation
  have hLB : L.IsKirbyEquivalent B' :=
    .trans _ B _ (.rel _ _ (.inr (.inl ⟨A, B₀, hLA, hAB, hB₀B⟩)))
      (.trans _ B₀ _ (.symm _ _ (.rel _ _ (.inl hB₀B))) (.rel _ _ (.inl hB)))
  obtain ⟨u', hu⟩ := ofWord_surjective (stabilization k.succ_pos (inclusion k.le_succ β) o)
  let u : List (Fin (k + 1) × Bool) := u'
  let w : BraidWord (k + 1 + 1) := quadruples (List.finRange (k + 1)) ++ u
  have hw : ofWord w = stabilization k.succ_pos (inclusion k.le_succ β) o :=
    (ofWord_quadruples_append _ u).trans hu
  obtain ⟨hg, hl⟩ := w.exists_isLabelledClosure_closedLink
  obtain ⟨-, place, hs, hlab⟩ := w.exists_labelsPositions_closedLink
  have hiso := hl.isFramedClosure.isIsotopic (hw.symm ▸ hf'.isFramedClosure)
  have hc := hl.topColours_rev
  let F := w.closedLink.blackboard hg.immersed
  let e : Fin w.closedLink.numComponents ≃ Fin F.numComponents := Equiv.refl _
  have hd := isNumberedDiagram_closeUp_of_drawn (F := F) (f := w.componentAt) (e := e) hg hs hlab
    (SpatialFramedLink.isIsotopicVia_refl _) hc
  refine ⟨k + 1, w, _, hg, _, hc, N', k.succ_pos, rfl, rfl,
    hN'.of_isIsotopicUnoriented hiso.isIsotopicUnoriented,
    hMN.trans ((hL.areOrientedHomeomorphic_iff_isKirbyEquivalent hN').2 hLB), hl, hd,
    fun p q => hl.apply_eq_iff _ _, ?_⟩
  set v : BraidWord (k + 1 + 1) := w.map (Prod.map Fin.rev _root_.id)
  have hv : v = quadruples ((List.finRange (k + 1)).map Fin.rev) ++
      u.map (Prod.map Fin.rev _root_.id) := by
    simp [v, w, quadruples, List.map_flatMap, List.flatMap_map]
  have key := fun {m : ℕ} (c : Fin (k + 1 + 1) → Fin m) => exists_colourAt_quadruples k.succ_pos c
    (l := (List.finRange (k + 1)).map Fin.rev)
    (fun i => List.mem_map.2 ⟨i.rev, List.mem_finRange _, Fin.rev_rev i⟩) _ v hv
  refine ⟨fun i => ?_, fun q => ?_⟩
  · obtain ⟨p, rfl⟩ := hl.surjective i
    obtain ⟨t, ht⟩ := (key (w.componentAt ∘ Fin.rev) p.rev).1
    exact ⟨t, ht.trans (by simp)⟩
  · obtain ⟨t, ht⟩ := (key _root_.id q).2
    obtain ⟨h₁, h₂⟩ := iterate_flow v q t.pos t t.2
    exact ⟨t, Prod.ext (Fin.ext h₁)
      (topColours_injective _ Function.injective_id (h₂.trans ht.symm))⟩

end Canon.SurgeryDiagram
