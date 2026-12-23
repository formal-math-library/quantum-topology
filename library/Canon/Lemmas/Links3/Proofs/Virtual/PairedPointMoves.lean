import Canon.Lemmas.Links3.Proofs.Virtual.Erasure
import Canon.Lemmas.Links3.Proofs.Virtual.GaussMoves
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Bigon

/-!
# The Reidemeister moves on paired points

`Canon.PairedPoints` stores a Gauss diagram by points on circles: an involution pairs the two visits
of each crossing, and further points may lie between them.  A move of paired points is given by data
at some of the points.  The Gauss diagrams before and after such a move are those before and after
the official Reidemeister move.

## Main results

* `isFirstMove_iff_kinkData`, `isSecondMove_iff_bigonData`, `isThirdMove_iff_triangleData`: the
  three moves of Gauss diagrams are those that the data of paired points describe.
* `presents_eraseBigon_iff`: erasing the two crossings of a bigon deletes their two arrows.
-/

open Function Canon Published3.Links.GaussDiagrams

namespace Published3.Links.PairedPointMoves

/-! ### The ends of the arrows as points -/

section Ends

variable (G : Canon.GaussDiagram)

/-- The ends of the arrows of a Gauss diagram, with a further point on each circle without ends. -/
abbrev Ends : Type := (Fin G.numArrows × Bool) ⊕ Fin G.numEmptyCircles

/-- The step from each point to the next one on its circle. -/
def nextEnd : Equiv.Perm (Ends G) := Equiv.Perm.sumCongrHom _ _ (G.next, 1)

/-- Several steps from the end of an arrow. -/
theorem nextEnd_zpow_inl (k : ℤ) (v : Fin G.numArrows × Bool) :
    (nextEnd G ^ k) (.inl v) = .inl ((G.next ^ k) v) := by
  rw [nextEnd, ← map_zpow]
  rfl

/-- Several steps on a circle without ends. -/
theorem nextEnd_zpow_inr (k : ℤ) (i : Fin G.numEmptyCircles) :
    (nextEnd G ^ k) (.inr i) = .inr i := by
  rw [nextEnd, ← map_zpow]
  show Sum.inr (((1 : Equiv.Perm (Fin G.numEmptyCircles)) ^ k) i) = _
  rw [one_zpow]
  rfl

/-- The points lie on as many circles as the Gauss diagram has. -/
theorem numCircleOrbits_nextEnd : numCircleOrbits (nextEnd G) = G.numCircles := by
  rw [GaussDiagram.numCircles_eq_numCircleOrbits, numCircleOrbits, numCircleOrbits]
  let c : Quotient (Equiv.Perm.SameCycle.setoid G.next) ⊕ Fin G.numEmptyCircles →
      Quotient (Equiv.Perm.SameCycle.setoid (nextEnd G)) :=
    Sum.elim (Quotient.map' Sum.inl fun v w ⟨k, hk⟩ => ⟨k, by rw [nextEnd_zpow_inl, hk]⟩)
      fun i => Quotient.mk'' (.inr i)
  have hc : Bijective c := by
    refine ⟨?_, fun x => Quotient.inductionOn' x ?_⟩
    · rintro (x | i) (y | j) h
      · induction x, y using Quotient.inductionOn₂' with
        | h v w =>
          obtain ⟨k, hk⟩ := Quotient.exact' h
          rw [nextEnd_zpow_inl] at hk
          exact congrArg _ (Quotient.sound' ⟨k, Sum.inl_injective hk⟩)
      · induction x using Quotient.inductionOn' with
        | h v =>
          obtain ⟨k, hk⟩ := Quotient.exact' h
          rw [nextEnd_zpow_inl] at hk
          exact absurd hk Sum.inl_ne_inr
      · induction y using Quotient.inductionOn' with
        | h w =>
          obtain ⟨k, hk⟩ := Quotient.exact' h
          rw [nextEnd_zpow_inr] at hk
          exact absurd hk Sum.inr_ne_inl
      · obtain ⟨k, hk⟩ := Quotient.exact' h
        rw [nextEnd_zpow_inr] at hk
        exact congrArg _ (Sum.inr_injective hk)
    · rintro (v | i)
      exacts [⟨.inl (Quotient.mk'' v), rfl⟩, ⟨.inr i, rfl⟩]
  rw [← Nat.card_eq_of_bijective c hc, Nat.card_sum, Nat.card_fin]

/-- The Gauss diagram is presented by paired points at the ends of its arrows. -/
theorem exists_realises_inl :
    ∃ D : PairedPoints (Ends G), D.Realises (nextEnd G) G Sum.inl :=
  PairedPoints.exists_of_follows ⟨Sum.inl_injective, fun v => ⟨1, one_pos, nextEnd_zpow_inl G 1 v,
    fun j hj hj' => absurd hj (by omega)⟩⟩ (numCircleOrbits_nextEnd G).symm

end Ends

/-! ### The moves -/

/-- The paired points `D` on the circles of the permutation `τ` present the Gauss diagram `A`: the
visits of the crossings are the ends of the arrows, the upper visit being the tail, with the same
signs and the same cyclic orders, and there are as many circles. -/
def Presents {P : Type} (D : PairedPoints P) (τ : Equiv.Perm P) (A : LinkGaussDiagram) : Prop :=
  ∃ f, D.Realises τ (linkGaussEquiv A) f

variable {A B : LinkGaussDiagram}

/-- **The first move.**  Two Gauss diagrams differ by a first Reidemeister move exactly when they
are presented by paired points that differ by `Canon.PairedPoints.KinkData` at some point. -/
theorem isFirstMove_iff_kinkData : GaussDiagram.IsFirstMove A B ↔
    ∃ (P : Type) (_ : Finite P) (_ : DecidableEq P) (τ : Equiv.Perm P) (D D' : PairedPoints P)
      (t : P), D.KinkData D' τ t ∧ Presents D τ A ∧ Presents D' τ B := by
  rw [← isFirstMove_linkGaussEquiv_iff]
  unfold Presents
  generalize linkGaussEquiv A = G
  generalize linkGaussEquiv B = H
  constructor
  · rintro ⟨a, b, hn, he⟩
    obtain ⟨e, he⟩ := (Canon.GaussDiagram.isErasure_iff _).1 he
    obtain ⟨D, hD⟩ := exists_realises_inl G
    obtain ⟨D', hDD', hD'⟩ := hD.erase he
    have ht : nextEnd G (.inl (a, b)) = .inl (a, !b) := (nextEnd_zpow_inl G 1 _).trans
      (congrArg _ hn)
    refine ⟨_, inferInstance, inferInstance, nextEnd G, D, D', .inl (a, b),
      ⟨by simp [ht], (hD.mate_apply a b).trans ht.symm, ?_⟩, ⟨_, hD⟩, _, hD'⟩
    rw [ht]
    convert hDD' using 1
    ext p
    cases b <;> simp [or_comm]
  · rintro ⟨P, _, _, τ, D, D', t, ht, ⟨f, hf⟩, f', hf'⟩
    exact hf.isFirstMove_of_kink ht hf'

/-- **The second move.**  Two Gauss diagrams differ by a second Reidemeister move exactly when they
are presented by paired points that differ by `Canon.PairedPoints.BigonData` at some point. -/
theorem isSecondMove_iff_bigonData : GaussDiagram.IsSecondMove A B ↔
    ∃ (P : Type) (_ : Finite P) (_ : DecidableEq P) (τ : Equiv.Perm P) (D D' : PairedPoints P)
      (t : P), D.BigonData D' τ t ∧ Presents D τ A ∧ Presents D' τ B := by
  rw [← isSecondMove_linkGaussEquiv_iff]
  unfold Presents
  generalize linkGaussEquiv A = G
  generalize linkGaussEquiv B = H
  constructor
  · rintro ⟨a, a', hne, hs, ht, hh, he⟩
    obtain ⟨u, v, hsuv, hnuv, hhuv, heuv⟩ : ∃ u v, G.isPositive v ≠ G.isPositive u ∧
        G.next (u, true) = (v, true) ∧ G.AreAdjacent (u, false) (v, false) ∧
          G.IsErasure H {u, v} := by
      rcases ht with ht | ht
      · exact ⟨a, a', hs.symm, ht, hh, he⟩
      · exact ⟨a', a, hs, ht, hh.symm, by rwa [Finset.pair_comm]⟩
    obtain ⟨e, heuv⟩ := (Canon.GaussDiagram.isErasure_iff _).1 heuv
    obtain ⟨D, hD⟩ := exists_realises_inl G
    obtain ⟨D', hDD', hD'⟩ := hD.erase heuv
    have hτ : ∀ v, nextEnd G (.inl v) = .inl (G.next v) := nextEnd_zpow_inl G 1
    refine ⟨_, inferInstance, inferInstance, nextEnd G, D, D', .inl (u, true),
      ⟨hD.mate_apply_ne _, ?_, hD.over_apply u true, ?_, ?_, ?_, ?_⟩, ⟨_, hD⟩, _, hD'⟩
    · rw [hτ]
      exact hD.mate_apply_ne _
    · rw [hτ, hnuv, hD.over_apply]
    · rw [hτ, hnuv, hD.positive_apply, hD.positive_apply]
      exact hsuv
    · rw [hτ, hnuv, hD.mate_apply, hD.mate_apply, hτ, hτ]
      exact hhuv.imp (congrArg _) (congrArg _)
    · rw [hτ, hnuv, hD.mate_apply, hD.mate_apply]
      convert hDD' using 1
      ext p
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, and_true, Bool.not_true]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩, ⟨_, Or.inl rfl, rfl⟩,
          ⟨_, Or.inr rfl, rfl⟩]
      · rintro ⟨⟨c, b⟩, hc | hc, rfl⟩ <;> cases b <;> simp_all
  · rintro ⟨P, _, _, τ, D, D', t, ht, ⟨f, hf⟩, f', hf'⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := hf.mem_range t ht.mate_ne
    obtain rfl : b = true := (hf.over_apply a b).symm.trans ht.over_eq
    obtain ⟨⟨a', b'⟩, ha'⟩ := hf.mem_range _ ht.mate_next_ne
    obtain rfl : b' = true := by
      rw [← hf.over_apply a' b', ha']
      exact ht.over_next
    have hp := ht.positive_ne
    have hl := ht.lower
    simp only [← ha', hf.positive_apply, hf.mate_apply, Bool.not_true] at hp hl
    refine ⟨a, a', fun h => hp (by rw [h]), hp.symm,
      Or.inl (hf.follows.apply_eq_of_next ha'.symm),
      hl.imp hf.follows.apply_eq_of_next hf.follows.apply_eq_of_next,
      hf.isErasure_of_erases ht.erases (fun c => ?_) hf'⟩
    simp [← ha', hf.mate_apply, hf.follows.injective.eq_iff]

/-- **The third move.**  Two Gauss diagrams differ by a third Reidemeister move exactly when they
are presented by paired points that differ by `Canon.PairedPoints.TriangleData` at some points. -/
theorem isThirdMove_iff_triangleData : GaussDiagram.IsThirdMove A B ↔
    ∃ (P : Type) (_ : Finite P) (_ : DecidableEq P) (τ : Equiv.Perm P) (D D' : PairedPoints P)
      (x y z : P) (oT oM oB : Bool), D.TriangleData D' τ x y z oT oM oB ∧
        Presents D τ A ∧ Presents D' τ B := by
  rw [← isThirdMove_linkGaussEquiv_iff]
  unfold Presents
  generalize linkGaussEquiv A = G
  generalize linkGaussEquiv B = H
  constructor
  · rintro ⟨p, q, r, hpq, hqr, hpr, oT, oM, oB, hT, hM, hB, hs₁, hs₂, hiso⟩
    obtain ⟨D, hD⟩ := exists_realises_inl G
    have hi := hD.follows.injective
    have hord : ∀ {o : Bool} {u v : Fin G.numArrows × Bool},
        (if o then G.next u = v else G.next v = u) →
          PairedPoints.InOrder (nextEnd G) o (Sum.inl u) (Sum.inl v) := by
      rintro (_ | _) u v h
      exacts [(nextEnd_zpow_inl G 1 v).trans (congrArg _ h),
        (nextEnd_zpow_inl G 1 u).trans (congrArg _ h)]
    set T := G.triangleSwap p q r
    have hTi : Involutive T := G.triangleSwap_involutive hpq hqr hpr
    set s : Equiv.Perm (Ends G) := Equiv.swap (Sum.inl (p, true)) (Sum.inl (q, true)) *
      Equiv.swap (D.mate (Sum.inl (p, true))) (Sum.inl (r, true)) *
        Equiv.swap (D.mate (Sum.inl (q, true))) (D.mate (Sum.inl (r, true))) with hs
    have hsT : ∀ v, s (Sum.inl v) = Sum.inl (T v) := fun v => by
      simp only [hs, hD.mate_apply, Bool.not_true, Equiv.Perm.mul_apply, hi.swap_apply, T,
        Canon.GaussDiagram.triangleSwap]
    have hsi : Involutive s := by
      rintro (v | i)
      · rw [hsT, hsT, hTi]
      · have : s (Sum.inr i) = Sum.inr i := by
          simp only [hs, hD.mate_apply, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl,
            Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl,
            Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
        rw [this, this]
    have hm := D.movedBy_moved hsi
    have hf : IsFirstReturn (nextEnd G) (s ∘ Sum.inl) (T * G.next * T) := by
      rw [show s ∘ Sum.inl = Sum.inl ∘ T from funext hsT]
      exact hD.follows.comp ⟨T.injective, fun x => ⟨1, one_pos, by simp [hTi (G.next (T x))],
        fun j hj hj' => absurd hj (by omega)⟩⟩
    have hK : (G.triangleMoved p q r).numCircles = numCircleOrbits (nextEnd G) :=
      (Canon.GaussDiagram.IsThirdMove.numCircles_eq ⟨p, q, r, hpq, hqr, hpr, oT, oM, oB, hT, hM, hB,
        hs₁, hs₂, Canon.GaussDiagram.isIso_refl _⟩).symm.trans hD.numCircles_eq
    obtain ⟨f', hf'⟩ := (hD.moved hm hf hK).of_isIso hiso
    refine ⟨_, inferInstance, inferInstance, nextEnd G, D, D.moved s hsi, Sum.inl (p, true),
      Sum.inl (q, true), Sum.inl (r, true), oT, oM, oB,
      ⟨hD.over_apply _ _, hD.over_apply _ _, hD.over_apply _ _, hD.mate_apply_ne _,
        hD.mate_apply_ne _, hD.mate_apply_ne _, fun h => hpq (congrArg Prod.fst (hi h)),
        fun h => hpr (congrArg Prod.fst (hi h)), fun h => hqr (congrArg Prod.fst (hi h)),
        hord hT, ?_, ?_, ?_, ?_, hm⟩, ⟨_, hD⟩, f', hf'⟩
    · rw [hD.mate_apply]
      exact hord hM
    · rw [hD.mate_apply, hD.mate_apply]
      exact hord hB
    · rwa [hD.positive_apply, hD.positive_apply]
    · rwa [hD.positive_apply, hD.positive_apply]
  · rintro ⟨P, _, _, τ, D, D', x, y, z, oT, oM, oB, ht, ⟨f, hf⟩, f', hf'⟩
    obtain ⟨⟨p, b⟩, rfl⟩ := hf.mem_range x ht.mate_x
    obtain rfl : b = true := (hf.over_apply p b).symm.trans ht.over_x
    obtain ⟨⟨q, b⟩, rfl⟩ := hf.mem_range y ht.mate_y
    obtain rfl : b = true := (hf.over_apply q b).symm.trans ht.over_y
    obtain ⟨⟨r, b⟩, rfl⟩ := hf.mem_range z ht.mate_z
    obtain rfl : b = true := (hf.over_apply r b).symm.trans ht.over_z
    have hpq : p ≠ q := fun h => ht.ne_xy (by rw [h])
    have hqr : q ≠ r := fun h => ht.ne_yz (by rw [h])
    have hpr : p ≠ r := fun h => ht.ne_xz (by rw [h])
    set T := G.triangleSwap p q r
    have hTi : Involutive T := G.triangleSwap_involutive hpq hqr hpr
    have hord : ∀ {o : Bool} {u v}, PairedPoints.InOrder τ o (f u) (f v) →
        if o then G.next u = v else G.next v = u := by
      rintro (_ | _) u v h
      exacts [hf.follows.apply_eq_of_next h, hf.follows.apply_eq_of_next h]
    have hM := ht.middle
    have hB := ht.bottom
    have hs₁ := ht.sign_top
    have hs₂ := ht.sign_middle
    simp only [hf.mate_apply, hf.positive_apply, Bool.not_true] at hM hB hs₁ hs₂
    have hT : ∀ {K : Canon.GaussDiagram}, (G.triangleMoved p q r).IsIso K → G.IsThirdMove K :=
      fun hK => ⟨p, q, r, hpq, hqr, hpr, oT, oM, oB, hord ht.top, hord hM, hord hB, hs₁, hs₂, hK⟩
    set s : P → P := ⇑(Equiv.swap (f (p, true)) (f (q, true)) *
      Equiv.swap (D.mate (f (p, true))) (f (r, true)) *
        Equiv.swap (D.mate (f (q, true))) (D.mate (f (r, true))) : Equiv.Perm P) with hs
    have hsf : s ∘ f = f ∘ T := funext fun v => by
      simp only [hs, comp_apply, hf.mate_apply, Bool.not_true, Equiv.Perm.mul_apply,
        hf.follows.injective.swap_apply, T, Canon.GaussDiagram.triangleSwap]
    have hTg : IsFirstReturn G.next T (T * G.next * T : Equiv.Perm _) :=
      ⟨T.injective, fun v => ⟨1, one_pos, by simp [hTi (G.next (T v))],
        fun j hj hj' => absurd hj (by omega)⟩⟩
    have hK : (G.triangleMoved p q r).numCircles = numCircleOrbits τ :=
      (Canon.GaussDiagram.IsThirdMove.numCircles_eq
        (hT (Canon.GaussDiagram.isIso_refl _))).symm.trans hf.numCircles_eq
    exact hT ((hf.moved ht.moved (hsf ▸ hf.follows.comp hTg) hK).isIso hf')

/-- **Erasing a bigon.**  Let `f` place the ends of the arrows of `A` on the points of `D`, and let
`(f (a, b), o)` and `(f (a', b'), o')` be the two corners of a bigon, at the crossings of the arrows
`a` and `a'`.  The Gauss diagrams that `Canon.PairedPoints.eraseBigon` presents are those that are
left when `a` and `a'` are deleted from `A`. -/
theorem presents_eraseBigon_iff {P : Type} [Finite P] {τ : Equiv.Perm P} {D : PairedPoints P}
    {f : Fin A.m × Bool → P} (hD : D.Realises τ (linkGaussEquiv A) f) (a a' : Fin A.m)
    (b b' o o' : Bool) :
    Presents (D.eraseBigon (f (a, b), o) (f (a', b'), o')) τ B ↔ A.IsDeletion {a, a'} B := by
  classical
  rw [← Erasure.exists_erasesVisits_iff hD]
  have hm : ∀ (c : Fin A.m) d, D.mate (f (c, d)) = f (c, !d) := hD.mate_apply
  have hT : ∀ q, q ∈ (({a, a'} : Finset (Fin A.m)) ×ˢ Finset.univ).image f ↔
      D.IsBigonPoint (f (a, b), o) (f (a', b'), o') q := fun q => by
    simp only [PairedPoints.IsBigonPoint, hm, Finset.mem_image, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨c, d⟩, rfl | rfl, rfl⟩
      · cases b <;> cases d <;> simp
      · cases b' <;> cases d <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inl rfl, rfl⟩, ⟨_, .inr rfl, rfl⟩, ⟨_, .inr rfl, rfl⟩]
  have hE : D.ErasesVisits (D.eraseBigon (f (a, b), o) (f (a', b'), o'))
      ((({a, a'} : Finset (Fin A.m)) ×ˢ Finset.univ).image f) :=
    ⟨fun q => by rw [hT, hT, ← not_iff_not, D.eraseBigon_point], fun q => by
      simp only [hT]
      exact ite_not _ _ _, rfl, rfl⟩
  refine ⟨fun ⟨g, hg⟩ => ⟨_, g, hE, hg⟩, fun ⟨D', g, hD', hg⟩ => ⟨g, ?_⟩⟩
  rwa [show D.eraseBigon (f (a, b), o) (f (a', b'), o') = D' from PairedPoints.ext
    (funext fun q => (hE.mate_eq q).trans (hD'.mate_eq q).symm) hD'.over_eq.symm
      hD'.positive_eq.symm]

end Published3.Links.PairedPointMoves
