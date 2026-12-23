/-
The lakes of the cell under an end ball, counted.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Opened

/-!
# The lakes under an end ball

With the quads at the frontier of an end ball unglued, take the part of the node of the ball. Its
vertices at points of the surface are those of the ball, and each of its regions off the lower copy
has a segment of an old edge. So twice the Euler characteristic of its lakes is two, from the open
ball, plus the count of the segments, of their feet and of their regions.

## Main results

* `IsEndBall.two_mul_lakeEuler_lower`: the count.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

namespace Pattern.IsEndBall

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop} (h : P.IsEndBall s K b U)
  {N : Finset (Fin (C.cut P).size)} (hN : P.IsEndNode h N)

include hN

/-- The regions along the lower copy are the circles of the ball. -/
private theorem card_beside_regions (hs : P.IsCoorientation s) :
    Nat.card (Quotient (((Perm.SameCycle.setoid h.opened.next).comap
      (Subtype.val : {d // d ∈ N ∧ h.opened.kind d = .lake} → Fin h.opened.size)).comap
      (Subtype.val : {u : {d // d ∈ N ∧ h.opened.kind d = .lake} |
        ∃ p, u.1 = cutEquiv P (.beside p)} → _))) = numCircles h.ballArc h.ballFlip := by
  classical
  let a := h.ballArc
  let f := h.ballFlip
  have hflipb := fun {p : Point P.count} (hp : U p) => h.isLowerPoint_flipPoint_iff hs hp
  have harcb := fun {p : Point P.count} (hp : U p) => h.isLowerPoint_arc_iff hs hp
  have hkbeside := h.kind_opened_beside
  let D := {d : Fin h.opened.size // d ∈ N ∧ h.opened.kind d = .lake}
  let Kb : Set D := {u | ∃ p, u.1 = cutEquiv P (.beside p)}
  show Nat.card (Quotient (((Perm.SameCycle.setoid h.opened.next).comap
    (Subtype.val : D → Fin h.opened.size)).comap (Subtype.val : Kb → D))) = numCircles a f
  have hex : ∀ u : Kb, ∃ p : {p // U p}, P.IsLowerPoint s b U p.1 ∧
      u.1.1 = cutEquiv P (.beside p.1) := fun u => by
    obtain ⟨p, hp⟩ := u.2
    have hl := (hN.beside_mem p).1 (hp ▸ u.1.2.1)
    exact ⟨⟨p, hl.1⟩, hl, hp⟩
  choose χ hχl hχ using hex
  let ρ : {p // U p} → {p // U p} := fun p => if P.IsLowerPoint s b U p.1 then p else a p
  have hρ : ∀ p, P.IsLowerPoint s b U (ρ p).1 := fun p => by
    by_cases hp : P.IsLowerPoint s b U p.1
    · simp [ρ, hp]
    · simp only [ρ, if_neg hp]
      exact (harcb p.2).2 hp
  refine card_quotient_eq_of_maps χ
    (fun p => ⟨⟨cutEquiv P (.beside (ρ p).1), (hN.beside_mem _).2 (hρ p), hkbeside _⟩, _, rfl⟩)
    (fun x y e => ?_) (fun p q e => ?_) (fun p => ?_) fun u => ?_
  · obtain ⟨n, hn⟩ := SameRegion.exists_iterate (show h.opened.SameRegion x.1.1 y.1.1 from e)
    rw [hχ, hχ] at hn
    have key : ∀ n, ∃ q : {p // U p}, circleSetoid a f (χ x) q ∧
        (⇑h.opened.next)^[n] (cutEquiv P (.beside (χ x).1)) = cutEquiv P (.beside q.1) := by
      intro n
      induction n with
      | zero => exact ⟨χ x, Setoid.refl' _ _, rfl⟩
      | succ n ih =>
        obtain ⟨q, hq, hq'⟩ := ih
        refine ⟨a (f q), Setoid.trans' _ hq (Setoid.trans' _ (circleSetoid_right a f q)
          (circleSetoid_left a f _)), ?_⟩
        exact (Function.iterate_succ_apply' _ _ _).trans
          ((congrArg _ hq').trans (h.unglue_next _))
    obtain ⟨q, hq, hq'⟩ := key n
    have e' : (χ y) = q := Subtype.ext
      (CutDart.beside.inj ((cutEquiv P).injective (hn.symm.trans hq')))
    exact e' ▸ hq
  · refine (circleSetoid_le (α := a) (τ := f) (r := (Perm.SameCycle.setoid h.opened.next).comap
      fun p => cutEquiv P (.beside (ρ p).1)) (fun p => ?_) (fun p => ?_)) e
    · show h.opened.SameRegion _ _
      have e' : ρ (a p) = ρ p := by
        by_cases hp : P.IsLowerPoint s b U p.1
        · exact (if_neg fun hl => (harcb p.2).1 hl hp).trans
            ((Subtype.ext (P.arc_arc _)).trans (if_pos hp).symm)
        · exact (if_pos ((harcb p.2).2 hp)).trans (if_neg hp).symm
      exact Eq.subst (motive := fun z => h.opened.SameRegion (cutEquiv P (.beside (ρ p).1)) z)
        (congrArg (fun z : {p // U p} => cutEquiv P (.beside z.1)) e'.symm)
        (Perm.SameCycle.refl _ _)
    · show h.opened.SameRegion _ _
      have hnext : ∀ q : Point P.count, h.opened.SameRegion (cutEquiv P (.beside q))
          (cutEquiv P (.beside (P.arc (P.flipPoint q)))) := fun q => by
        have h' : h.opened.SameRegion (cutEquiv P (.beside q))
            (h.opened.next (cutEquiv P (.beside q))) :=
          (Perm.SameCycle.refl h.opened.next _).apply_right
        rw [h.unglue_next] at h'
        exact h'
      have hρ₂ : ∀ x y u v : {p // U p}, ρ x = u → ρ y = v →
          h.opened.SameRegion (cutEquiv P (.beside u.1)) (cutEquiv P (.beside v.1)) →
          h.opened.SameRegion (cutEquiv P (.beside (ρ x).1)) (cutEquiv P (.beside (ρ y).1)) := by
        rintro x y u v rfl rfl h'
        exact h'
      by_cases hp : P.IsLowerPoint s b U p.1
      · exact hρ₂ p (f p) p (a (f p)) (if_pos hp)
          (if_neg fun hl => (hflipb p.2).1 hl hp) (hnext p.1)
      · refine hρ₂ p (f p) (a p) (f p) (if_neg hp) (if_pos ((hflipb p.2).2 hp)) ?_
        refine Perm.SameCycle.symm ?_
        have := hnext (P.flipPoint p.1)
        rwa [P.flipPoint_flipPoint] at this
  · have e' : χ ⟨⟨_, (hN.beside_mem _).2 (hρ p), hkbeside _⟩, _, rfl⟩ = ρ p :=
      Subtype.ext (CutDart.beside.inj ((cutEquiv P).injective (hχ _).symm))
    rw [e']
    by_cases hp : P.IsLowerPoint s b U p.1
    · simp only [ρ, if_pos hp]
      exact Setoid.refl' _ _
    · simp only [ρ, if_neg hp]
      exact Setoid.symm' _ (circleSetoid_left a f p)
  · show h.opened.SameRegion (cutEquiv P _) u.1.1
    rw [show ρ (χ u) = χ u from if_pos (hχl u), ← hχ]
    exact Perm.SameCycle.refl _ _

/-- The other regions are those of the segments. -/
private theorem card_seg_regions :
    Nat.card (Quotient (((Perm.SameCycle.setoid h.opened.next).comap
      (Subtype.val : {d // d ∈ N ∧ h.opened.kind d = .lake} → Fin h.opened.size)).comap
      (Subtype.val : ({u : {d // d ∈ N ∧ h.opened.kind d = .lake} |
        ∃ p, u.1 = cutEquiv P (.beside p)}ᶜ : Set _) → _))) =
      Nat.card (Quotient ((Perm.SameCycle.setoid h.opened.next).comap
        (fun x : {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
          h.opened.kind (cutEquiv P (.seg x)) = .lake} => cutEquiv P (.seg x.1)))) := by
  classical
  have hnextmem : ∀ d, h.opened.next d ∈ N ↔ d ∈ N := fun d =>
    (hN.rot_mem _).trans (hN.flip_mem d)
  let D := {d : Fin h.opened.size // d ∈ N ∧ h.opened.kind d = .lake}
  let Kb : Set D := {u | ∃ p, u.1 = cutEquiv P (.beside p)}
  have hkalong : ∀ q : Point P.count,
      h.opened.kind (cutEquiv P (.seg (P.arc q).place)) =
        h.opened.kind (cutEquiv P (.along q)) := fun q => by
    rw [← show P.cutNext (.along q) = .seg (P.arc q).place from rfl, ← h.unglue_next]
    exact h.opened.kind_next _
  have hmalong : ∀ q : Point P.count,
      cutEquiv P (.seg (P.arc q).place) ∈ N ↔ cutEquiv P (.along q) ∈ N := fun q => by
    rw [← show P.cutNext (.along q) = .seg (P.arc q).place from rfl, ← h.unglue_next]
    exact hnextmem _
  have hex : ∀ u : (Kbᶜ : Set D), ∃ x : {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
      h.opened.kind (cutEquiv P (.seg x)) = .lake},
        h.opened.SameRegion (cutEquiv P (.seg x.1)) u.1.1 := by
    intro u
    obtain ⟨w, hw⟩ := (cutEquiv P).surjective u.1.1
    have hm := hw ▸ u.1.2
    rcases w with x | q | q
    · exact ⟨⟨x, hm⟩, hw ▸ Perm.SameCycle.refl _ _⟩
    · refine ⟨⟨_, (hmalong q).2 hm.1, (hkalong q).trans hm.2⟩, hw ▸ ?_⟩
      have h' : h.opened.SameRegion (cutEquiv P (.along q))
          (h.opened.next (cutEquiv P (.along q))) :=
        (Perm.SameCycle.refl h.opened.next _).apply_right
      rw [h.unglue_next] at h'
      exact h'.symm
    · exact absurd ⟨q, hw.symm⟩ u.2
  choose ω hω using hex
  refine card_quotient_eq_of_maps ω
    (fun x => ⟨⟨_, x.2⟩, fun ⟨p, hp⟩ => nomatch (cutEquiv P).injective hp⟩)
    (fun x y e => (hω x).trans (Perm.SameCycle.trans e (hω y).symm)) (fun x y e => e)
    (fun x => hω _) fun u => hω u

/-- The regions: the new lakes at the lower copy and those of the segments. -/
private theorem card_regions (hs : P.IsCoorientation s) :
    Nat.card (Quotient ((Perm.SameCycle.setoid h.opened.next).comap
        (Subtype.val : {d // d ∈ N ∧ h.opened.kind d = .lake} → Fin h.opened.size))) =
      numCircles h.ballArc h.ballFlip +
        Nat.card (Quotient ((Perm.SameCycle.setoid h.opened.next).comap
          (fun x : {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
            h.opened.kind (cutEquiv P (.seg x)) = .lake} => cutEquiv P (.seg x.1)))) := by
  classical
  let D := {d : Fin h.opened.size // d ∈ N ∧ h.opened.kind d = .lake}
  let Kb : Set D := {u | ∃ p, u.1 = cutEquiv P (.beside p)}
  have hbnext : ∀ x y, h.opened.SameRegion x y → (∃ p, x = cutEquiv P (.beside p)) →
      ∃ p, y = cutEquiv P (.beside p) := by
    rintro x y hxy hx
    obtain ⟨n, rfl⟩ := hxy.exists_iterate
    clear hxy
    induction n with
    | zero => exact hx
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨P.arc (P.flipPoint p), by
        rw [Function.iterate_succ_apply', hp, h.unglue_next]; rfl⟩
  have hFsplit := card_quotient_eq_add_of_isSaturated (K := Kb)
    ((Perm.SameCycle.setoid h.opened.next).comap (Subtype.val : D → Fin h.opened.size))
    fun x y e hx => hbnext _ _ e hx
  exact hFsplit.trans
    (congrArg₂ (· + ·) (h.card_beside_regions hN hs) (h.card_seg_regions hN))

/-- The darts: those along the lower copy and the segments. -/
private theorem two_mul_card_darts (hs : P.IsCoorientation s) :
    2 * Nat.card {d // d ∈ N ∧ h.opened.kind d = .lake} =
      Nat.card {p // U p} + Nat.card {p : {p // U p} // ballGlue U p = p} +
        2 * Nat.card {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
          h.opened.kind (cutEquiv P (.seg x)) = .lake} := by
  classical
  let g := (ballGlue U)
  have harcb := fun {p : Point P.count} (hp : U p) => h.isLowerPoint_arc_iff hs hp
  have hkbeside := h.kind_opened_beside
  let D := {d : Fin h.opened.size // d ∈ N ∧ h.opened.kind d = .lake}
  let S := {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
    h.opened.kind (cutEquiv P (.seg x)) = .lake}
  let Al := {q // P.IsLowerPoint s b U q ∧ ¬ (C.kind q.1 = .glued ∧ U (P.gluePoint q))}
  have hD : Nat.card D = Nat.card {q // P.IsLowerPoint s b U q} + Nat.card Al + Nat.card S := by
    rw [← Nat.card_sum, ← Nat.card_sum]
    refine (Nat.card_eq_of_bijective (Sum.elim (Sum.elim
      (fun q : {q // P.IsLowerPoint s b U q} =>
        (⟨cutEquiv P (.beside q.1), (hN.beside_mem _).2 q.2, hkbeside _⟩ : D))
      (fun q : Al => ⟨cutEquiv P (.along q.1), (h.mem_along_iff hN _).2 q.2.1,
        (h.kind_unglue_along_iff hs q.2.1).2 q.2.2⟩)) fun x : S => ⟨_, x.2⟩) ⟨?_, ?_⟩).symm
    · rintro ((x | x) | x) ((y | y) | y) e <;>
        have e' := (cutEquiv P).injective (congrArg Subtype.val e) <;>
        first
          | (obtain rfl : x = y := Subtype.ext (by injection e'); rfl)
          | cases e'
    · rintro ⟨d, hd⟩
      obtain ⟨w, rfl⟩ := (cutEquiv P).surjective d
      rcases w with x | q | q
      · exact ⟨.inr ⟨x, hd⟩, rfl⟩
      · have hl := (h.mem_along_iff hN q).1 hd.1
        exact ⟨.inl (.inr ⟨q, hl, (h.kind_unglue_along_iff hs hl).1 hd.2⟩), rfl⟩
      · exact ⟨.inl (.inl ⟨q, (hN.beside_mem q).1 hd.1⟩), rfl⟩
  have hhalf : ∀ Q : Point P.count → Prop, (∀ p, Q (P.arc p) ↔ Q p) →
      Nat.card {p : {p // U p} // Q p.1} = 2 * Nat.card {q // P.IsLowerPoint s b U q ∧ Q q} := by
    intro Q hQ
    rw [two_mul, ← Nat.card_sum]
    refine Nat.card_congr
      { toFun := fun p => if hp : P.IsLowerPoint s b U p.1.1 then .inl ⟨p.1.1, hp, p.2⟩
          else .inr ⟨P.arc p.1.1, (harcb p.1.2).2 hp, (hQ _).2 p.2⟩
        invFun := Sum.elim (fun q => ⟨⟨q.1, q.2.1.1⟩, q.2.2⟩)
          fun q => ⟨⟨P.arc q.1, (h.arc _).2 q.2.1.1⟩, (hQ _).2 q.2.2⟩
        left_inv := fun p => ?_
        right_inv := ?_ }
    · by_cases hp : P.IsLowerPoint s b U p.1.1 <;> simp [hp, P.arc_arc]
    · rintro (q | q)
      · simp [q.2.1]
      · have : ¬ P.IsLowerPoint s b U (P.arc q.1) := fun hl => (harcb q.2.1.1).1 hl q.2.1
        simp [this, P.arc_arc]
  have hall : Nat.card {p // U p} = 2 * Nat.card {q // P.IsLowerPoint s b U q} := by
    rw [← Nat.card_congr (Equiv.subtypeUnivEquiv (α := {p // U p}) (p := fun _ => True)
      fun _ => trivial), hhalf (fun _ => True) fun _ => Iff.rfl]
    simp
  have hfix : Nat.card {p : {p // U p} // g p = p} = 2 * Nat.card Al := by
    rw [← hhalf (fun q => ¬ (C.kind q.1 = .glued ∧ U (P.gluePoint q))) fun p => by
      rw [P.kind_arc, ← P.arc_gluePoint, h.arc]]
    exact Nat.card_congr (Equiv.subtypeEquivRight ballGlue_eq_self_iff)
  show 2 * Nat.card D = Nat.card {p // U p} + Nat.card {p : {p // U p} // g p = p} +
    2 * Nat.card S
  omega

/-- **Twice the Euler characteristic of the lakes under an end ball.** -/
theorem two_mul_lakeEuler_lower (hs : P.IsCoorientation s) {X : PatternedComplex}
    {f : Fin X.size → Fin h.opened.size} (hf : IsPartMap f) (hfN : ∀ d, d ∈ N ↔ ∃ x, f x = d)
    (hsep : X.HasSeparateCaps) (hreg : X.HasRegularVertices) :
    2 * X.lakeEuler =
      2 + 2 * (Nat.card (Quotient (h.opened.vertexSetoid.comap
          (fun x : {d : Fin C.size // cutEquiv P (.seg ⟨d, 0⟩) ∈ N ∧
            h.opened.kind (cutEquiv P (.seg ⟨d, 0⟩)) = .lake} =>
              cutEquiv P (.seg ⟨x.1, 0⟩)))) : ℤ) -
        Nat.card {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
          h.opened.kind (cutEquiv P (.seg x)) = .lake} +
        2 * Nat.card (Quotient ((Perm.SameCycle.setoid h.opened.next).comap
          (fun x : {x : Place P.count // cutEquiv P (.seg x) ∈ N ∧
            h.opened.kind (cutEquiv P (.seg x)) = .lake} => cutEquiv P (.seg x.1)))) := by
  classical
  let a := h.ballArc
  let g := (ballGlue U)
  have hg : ∀ p, (g p).1 = if U (P.gluePoint p.1) then P.gluePoint p.1 else p.1 :=
    fun p => ballGlue_apply p
  have hag : 4 * numCircles a g = Nat.card {p // U p} + Nat.card {p : {p // U p} // g p = p} := by
    refine four_mul_numCircles (fun p => Subtype.ext (P.arc_arc _))
      (fun p e => P.arc_ne _ (congrArg Subtype.val e)) (fun p => ?_) (fun p => ?_) fun p e => ?_
    · exact Equiv.apply_symm_apply g p
    · refine Subtype.ext ?_
      show P.arc (g p).1 = (g (a p)).1
      rw [hg p, hg (a p)]
      show _ = if U (P.gluePoint (P.arc p.1)) then _ else P.arc p.1
      rw [← P.arc_gluePoint, h.arc]
      split_ifs <;> first | rfl | exact P.arc_gluePoint _
    · have e' : P.arc p.1 = (g p).1 := congrArg Subtype.val e
      rw [hg p] at e'
      by_cases hp : U (P.gluePoint p.1)
      · exact P.isBorderedSurface.ne₀₂ p.1 (e'.trans (if_pos hp))
      · exact P.arc_ne p.1 (e'.trans (if_neg hp))
  have hopen : (numCircles h.ballFlip g : ℤ) - numCircles a g + numCircles a h.ballFlip = 1 := by
    rw [← h.openEuler_eq, openEuler_eq_eulerChar h.arc h.flip a h.ballFlip g (fun _ => rfl)
      (fun _ => rfl) hg]
  have arith : ∀ {χ : ℤ} {nV nVf nVp nF nFb nFs nD nS nag nU nfix : ℕ},
      2 * χ = 2 * (nV : ℤ) - nD + 2 * nF → nV = nVf + nVp → nF = nFb + nFs →
      2 * nD = nU + nfix + 2 * nS → (nVp : ℤ) - nag + nFb = 1 → 4 * nag = nU + nfix →
      2 * χ = 2 + 2 * (nVf : ℤ) - nS + 2 * nFs := by
    intros
    omega
  exact arith (two_mul_lakeEuler_of_isPartMap hf hfN hsep hreg) (h.card_vertices hN hs)
    (h.card_regions hN hs) (h.two_mul_card_darts hN hs) hopen hag

end Pattern.IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex
