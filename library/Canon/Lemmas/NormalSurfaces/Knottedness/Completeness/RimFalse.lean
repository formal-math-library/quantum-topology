/-
Untouched rims of the classes left lie off a trivial side.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.ClassRims
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimLeaf

/-!
# Untouched rims of the classes left

Where all band discs of the surface run parallel above, a trivial side of a disc that crosses the
marks at most three times holds no vertex of the upper rim of a class left, if the disc avoids this
rim: the side would hold a rim run and with it a band disc with a curve without parallel above.

## Main results

* `PatternedComplex.Pattern.IsLeafList.apply_beside_eq_false`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

open scoped Classical in
/-- **An untouched rim of a class left is off every trivial side**, where the band discs run
parallel above and no group is collapsed into the class. The rim is seen at the sides with
negative sign above which the class has a gap while across the glued region it has none. -/
theorem IsLeafList.apply_beside_eq_false
    {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {es rs : List (C.cut P).CapRecord} (h : IsLeafList hV es rs) (hN : P.IsNormal)
    (hs : P.IsCoorientation s) (hsteady : C.HasSteadyBridges)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake) (hsep : (C.cut P).HasSeparateCaps)
    (hreg : (C.cut P).HasRegularVertices) (hclosed : (C.cut P).HasClosedMarks)
    (hdisc : ∀ A, P.IsBandDisc s A → ∀ p, A p → P.HasParallelAbove s p)
    {x : Place P.count} (hcoh : ∀ y, P.bundleSetoid x y → ¬ P.IsInwardGap s y)
    (hkept : ∀ y, P.bundleSetoid x y → cutEquiv P (.seg y) ∈ (C.cut P).keptDarts rs)
    (hrec : ∀ r ∈ rs, ∀ o ∈ r.out, (C.cut P).glue o ∉ (C.cut P).productDarts
      (P.bundleVerticals (Finset.univ.filter fun y => P.bundleSetoid x y)))
    {L : (C.cut P).Pattern} {col : Place L.count → Bool} (ht : L.IsTrivialSide col)
    (hL : L.IsDisc) (hcr : L.crossings ≤ 3)
    (hfree : ∀ q, C.kind q.1 = .glued → s q = false → P.bundleSetoid x (P.upperGap s q) →
      P.IsParallelGap (P.upperGap s q) → ¬ P.IsParallelGap (P.upperGap s (P.gluePoint q)) →
      L.count (cutEquiv P (.beside q)) = 0)
    {q : Point P.count} (hk : C.kind q.1 = .glued) (hsq : s q = false)
    (hx : P.bundleSetoid x (P.upperGap s q)) (hpar : P.IsParallelGap (P.upperGap s q))
    (hout : ¬ P.IsParallelGap (P.upperGap s (P.gluePoint q))) :
    col ⟨cutEquiv P (.beside q), 0⟩ = false := by
  by_contra htrue
  simp only [Bool.not_eq_false] at htrue
  let T : Point P.count → Prop := fun u =>
    P.IsParallelGap (P.upperGap s u) ∧ P.bundleSetoid x (P.upperGap s u)
  let F : Point P.count → Prop := P.IsFrontierSide s T
  -- a class glued within the bundle goes on
  have hglue : ∀ u, C.kind u.1 = .glued → T u → ¬ T (P.gluePoint u) →
      ¬ P.IsParallelGap (P.upperGap s (P.gluePoint u)) := fun u hku hu hg hp =>
    hg ⟨hp, Setoid.trans' _ hu.2 (Relation.EqvGen.rel _ _ ⟨hu.1, hp, .inr (.inr
      ⟨by
        cases hsu : s u
        · rw [upperGap_of_down hsu]
          exact hku
        · rw [upperGap_of_up hsu]
          exact hku,
        upperGap_gluePoint hs hku⟩)⟩)⟩
  have harc : ∀ u, T (P.arc u) ↔ T u := by
    have key : ∀ u, T u → T (P.arc u) := fun u ⟨h₁, h₂⟩ => by
      simp only [T, upperGap_arc hs h₁.isStrip]
      exact ⟨h₁.stripMate, Setoid.trans' _ h₂
        (Relation.EqvGen.rel _ _ ⟨h₁, h₁.stripMate, .inr (.inl rfl)⟩)⟩
    exact fun u => ⟨fun hu => P.arc_arc u ▸ key _ hu, key u⟩
  -- the disc avoids the whole frontier
  have hcount : ∀ u, F u → L.count (cutEquiv P (.beside u)) = 0 := fun u hu => by
    by_cases hTu : T u
    · exact hfree u hu.1 hu.2.1 hTu.2 hTu.1
        (hglue u hu.1 hTu fun e => hu.2.2 (iff_of_true hTu e))
    · have hg : T (P.gluePoint u) := by_contra fun e => hu.2.2 (iff_of_false hTu e)
      set m := P.gluePoint (P.arc u) with hm
      have hkm : C.kind m.1 = .glued := by
        rw [hm, fst_gluePoint, C.kind_glue, P.kind_arc, hu.1]
      have hTm : T m := by rwa [hm, ← P.arc_gluePoint, harc]
      have hTm' : ¬ T (P.gluePoint m) := by rwa [hm, P.gluePoint_gluePoint, harc]
      have hsm : s m = false := by
        rw [hm, hs.glue _ ((P.kind_arc u).trans hu.1), hs.arc, hu.2.1]
        rfl
      have h0 := hfree m hkm hsm hTm.2 hTm.1 (hglue m hkm hTm hTm')
      have hflip : ∀ v, L.count (cutEquiv P (.along v)) = L.count (cutEquiv P (.beside v)) :=
        fun v => by
          rw [← L.count_flip (cutEquiv P (.beside v)), cut_flip]
          simp [cutFlip]
      rw [← hflip] at h0 ⊢
      rw [← L.count_glue, cut_glue, cutGlue, if_pos hkm] at h0
      rwa [hm, P.arc_gluePoint, P.arc_arc, P.gluePoint_gluePoint] at h0
  have hqF : F q := ⟨hk, hsq, fun e => hout (e.1 ⟨hpar, hx⟩).1⟩
  obtain ⟨R, hR, hjoin, hband⟩ := exists_isRimRun_of_bundleClass hs hcoh hk hx hpar hout
  have hjoinF : ∀ {a b}, P.rimJoin F a b → (F a ↔ F b) := fun {a b} hab => by
    induction hab with
    | rel a b hab => exact iff_of_true hab.1 hab.2.1
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hrun : ∀ p ∈ R, L.count (cutEquiv P (.beside p)) = 0 ∧
      col ⟨cutEquiv P (.beside p), 0⟩ = true := fun p hp => by
    obtain ⟨o, ho, hso, hj⟩ := hjoin p hp
    obtain rfl : o = q := ho.resolve_right fun e => by
      rw [e, hs.arc, hsq] at hso
      cases hso
    exact ⟨hcount p ((hjoinF hj).1 hqF), (ht.isColouring.apply_beside_eq_of_rimJoin hs hsep hreg
      (fun _ e => e.1) (fun _ e => e.2.1) hcount hj).trans htrue⟩
  obtain ⟨A, hA, -, p, hp, hnot⟩ := h.exists_not_hasParallelAbove hN hs hsteady hseam hsep hreg
    hclosed ht hL hcr hR hrun
    (fun p hp => ⟨(hband p hp).1, (hband p hp).2.1, (hband p hp).2.2.1,
      fun e => hkept _ ((hband p hp).2.2.2 e)⟩)
    fun p hp hpg r hr o ho => by
      have hy := (hband p hp).2.2.2 hpg
      rw [show (Finset.univ.filter fun y => P.bundleSetoid (P.upperGap s p) y) =
        Finset.univ.filter fun y => P.bundleSetoid x y from Finset.filter_congr fun z _ =>
          ⟨Setoid.trans' _ hy, Setoid.trans' _ (Setoid.symm' _ hy)⟩]
      exact hrec r hr o ho
  exact hnot (hdisc A hA p hp)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
