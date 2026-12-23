import Canon.Other.Proofs.Lemmas.Braid.Word.ShiftPerm
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.LongWords
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.PlatForm

/-!
# The short-circuit normal form

A word with pairs of minima below a braid and pairs of maxima above it is a closed long word, whose
middle is a short-circuit shape: minima at the places `2j`, `2j + 1`, a braid, maxima at the
places `2j + 1`, `2j + 2`.

## Main results

* `Canon.BraidGroup.shift_mem_pureGamma`: shifted braids keep their depth.
* `Canon.SlicedTangle.exists_long_form`: plats are closed short-circuit words.
* `Canon.SlicedTangle.exists_boxShape`: a family of boxes under maxima is one of braids in
  short-circuit shape.
* `Canon.SlicedTangle.GammaChange.exists_shape`: a change by a box is one of braids in
  short-circuit shape.
-/

namespace Canon

namespace BraidGroup

variable {n N k m : ℕ}

/-- Shifted braids keep their depth in the lower central series of the pure braids. -/
theorem shift_mem_pureGamma (h : k + m ≤ N) {β : BraidGroup m} (hβ : β ∈ pureGamma n m) :
    shift k h β ∈ pureGamma n N := by
  obtain ⟨γ, hγ, rfl⟩ := hβ
  let f : pureBraidGroup m →* pureBraidGroup N :=
    ((shift k h).comp (pureBraidGroup m).subtype).codRestrict _ fun x =>
      shift_mem_pureBraidGroup h x.2
  refine ⟨f γ, ?_, rfl⟩
  exact Subgroup.lowerCentralSeries_mono (n - 1) le_top
    ((Subgroup.map_lowerCentralSeries ⊤ f (n - 1)).le (Subgroup.mem_map_of_mem f hγ))

end BraidGroup

namespace SlicedTangle

open CodeValue (Word)

variable {s t : List (TangleEnd Unit)} {g : Word} {n : ℕ}

theorem IsBraiding.exists_word (hb : IsBraiding s t g) (hn : s.length = n) :
    ∃ w : BraidWord n, braidEnds s w = t ∧ PlainIsotopic s t (braidSlices s w) g := by
  obtain ⟨m, w, hm, h₁, h₂⟩ := hb
  obtain rfl : m = n := hm.symm.trans hn
  exact ⟨w, h₁, h₂⟩

/-- The line of a short-circuit closure is pairs opened upward and a last end. -/
theorem shortCircuitLine_eq_bottom : ∀ k,
    shortCircuitLine k = pairEnds (List.replicate k upEnd) ++ [downEnd]
  | 0 => rfl
  | k + 1 => by
    simp [shortCircuitLine, shortCircuitLine_eq_bottom k, List.replicate_succ, pairEnds,
      TangleEnd.flip]

/-- The line of a short-circuit closure is a first end and pairs opened downward. -/
theorem shortCircuitLine_eq_top : ∀ k,
    shortCircuitLine k = [downEnd] ++ pairEnds (List.replicate k downEnd)
  | 0 => rfl
  | k + 1 => by
    simp [shortCircuitLine, shortCircuitLine_eq_top k, List.replicate_succ, pairEnds,
      TangleEnd.flip]

theorem shortCircuitTop_eq : ∀ k, shortCircuitTop k =
    (pairCaps (List.replicate k downEnd)).map (Slice.whisker · [downEnd] [])
  | 0 => rfl
  | k + 1 => by
    simp [shortCircuitTop, shortCircuitTop_eq k, List.replicate_succ, pairCaps, TangleEnd.flip,
      Slice.whisker, Function.comp_def]

theorem plainIsotopic_shortCircuitBottom : ∀ k,
    PlainIsotopic [downEnd] (shortCircuitLine k)
      ((pairCups (List.replicate k upEnd)).map (Slice.whisker · [] [downEnd]))
      (shortCircuitBottom k)
  | 0 => .refl rfl
  | k + 1 => by
    have h₁ := (plainIsotopic_pairCups_append [upEnd] (List.replicate k upEnd)).whisker
      [] [downEnd]
    have h₂ := (PlainIsotopic.refl (w := [(⟨[], .cup downEnd, [downEnd]⟩ :
        Slice Unit (NoCoupon Unit))]) (t := [downEnd, upEnd, downEnd])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip] :
        IsPath [downEnd] _ _)).append
      (((plainIsotopic_shortCircuitBottom k).whisker [downEnd, upEnd] []).cast
        (s' := [downEnd, upEnd, downEnd]) (t' := shortCircuitLine (k + 1)) (by simp)
        (by simp [shortCircuitLine]))
    simp [pairCups, pairEnds, TangleEnd.flip, List.replicate_succ, shortCircuitBottom,
      shortCircuitLine, shortCircuitLine_eq_bottom, Slice.whisker, Function.comp_def] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- Pairs of minima, anything, and at least one pair of maxima make a closed long word in
short-circuit shape, with fixed braidings on both sides of what was in the middle. -/
theorem exists_long_form (j : ℕ) :
    ∃ b e : Word,
      IsBraiding (shortCircuitLine (j + 1))
        ([downEnd] ++ pairEnds (List.replicate (j + 1) upEnd)) b ∧
      IsBraiding ([downEnd] ++ pairEnds (List.replicate (j + 1) downEnd))
        (shortCircuitLine (j + 1)) e ∧
      ∀ g, IsPath (pairEnds (List.replicate (j + 1) upEnd)) g
          (pairEnds (List.replicate (j + 1) downEnd)) →
        PlainIsotopic [] []
          (pairCups (List.replicate (j + 1) upEnd) ++
            (g ++ pairCaps (List.replicate (j + 1) downEnd)))
          (closeLong (shortCircuitBottom (j + 1) ++
            ((b ++ (g.map (Slice.whisker · [downEnd] []) ++ e)) ++ shortCircuitTop (j + 1)))) := by
  set D := pairEnds (List.replicate j downEnd) with hD
  set U := pairEnds (List.replicate (j + 1) upEnd) with hU
  let x : Word := braidWord true [downEnd, upEnd] [downEnd] ++
    [⟨[downEnd], .crossing downEnd upEnd true, []⟩]
  have hx : IsBraiding [downEnd, upEnd, downEnd] [downEnd, upEnd, downEnd] x := by
    have h₁ := isBraiding_braidWord true [downEnd, upEnd] [downEnd]
    have h₂ := (isBraiding_crossing downEnd upEnd true).whisker [downEnd] []
    simp only [List.cons_append, List.nil_append] at h₁ h₂
    simpa [x, Slice.whisker] using h₁.append h₂
  have eT : [downEnd] ++ pairEnds (List.replicate (j + 1) downEnd) =
      [downEnd, upEnd, downEnd] ++ D := by
    simp [hD, List.replicate_succ, pairEnds, TangleEnd.flip]
  refine ⟨braidWord true U [downEnd], x.map (Slice.whisker · [] D), ?_, ?_, fun g hg => ?_⟩
  · rw [shortCircuitLine_eq_bottom, ← hU]
    exact isBraiding_braidWord true U [downEnd]
  · rw [shortCircuitLine_eq_top, eT]
    simpa using hx.whisker [] D
  have pU : IsPath [] (pairCups (List.replicate (j + 1) upEnd)) U := isPath_pairCups _
  have pg : IsPath U g ([upEnd, downEnd] ++ D) := by
    simpa [hD, List.replicate_succ, pairEnds, TangleEnd.flip] using hg
  have pK : IsPath ([upEnd, downEnd] ++ D)
      ((pairCaps (List.replicate j downEnd)).map (Slice.whisker · [upEnd, downEnd] []))
      [upEnd, downEnd] := by
    simpa using (isPath_pairCaps (List.replicate j downEnd)).whisker [upEnd, downEnd] []
  have pY := pU.append (pg.append pK)
  -- the lowest maximum is the arc round the left
  have pcu : IsPath (Coupon := NoCoupon Unit) [] [⟨[], .cup upEnd, []⟩] [upEnd, downEnd] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have pau : IsPath (Coupon := NoCoupon Unit) [upEnd, downEnd] [⟨[], .cap upEnd, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have pz : IsPath (Coupon := NoCoupon Unit) [upEnd, downEnd, upEnd, downEnd]
      [⟨[upEnd], .cap downEnd, [downEnd]⟩] [upEnd, downEnd] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have z := ((((WordIsotopic.of_move (s := [upEnd]) (t := [upEnd])
    (Or.inl (Move.zigzagRight (Coupon := NoCoupon Unit) upEnd))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]) rfl
    ).whisker [] [downEnd]).cast (s' := [upEnd, downEnd]) (t' := [upEnd, downEnd]) (by simp)
      (by simp)).appendRight pau).appendLeft pY |>.plain
  have c := ((((wordIsotopic_comm pcu pY []).plain).cast (s' := [])
    (t' := [upEnd, downEnd, upEnd, downEnd]) (by simp) (by simp)).append (.refl pz)).append
      (.refl pau)
  -- the next one turns into the maximum of the short-circuit closure
  have pcd : IsPath (Coupon := NoCoupon Unit) [downEnd, upEnd] [⟨[], .cap downEnd, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have n₁ := (wordIsotopic_braidWord_natural_left true [downEnd] pcd).plain
  have t₁ := (((CodeValue.plainIsotopic_crossing_cap upEnd true).symm.whisker [downEnd] []).cast
    (s' := [downEnd, downEnd, upEnd]) (t' := [downEnd]) (by simp [TangleEnd.flip]) (by simp))
  have top : PlainIsotopic [downEnd, upEnd, downEnd] [downEnd]
      [⟨[], .cap downEnd, [downEnd]⟩] (x ++ [⟨[downEnd], .cap upEnd, []⟩]) := by
    have h₂ := (PlainIsotopic.refl
      (isPath_braidWord (Coupon := NoCoupon Unit) true [downEnd, upEnd] [downEnd])).append t₁
    simp [x, TangleEnd.flip, Slice.whisker] at n₁ h₂ ⊢
    exact n₁.trans h₂
  have k₁ :=
    (wordIsotopic_comm hx.isPath (isPath_pairCaps (List.replicate j downEnd)) []).symm.plain
  have pA : IsPath [downEnd]
      ((pairCups (List.replicate (j + 1) upEnd)).map (Slice.whisker · [downEnd] []))
      (downEnd :: U) := by
    simpa using pU.whisker [downEnd] []
  have pG : IsPath (downEnd :: U) (g.map (Slice.whisker · [downEnd] []))
      ([downEnd, upEnd, downEnd] ++ D) := by
    simpa using pg.whisker [downEnd] []
  have pT : IsPath [downEnd, upEnd, downEnd]
      [(⟨[downEnd], .cap upEnd, []⟩ : Slice Unit (NoCoupon Unit))] [downEnd] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have pK' : IsPath ([downEnd, upEnd, downEnd] ++ D)
      ((pairCaps (List.replicate j downEnd)).map
        (Slice.whisker · [downEnd, upEnd, downEnd] [])) [downEnd, upEnd, downEnd] := by
    simpa using (isPath_pairCaps (List.replicate j downEnd)).whisker
      [downEnd, upEnd, downEnd] []
  have n₂ := (wordIsotopic_braidWord_natural_left true [downEnd] pU).plain.symm
  have n₃ := (plainIsotopic_shortCircuitBottom (j + 1)).append
    (.refl (t := downEnd :: U) (w := braidWord true U [downEnd]) (by
      rw [shortCircuitLine_eq_bottom, ← hU]
      exact isPath_braidWord true U [downEnd]))
  have m₁ := (PlainIsotopic.refl pA).append ((PlainIsotopic.refl pG).append
    ((PlainIsotopic.refl pK').append top))
  have m₂ := (PlainIsotopic.refl pA).append ((PlainIsotopic.refl pG).append
    ((k₁.cast (s' := [downEnd, upEnd, downEnd] ++ D) (t' := [downEnd, upEnd, downEnd])
      (by simp [hD]) (by simp)).append (.refl pT)))
  have pX : IsPath ([downEnd, upEnd, downEnd] ++ D) (x.map (Slice.whisker · [] D))
      ([downEnd, upEnd, downEnd] ++ D) := by
    simpa using hx.isPath.whisker [] D
  have pTail := pG.append ((pX.append pK').append pT)
  simp only [List.nil_append, List.singleton_append, braidWord_nil_left] at n₂ n₃
  have m₃ := (n₂.trans n₃).append (.refl pTail)
  rw [shortCircuitTop_eq (j + 1)]
  simp only [List.replicate_succ (n := j), pairCaps, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, Slice.whisker, List.nil_append,
    List.append_nil, List.cons_append, List.append_assoc,
    TangleEnd.flip, Bool.not_false, Bool.not_true, List.map_id'] at z c m₁ m₂ m₃ ⊢
  have hℓ := m₁.trans (m₂.trans m₃)
  have hC := plainIsotopic_closeLong hℓ
  simp only [closeLong, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, Slice.whisker, List.nil_append,
    List.append_nil, List.cons_append, List.append_assoc] at hC ⊢
  exact z.symm.trans (c.symm.trans hC)

/-- A pure braid box under maxima becomes one between two fixed braids in short-circuit shape;
the braids on the line need not be pure yet, but keep it. -/
theorem exists_boxShape {as : List (TangleEnd Unit)} {X : Word} (hX : IsPath [] X (pairEnds as))
    (hne : ¬ PlainIsotopic [] [] (X ++ pairCaps as) []) :
    ∃ (k : ℕ) (hk : 1 + 2 * as.length ≤ 2 * k + 1) (p q : BraidWord (2 * k + 1)),
      ∀ c : BraidWord (2 * as.length), BraidGroup.ofWord c ∈ BraidGroup.pureBraidGroup _ →
        braidEnds (shortCircuitLine k) (q ++ (shiftWord 1 hk c ++ p)) = shortCircuitLine k ∧
        PlainIsotopic [] [] (X ++ (braidSlices (pairEnds as) c ++ pairCaps as))
          (closeLong (shortCircuitWord (q ++ (shiftWord 1 hk c ++ p)))) := by
  obtain ⟨ds, es, g, hg, i, i'⟩ := exists_platForm_box hX
  have hlen : ds.length = as.length + es.length := by
    obtain ⟨m, u, hm, he, -⟩ := hg
    have := congrArg List.length he
    simp at this
    omega
  obtain ⟨j, hj⟩ : ∃ j, as.length + es.length = j + 1 := by
    refine ⟨as.length + es.length - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero ?_)).symm⟩
    intro h0
    obtain rfl : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : es = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    obtain rfl : ds = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    obtain ⟨m, u, hm, he, iu⟩ := hg
    obtain rfl : m = 0 := hm.symm
    obtain rfl : u = [] := List.eq_nil_iff_forall_not_mem.2 fun l _ => l.1.elim0
    refine hne (i.trans ?_)
    simpa [pairCups, pairCaps, braidSlices, pairEnds] using iu.symm
  obtain ⟨hi, hA⟩ := exists_absorbed_replicate downEnd (as ++ es)
  obtain ⟨lo, hd⟩ := exists_absorbedBelow_replicate upEnd ds
  rw [List.length_append, hj] at hA
  rw [hlen, hj] at hd
  obtain ⟨lo', hlo', hll', -⟩ := hd.1.exists_inverse
  obtain ⟨b, e, hb, he, hlong⟩ := exists_long_form j
  have cups : PlainIsotopic [] (pairEnds ds) (pairCups ds)
      (pairCups (List.replicate (j + 1) upEnd) ++ lo') := by
    have h₁ := (PlainIsotopic.refl (isPath_pairCups ds)).append hll'.symm
    have h₂ := hd.2.append (.refl hlo'.isPath)
    simp only [List.append_nil, List.append_assoc] at h₁ h₂
    exact h₁.trans h₂
  -- the braidings below and above the box
  have hN : (shortCircuitLine (j + 1)).length = 2 * (j + 1) + 1 := length_shortCircuitLine _
  have hlower : IsBraiding (shortCircuitLine (j + 1)) ([downEnd] ++ pairEnds (as ++ es))
      (b ++ (lo' ++ g).map (Slice.whisker · [downEnd] [])) := by
    refine hb.append ?_
    simpa using (hlo'.append hg).whisker [downEnd] []
  have hupper : IsBraiding ([downEnd] ++ pairEnds (as ++ es)) (shortCircuitLine (j + 1))
      (hi.map (Slice.whisker · [downEnd] []) ++ e) := by
    refine IsBraiding.append ?_ he
    simpa using hA.1.whisker [downEnd] []
  obtain ⟨p, hp, ip⟩ := hlower.exists_word hN
  obtain ⟨q, hq, iq⟩ := hupper.exists_word (n := 2 * (j + 1) + 1) (by simp; omega)
  have hk : [downEnd].length + 2 * as.length ≤ 2 * (j + 1) + 1 := by simp; omega
  have eA : [downEnd] ++ pairEnds (as ++ es) = [downEnd] ++ (pairEnds as ++ pairEnds es) := by
    rw [pairEnds_append]
  refine ⟨j + 1, hk, p, q, fun c hc => ?_⟩
  have hcp : BraidGroup.ofWord (shiftWord [downEnd].length hk c) ∈
      BraidGroup.pureBraidGroup (2 * (j + 1) + 1) := by
    rw [ofWord_shiftWord]
    exact BraidGroup.shift_mem_pureBraidGroup hk hc
  have hce : braidEnds ([downEnd] ++ pairEnds (as ++ es)) (shiftWord [downEnd].length hk c) =
      [downEnd] ++ pairEnds (as ++ es) :=
    braidEnds_of_pure (by simp; omega) hcp
  have hcs : braidSlices (Coupon := NoCoupon Unit) ([downEnd] ++ pairEnds (as ++ es))
      (shiftWord [downEnd].length hk c) =
      ((braidSlices (pairEnds as) c).map (Slice.whisker · [] (pairEnds es))).map
        (Slice.whisker · [downEnd] []) := by
    rw [eA, braidSlices_shiftWord (length_pairEnds as) hk, map_whisker_map_whisker]
    simp
  change braidEnds _ (q ++ (shiftWord [downEnd].length hk c ++ p)) = _ ∧ PlainIsotopic [] [] _
    (closeLong (shortCircuitWord (q ++ (shiftWord [downEnd].length hk c ++ p))))
  refine ⟨by rw [braidEnds_append, braidEnds_append, hp, hce, hq], ?_⟩
  have pc : IsPath (pairEnds as) (braidSlices (Coupon := NoCoupon Unit) (pairEnds as) c)
      (pairEnds as) :=
    (isPath_braidSlices (Coupon := NoCoupon Unit) (pairEnds as) c).trans_eq
      (braidEnds_of_pure (length_pairEnds as) hc)
  have pB := isPath_shortCircuitBottom (j + 1)
  have pT := isPath_shortCircuitTop (j + 1)
  have pc' : IsPath (Coupon := NoCoupon Unit) (pairEnds (as ++ es))
      ((braidSlices (pairEnds as) c).map (Slice.whisker · [] (pairEnds es)))
      (pairEnds (as ++ es)) := by
    simpa [pairEnds_append] using pc.whisker [] (pairEnds es)
  have h₁ := (i' _ pc).trans (cups.append ((PlainIsotopic.refl hg.isPath).append
    ((PlainIsotopic.refl pc').append hA.2.symm)))
  have pg := (hlo'.append hg).isPath.append (pc'.append hA.1.isPath)
  have h₂ := hlong _ pg
  have icq := (PlainIsotopic.refl ((isPath_braidSlices (Coupon := NoCoupon Unit)
    ([downEnd] ++ pairEnds (as ++ es)) (shiftWord [downEnd].length hk c)).trans_eq hce)).append iq
  have hl := ((PlainIsotopic.refl pB).append ((ip.append icq).append (.refl pT))).symm
  rw [hcs] at hl
  have h₃ := plainIsotopic_closeLong hl
  rw [shortCircuitWord, braidSlices_append, braidSlices_append, braidEnds_append, hp, hce, hcs]
  simp only [closeLong, List.map_append,
    List.cons_append, List.nil_append, List.append_assoc] at h₁ h₂ h₃ ⊢
  simp only [List.map_map, Function.comp_def, Slice.whisker_whisker] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- A change by a pure braid box is a change of a braid in short-circuit shape; the braid need
not be pure yet, but keeps the line. -/
theorem GammaChange.exists_shape {v v' : Word} (h : GammaChange n v v')
    (hne : ¬ PlainIsotopic [] [] v []) :
    ∃ (k : ℕ) (x x' : BraidWord (2 * k + 1)),
      braidEnds (shortCircuitLine k) x = shortCircuitLine k ∧
      braidEnds (shortCircuitLine k) x' = shortCircuitLine k ∧
      BraidGroup.ofWord x * (BraidGroup.ofWord x')⁻¹ ∈ BraidGroup.pureGamma n (2 * k + 1) ∧
      PlainIsotopic [] [] v (closeLong (shortCircuitWord x)) ∧
      PlainIsotopic [] [] v' (closeLong (shortCircuitWord x')) := by
  obtain ⟨as, X, c, hX, hc, hv, hv'⟩ := h
  obtain ⟨k, hk, p, q, hbox⟩ := exists_boxShape hX fun e => hne (hv.trans e)
  obtain ⟨h₀, i₀⟩ := hbox [] (one_mem _)
  obtain ⟨h₁, i₁⟩ := hbox c (pureGamma_le_pure _ _ hc)
  refine ⟨k, q ++ p, q ++ (shiftWord 1 hk c ++ p), h₀, h₁, ?_, hv.trans i₀, hv'.trans i₁⟩
  have := (pureGamma_normal n (2 * k + 1)).conj_mem _
    (inv_mem (BraidGroup.shift_mem_pureGamma hk hc)) (BraidGroup.ofWord q)
  simpa [mul_assoc, ofWord_shiftWord] using this

end SlicedTangle

end Canon
