import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.MarkRules
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BottomTangleColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandCable

/-!
# Closed braids as plats

Nested minima are minima side by side under one fixed braid, and nested maxima absorb that braid.
So the closure of a coloured braid word is plain isotopic to minima side by side, a braid and
maxima side by side, the braid moving the upward ends as the word does and keeping the downward
ones.

## Main definitions

* `Canon.BottomTangleDiagram.colouredCaps`: maxima side by side over pairs of coloured ends.
* `Canon.BottomTangleDiagram.nestWord`: the braid from pairs of ends to nested pairs.

## Main results

* `Canon.BottomTangleDiagram.exists_plat_closure`
-/

namespace Canon.BottomTangleDiagram

open SlicedTangle hiding pairEnds
open BraidWord (upEnds wordSlices topColours letterSlice coloursAbove)

variable {κ κ' : Type} {n k : ℕ}

/-- Maxima side by side over pairs of ends, the pair `i` of the colour `c i`. -/
def colouredCaps : ∀ {k : ℕ}, (Fin k → κ) → List (Slice κ (NoCoupon κ))
  | 0, _ => []
  | _ + 1, c => (colouredCaps (Fin.tail c)).map (Slice.whisker · [(c 0, false), (c 0, true)] []) ++
      [⟨[], .cap (c 0, false), []⟩]

theorem isPath_colouredCaps : ∀ {k : ℕ} (c : Fin k → κ), IsPath (pairEnds c) (colouredCaps c) []
  | 0, _ => rfl
  | _ + 1, c => by
    have h := (isPath_colouredCaps (Fin.tail c)).whisker [(c 0, false), (c 0, true)] []
    simp only [List.append_nil] at h
    exact h.append (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
      TangleEnd.flip])

/-- New colours for the ends go through a braid word. -/
theorem map_braidEnds_ends (F : TangleEnd κ → TangleEnd κ') (s : List (TangleEnd κ)) :
    ∀ w : BraidWord n, braidEnds (s.map F) w = (braidEnds s w).map F
  | [] => rfl
  | l :: w => by
    have h : ∀ (t : List (TangleEnd κ)) (i : ℕ), swapAt (t.map F) i = (swapAt t i).map F := by
      intro t
      induction t with
      | nil => intro i; cases i <;> rfl
      | cons a r ih =>
        intro i
        rcases i with _ | i
        · cases r <;> rfl
        · simp [swapAt, ih]
    simp [braidEnds, map_braidEnds_ends F s w, h]

/-- A braid word that keeps a line without repetitions is pure. -/
theorem mem_pure_of_braidEnds {s : List (TangleEnd κ)} (hs : s.length = n) (hd : s.Nodup)
    {w : BraidWord n} (hw : braidEnds s w = s) :
    BraidGroup.ofWord w ∈ BraidGroup.pureBraidGroup n := by
  refine MonoidHom.mem_ker.2 (Equiv.ext fun p => Fin.ext ?_)
  have h := getElem?_braidEnds s hs w p
  rw [hw, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.some.injEq, hd.getElem_inj_iff] at h
  simpa using h

/-- The slices of a word of coloured upward strands are those of the reversed word on their
line. -/
theorem braidSlices_upEnds : ∀ (c : Fin (n + 1) → κ) (w : BraidWord (n + 1)),
    braidEnds (upEnds c) (w.reverse : BraidWord (n + 1)) = upEnds (topColours c w) ∧
      braidSlices (Coupon := NoCoupon κ) (upEnds c) (w.reverse : BraidWord (n + 1)) =
        wordSlices c w
  | c, [] => ⟨rfl, rfl⟩
  | c, l :: w => by
    set L := (upEnds c).take l.1 with hL
    set R := (upEnds c).drop (l.1 + 2) with hR
    have hlen : L.length = l.1 := by
      simp [L, BraidWord.upEnds_eq_ofFn]
      omega
    have hs : upEnds c = L ++ (c l.1.castSucc, true) :: (c l.1.succ, true) :: R := by
      simpa [letterSlice, Slice.src, Generator.src, L, R] using
        (BraidWord.src_letterSlice (Coupon := NoCoupon κ) c l).symm
    have ht : upEnds (coloursAbove c l.1) =
        L ++ (c l.1.succ, true) :: (c l.1.castSucc, true) :: R := by
      simpa [letterSlice, Slice.tgt, Generator.tgt, L, R] using
        (BraidWord.tgt_letterSlice (Coupon := NoCoupon κ) c l).symm
    have he : swapAt (upEnds c) l.1 = upEnds (coloursAbove c l.1) := by
      have := swapAt_append_left L ((c l.1.castSucc, true) :: (c l.1.succ, true) :: R) 0
      simp only [hlen, Nat.add_zero, ← hs] at this
      rw [this, ht]
      rfl
    have hc : crossingAt (Coupon := NoCoupon κ) (upEnds c) l.1 l.2 = [letterSlice c l] := by
      have := crossingAt_append_left (Coupon := NoCoupon κ) L
        ((c l.1.castSucc, true) :: (c l.1.succ, true) :: R) 0 l.2
      simp only [hlen, Nat.add_zero, ← hs] at this
      simp [this, crossingAt, letterSlice, Slice.whisker, L, R]
    obtain ⟨h₁, h₂⟩ := braidSlices_upEnds (coloursAbove c l.1) w
    rw [List.reverse_cons, braidEnds_append, braidSlices_append]
    simp only [braidEnds, braidSlices, he, hc, List.nil_append]
    exact ⟨h₁, by rw [h₂]; rfl⟩

/-- The braid from `k` pairs of ends to `k` nested pairs: the first pair is turned, and its
downward end passes to the far right. -/
def nestWord : ∀ k : ℕ, BraidWord (2 * k)
  | 0 => []
  | k + 1 => shiftWord 1 (by omega) (nestWord k) ++
      ((blockWord 1 (2 * k) (by omega) false).reverse ++ [(⟨0, by omega⟩, true)])

theorem length_pairEnds : ∀ {k : ℕ} (c : Fin k → κ), (pairEnds c).length = 2 * k
  | 0, _ => rfl
  | k + 1, c => by
    show (_ :: _ :: _ : List (TangleEnd κ)).length = _
    simp [length_pairEnds fun i => c i.succ]
    omega

/-- The braid carries pairs to nested pairs, which are absorbed by nested minima and maxima. -/
theorem nestWord_spec : ∀ {k : ℕ} (c : Fin k → κ),
    braidEnds (pairEnds c) (nestWord k) = upEnds c ++ dualEnds (upEnds c) ∧
      PlainIsotopic [] (upEnds c ++ dualEnds (upEnds c))
        (colouredArcs c 0 ++ braidSlices (pairEnds c) (nestWord k)) (cupsWord (upEnds c)) ∧
      PlainIsotopic (pairEnds c) []
        (braidSlices (pairEnds c) (nestWord k) ++ capsWord (upEnds c)) (colouredCaps c)
  | 0, _ => ⟨rfl, .refl rfl, .refl rfl⟩
  | k + 1, c => by
    obtain ⟨he, hb, ht⟩ := nestWord_spec (Fin.tail c)
    have hr : (pairEnds (Fin.tail c)).length = 2 * k := length_pairEnds _
    set r := pairEnds (Fin.tail c) with hr'
    set u : TangleEnd κ := (c 0, true)
    set d : TangleEnd κ := (c 0, false)
    set m := upEnds (Fin.tail c) ++ dualEnds (upEnds (Fin.tail c)) with hm
    have hp : pairEnds c = d :: u :: r := rfl
    -- the three steps of the word
    have s₀ : braidEnds (d :: u :: r) [((⟨0, by omega⟩ : Fin (2 * (k + 1) - 1)), true)] =
        u :: d :: r ∧ braidSlices (Coupon := NoCoupon κ) (d :: u :: r)
          [((⟨0, by omega⟩ : Fin (2 * (k + 1) - 1)), true)] = [⟨[], .crossing d u true, r⟩] :=
      ⟨rfl, rfl⟩
    obtain ⟨e₁, b₁⟩ := braidSlices_reverse_blockWord (M := 2 * (k + 1))
      (Coupon := NoCoupon κ) false d r [u] [] (by simp [hr]; omega)
    simp only [List.append_nil, List.cons_append, List.nil_append, List.length_singleton] at e₁ b₁
    have hk : ([u] : List (TangleEnd κ)).length + 2 * k ≤ 2 * (k + 1) := by simp; omega
    have e₂ := braidEnds_shiftWord (l := [u]) (r := [d]) hr hk (nestWord k)
    have b₂ := braidSlices_shiftWord (Coupon := NoCoupon κ) (l := [u]) (r := [d]) hr hk
      (nestWord k)
    simp only [List.length_singleton, List.cons_append, List.nil_append] at e₂ b₂
    have hE : braidEnds (pairEnds c) (nestWord (k + 1)) = u :: (m ++ [d]) := by
      simp only [nestWord, braidEnds_append, hp, s₀.1]
      simp only [hr] at e₁
      rw [e₁, e₂, he]
    have hS : braidSlices (Coupon := NoCoupon κ) (pairEnds c) (nestWord (k + 1)) =
        [⟨[], .crossing d u true, r⟩] ++ ((braidWord false [d] r).map (Slice.whisker · [u] []) ++
          (braidSlices r (nestWord k)).map (Slice.whisker · [u] [d])) := by
      simp only [nestWord, braidSlices_append, braidEnds_append, hp, s₀.1, s₀.2]
      simp only [hr] at e₁ b₁
      rw [b₁, e₁, b₂, List.append_assoc]
    have hline : upEnds c ++ dualEnds (upEnds c) = u :: (m ++ [d]) := by
      rw [show upEnds c = u :: upEnds (Fin.tail c) from rfl, dualEnds_cons]
      simp [hm, u, d, TangleEnd.flip]
    refine ⟨hE.trans hline.symm, ?_, ?_⟩
    · -- the first minimum is turned, the others move to its right
      have pA := isPath_colouredArcs (Fin.tail c) 0
      rw [← hr'] at pA
      have pcup : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup u, []⟩] [u, d] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, u, d, TangleEnd.flip]
      have pd : IsPath (Coupon := NoCoupon κ) [] [⟨[], .cup d, []⟩] [d, u] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, u, d, TangleEnd.flip]
      have pX : IsPath (Coupon := NoCoupon κ) [d, u] [⟨[], .crossing d u true, []⟩] [u, d] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have pR : IsPath (Coupon := NoCoupon κ) (u :: d :: r)
          ((braidWord false [d] r).map (Slice.whisker · [u] [])) (u :: (r ++ [d])) := by
        simpa using (isPath_braidWord false [d] r).whisker [u] []
      have pW : IsPath (Coupon := NoCoupon κ) (u :: (r ++ [d]))
          ((braidSlices r (nestWord k)).map (Slice.whisker · [u] [d])) (u :: (m ++ [d])) := by
        simpa [← he] using (isPath_braidSlices r (nestWord k)).whisker [u] [d]
      -- crossing below the other minima
      have c₁ := ((wordIsotopic_comm pX pA []).symm.appendLeft pd).appendRight
        (pR.append pW) |>.plain
      have t : PlainIsotopic [] [u, d] [⟨[], .cup d, []⟩, ⟨[], .crossing d u true, []⟩]
          [⟨[], .cup u, []⟩] := Marked.plainIsotopic_cup_turn d true
      have c₂ := t.append (.refl (w := (colouredArcs (Fin.tail c) 0).map
        (Slice.whisker · [u, d] []) ++ ((braidWord false [d] r).map (Slice.whisker · [u] []) ++
          (braidSlices r (nestWord k)).map (Slice.whisker · [u] [d]))) (t := u :: (m ++ [d]))
        (IsPath.append (t := u :: d :: r) (by simpa using pA.whisker [u, d] []) (pR.append pW)))
      -- the others pass under the downward end
      have c₃ := ((PlainIsotopic.refl pcup).append
        (((wordIsotopic_braidWord_natural_right false [d] pA).plain.whisker [u] []).cast
          (s' := [u, d]) (t' := u :: (r ++ [d])) (by simp) (by simp))).append (.refl pW)
      have c₄ := (PlainIsotopic.refl pcup).append
        ((hb.whisker [u] [d]).cast (s' := [u, d]) (t' := u :: (m ++ [d])) (by simp) (by simp))
      have harc : colouredArcs c 0 = [⟨[], .cup d, []⟩] ++
          (colouredArcs (Fin.tail c) 0).map (Slice.whisker · [d, u] []) := by
        simp [colouredArcs, colouredArc, d, u, Pi.zero_def]
        rfl
      have hcups : cupsWord (Coupon := NoCoupon κ) (upEnds c) = [⟨[], .cup u, []⟩] ++
          (cupsWord (upEnds (Fin.tail c))).map (Slice.whisker · [u] [d]) := rfl
      refine PlainIsotopic.cast ?_ rfl hline.symm
      rw [hS, harc, hcups]
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
        Slice.whisker, braidWord_nil_right, List.nil_append,
        List.append_nil, List.cons_append, List.append_assoc] at c₁ c₂ c₃ c₄ ⊢
      exact c₁.trans (c₂.trans (c₃.trans c₄))
    · -- the others come back, and the turn is absorbed
      have pC := isPath_colouredCaps (Fin.tail c)
      rw [← hr'] at pC
      have pX : IsPath (Coupon := NoCoupon κ) (d :: u :: r) [⟨[], .crossing d u true, r⟩]
          (u :: d :: r) := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have pX' : IsPath (Coupon := NoCoupon κ) [d, u] [⟨[], .crossing d u true, []⟩] [u, d] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have pcap : IsPath (Coupon := NoCoupon κ) [u, d] [⟨[], .cap u, []⟩] [] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, u, d, TangleEnd.flip]
      have pR : IsPath (Coupon := NoCoupon κ) (u :: d :: r)
          ((braidWord false [d] r).map (Slice.whisker · [u] [])) (u :: (r ++ [d])) := by
        simpa using (isPath_braidWord false [d] r).whisker [u] []
      have t₁ := (PlainIsotopic.refl (pX.append pR)).append
        (((ht.whisker [u] [d]).cast (s' := u :: (r ++ [d])) (t' := [u, d]) (by simp)
          (by simp)).append (.refl pcap))
      have t₂ := (PlainIsotopic.refl pX).append
        ((((wordIsotopic_braidWord_natural_right false [d] pC).plain.symm.whisker [u] []).cast
          (s' := u :: d :: r) (t' := [u, d]) (by simp) (by simp)).append (.refl pcap))
      have t₃ := ((wordIsotopic_comm pX' pC []).appendRight pcap).plain
      have t₄ := (PlainIsotopic.refl (t := [d, u]) (w := (colouredCaps (Fin.tail c)).map
        (Slice.whisker · [d, u] [])) (s := d :: u :: r) (by simpa using pC.whisker [d, u] [])).append
        (CodeValue.plainIsotopic_crossing_cap u true)
      have hcaps : capsWord (Coupon := NoCoupon κ) (upEnds c) =
          (capsWord (upEnds (Fin.tail c))).map (Slice.whisker · [u] [d]) ++
            [⟨[], .cap u, []⟩] := rfl
      rw [hS, hcaps, hp, show colouredCaps c = (colouredCaps (Fin.tail c)).map
        (Slice.whisker · [d, u] []) ++ [⟨[], .cap d, []⟩] from rfl]
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
        Slice.whisker, braidWord_nil_right, List.nil_append,
        List.append_nil, List.cons_append, List.append_assoc, TangleEnd.flip, Bool.not_true,
        u, d] at t₁ t₂ t₃ t₄ ⊢
      exact t₁.trans (t₂.trans (t₃.trans t₄))

/-- Pairs of ends, the downward end of the pair `j` of the colour `d j`, the upward one of the
colour `c j`. -/
def mixedEnds (d c : Fin k → κ) : List (TangleEnd κ) :=
  (pairEnds (_root_.id : Fin k → Fin k)).map fun e => (if e.2 then c e.1 else d e.1, e.2)

theorem length_mixedEnds (d c : Fin k → κ) : (mixedEnds d c).length = 2 * k := by
  simp [mixedEnds, length_pairEnds]

theorem map_pairEnds_ends (G : TangleEnd κ' → TangleEnd κ) : ∀ {k : ℕ} (e : Fin k → κ')
    (c : Fin k → κ), (∀ j b, G (e j, b) = (c j, b)) → (pairEnds e).map G = pairEnds c
  | 0, _, _, _ => rfl
  | k + 1, e, c, h => by
    simp [pairEnds, h, map_pairEnds_ends G (fun i => e i.succ) (fun i => c i.succ)
      fun j b => h j.succ b]

theorem mixedEnds_self (c : Fin k → κ) : mixedEnds c c = pairEnds c :=
  map_pairEnds_ends _ _ _ fun j b => by simp

theorem nodup_pairEnds : ∀ {k : ℕ} {c : Fin k → κ}, Function.Injective c → (pairEnds c).Nodup
  | 0, _, _ => List.nodup_nil
  | k + 1, c, hc => by
    have hmem : ∀ {k : ℕ} (e : Fin k → κ) (x : TangleEnd κ), x ∈ pairEnds e → ∃ j, x.1 = e j := by
      intro k
      induction k with
      | zero => simp [pairEnds]
      | succ k ih =>
        intro e x hx
        simp only [pairEnds, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact ⟨0, rfl⟩
        · exact ⟨0, rfl⟩
        · obtain ⟨j, hj⟩ := ih _ _ hx
          exact ⟨j.succ, hj⟩
    have h : ∀ b, (c 0, b) ∉ pairEnds (fun i : Fin k => c i.succ) := fun b hb => by
      obtain ⟨j, hj⟩ := hmem _ _ hb
      exact Fin.succ_ne_zero j (hc hj).symm
    have := nodup_pairEnds (c := fun i : Fin k => c i.succ) (hc.comp (Fin.succ_injective _))
    simp [pairEnds, h, this]

theorem map_upEnds_ends (G : TangleEnd κ' → TangleEnd κ) (e : Fin k → κ') (c : Fin k → κ)
    (h : ∀ j, G (e j, true) = (c j, true)) : (upEnds e).map G = upEnds c := by
  simp [BraidWord.upEnds_eq_ofFn, List.map_ofFn, Function.comp_def, h]

/-- The braid to nested pairs takes the upward ends to the left and the downward ones to the
right. -/
theorem braidEnds_nestWord (d c : Fin k → κ) :
    braidEnds (mixedEnds d c) (nestWord k) = upEnds c ++ dualEnds (upEnds d) := by
  rw [mixedEnds, map_braidEnds_ends, (nestWord_spec _).1, List.map_append,
    map_upEnds_ends _ _ c fun j => by simp]
  simp [dualEnds, BraidWord.upEnds_eq_ofFn, List.map_ofFn, List.map_reverse, Function.comp_def,
    TangleEnd.flip]

/-- **Closed braids are plats.** A closed coloured braid word is minima side by side, a braid and
maxima side by side; the braid moves the upward ends of the pairs as the word does and keeps the
downward ones. -/
theorem exists_plat_closure (w : BraidWord (n + 1)) :
    ∃ g : BraidWord (2 * (n + 1)),
      (∀ {α : Type} (d c : Fin (n + 1) → α),
          braidEnds (mixedEnds d c) g = mixedEnds d (topColours c w)) ∧
      ∀ c : Fin (n + 1) → κ, topColours c w = c →
        PlainIsotopic [] [] (cupsWord (upEnds c) ++
            ((wordSlices c w).map (Slice.whisker · [] (dualEnds (upEnds c))) ++
              capsWord (upEnds c)))
          (colouredArcs c 0 ++ (braidSlices (pairEnds c) g ++ colouredCaps c)) := by
  obtain ⟨V, hV⟩ := BraidGroup.ofWord_surjective (BraidGroup.ofWord (nestWord (n + 1)))⁻¹
  have hVN : BraidGroup.ofWord (V ++ nestWord (n + 1)) =
      BraidGroup.ofWord ([] : BraidWord (2 * (n + 1))) := by simp [hV]
  have hk : ([] : List (TangleEnd κ)).length + (n + 1) ≤ 2 * (n + 1) := by
    rw [List.length_nil]; omega
  let W : BraidWord (2 * (n + 1)) := shiftWord 0 (by omega) (w.reverse : BraidWord (n + 1))
  have hW : ∀ {α : Type} (d c : Fin (n + 1) → α),
      braidEnds (upEnds c ++ dualEnds (upEnds d)) W =
        upEnds (topColours c w) ++ dualEnds (upEnds d) := fun d c => by
    have := braidEnds_shiftWord (l := []) (r := dualEnds (upEnds d))
      (show (upEnds c).length = n + 1 by simp [BraidWord.upEnds_eq_ofFn])
      (show ([] : List (TangleEnd _)).length + (n + 1) ≤ 2 * (n + 1) by rw [List.length_nil]; omega)
      (w.reverse : BraidWord (n + 1))
    rw [(braidSlices_upEnds c w).1] at this
    simpa [W] using this
  have hVend : ∀ {α : Type} (d c : Fin (n + 1) → α),
      braidEnds (upEnds c ++ dualEnds (upEnds d)) V = mixedEnds d c := fun d c => by
    have := braidEnds_congr (length_mixedEnds d c) hVN
    rwa [braidEnds_append, braidEnds_nestWord] at this
  refine ⟨V ++ (W ++ nestWord (n + 1)), fun d c => by
    rw [braidEnds_append, braidEnds_append, braidEnds_nestWord, hW, hVend], fun c hc => ?_⟩
  obtain ⟨he, hb, ht⟩ := nestWord_spec c
  have hw := braidSlices_shiftWord (Coupon := NoCoupon κ) (l := []) (r := dualEnds (upEnds c))
    (show (upEnds c).length = n + 1 by simp [BraidWord.upEnds_eq_ofFn]) hk
    (w.reverse : BraidWord (n + 1))
  rw [(braidSlices_upEnds c w).2, List.nil_append] at hw
  have hWc := hW c c
  rw [hc] at hWc
  have hVc := hVend c c
  rw [mixedEnds_self] at hVc
  have hg : braidSlices (Coupon := NoCoupon κ) (pairEnds c) (V ++ (W ++ nestWord (n + 1))) =
      braidSlices (pairEnds c) (nestWord (n + 1)) ++
        ((wordSlices c w).map (Slice.whisker · [] (dualEnds (upEnds c))) ++
          braidSlices (upEnds c ++ dualEnds (upEnds c)) V) := by
    rw [braidSlices_append, braidSlices_append, braidEnds_append, he, hWc]
    simp [W, ← hw, List.append_assoc]
  -- nested maxima are maxima side by side below the inverse braid
  have hVN' : PlainIsotopic (upEnds c ++ dualEnds (upEnds c)) []
      (braidSlices (upEnds c ++ dualEnds (upEnds c)) V ++ colouredCaps c)
      (capsWord (upEnds c)) := by
    have hlen : (upEnds c ++ dualEnds (upEnds c)).length = 2 * (n + 1) := by
      rw [← he, length_braidEnds, length_pairEnds]
    have hNV : BraidGroup.ofWord (nestWord (n + 1) ++ V) =
        BraidGroup.ofWord ([] : BraidWord (2 * (n + 1))) := by simp [hV]
    have i := (wordIsotopic_braidSlices (Coupon := NoCoupon κ) hlen hNV).plain
    rw [braidEnds_append, hVc, he, braidSlices_append, hVc] at i
    have pV : IsPath _ _ (pairEnds c) := hVc ▸ isPath_braidSlices (Coupon := NoCoupon κ)
      (upEnds c ++ dualEnds (upEnds c)) V
    have h₁ := (PlainIsotopic.refl pV).append ht.symm
    have h₂ := i.append (.refl (isPath_capsWord (upEnds c)))
    simp only [braidSlices, List.nil_append, List.append_assoc] at h₁ h₂
    exact h₁.trans h₂
  have pw : IsPath (upEnds c ++ dualEnds (upEnds c))
      ((wordSlices (Coupon := NoCoupon κ) c w).map (Slice.whisker · [] (dualEnds (upEnds c))))
      (upEnds c ++ dualEnds (upEnds c)) := by
    simpa [hc] using (BraidWord.isPath_wordSlices c w).whisker [] (dualEnds (upEnds c))
  have key := hb.symm.append ((PlainIsotopic.refl pw).append hVN'.symm)
  rw [hg]
  simpa [List.append_assoc] using key

end Canon.BottomTangleDiagram
