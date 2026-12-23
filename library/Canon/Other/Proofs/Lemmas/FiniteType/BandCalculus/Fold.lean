import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.Congruence
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.FarClaspFold
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.CloseEnds

/-!
# The removable braids are closed under folding

Let `z` be a pure braid and `x` the clasp of the first and the last strand, on a line. The last
strand gets a finger to the right, so that `x` becomes a loop of a further strand and sinks below
`z` there. A finger of the first strand to the left then lets that loop pass round the outside
exactly, and a second use of the hypothesis brings it back below `z` as `x`.

## Main results

* `Canon.SlicedTangle.isFoldClosed_removableBraids`
-/

noncomputable section

namespace Canon.SlicedTangle

open BraidGroup (ofWord ofWord_surjective inclusion shift natGen farClasp)
open CodeValue (Word)
open scoped commutatorElement

variable {n k m : ℕ} {D : Set (TangleEnd Unit)} {S : List (TangleEnd Unit)} {a b : TangleEnd Unit}

/-! ### Braids drawn on a line that they keep -/

/-- The braids that keep a line. -/
private def keepingSubgroup (hS : S.length = k) : Subgroup (BraidGroup k) where
  carrier := {g | ∃ w : BraidWord k, ofWord w = g ∧ braidEnds S w = S}
  one_mem' := ⟨[], by simp, rfl⟩
  mul_mem' := by
    rintro x y ⟨v, rfl, hv⟩ ⟨w, rfl, hw⟩
    exact ⟨v ++ w, BraidGroup.ofWord_append v w, by rw [braidEnds_append, hw, hv]⟩
  inv_mem' := by
    rintro x ⟨v, rfl, hv⟩
    obtain ⟨w, hw⟩ := ofWord_surjective (ofWord v)⁻¹
    refine ⟨w, hw, ?_⟩
    have := braidEnds_congr (s := S) (v := w ++ v) (w := []) hS
      (by simp [BraidGroup.ofWord_append, hw])
    rw [braidEnds_append, hv] at this
    exact this

/-- A word of a braid. -/
private def wordOf (g : BraidGroup k) : BraidWord k := (ofWord_surjective g).choose

private theorem ofWord_wordOf (g : BraidGroup k) : ofWord (wordOf g) = g :=
  (ofWord_surjective g).choose_spec

/-- The slices of a braid on a line. -/
private def drawn (S : List (TangleEnd Unit)) (g : BraidGroup k) : Word :=
  braidSlices S (wordOf g)

private theorem braidEnds_of_keeps (hS : S.length = k) {g : BraidGroup k}
    (hg : g ∈ keepingSubgroup hS) {w : BraidWord k} (hw : ofWord w = g) :
    braidEnds S w = S := by
  obtain ⟨v, hv, hv'⟩ := hg
  rw [braidEnds_congr hS (hw.trans hv.symm), hv']

private theorem keeps_of_pure (hS : S.length = k) {g : BraidGroup k}
    (hg : g ∈ BraidGroup.pureBraidGroup k) : g ∈ keepingSubgroup hS :=
  ⟨wordOf g, ofWord_wordOf g, braidEnds_of_pure hS (by rwa [ofWord_wordOf])⟩

private theorem isPath_drawn (hS : S.length = k) {g : BraidGroup k}
    (hg : g ∈ keepingSubgroup hS) : IsPath S (drawn S g) S := by
  have := isPath_braidSlices (Coupon := NoCoupon Unit) S (wordOf g)
  rwa [braidEnds_of_keeps hS hg (ofWord_wordOf g)] at this

private theorem boxEquivalent_drawn (hS : S.length = k) {g : BraidGroup k}
    (hg : g ∈ keepingSubgroup hS) {w : BraidWord k} (hw : ofWord w = g) :
    BoxEquivalent n D D S S (drawn S g) (braidSlices S w) := by
  have := (wordIsotopic_braidSlices (Coupon := NoCoupon Unit) hS
    ((ofWord_wordOf g).trans hw.symm)).boxEquivalent (n := n) (D := D) (E := D)
  rwa [braidEnds_of_keeps hS hg (ofWord_wordOf g)] at this

private theorem boxEquivalent_drawn_mul (hS : S.length = k) {g h : BraidGroup k}
    (hg : g ∈ keepingSubgroup hS) (hh : h ∈ keepingSubgroup hS) :
    BoxEquivalent n D D S S (drawn S (g * h)) (drawn S h ++ drawn S g) := by
  have := boxEquivalent_drawn (n := n) (D := D) hS (mul_mem hg hh) (w := wordOf g ++ wordOf h)
    (by rw [BraidGroup.ofWord_append, ofWord_wordOf, ofWord_wordOf])
  rwa [braidSlices_append, braidEnds_of_keeps hS hh (ofWord_wordOf h)] at this

/-- Only the class modulo removable braids matters. -/
private theorem boxEquivalent_drawn_congr (hS : S.length = k) (hD : ∀ x ∈ S, x ∈ D)
    {g h : BraidGroup k}
    (hg : g ∈ keepingSubgroup hS)
    (e : QuotientGroup.mk' (removableBraids n D k) g =
      QuotientGroup.mk' (removableBraids n D k) h) :
    BoxEquivalent n D D S S (drawn S g) (drawn S h) := by
  have hr : g⁻¹ * h ∈ removableBraids n D k := QuotientGroup.eq.1 e
  have h₁ := boxEquivalent_drawn_mul (n := n) (D := D) hS hg (keeps_of_pure hS hr.1)
  rw [mul_inv_cancel_left] at h₁
  have h₂ := (hr.2 S _ hS hD (ofWord_wordOf (g⁻¹ * h))).appendRight (isPath_drawn hS hg)
  exact h₂.symm.trans h₁.symm

private theorem boxEquivalent_drawn_shift {M : ℕ} {l t r : List (TangleEnd Unit)}
    (ht : t.length = k) (hM : (l ++ (t ++ r)).length = M) (h : l.length + k ≤ M)
    {g : BraidGroup k} (hg : g ∈ keepingSubgroup ht) :
    shift l.length h g ∈ keepingSubgroup hM ∧
      BoxEquivalent n D D (l ++ (t ++ r)) (l ++ (t ++ r))
        (drawn (l ++ (t ++ r)) (shift l.length h g))
        ((drawn t g).map (Slice.whisker · l r)) := by
  have hw : ofWord (shiftWord l.length h (wordOf g)) = shift l.length h g := by
    rw [ofWord_shiftWord, ofWord_wordOf]
  have hk : shift l.length h g ∈ keepingSubgroup hM := ⟨_, hw, by
    rw [braidEnds_shiftWord ht h, braidEnds_of_keeps ht hg (ofWord_wordOf g)]⟩
  refine ⟨hk, ?_⟩
  have := boxEquivalent_drawn (n := n) (D := D) hM hk hw
  rwa [braidSlices_shiftWord ht h] at this

private theorem boxEquivalent_drawn_crossing {l r : List (TangleEnd Unit)} (a : TangleEnd Unit)
    (hS : (l ++ a :: a :: r).length = k) :
    (natGen k l.length)⁻¹ ∈ keepingSubgroup hS ∧
      BoxEquivalent n D D (l ++ a :: a :: r) (l ++ a :: a :: r)
        (drawn (l ++ a :: a :: r) (natGen k l.length)⁻¹) [⟨l, .crossing a a false, r⟩] := by
  have hi : l.length < k - 1 := by simp at hS; omega
  have hw : ofWord ([(⟨l.length, hi⟩, false)] : BraidWord k) = (natGen k l.length)⁻¹ := by
    simp [BraidGroup.natGen_of_lt hi]
  have e₁ := swapAt_append_left l (a :: a :: r) 0
  have e₂ := crossingAt_append_left (Coupon := NoCoupon Unit) l (a :: a :: r) 0 false
  simp only [add_zero] at e₁ e₂
  have hk : (natGen k l.length)⁻¹ ∈ keepingSubgroup hS :=
    ⟨_, hw, by simp [braidEnds, e₁, swapAt]⟩
  refine ⟨hk, ?_⟩
  have := boxEquivalent_drawn (n := n) (D := D) hS hk hw
  simpa [braidSlices, braidEnds, e₂, crossingAt, Slice.whisker] using this

private theorem shift_zero_eq (h : 0 + k ≤ m) (g : BraidGroup k) :
    shift 0 h g = inclusion (show k ≤ m by omega) g :=
  DFunLike.congr_fun (BraidGroup.hom_ext (φ := shift 0 h) (ψ := inclusion (show k ≤ m by omega))
    fun i => by simp) g

private theorem boxEquivalent_drawn_inclusion {t : List (TangleEnd Unit)} (c : TangleEnd Unit)
    (ht : t.length = k) (hM : (t ++ [c]).length = k + 1) {g : BraidGroup k}
    (hg : g ∈ keepingSubgroup ht) :
    inclusion k.le_succ g ∈ keepingSubgroup hM ∧
      BoxEquivalent n D D (t ++ [c]) (t ++ [c]) (drawn (t ++ [c]) (inclusion k.le_succ g))
        ((drawn t g).map (Slice.whisker · [] [c])) := by
  have := boxEquivalent_drawn_shift (n := n) (D := D) (l := []) (r := [c]) (M := k + 1) ht hM
    (h := by simp) hg
  simpa [shift_zero_eq] using this

/-! ### Fingers -/

theorem BoxEquivalent.closeLast {w w' : Word}
    (e : BoxEquivalent n D D (S ++ [b]) (S ++ [b]) w w') :
    BoxEquivalent n D D S S (SlicedTangle.closeLast S b w) (SlicedTangle.closeLast S b w') := by
  have hU : IsPath (Coupon := NoCoupon Unit) S [⟨S, .cup b, []⟩] (S ++ [b, b.flip]) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hC : IsPath (Coupon := NoCoupon Unit) (S ++ [b, b.flip]) [⟨S, .cap b, []⟩] S := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  exact (((e.whisker [] [b.flip]).cast (s' := S ++ [b, b.flip]) (t' := S ++ [b, b.flip]) (by simp)
    (by simp)).appendRight hC).appendLeft hU

theorem BoxEquivalent.closeFirst {w w' : Word}
    (e : BoxEquivalent n D D (a :: S) (a :: S) w w') :
    BoxEquivalent n D D S S (SlicedTangle.closeFirst a S w) (SlicedTangle.closeFirst a S w') := by
  have hU : IsPath (Coupon := NoCoupon Unit) S [⟨[], .cup a.flip, S⟩] (a.flip :: a :: S) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hC : IsPath (Coupon := NoCoupon Unit) (a.flip :: a :: S) [⟨[], .cap a.flip, S⟩] S := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  exact (((e.whisker [a.flip] []).cast (s' := a.flip :: a :: S) (t' := a.flip :: a :: S) (by simp)
    (by simp)).appendRight hC).appendLeft hU

/-- A finger of the last strand that a braid crosses once is pulled back. -/
private theorem boxEquivalent_retract_last {L : List (TangleEnd Unit)}
    (hS : (L ++ [b]).length = k) (hS' : (L ++ [b] ++ [b]).length = k + 1) {p q : BraidGroup k}
    (hp : p ∈ keepingSubgroup hS) (hq : q ∈ keepingSubgroup hS) :
    inclusion k.le_succ p * (natGen (k + 1) L.length)⁻¹ * inclusion k.le_succ q ∈
        keepingSubgroup hS' ∧
      BoxEquivalent n D D (L ++ [b]) (L ++ [b])
        (closeLast (L ++ [b]) b (drawn (L ++ [b] ++ [b])
          (inclusion k.le_succ p * (natGen (k + 1) L.length)⁻¹ * inclusion k.le_succ q)))
        (drawn (L ++ [b]) (p * q)) := by
  obtain ⟨kp, ep⟩ := boxEquivalent_drawn_inclusion (n := n) (D := D) b hS hS' hp
  obtain ⟨kq, eq⟩ := boxEquivalent_drawn_inclusion (n := n) (D := D) b hS hS' hq
  obtain ⟨kx, ex⟩ := boxEquivalent_drawn_crossing
    (n := n) (D := D) (l := L) (r := []) (k := k + 1) b
    (by simpa using hS')
  have eL : L ++ [b] ++ [b] = L ++ b :: b :: [] := by simp
  have kx' : (natGen (k + 1) L.length)⁻¹ ∈ keepingSubgroup hS' := by
    convert kx using 2
  replace ex := ex.cast eL.symm eL.symm
  rw [← eL] at ex
  refine ⟨mul_mem (mul_mem kp kx') kq, ?_⟩
  have e₁ := (boxEquivalent_drawn_mul (n := n) (D := D) hS' (mul_mem kp kx') kq).trans
    (eq.append ((boxEquivalent_drawn_mul hS' kp kx').trans (ex.append ep)))
  refine e₁.closeLast.trans (.trans ?_ (boxEquivalent_drawn_mul hS hp hq).symm)
  exact (plainIsotopic_closeLast_crossing false (isPath_drawn hS hq)
    (isPath_drawn hS hp)).boxEquivalent

/-- A finger of the first strand that a braid crosses once is pulled back. -/
private theorem boxEquivalent_retract_first {R : List (TangleEnd Unit)}
    (hS : (a :: R).length = k) (hS' : (a :: a :: R).length = k + 1) {p q : BraidGroup k}
    (hp : p ∈ keepingSubgroup hS) (hq : q ∈ keepingSubgroup hS) :
    shift 1 (show 1 + k ≤ k + 1 by omega) p * (natGen (k + 1) 0)⁻¹ *
        shift 1 (show 1 + k ≤ k + 1 by omega) q ∈ keepingSubgroup hS' ∧
      BoxEquivalent n D D (a :: R) (a :: R)
        (closeFirst a (a :: R) (drawn (a :: a :: R)
          (shift 1 (show 1 + k ≤ k + 1 by omega) p * (natGen (k + 1) 0)⁻¹ *
            shift 1 (show 1 + k ≤ k + 1 by omega) q)))
        (drawn (a :: R) (p * q)) := by
  have hl : ([a] ++ ((a :: R) ++ [])).length = k + 1 := by simpa using hS'
  have h₁ : [a].length + k ≤ k + 1 := by simp; omega
  obtain ⟨kp, ep⟩ := boxEquivalent_drawn_shift (n := n) (D := D) (l := [a]) (r := []) hS hl h₁ hp
  obtain ⟨kq, eq⟩ := boxEquivalent_drawn_shift (n := n) (D := D) (l := [a]) (r := []) hS hl h₁ hq
  obtain ⟨kx, ex⟩ := boxEquivalent_drawn_crossing
    (n := n) (D := D) (l := []) (r := R) (k := k + 1) a hS'
  simp only [List.append_nil, List.cons_append, List.nil_append, List.length_nil,
    List.length_cons, zero_add] at kp ep kq eq kx ex
  refine ⟨mul_mem (mul_mem kp kx) kq, ?_⟩
  have e₁ := (boxEquivalent_drawn_mul (n := n) (D := D) hS' (mul_mem kp kx) kq).trans
    (eq.append ((boxEquivalent_drawn_mul hS' kp kx).trans (ex.append ep)))
  refine e₁.closeFirst.trans (.trans ?_ (boxEquivalent_drawn_mul hS hp hq).symm)
  exact (plainIsotopic_closeFirst_crossing false (isPath_drawn hS hq)
    (isPath_drawn hS hp)).boxEquivalent

/-! ### Passing -/

/-- The braid `z` and the clasp of the first and the last strand pass each other on a line. -/
private theorem boxEquivalent_pass {T : List (TangleEnd Unit)}
    (hs : (a :: (T ++ [b])).length = m) (hD : ∀ x ∈ a :: (T ++ [b]), x ∈ D) {z : BraidGroup m}
    (hz : BraidGroup.toPerm z = 1)
    (hr : ⁅inclusion m.le_succ z, farClasp (m + 1) m⁆ ∈ removableBraids n D (m + 1))
    (hl : ⁅shift 1 (show 1 + m ≤ m + 1 by omega) z, farClasp (m + 1) m⁆ ∈
      removableBraids n D (m + 1)) :
    BoxEquivalent n D D (a :: (T ++ [b])) (a :: (T ++ [b]))
      (drawn (a :: (T ++ [b])) (farClasp m (m - 1) * z))
      (drawn (a :: (T ++ [b])) (z * farClasp m (m - 1))) := by
  set s := a :: (T ++ [b]) with hsdef
  have hm : 2 ≤ m := by rw [← hs, hsdef]; simp
  have hR : (s ++ [b]).length = m + 1 := by simp [hs]
  have hL : (a :: s).length = m + 1 := by simp [hs]
  have hW : (a :: (s ++ [b])).length = m + 2 := by simp [hs]
  have hT : (a :: T).length = m - 1 := by rw [← hs, hsdef]; simp
  set σR : BraidGroup m →* BraidGroup (m + 1) := inclusion m.le_succ
  set σL : BraidGroup m →* BraidGroup (m + 1) := shift 1 (show 1 + m ≤ m + 1 by omega)
  set ρR : BraidGroup (m + 1) →* BraidGroup (m + 2) := inclusion (m + 1).le_succ
  set ρL : BraidGroup (m + 1) →* BraidGroup (m + 2) := shift 1 (show 1 + (m + 1) ≤ m + 2 by omega)
  set X := farClasp m (m - 1)
  set F := farClasp (m + 1) m with hF
  set A := natGen (m + 1) 0
  set B := natGen (m + 1) (m - 1)
  have hX : BraidGroup.toPerm X = 1 := by
    simp [X, farClasp, BraidGroup.natGen_of_lt (show m - 1 - 1 < m - 1 by omega), pow_two]
  have kX := keeps_of_pure hs (MonoidHom.mem_ker.2 hX)
  have kz := keeps_of_pure hs (MonoidHom.mem_ker.2 hz)
  -- the clasp as a loop of a further strand
  have eB : B * σR X * B⁻¹ = F := by
    have e := BraidGroup.conj_farClasp (N := m + 1) (k := m - 1) (by omega) (by omega)
    rw [← BraidGroup.inclusion_farClasp m.le_succ (show 1 ≤ m - 1 by omega) (by omega),
      show m - 1 + 1 = m by omega] at e
    exact e
  have eA : A⁻¹ * σL X * A = F := by
    have e := BraidGroup.inv_mul_shift_farClasp (N := m + 1) (M := m) (k := m - 1)
      (show 1 + m ≤ m + 1 by omega) (by omega) (by omega)
    rw [show m - 1 + 1 = m by omega] at e
    exact e
  -- the exact exchange between two fingers
  have exchange : ρL (B⁻¹ * σR z) * (natGen (m + 2) 0)⁻¹ * ρL F =
      ρR F * (natGen (m + 2) m)⁻¹ * ρR (σL z * A⁻¹) := by
    set K := farClasp (m + 2) (m + 1)
    have c : Commute (shift 1 (show 1 + m ≤ m + 2 by omega) z) K :=
      BraidGroup.commute_shift_farClasp _ z
    have k₁ : (natGen (m + 2) 0)⁻¹ * ρL F * natGen (m + 2) 0 = K :=
      BraidGroup.inv_mul_shift_farClasp _ (by omega) (by omega)
    have k₂ : natGen (m + 2) m * ρR F * (natGen (m + 2) m)⁻¹ = K := by
      rw [hF, BraidGroup.inclusion_farClasp _ (by omega) (by omega)]
      exact BraidGroup.conj_farClasp (by omega) (by omega)
    have zL : ρL (σR z) = shift 1 (show 1 + m ≤ m + 2 by omega) z := by
      rw [← MonoidHom.comp_apply]
      congr 1
      exact BraidGroup.hom_ext fun i => by simp [ρL, σR]
    have zR : ρR (σL z) = shift 1 (show 1 + m ≤ m + 2 by omega) z := by
      rw [← MonoidHom.comp_apply]
      congr 1
      exact BraidGroup.hom_ext fun i => by simp [ρR, σL]
    have bL : ρL B = natGen (m + 2) m := by
      simp only [ρL, B]
      rw [BraidGroup.shift_natGen _ (show m - 1 < m + 1 - 1 by omega)]
      congr 1
      omega
    have aR : ρR A = natGen (m + 2) 0 :=
      BraidGroup.inclusion_natGen _ (show 0 < m + 1 - 1 by omega)
    simp only [map_mul, map_inv, zL, zR, bL, aR]
    set z₂ := shift 1 (show 1 + m ≤ m + 2 by omega) z
    calc (natGen (m + 2) m)⁻¹ * z₂ * (natGen (m + 2) 0)⁻¹ * ρL F
        = (natGen (m + 2) m)⁻¹ * (z₂ * ((natGen (m + 2) 0)⁻¹ * ρL F * natGen (m + 2) 0)) *
            (natGen (m + 2) 0)⁻¹ := by group
      _ = (natGen (m + 2) m)⁻¹ * (K * z₂) * (natGen (m + 2) 0)⁻¹ := by rw [k₁, c.eq]
      _ = _ := by rw [← k₂]; group
  -- the five steps
  obtain ⟨k₁, e₁⟩ := boxEquivalent_retract_last (n := n) (D := D) (L := a :: T) hs hR kX kz
  simp only [hT] at k₁ e₁
  have u₁ : σR X * B⁻¹ * σR z = B⁻¹ * (F * σR z) := by rw [← eB]; group
  rw [u₁] at k₁ e₁
  set q := QuotientGroup.mk' (removableBraids n D (m + 1))
  have cR : Commute (q (σR z)) (q F) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 hr
  have cL : Commute (q (σL z)) (q F) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 hl
  have s₁ : BoxEquivalent n D D (s ++ [b]) (s ++ [b]) (drawn (s ++ [b]) (B⁻¹ * (F * σR z)))
      (drawn (s ++ [b]) (B⁻¹ * σR z * F)) :=
    boxEquivalent_drawn_congr hR (by simp [hsdef] at hD ⊢; simp_all) k₁ (by
      show q _ = q _
      simp only [map_mul, mul_assoc]
      rw [cR.eq])
  have kB : B⁻¹ ∈ keepingSubgroup hR := by
    have := (boxEquivalent_drawn_crossing (n := n) (D := D) (l := a :: T) (r := []) (k := m + 1) b
      (by simpa [hsdef] using hR)).1
    rw [hT] at this
    convert this using 2
    simp [hsdef]
  have kσz : σR z ∈ keepingSubgroup hR := keeps_of_pure hR (BraidGroup.inclusion_mem_pure _ hz)
  have kF : F ∈ keepingSubgroup hR := by
    rw [← eB]
    exact mul_mem (mul_mem (by simpa using inv_mem kB)
      (keeps_of_pure hR (BraidGroup.inclusion_mem_pure _ hX))) kB
  obtain ⟨k₂, e₂⟩ := boxEquivalent_retract_first (n := n) (D := D) (R := T ++ [b] ++ [b]) hR hW
    (mul_mem kB kσz) kF
  rw [show shift 1 (show 1 + (m + 1) ≤ m + 1 + 1 by omega) = ρL from rfl, exchange] at k₂ e₂
  -- the right finger goes
  have kA : A⁻¹ ∈ keepingSubgroup hL :=
    (boxEquivalent_drawn_crossing (n := n) (D := D) (l := []) (r := T ++ [b]) (k := m + 1) a hL).1
  have pz : BraidGroup.toPerm (σL z) = 1 := by
    simp [σL, BraidGroup.shift_one_eq, BraidGroup.toPerm_inclusion _ z hz]
  have kLz : σL z ∈ keepingSubgroup hL := keeps_of_pure hL (MonoidHom.mem_ker.2 pz)
  have kF' : F ∈ keepingSubgroup hL := by
    rw [← eA]
    refine mul_mem (mul_mem kA (keeps_of_pure hL (MonoidHom.mem_ker.2 ?_)))
      (by simpa using inv_mem kA)
    simp [σL, BraidGroup.shift_one_eq, BraidGroup.toPerm_inclusion _ X hX]
  obtain ⟨k₃, e₃⟩ := boxEquivalent_retract_last (n := n) (D := D) (L := a :: a :: T) hL hW kF'
    (mul_mem kLz kA)
  have hT' : (a :: a :: T).length = m := by simp only [List.length_cons] at hT ⊢; omega
  simp only [hT'] at k₃ e₃
  have s₂ : BoxEquivalent n D D (a :: s) (a :: s) (drawn (a :: s) (F * (σL z * A⁻¹)))
      (drawn (a :: s) (σL z * A⁻¹ * σL X)) :=
    boxEquivalent_drawn_congr hL (by simp [hsdef] at hD ⊢; simp_all) (mul_mem kF'
      (mul_mem kLz kA)) (by
      rw [show σL z * A⁻¹ * σL X = σL z * F * A⁻¹ by rw [← eA]; group]
      show q _ = q _
      simp only [map_mul, ← mul_assoc]
      rw [cL.eq])
  obtain ⟨-, e₅⟩ := boxEquivalent_retract_first (n := n) (D := D) (R := T ++ [b]) hs hL kz kX
  have sw := (wordIsotopic_closeLast_closeFirst
    (show IsPath (a :: (s ++ [b])) _ (a :: (s ++ [b])) from isPath_drawn hW k₂)).boxEquivalent
      (n := n) (D := D) (E := D)
  exact e₁.symm.trans ((s₁.trans e₂.symm).closeLast.trans
    (sw.trans ((e₃.trans s₂).closeFirst.trans e₅)))

/-- The removable braids are closed under folding. -/
theorem isFoldClosed_removableBraids (n : ℕ) (D : Set (TangleEnd Unit)) :
    BraidGroup.IsFoldClosed fun m => removableBraids n D m := by
  refine BraidGroup.isFoldClosed_of_farClasp (fun m => inferInstance) fun m z hm hz hr hl => ?_
  set X := farClasp m (m - 1)
  have hX : BraidGroup.toPerm X = 1 := by
    simp [X, farClasp, BraidGroup.natGen_of_lt (show m - 1 - 1 < m - 1 by omega), pow_two]
  have hp : ⁅z, X⁆ ∈ BraidGroup.pureBraidGroup m :=
    MonoidHom.mem_ker.2 (by simp [commutatorElement_def, hz, hX])
  refine ⟨hp, fun S w hS hD hw => ?_⟩
  obtain ⟨a, T, b, rfl⟩ : ∃ a T b, S = a :: (T ++ [b]) := by
    obtain ⟨a, R, rfl⟩ := List.exists_cons_of_ne_nil (l := S) (by rintro rfl; simp at hS; omega)
    obtain ⟨T, b, rfl⟩ := (List.eq_nil_or_concat' R).resolve_left
      (by rintro rfl; simp at hS; omega)
    exact ⟨a, T, b, rfl⟩
  have kz := keeps_of_pure hS (MonoidHom.mem_ker.2 hz)
  have kX := keeps_of_pure hS (MonoidHom.mem_ker.2 hX)
  have kt := mul_mem (inv_mem kz) (inv_mem kX)
  have i₁ := (boxEquivalent_drawn (n := n) (D := D) hS (keeps_of_pure hS hp) hw).symm
  have i₂ := boxEquivalent_drawn_mul (n := n) (D := D) hS (mul_mem kz kX) kt
  have i₃ := (boxEquivalent_pass hS hD hz hr hl).symm.appendLeft (isPath_drawn hS kt)
  have i₄ := boxEquivalent_drawn_mul (n := n) (D := D) hS (mul_mem kX kz) kt
  rw [show z * X * (z⁻¹ * X⁻¹) = ⁅z, X⁆ by simp [commutatorElement_def, mul_assoc]] at i₂
  rw [show X * z * (z⁻¹ * X⁻¹) = 1 by group] at i₄
  exact i₁.trans (i₂.trans (i₃.trans (i₄.symm.trans
    ((removableBraids n D m).one_mem.2 _ _ hS hD (ofWord_wordOf 1)))))

end Canon.SlicedTangle
