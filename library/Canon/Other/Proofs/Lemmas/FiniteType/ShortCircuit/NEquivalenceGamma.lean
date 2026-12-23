import Canon.Other.Proofs.FiniteType.Goussarov.NEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.BoxFamily
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.GammaGroup
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Relators
import Canon.Other.Proofs.Lemmas.FiniteType.SingularBraiding.Switchings

/-!
# Vassiliev invariants from short-circuit closures

The class of a knot under `γₙ₊₁`-equivalence is a Vassiliev invariant of order at most `n`, so
`n`-equivalent knots are `γₙ₊₁`-equivalent. The resolutions of a singular knot are the closures of
one braid under products of chosen pure braids, hence short-circuit closures of such products, and
the relators vanish.

## Main results

* `Canon.GammaEquiv.of_isNEquivalent`
-/

noncomputable section

namespace Canon

open SlicedTangle
open BraidGroup (ofWord pureBraidGroup pureGamma shift shift_mem_pureBraidGroup)

/-- The switched words of a word are one braid under products of named pure braids. -/
theorem exists_switchFactors {n : ℕ} {ι : Type*} [DecidableEq ι] :
    ∀ l : List (Fin (n - 1) × Option ι × Bool), ∃ L : List (BraidGroup n × ι),
      (∀ p ∈ L, p.1 ∈ pureBraidGroup n) ∧ ∀ U : Finset ι, ofWord (switchedWord l U) =
        ((L.filter fun p => decide (p.2 ∈ U)).map Prod.fst).prod * ofWord (switchedWord l ∅)
  | [] => ⟨[], by simp, fun U => by simp [switchedWord]⟩
  | (i, q, b) :: l => by
    obtain ⟨L, hL, e⟩ := exists_switchFactors l
    let a : BraidGroup n := cond b (BraidGroup.σ i) (BraidGroup.σ i)⁻¹
    let L' : List (BraidGroup n × ι) := L.map fun p => (a * p.1 * a⁻¹, p.2)
    have hL' : ∀ p ∈ L', p.1 ∈ pureBraidGroup n := fun p hp => by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact (MonoidHom.normal_ker _).conj_mem _ (hL p' hp') a
    have conj : ∀ U : Finset ι, ((L'.filter fun p => decide (p.2 ∈ U)).map Prod.fst).prod =
        a * ((L.filter fun p => decide (p.2 ∈ U)).map Prod.fst).prod * a⁻¹ := fun U => by
      rw [← MulAut.conj_apply, map_list_prod]
      simp [L', List.filter_map, Function.comp_def, MulAut.conj_apply]
    have e₀ : ∀ U : Finset ι, ofWord (switchedWord ((i, q, b) :: l) U) =
        cond (q.elim false (fun p => decide (p ∈ U)) ^^ b) (BraidGroup.σ i) (BraidGroup.σ i)⁻¹ *
          ofWord (switchedWord l U) := fun U => BraidGroup.ofWord_cons _ _
    rcases q with _ | p
    · refine ⟨L', hL', fun U => ?_⟩
      rw [e₀, e₀, e U, conj]
      simp [a, mul_assoc]
    · refine ⟨((a * a)⁻¹, p) :: L', fun z hz => ?_, fun U => ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · refine inv_mem (MonoidHom.mem_ker.2 ?_)
          cases b <;> simp [a]
        · exact hL' z hz
      rw [e₀, e₀, e U]
      by_cases hp : p ∈ U
      · rw [List.filter_cons, if_pos (by simpa using hp), List.map_cons, List.prod_cons, conj]
        cases b <;> simp [a, hp, mul_assoc]
      · rw [List.filter_cons, if_neg (by simpa using hp), conj]
        simp [a, hp, mul_assoc]

namespace SlicedTangle

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}

theorem braidEnds_replicate {n : ℕ} (a : TangleEnd κ) (w : BraidWord n) :
    braidEnds (List.replicate n a) w = List.replicate n a := by
  refine List.ext_getElem? fun m => ?_
  by_cases hm : m < n
  · obtain ⟨p, hp⟩ := (BraidGroup.toPerm (ofWord w)).surjective ⟨m, hm⟩
    have := getElem?_braidEnds (List.replicate n a) List.length_replicate w p
    rw [hp] at this
    simpa [hm] using this
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem crossingAt_replicate {n : ℕ} (a : TangleEnd κ) {i : ℕ} (o : Bool) (h : i + 1 < n) :
    crossingAt (Coupon := Coupon) (List.replicate n a) i o =
      [⟨List.replicate i a, .crossing a a o, List.replicate (n - 2 - i) a⟩] := by
  have e : List.replicate n a = List.replicate i a ++ (a :: a :: List.replicate (n - 2 - i) a) := by
    simp only [← List.replicate_succ, ← List.replicate_add]
    congr 1
    omega
  have h' := crossingAt_append_left (Coupon := Coupon) (List.replicate i a)
    (a :: a :: List.replicate (n - 2 - i) a) 0 o
  rw [List.length_replicate, Nat.add_zero] at h'
  rw [e, h']
  simp [crossingAt, Slice.whisker]

/-- The letters of a closure are the slices of the word moved onto its line. -/
theorem braidSlices_closureLine {n : ℕ} (h : 0 + n ≤ n + n) (w : BraidWord n) :
    braidSlices (Coupon := NoCoupon Unit)
        (List.replicate n downEnd ++ List.replicate n upEnd) (shiftWord 0 h w) =
      w.reverse.map (BraidWord.closureLetterSlice n) := by
  have := braidSlices_shiftWord (Coupon := NoCoupon Unit) (n := n + n) (l := [])
    (t := List.replicate n downEnd) (r := List.replicate n upEnd) List.length_replicate h w
  simp only [List.nil_append, List.length_nil] at this
  rw [this]
  clear this
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [braidSlices, List.map_append, ih, braidEnds_replicate,
      crossingAt_replicate _ _ (by have := x.1.isLt; omega)]
    simp [BraidWord.closureLetterSlice, Slice.whisker]

end SlicedTangle

namespace GammaEquiv

variable {n : ℕ} {K K' : Knot}

/-- Goussarov's theorem on n-equivalence: knots that no invariant of order at most `n` tells
apart are `γₙ₊₁`-equivalent. -/
theorem of_isNEquivalent (h : IsNEquivalent n K K') : GammaEquiv (n + 1) K K' := by
  classical
  obtain ⟨heq, G, -, hG⟩ := GammaEquiv.exists_commGroup (n + 1)
  let := G
  let cls : Knot → Additive (Quot (GammaEquiv (n + 1))) := fun K => .ofMul (Quot.mk _ K)
  choose word hword using fun (k : ℕ) (β : BraidGroup (2 * k + 1)) => BraidGroup.ofWord_surjective β
  choose knot hknot using fun (k : ℕ) (β : pureBraidGroup (2 * k + 1)) =>
    BraidGroup.exists_knot_shortCircuit (w := word k β) (by rw [hword]; exact β.2)
  let f : ∀ k : ℕ, BraidGroup (2 * k + 1) → Additive (Quot (GammaEquiv (n + 1))) :=
    fun k β => if h : β ∈ pureBraidGroup _ then cls (knot k ⟨β, h⟩) else 0
  have fcls : ∀ {k : ℕ} {w : BraidWord (2 * k + 1)} {L : Knot}, ofWord w ∈ pureBraidGroup _ →
      L.HasWord (closeLong (shortCircuitWord w)) → f k (ofWord w) = cls L := by
    intro k w L hw hL
    simp only [f, dif_pos hw, cls]
    congr 1
    exact Quot.sound (GammaEquiv.of_isIsotopic ((hknot k ⟨_, hw⟩).isIsotopic hL
      (plainIsotopic_closeLong (plainIsotopic_shortCircuitWord_congr
        (by rw [hword]; exact hw) (hword k _)))))
  have fknot : ∀ {k : ℕ} {w : BraidWord (2 * k + 1)}, ofWord w ∈ pureBraidGroup _ →
      ∃ L : Knot, L.HasWord (closeLong (shortCircuitWord w)) := BraidGroup.exists_knot_shortCircuit
  have hval : IsClosureValue n f := by
    constructor
    · intro k t y ht htp hy
      obtain ⟨w, rfl⟩ := BraidGroup.ofWord_surjective y
      have hp : ofWord (t ++ w) ∈ pureBraidGroup _ := by
        rw [BraidGroup.ofWord_append]; exact mul_mem htp hy
      obtain ⟨L, hL⟩ := fknot hp
      rw [← BraidGroup.ofWord_append, fcls hp hL, fcls hy
        (hL.congr (plainIsotopic_closeLong (plainIsotopic_shortCircuitWord_topFree ht hy)))]
    · intro k y b hb hbp hy
      obtain ⟨w, rfl⟩ := BraidGroup.ofWord_surjective y
      have hp : ofWord (w ++ b) ∈ pureBraidGroup _ := by
        rw [BraidGroup.ofWord_append]; exact mul_mem hy hbp
      obtain ⟨L, hL⟩ := fknot hp
      rw [← BraidGroup.ofWord_append, fcls hp hL, fcls hy
        (hL.congr (plainIsotopic_closeLong (plainIsotopic_shortCircuitWord_bottomFree hb hy)))]
    · intro k c hc y hy
      obtain ⟨w, rfl⟩ := BraidGroup.ofWord_surjective y
      obtain ⟨w', hw'⟩ := BraidGroup.ofWord_surjective (c * ofWord w)
      have hp : ofWord w' ∈ pureBraidGroup _ :=
        hw' ▸ mul_mem (pureGamma_le_pure _ _ hc) hy
      obtain ⟨L, hL⟩ := fknot hp
      obtain ⟨L', hL'⟩ := fknot hy
      rw [← hw', fcls hp hL, fcls hy hL']
      refine congrArg Additive.ofMul (Quot.sound (GammaEquiv.iff_gammaChange.2
        ⟨_, _, hL, hL', gammaChange_shortCircuit hp hy ?_⟩))
      simpa [hw'] using hc
    · intro k l x y hx hy
      obtain ⟨w, rfl⟩ := BraidGroup.ofWord_surjective x
      obtain ⟨v, rfl⟩ := BraidGroup.ofWord_surjective y
      obtain ⟨A, hA⟩ := fknot hx
      obtain ⟨B, hB⟩ := fknot hy
      obtain ⟨C, hC⟩ := Knot.exists_isConnectedSum A B
      have hw := Knot.hasWord_connectedSum hA hB (isPath_shortCircuitWord hx)
        (isPath_shortCircuitWord hy) hC
      rw [← ofWord_shiftWord, ← ofWord_shiftWord, ← BraidGroup.ofWord_append, fcls ?_
        (hw.congr (plainIsotopic_closeLong (plainIsotopic_shortCircuit_splice hx hy).symm)),
        fcls hx hA, fcls hy hB]
      · exact (congrArg Additive.ofMul (hG A B C hC)).symm
      · rw [BraidGroup.ofWord_append, ofWord_shiftWord, ofWord_shiftWord]
        exact mul_mem (shift_mem_pureBraidGroup _ hy) (shift_mem_pureBraidGroup _ hx)
  let v : KnotType → Additive (Quot (GammaEquiv (n + 1))) :=
    Quotient.lift cls fun A B e => congrArg Additive.ofMul (Quot.sound (GammaEquiv.of_isIsotopic e))
  have hv : IsVassiliev n v := by
    intro S hS K hK
    obtain ⟨m, l, hl⟩ := S.exists_switchedWord
    choose L hLt hLc using fun ε => hl ε (K ε) (hK ε)
    obtain ⟨F, hF, eF⟩ := exists_switchFactors l
    set β := switchedWord l (∅ : Finset S.doublePoints) with hβ
    have hm : 0 + m ≤ m + m := by omega
    set line := List.replicate m downEnd ++ List.replicate m upEnd with hline
    have hlen : line.length = m + m := by simp [hline]
    have hends : ∀ w : BraidWord m, braidEnds line (shiftWord 0 hm w) = line := fun w => by
      have := braidEnds_shiftWord (n := m + m) (l := [])
        (t := List.replicate m downEnd) (r := List.replicate m upEnd) List.length_replicate hm w
      simpa [hline, braidEnds_replicate] using this
    let X : CodeValue.Word :=
      cupsWord (List.replicate m downEnd) ++ braidSlices line (shiftWord 0 hm β)
    let Y : CodeValue.Word := capsWord (List.replicate m downEnd)
    have hwordL : ∀ ε (c : BraidWord (m + m)), ofWord c = shift 0 hm
        ((F.filter fun p =>
            decide (p.2 ∈ Finset.univ.filter fun q => ε q = -1)).map Prod.fst).prod →
        (L ε).HasWord (X ++ (braidSlices line c ++ Y)) := by
      intro ε c hc
      obtain ⟨w, hw, hwd⟩ := hLc ε
      have e : ofWord (shiftWord 0 hm w) = ofWord (c ++ shiftWord 0 hm β) := by
        rw [BraidGroup.ofWord_append, hc, ofWord_shiftWord, ofWord_shiftWord, hw, eF, map_mul]
      have i := (wordIsotopic_braidSlices (Coupon := NoCoupon Unit) hlen e).plain
      rw [hends, braidSlices_append, hends] at i
      have pc : IsPath (Coupon := NoCoupon Unit) [] (cupsWord (List.replicate m downEnd)) line := by
        simpa [hline, BraidWord.dualEnds_replicate] using
          isPath_cupsWord (Coupon := NoCoupon Unit) (List.replicate m downEnd)
      have pa : IsPath (Coupon := NoCoupon Unit) line (capsWord (List.replicate m downEnd)) [] := by
        simpa [hline, BraidWord.dualEnds_replicate] using
          isPath_capsWord (Coupon := NoCoupon Unit) (List.replicate m downEnd)
      have := (Knot.hasWord_of_closure hwd)
      rw [BraidWord.closureSlices, ← braidSlices_closureLine hm w] at this
      refine this.congr ?_
      simpa [X, Y, List.append_assoc] using
        (PlainIsotopic.refl pc).append (i.append (.refl pa))
    have h₁ := hwordL (fun _ => 1) [] (by simp)
    have hX : IsPath [] X line := by
      have p₁ : IsPath (Coupon := NoCoupon Unit) [] (cupsWord (List.replicate m downEnd)) line := by
        simpa [hline, BraidWord.dualEnds_replicate] using
          isPath_cupsWord (Coupon := NoCoupon Unit) (List.replicate m downEnd)
      exact p₁.append ((isPath_braidSlices _ _).trans_eq (hends β))
    have hY : IsPath line Y [] := by
      simpa [hline, Y, BraidWord.dualEnds_replicate] using
        isPath_capsWord (Coupon := NoCoupon Unit) (List.replicate m downEnd)
    obtain ⟨k, φ, y, hy, hφ, -, hfam⟩ :=
      exists_shortCircuit_family hlen hX hY h₁.colourConnected h₁.ne_nil
    let ψ := φ.comp (shift 0 hm)
    have hψ : ∀ z ∈ pureBraidGroup m, ψ z ∈ pureBraidGroup _ := fun z hz =>
      hφ _ (shift_mem_pureBraidGroup _ hz)
    set M : List (BraidGroup (2 * k + 1) × S.doublePoints) := F.map fun p => (ψ p.1, p.2) with hM
    have hval' : ∀ ε, v (K ε) = f k (((M.filter fun p =>
        decide (p.2 ∈ Finset.univ.filter fun q => ε q = -1)).map Prod.fst).prod * y) := by
      intro ε
      set z := ((F.filter fun p =>
        decide (p.2 ∈ Finset.univ.filter fun q => ε q = -1)).map Prod.fst).prod with hz
      have hzp : z ∈ pureBraidGroup m := list_prod_mem fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact hF p (List.mem_filter.1 hp).1
      obtain ⟨c, hc⟩ := BraidGroup.ofWord_surjective (shift 0 hm z)
      obtain ⟨u, hu⟩ := BraidGroup.ofWord_surjective (ψ z * y)
      have hw := (hwordL ε c hc).congr (hfam c u (hc ▸ shift_mem_pureBraidGroup _ hzp)
        (by rw [hu, hc]; rfl))
      have e : ψ z = ((M.filter fun p =>
          decide (p.2 ∈ Finset.univ.filter fun q => ε q = -1)).map Prod.fst).prod := by
        rw [hz, map_list_prod]
        simp [hM, List.filter_map, Function.comp_def]
      rw [← e, ← hu, fcls (hu ▸ mul_mem (hψ z hzp) hy) hw, ← hLt ε]
      rfl
    have hsum : S.resolutionSum K v = ∑ U ∈ (Finset.univ : Finset S.doublePoints).powerset,
        (-1 : ℤ) ^ U.card •
          f k (((M.filter fun p => decide (p.2 ∈ U)).map Prod.fst).prod * y) := by
      rw [SingularKnot.resolutionSum]
      refine Finset.sum_bij' (fun ε _ => Finset.univ.filter fun q => ε q = -1)
        (fun U _ q => if q ∈ U then -1 else 1) (by simp) (by simp) (fun ε _ => ?_)
        (fun U _ => by ext q; simp) (fun ε _ => ?_)
      · funext q
        rcases Int.units_eq_one_or (ε q) with e | e <;> simp [e]
      · rw [hval' ε, show ∏ p, ε p =
            (-1) ^ (Finset.univ.filter fun q => ε q = -1).card from ?_, Units.val_pow_eq_pow_val]
        · norm_num
        · rw [← Finset.prod_const, Finset.prod_filter]
          refine Finset.prod_congr rfl fun q _ => ?_
          rcases Int.units_eq_one_or (ε q) with e | e <;> simp [e]
    rw [hsum]
    refine sum_powerset_altValue_eq_zero (n := n) (H := pureBraidGroup (2 * k + 1))
      (fun xs y' hxs hy' hlen' => ?_) (fun p hp => ?_) ?_ hy
    · have := hval.altValue_eq_zero (xs.map fun x => (x, 1)) (fun p hp => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
          exact ⟨le_rfl, mem_pureGamma_one (hxs x hx)⟩)
        (by simp [Function.comp_def]; omega) (one_mem _) hy'
      simpa [Function.comp_def] using this
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (show p ∈ F.map _ from hp)
      exact hψ _ (hF q hq)
    · simp [SingularKnot.numDoublePoints] at hS ⊢
      omega
  have := h _ v hv
  exact (heq.quot_mk_eq_iff K K').1 (Additive.ofMul.injective this)

end GammaEquiv

end Canon
