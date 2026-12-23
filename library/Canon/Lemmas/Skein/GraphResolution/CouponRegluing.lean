import Canon.Lemmas.Combinatorics.PartialInjectionChains
import Canon.Lemmas.Skein.GraphRegluing
import Canon.Lemmas.Skein.GraphResolution.EdgeHomotopy
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Card

/-!
# Existence of regluings

A graph in which some vertices are removed and the edge-ends at them are joined in pairs, every end
to a beginning, reglues to a graph: the chains of joined edges become edges and loops, each cut
into segments of equal length.

## Main results

* `Skein.Regluing.exists_of_join`: the reglued graph with the data of the regluing.
* `Skein.GraphRep.exists_skeinFamily`: every source and sink at one point belong to a family of
  skein related graphs, whose terms have two vertices fewer.
-/

universe u

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

/-- The point with local parameter `t` in the segment with index `i` of the unit interval cut
into `N` segments of equal length. -/
def segPoint (N i : ℕ) (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (((i : ℝ) + t) / N)

/-- The point of a segment is `(i + t) / N`. -/
theorem coe_segPoint {N i : ℕ} (h : i < N) (t : I) :
    (segPoint N i t : ℝ) = ((i : ℝ) + t) / N := by
  have h' : (i : ℝ) + 1 ≤ N := by exact_mod_cast h
  have hN : (0 : ℝ) < N := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  rw [segPoint, Set.projIcc_of_mem]
  constructor
  · exact div_nonneg (add_nonneg (Nat.cast_nonneg i) t.2.1) hN.le
  · rw [div_le_one hN]
    linarith [t.2.2]

/-- The parameter along a segment is strictly increasing. -/
theorem strictMono_segPoint {N i : ℕ} (h : i < N) : StrictMono (segPoint N i) := fun t t' ht ↦
  Subtype.coe_lt_coe.1 (by
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le i) h
    rw [coe_segPoint h, coe_segPoint h]
    exact div_lt_div_of_pos_right (by linarith [Subtype.coe_lt_coe.2 ht]) hN)

/-- The parameter along a segment is continuous. -/
theorem continuous_segPoint (N i : ℕ) : Continuous (segPoint N i) :=
  continuous_projIcc.comp ((continuous_const.add continuous_subtype_val).div_const _)

/-- A segment ends where the next one begins. -/
theorem segPoint_one {N i : ℕ} (h : i + 1 < N) : segPoint N i 1 = segPoint N (i + 1) 0 :=
  Subtype.ext (by
    rw [coe_segPoint (Nat.lt_of_succ_lt h), coe_segPoint h]
    simp)

/-- The last segment ends at `1`. -/
theorem segPoint_last {N i : ℕ} (h : i + 1 = N) : segPoint N i 1 = 1 :=
  Subtype.ext (by
    rw [coe_segPoint (by omega : i < N)]
    subst h
    push_cast
    exact div_self (by positivity))

/-- The first segment begins at `0`. -/
theorem segPoint_zero {N : ℕ} (h : 0 < N) : segPoint N 0 0 = 0 :=
  Subtype.ext (by
    rw [coe_segPoint h]
    simp)

/-- The segments cover the unit interval. -/
theorem exists_segPoint_eq {N : ℕ} (h : 0 < N) (s : I) : ∃ (i : Fin N) (t : I),
    segPoint N i t = s := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h
  rcases eq_or_lt_of_le (s.2.2 : (s : ℝ) ≤ 1) with h1 | h1
  · exact ⟨⟨N - 1, by omega⟩, 1, (segPoint_last (show N - 1 + 1 = N by omega)).trans
      (Subtype.ext h1.symm)⟩
  · have h0 : 0 ≤ (s : ℝ) * N := mul_nonneg s.2.1 hN.le
    have hi : ⌊(s : ℝ) * N⌋₊ < N := (Nat.floor_lt h0).2 (mul_lt_of_lt_one_left hN h1)
    refine ⟨⟨_, hi⟩, ⟨(s : ℝ) * N - ⌊(s : ℝ) * N⌋₊,
      sub_nonneg.2 (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one ((s : ℝ) * N)]⟩,
      Subtype.ext ?_⟩
    rw [coe_segPoint hi]
    field_simp
    ring

/-- Two segments meet only at their ends. -/
theorem segPoint_eq_segPoint {N i j : ℕ} (hi : i < N) (hj : j < N) {t t' : I}
    (h : segPoint N i t = segPoint N j t') (h0 : 0 < t) (h1 : t < 1) : i = j ∧ t = t' := by
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    exact_mod_cast this.ne'
  have h' := congrArg Subtype.val h
  rw [coe_segPoint hi, coe_segPoint hj, div_left_inj' hN] at h'
  have h0' : (0 : ℝ) < t := h0
  have h1' : (t : ℝ) < 1 := h1
  have hij : (i : ℤ) = j := by
    have a : ((i : ℤ) : ℝ) < ((j : ℤ) : ℝ) + 1 := by push_cast; linarith [t'.2.2]
    have b : ((j : ℤ) : ℝ) < ((i : ℤ) : ℝ) + 1 := by push_cast; linarith [t'.2.1]
    norm_cast at a b
    omega
  obtain rfl : i = j := by exact_mod_cast hij
  exact ⟨rfl, Subtype.ext (by linarith)⟩

namespace Regluing

/-- **Existence of a regluing**: if every edge-end at a removed vertex is joined to one beginning
at a removed vertex and conversely, and nothing else is joined, there is a reglued graph. When
the given graph has only `n`-valent sources and sinks, so has the reglued one. -/
theorem exists_of_join (B : SikoraGraph) (del : Set B.V) (J : B.E → B.E → Prop)
    (hs : ∀ x y z, J x y → J x z → y = z) (hp : ∀ x y z, J x z → J y z → x = y)
    (hmem : ∀ x y, J x y → B.tgt x ∈ del ∧ B.src y ∈ del)
    (hpred : ∀ e, B.src e ∈ del → ∃ e', J e' e) (hsucc : ∀ e, B.tgt e ∈ del → ∃ e', J e e') :
    ∃ D : SikoraGraph, Nonempty (Regluing B D del J) ∧ ∀ n, B.IsGn n → D.IsGn n := by
  classical
  obtain ⟨K, hK, cyc, N, φ, hN, hJ⟩ := PartialInjection.exists_chains J hs hp
  let first : {k // ¬cyc k} → B.E := fun a ↦ φ ⟨a.1, ⟨0, hN a.1⟩⟩
  let last : {k // ¬cyc k} → B.E := fun a ↦ φ ⟨a.1, ⟨N a.1 - 1, Nat.sub_lt (hN a.1) one_pos⟩⟩
  have hfirst : ∀ a, B.src (first a) ∉ del := fun a h ↦ by
    obtain ⟨e', he'⟩ := hpred _ h
    obtain ⟨x, rfl⟩ := φ.surjective e'
    obtain ⟨hk, h' | ⟨hc, -, -⟩⟩ := (hJ _ _).1 he'
    · exact Nat.succ_ne_zero _ h'.symm
    · exact a.2 ((show x.1 = a.1 from hk) ▸ hc)
  have hlast : ∀ a, B.tgt (last a) ∉ del := fun a h ↦ by
    obtain ⟨e', he'⟩ := hsucc _ h
    obtain ⟨⟨k, i⟩, rfl⟩ := φ.surjective e'
    obtain ⟨hk, h' | ⟨hc, -, -⟩⟩ := (hJ _ _).1 he'
    · simp only at hk h'
      subst hk
      have := i.2
      omega
    · exact a.2 hc
  have hfirst_of : ∀ e, B.src e ∉ del → ∃ a, first a = e := by
    intro e he
    obtain ⟨⟨k, i⟩, rfl⟩ := φ.surjective e
    have hno : ∀ x, ¬J x (φ ⟨k, i⟩) := fun x hx ↦ he (hmem _ _ hx).2
    have hi : (i : ℕ) = 0 := by
      by_contra h
      exact hno _ ((hJ ⟨k, ⟨i - 1, by omega⟩⟩ ⟨k, i⟩).2
        ⟨rfl, Or.inl (show (i : ℕ) = i - 1 + 1 by omega)⟩)
    have hc : ¬cyc k := fun hc ↦ hno _ ((hJ ⟨k, ⟨N k - 1, Nat.sub_lt (hN k) one_pos⟩⟩ ⟨k, i⟩).2
      ⟨rfl, Or.inr ⟨hc, show N k - 1 + 1 = N k by have := hN k; omega, hi⟩⟩)
    exact ⟨⟨k, hc⟩, congrArg φ (by rw [show i = ⟨0, hN k⟩ from Fin.ext hi])⟩
  have hlast_of : ∀ e, B.tgt e ∉ del → ∃ a, last a = e := by
    intro e he
    obtain ⟨⟨k, i⟩, rfl⟩ := φ.surjective e
    have hno : ∀ x, ¬J (φ ⟨k, i⟩) x := fun x hx ↦ he (hmem _ _ hx).1
    have hi : (i : ℕ) = N k - 1 := by
      by_contra h
      exact hno _ ((hJ ⟨k, i⟩ ⟨k, ⟨i + 1, by omega⟩⟩).2 ⟨rfl, Or.inl rfl⟩)
    have hc : ¬cyc k := fun hc ↦ hno _ ((hJ ⟨k, i⟩ ⟨k, ⟨0, hN k⟩⟩).2
      ⟨rfl, Or.inr ⟨hc, show (i : ℕ) + 1 = N k by have := hN k; omega, rfl⟩⟩)
    exact ⟨⟨k, hc⟩, congrArg φ (by rw [show i = ⟨N k - 1, by omega⟩ from Fin.ext hi])⟩
  have hfirst_inj : Function.Injective first := fun a a' h ↦
    Subtype.ext (congrArg Sigma.fst (φ.injective h))
  have hlast_inj : Function.Injective last := fun a a' h ↦
    Subtype.ext (congrArg Sigma.fst (φ.injective h))
  let half : {k // ¬cyc k} × Bool → B.E × Bool := fun h ↦
    (bif h.2 then last h.1 else first h.1, h.2)
  let src' : {k // ¬cyc k} → {u // u ∉ del} := fun a ↦ ⟨B.src (first a), hfirst a⟩
  let tgt' : {k // ¬cyc k} → {u // u ∉ del} := fun a ↦ ⟨B.tgt (last a), hlast a⟩
  have hbij : ∀ u : {u // u ∉ del}, Set.BijOn half
      {h | (bif h.2 then tgt' h.1 else src' h.1) = u} {h | B.vertexOf h = u.1} := by
    intro u
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ h
      cases b <;> exact congrArg Subtype.val h
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
      obtain rfl : b = b' := congrArg Prod.snd h
      cases b
      · exact congrArg (·, false) (hfirst_inj (congrArg Prod.fst h))
      · exact congrArg (·, true) (hlast_inj (congrArg Prod.fst h))
    · rintro ⟨e, b⟩ h
      cases b
      · obtain ⟨a, rfl⟩ := hfirst_of e (fun hd ↦ u.2 (h ▸ hd))
        exact ⟨(a, false), Subtype.ext h, rfl⟩
      · obtain ⟨a, rfl⟩ := hlast_of e (fun hd ↦ u.2 (h ▸ hd))
        exact ⟨(a, true), Subtype.ext h, rfl⟩
  let D : SikoraGraph :=
    { V := {u // u ∉ del}
      E := {k // ¬cyc k}
      L := {k // cyc k} ⊕ B.L
      src := src'
      tgt := tgt'
      incidenceIndex := fun h ↦ B.incidenceIndex (half h)
      incidenceIndex_bijOn := fun u ↦ by
        have hu := hbij u
        have h0 := (B.incidenceIndex_bijOn u.1).comp hu
        have hc := congrArg Set.ncard hu.image_eq
        rw [hu.injOn.ncard_image] at hc
        exact hc ▸ h0 }
  let str : K → D.E ⊕ D.L := fun k ↦
    if h : cyc k then Sum.inr (Sum.inl ⟨k, h⟩) else Sum.inl ⟨k, h⟩
  have hstr : Function.Injective str := by
    intro k k' h
    simp only [str] at h
    split_ifs at h with h1 h2
    · exact congrArg Subtype.val (Sum.inl_injective (Sum.inr_injective h))
    · exact congrArg Subtype.val (Sum.inl_injective h)
  let prm : (Σ k, Fin (N k)) → I → I := fun x ↦ segPoint (N x.1) x.2
  have hsame : ∀ x y : Σ k, Fin (N k), x.1 = y.1 → ∀ t t', prm x t = prm y t' → 0 < t → t < 1 →
      x = y ∧ t = t' := by
    rintro ⟨k, i⟩ ⟨k', i'⟩ (rfl : k = k') t t' h h0 h1
    obtain ⟨hi, ht⟩ := segPoint_eq_segPoint i.2 i'.2 h h0 h1
    exact ⟨by rw [Fin.ext hi], ht⟩
  refine ⟨D, ⟨
    { vert := Equiv.refl _
      strand := fun e ↦ str (φ.symm e).1
      param := fun e ↦ prm (φ.symm e)
      loop := Sum.inr
      mono := fun e ↦ strictMono_segPoint (φ.symm e).2.2
      cont := fun e ↦ continuous_segPoint _ _
      loop_injective := Sum.inr_injective
      strand_ne := fun e l ↦ by
        simp only [str]
        split_ifs <;> simp
      cover := ?_
      inj := fun e e' t t' he ht h0 h1 ↦
        (hsame _ _ (hstr he) t t' ht h0 h1).imp_left φ.symm.injective.eq_iff.1
      eqv := ?_
      join := ?_
      src := ?_
      tgt := ?_
      pred := hpred
      succ := hsucc }⟩, ?_⟩
  · intro a s
    have hk : (∃ k, str k = a) ∨ ∃ l, a = Sum.inr (Sum.inr l) := by
      rcases a with k | k | l
      · exact Or.inl ⟨k.1, dif_neg k.2⟩
      · exact Or.inl ⟨k.1, dif_pos k.2⟩
      · exact Or.inr ⟨l, rfl⟩
    rcases hk with ⟨k, rfl⟩ | hl
    · obtain ⟨i, t, ht⟩ := exists_segPoint_eq (hN k) s
      exact Or.inl ⟨φ ⟨k, i⟩, t, by rw [φ.symm_apply_apply], by rw [φ.symm_apply_apply]; exact ht⟩
    · exact Or.inr hl
  · intro e e' he
    have aux : ∀ k i (hi : i < N k),
        Relation.EqvGen J (φ ⟨k, ⟨0, hN k⟩⟩) (φ ⟨k, ⟨i, hi⟩⟩) := by
      intro k i
      induction i with
      | zero => exact fun _ ↦ Relation.EqvGen.refl _
      | succ i ih =>
        exact fun hi ↦ Relation.EqvGen.trans _ _ _ (ih (Nat.lt_of_succ_lt hi))
          (Relation.EqvGen.rel _ _ ((hJ _ _).2 ⟨rfl, Or.inl rfl⟩))
    obtain ⟨⟨k, i⟩, rfl⟩ := φ.surjective e
    obtain ⟨⟨k', i'⟩, rfl⟩ := φ.surjective e'
    rw [φ.symm_apply_apply, φ.symm_apply_apply] at he
    obtain rfl : k = k' := hstr he
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (aux k i i.2)) (aux k i' i'.2)
  · intro e e' he
    obtain ⟨⟨k, i⟩, rfl⟩ := φ.surjective e
    obtain ⟨⟨k', i'⟩, rfl⟩ := φ.surjective e'
    simp only [φ.symm_apply_apply]
    obtain ⟨rfl : k = k', h | ⟨hc, hi, hi'⟩⟩ := (hJ _ _).1 he
    · refine ⟨rfl, Or.inl ?_⟩
      have hlt : (i : ℕ) + 1 < N k := lt_of_eq_of_lt h.symm i'.2
      exact (segPoint_one hlt).trans (congrArg (fun j ↦ segPoint (N k) j 0) h.symm)
    · refine ⟨rfl, Or.inr ⟨?_, segPoint_last hi, ?_⟩⟩
      · simp only [str]
        rw [dif_pos (show cyc k from hc)]
        rfl
      · exact (congrArg (fun j ↦ segPoint (N k) j 0) hi').trans (segPoint_zero (hN k))
  · intro e he
    obtain ⟨a, rfl⟩ := hfirst_of e he
    refine ⟨a, ?_, ?_, rfl, rfl⟩
    · simp only [first, φ.symm_apply_apply]
      exact dif_neg a.2
    · simp only [first, φ.symm_apply_apply]
      exact segPoint_zero (hN a.1)
  · intro e he
    obtain ⟨a, rfl⟩ := hlast_of e he
    refine ⟨a, ?_, ?_, rfl, rfl⟩
    · simp only [last, φ.symm_apply_apply]
      exact dif_neg a.2
    · simp only [last, φ.symm_apply_apply]
      exact segPoint_last (show N a.1 - 1 + 1 = N a.1 by have := hN a.1; omega)
  · intro n hB u
    rcases hB u.1 with ⟨hcard, hno⟩ | ⟨hcard, hno⟩
    · refine Or.inl ⟨?_, fun a ha ↦ hno (last a) (congrArg Subtype.val ha)⟩
      rw [← hcard, ← Set.ncard_image_of_injective _ hfirst_inj]
      congr 1
      ext e
      exact ⟨fun ⟨a, ha, he⟩ ↦ he ▸ congrArg Subtype.val ha, fun he ↦ by
        obtain ⟨a, rfl⟩ := hfirst_of e (fun hd ↦ u.2 (he ▸ hd))
        exact ⟨a, Subtype.ext he, rfl⟩⟩
    · refine Or.inr ⟨?_, fun a ha ↦ hno (first a) (congrArg Subtype.val ha)⟩
      rw [← hcard, ← Set.ncard_image_of_injective _ hlast_inj]
      congr 1
      ext e
      exact ⟨fun ⟨a, ha, he⟩ ↦ he ▸ congrArg Subtype.val ha, fun he ↦ by
        obtain ⟨a, rfl⟩ := hlast_of e (fun hd ↦ u.2 (he ▸ hd))
        exact ⟨a, Subtype.ext he, rfl⟩⟩

end Regluing

section Coupon

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

omit [TopologicalSpace X] in
/-- The joining of a coupon at an `n`-valent source `w` and an `n`-valent sink `v` joins every
edge-end at `v` to exactly one beginning at `w` and conversely. -/
theorem couponJoins_spec (C : CellMap X) (τ : Equiv.Perm (Fin n)) {w v : C.1.V}
    (hw : C.1.IsSource n w) (hv : C.1.IsSink n v) (_hne : w ≠ v) :
    (∀ x y z, C.couponJoins n τ w v x y → C.couponJoins n τ w v x z → y = z) ∧
      (∀ x y z, C.couponJoins n τ w v x z → C.couponJoins n τ w v y z → x = y) ∧
      (∀ e, C.1.src e ∈ ({w, v} : Set C.1.V) → ∃ e', C.couponJoins n τ w v e' e) ∧
      ∀ e, C.1.tgt e ∈ ({w, v} : Set C.1.V) → ∃ e', C.couponJoins n τ w v e e' := by
  have hvs : {h : C.1.E × Bool | C.1.vertexOf h = v} = (·, true) '' {e | C.1.tgt e = v} := by
    ext ⟨e, b⟩
    cases b
    · exact iff_of_false (hv.2 e) fun ⟨_, _, h⟩ ↦ Bool.noConfusion (congrArg Prod.snd h)
    · exact ⟨fun h ↦ ⟨e, h, rfl⟩, by
          rintro ⟨_, h, h'⟩
          obtain ⟨rfl, -⟩ := Prod.mk.injEq _ _ _ _ ▸ h'
          exact h⟩
  have hws : {h : C.1.E × Bool | C.1.vertexOf h = w} = (·, false) '' {e | C.1.src e = w} := by
    ext ⟨e, b⟩
    cases b
    · exact ⟨fun h ↦ ⟨e, h, rfl⟩, by
          rintro ⟨_, h, h'⟩
          obtain ⟨rfl, -⟩ := Prod.mk.injEq _ _ _ _ ▸ h'
          exact h⟩
    · exact iff_of_false (hw.2 e) fun ⟨_, _, h⟩ ↦ Bool.noConfusion (congrArg Prod.snd h)
  have hcv : {h : C.1.E × Bool | C.1.vertexOf h = v}.ncard = n := by
    rw [hvs, Set.ncard_image_of_injective _ (Prod.mk_left_injective true)]
    exact hv.1
  have hcw : {h : C.1.E × Bool | C.1.vertexOf h = w}.ncard = n := by
    rw [hws, Set.ncard_image_of_injective _ (Prod.mk_left_injective false)]
    exact hw.1
  have hBv := C.1.incidenceIndex_bijOn v
  have hBw := C.1.incidenceIndex_bijOn w
  change Set.BijOn _ {h | C.1.vertexOf h = v} (Set.Icc 1 (Set.ncard _)) at hBv
  change Set.BijOn _ {h | C.1.vertexOf h = w} (Set.Icc 1 (Set.ncard _)) at hBw
  rw [show Set.ncard {h : C.1.E × Bool | (bif h.2 then C.1.tgt h.1 else C.1.src h.1) = v} = n
    from hcv] at hBv
  rw [show Set.ncard {h : C.1.E × Bool | (bif h.2 then C.1.tgt h.1 else C.1.src h.1) = w} = n
    from hcw] at hBw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x y z ⟨-, hy, i, hi, hi'⟩ ⟨-, hz, j, hj, hj'⟩
    obtain rfl : i = j := Fin.ext (by omega)
    exact congrArg Prod.fst (hBw.injOn (x₁ := (y, false)) (x₂ := (z, false)) hy hz
      (hi'.trans hj'.symm))
  · rintro x y z ⟨hx, -, i, hi, hi'⟩ ⟨hy, -, j, hj, hj'⟩
    obtain rfl : i = j := τ.injective (Fin.ext (by omega))
    exact congrArg Prod.fst (hBv.injOn (x₁ := (x, true)) (x₂ := (y, true)) hx hy
      (hi.trans hj.symm))
  · intro e he
    have he' : C.1.src e = w := he.resolve_right (hv.2 e)
    obtain ⟨hl, hu⟩ := hBw.mapsTo (x := (e, false)) he'
    obtain ⟨⟨e', b⟩, hb, hidx⟩ := hBv.surjOn
      (show (τ.symm ⟨C.1.incidenceIndex (e, false) - 1, by omega⟩ : ℕ) + 1 ∈ Set.Icc 1 n from
        ⟨Nat.le_add_left 1 _, Fin.is_lt _⟩)
    cases b
    · exact absurd hb (hv.2 e')
    · exact ⟨e', hb, he', _, hidx, by rw [Equiv.apply_symm_apply]; simp only; omega⟩
  · intro e he
    have he' : C.1.tgt e = v := he.resolve_left (hw.2 e)
    obtain ⟨hl, hu⟩ := hBv.mapsTo (x := (e, true)) he'
    obtain ⟨⟨e', b⟩, hb, hidx⟩ := hBw.surjOn
      (show (τ ⟨C.1.incidenceIndex (e, true) - 1, by omega⟩ : ℕ) + 1 ∈ Set.Icc 1 n from
        ⟨Nat.le_add_left 1 _, Fin.is_lt _⟩)
    cases b
    · exact ⟨e', he', hb, ⟨C.1.incidenceIndex (e, true) - 1, by omega⟩,
        by simp only; omega, hidx⟩
    · exact absurd hb (hw.2 e')

/-- **Every source and sink with the same image belong to a family of skein related graphs.** -/
theorem GraphRep.exists_skeinFamily (f : GraphRep X n) {w v : f.graph.V}
    (hw : f.graph.IsSource n w) (hv : f.graph.IsSink n v) (hne : w ≠ v)
    (heq : f.map (f.graph.vertex w) = f.map (f.graph.vertex v)) :
    ∃ F : SkeinFamily X n, F.base = f ∧
      ∀ τ, Nat.card (F.term τ).graph.V + 2 = Nat.card f.graph.V := by
  have key : ∀ τ, ∃ g : GraphRep X n, (ofMap f.graph f.map).IsRegluing {w, v}
      ((ofMap f.graph f.map).couponJoins n τ w v) g.graph g.map ∧
      Nat.card g.graph.V + 2 = Nat.card f.graph.V := by
    intro τ
    obtain ⟨h1, h2, h3, h4⟩ := couponJoins_spec (ofMap f.graph f.map) τ hw hv hne
    obtain ⟨D, ⟨R⟩, hGn⟩ := Regluing.exists_of_join f.graph {w, v}
      ((ofMap f.graph f.map).couponJoins n τ w v) h1 h2
      (fun x y hxy ↦ ⟨Set.mem_insert_of_mem _ hxy.1, hxy.2.1 ▸ Set.mem_insert _ _⟩) h3 h4
    obtain ⟨m, hV, hE, hL⟩ := R.exists_map f.map (f.map (f.graph.vertex w)) (by
      rintro u (rfl | rfl)
      · rfl
      · exact heq.symm)
    refine ⟨⟨D, hGn n f.isGn, m⟩, R.isRegluing f.map m hV hE hL, ?_⟩
    show Nat.card D.V + 2 = _
    rw [Nat.card_congr R.vert]
    have : Fintype f.graph.V := Fintype.ofFinite _
    classical
    have hc : ({w, v} : Set f.graph.V).ncard = 2 := Set.ncard_pair hne
    have := Set.ncard_add_ncard_compl ({w, v} : Set f.graph.V)
    rw [hc] at this
    rw [← this, Nat.add_comm]
    rfl
  choose g hg hc using key
  exact ⟨⟨f, w, v, hne, hw, hv, heq, g, hg⟩, rfl, hc⟩

end Coupon

end Skein
