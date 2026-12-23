/-
The 3-dimensional handlebody `M_{s,t}` as a relative cobordism.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.CapCobordism
import Canon.Lemmas.FiniteTypeFoundations.Examples.TurnedOver
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeUnique
import Canon.StatementNotions.PresentedCobordism

/-!
# The handlebody `M_{s,t}` is a relative cobordism

The cube with `t` handles on its top and `s` handles at its bottom is a relative cobordism from
`F_s` to `F_t`: a handlebody of genus `t` stacked on a handlebody of genus `s` that is turned over.

## Main results

* `StatementNotions.exists_homeomorph_union`: composites of cobordisms that lie in a space.
* `StatementNotions.exists_baseCobordism`: the relative cobordism `M_{s,t}`.
-/

open FiniteTypeFoundations Set Topology

noncomputable section

namespace StatementNotions

open Cobordism

/-- **A composite in a space**: when copies of two cobordisms in a space `X` meet like the factors
of a composite, their union is the composite. -/
theorem exists_homeomorph_union {g h f : ℕ} {M : Cobordism g h} {N : Cobordism h f}
    {P : Cobordism g f} (hP : IsComposite M N P) {X : Type*} [TopologicalSpace X] [T2Space X]
    (u : C(M.carrier, X)) (v : C(N.carrier, X)) (hu : Function.Injective u)
    (hv : Function.Injective v) (hm : ∀ a b, u a = v b ↔ ∃ x, a = M.bottom x ∧ b = N.top x) :
    ∃ e : P.carrier ≃ₜ ↥(range u ∪ range v), (∀ x, (e (P.top x) : X) = u (M.top x)) ∧
      (∀ x, (e (P.bottom x) : X) = v (N.bottom x)) ∧ ∀ p : sideFaces,
        (0 ≤ (p : Space) 2 → (e (P.side p) : X) = u (M.side (sideAt p (2 * (p : Space) 2 - 1)))) ∧
        ((p : Space) 2 ≤ 0 →
          (e (P.side p) : X) = v (N.side (sideAt p (2 * (p : Space) 2 + 1)))) := by
  obtain ⟨i, j, hi, hj, hc, hm', ht, hb, hup, hdown⟩ := hP
  have := M.compactSpace
  have := N.compactSpace
  have := P.compactSpace
  have := P.isTopologicalManifold.t2Space
  let π : C(M.carrier ⊕ N.carrier, P.carrier) := ⟨Sum.elim i j, i.continuous.sumElim j.continuous⟩
  let w : C(M.carrier ⊕ N.carrier, X) := ⟨Sum.elim u v, u.continuous.sumElim v.continuous⟩
  have hπs : Function.Surjective π := range_eq_univ.1 ((Sum.elim_range i j).trans hc)
  have hπ : IsQuotientMap π := π.continuous.isClosedMap.isQuotientMap π.continuous hπs
  have key : ∀ a b, π a = π b ↔ w a = w b := by
    rintro (a | a) (b | b)
    · exact hi.injective.eq_iff.trans hu.eq_iff.symm
    · exact (hm' a b).trans (hm a b).symm
    · exact eq_comm.trans ((hm' b a).trans ((hm b a).symm.trans eq_comm))
    · exact hj.injective.eq_iff.trans hv.eq_iff.symm
  have hw : Function.FactorsThrough w π := fun a b h => (key a b).1 h
  let G : C(P.carrier, X) := hπ.lift w hw
  have hG : ∀ a, G (π a) = w a := DFunLike.congr_fun (hπ.lift_comp w hw)
  have hinj : Function.Injective G := fun x y e => by
    obtain ⟨a, rfl⟩ := hπs x
    obtain ⟨b, rfl⟩ := hπs y
    exact (key a b).2 (by rwa [hG, hG] at e)
  have hr : range G = range u ∪ range v :=
    (hπs.range_comp G).symm.trans ((congrArg range (funext hG)).trans (Sum.elim_range u v))
  have hi' : ∀ a, G (i a) = u a := fun a => hG (.inl a)
  have hj' : ∀ b, G (j b) = v b := fun b => hG (.inr b)
  refine ⟨(G.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (.setCongr hr),
    fun x => (congrArg G (ht x)).trans (hi' _), fun x => (congrArg G (hb x)).trans (hj' _),
    fun p => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (congrArg G ((IsComposite.side_eq hup hdown p).1 h)).trans (hi' _)
  · exact (congrArg G ((IsComposite.side_eq hup hdown p).2 h)).trans (hj' _)

/-- The cube `[-1, 1]² × [-2, 0]` is compressed to the upper half of the cube `[-1, 1]³`, and what
lies above it is moved up by `1`. -/
def upperHalf : Space ≃ₜ Space where
  toFun q := !₂[q 0, q 1, 1 + max (q 2) (q 2 / 2)]
  invFun q := !₂[q 0, q 1, min (q 2 - 1) (2 * (q 2 - 1))]
  left_inv q := by
    have h : min (1 + max (q 2) (q 2 / 2) - 1) (2 * (1 + max (q 2) (q 2 / 2) - 1)) = q 2 := by
      rcases le_total 0 (q 2) with h | h
      · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
      · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
    ext k; fin_cases k
    exacts [rfl, rfl, h]
  right_inv q := by
    have h : 1 + max (min (q 2 - 1) (2 * (q 2 - 1))) (min (q 2 - 1) (2 * (q 2 - 1)) / 2) = q 2 := by
      rcases le_total 1 (q 2) with h | h
      · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    ext k; fin_cases k
    exacts [rfl, rfl, h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A point not above the square of `F_g` lies in the handlebody when it lies in its cube. -/
theorem mem_standardHandlebody_of_nonpos {g : ℕ} {q : Space} (h : q 2 ≤ 0) :
    q ∈ standardHandlebody g ↔ |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ -2 ≤ q 2 := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h' => Or.inl ⟨h', h⟩⟩
  rintro (h' | ⟨h', -⟩)
  exacts [h'.1, by linarith]

/-- The compressed handlebody is the part over the middle of the cube. -/
theorem mem_image_upperHalf_iff {g : ℕ} {q : Space} : q ∈ upperHalf '' standardHandlebody g ↔
    q - vertical ∈ standardHandlebody g ∧ 0 ≤ q 2 := by
  have h2 : (q - vertical) 2 = q 2 - 1 := by simp [vertical]
  have hs : upperHalf.symm q 2 = min (q 2 - 1) (2 * (q 2 - 1)) := rfl
  rw [← upperHalf.coe_toEquiv, Equiv.image_eq_preimage_symm]
  change upperHalf.symm q ∈ standardHandlebody g ↔ _
  rcases le_total 1 (q 2) with h | h
  · have e : upperHalf.symm q = q - vertical := by
      rw [min_eq_left (by linarith)] at hs
      ext k; fin_cases k
      · simp [upperHalf, vertical]
      · simp [upperHalf, vertical]
      · exact hs.trans h2.symm
    rw [e]
    exact ⟨fun h' => ⟨h', by linarith⟩, And.left⟩
  · rw [min_eq_right (by linarith)] at hs
    rw [mem_standardHandlebody_of_nonpos (by linarith), mem_standardHandlebody_of_nonpos
      (by linarith), hs, h2]
    have e0 : upperHalf.symm q 0 = (q - vertical) 0 := by simp [upperHalf, vertical]
    have e1 : upperHalf.symm q 1 = (q - vertical) 1 := by simp [upperHalf, vertical]
    rw [e0, e1]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b, by linarith⟩, by linarith⟩,
      fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, by linarith⟩⟩

theorem mirrored_mirrored (q : Space) : mirrored (mirrored q) = q := by
  ext k; fin_cases k <;> simp [mirrored]

/-- A point of the cube lies in the turned over handlebody too. -/
theorem mirrored_sub_mem {g h : ℕ} {q : Space} (hq : q - vertical ∈ standardHandlebody g)
    (h2 : q 2 ≤ 0) : mirrored q - vertical ∈ standardHandlebody h := by
  have e : (q - vertical) 2 = q 2 - 1 := by simp [vertical]
  have e' : (mirrored q - vertical) 2 = -q 2 - 1 := by simp [vertical, mirrored]
  obtain ⟨a, b, c⟩ := (mem_standardHandlebody_of_nonpos (by linarith)).1 hq
  refine ⟨by simpa [vertical, mirrored] using a, by simpa [vertical, mirrored] using b,
    Or.inl ⟨?_, ?_⟩⟩ <;> linarith

/-- **The handlebody `M_{s,t}` has an upper and a lower half.** -/
theorem baseHandlebody_eq (s t : ℕ) : baseHandlebody s t =
    upperHalf '' standardHandlebody t ∪ mirrored '' (upperHalf '' standardHandlebody s) := by
  have hm : ∀ (S : Set Space) q, q ∈ mirrored '' S ↔ mirrored q ∈ S := fun S q =>
    ⟨by rintro ⟨x, hx, rfl⟩; rwa [mirrored_mirrored], fun h => ⟨_, h, mirrored_mirrored q⟩⟩
  have hn : ∀ q : Space, mirrored q 2 = -q 2 := fun q => rfl
  have hs : ∀ x : Space, mirrored (mirrored x - vertical) = x + vertical := fun x => by
    ext k; fin_cases k <;> simp [mirrored, vertical]; ring
  ext q
  rw [mem_union, hm, mem_image_upperHalf_iff, mem_image_upperHalf_iff, hn]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hx' : x + vertical - vertical ∈ standardHandlebody t := by rwa [add_sub_cancel_right]
      rcases le_total 0 ((x + vertical) 2) with h | h
      exacts [Or.inl ⟨hx', h⟩, Or.inr ⟨mirrored_sub_mem hx' h, by linarith⟩]
    · have hx' : mirrored (mirrored x - vertical) - vertical ∈ standardHandlebody s := by
        rwa [hs, add_sub_cancel_right]
      rcases le_total 0 ((mirrored x - vertical) 2) with h | h
      · refine Or.inl ⟨?_, h⟩
        have := mirrored_sub_mem (h := t) hx' (by rw [hn]; linarith)
        rwa [mirrored_mirrored] at this
      · exact Or.inr ⟨hx', by linarith⟩
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl ⟨_, h, sub_add_cancel q vertical⟩
    · refine Or.inr ⟨_, h, ?_⟩
      ext k; fin_cases k <;> simp [mirrored, vertical]

open TurnedOver in
/-- **The handlebody turned over** is a cobordism from `F₀` to `F_g`. -/
theorem exists_turnedHandlebody (g : ℕ) :
    ∃ (M : Cobordism 0 g) (e : M.carrier ≃ₜ standardHandlebody g),
      (∀ x, (e (M.top x) : Space) = x - (2 : ℝ) • vertical) ∧ (∀ x, (e (M.bottom x) : Space) = x) ∧
        ∀ p, (e (M.side p) : Space) = mirrored p - vertical := by
  obtain ⟨M, e, he⟩ := exists_capCobordism g
  have := M.compactSpace
  let Φ := homeomorph 0 g
  let m : C(modelSurface 0 g, M.carrier) := M.param.comp (Φ : C(_, _))
  have hm : IsEmbedding m := M.isEmbedding_param.comp Φ.isEmbedding
  have hr : range m = TopManifold.manifoldBoundary 3 M.carrier :=
    (Φ.surjective.range_comp M.param).trans M.range_param
  obtain ⟨o, ho⟩ := exists_preservesBoundaryOrientation M.isTopologicalManifold hm hr
    ⟨M.orientation⟩
  refine ⟨⟨M.carrier, M.isTopologicalManifold, M.compactSpace, M.connectedSpace, o, m, hm, hr, ho⟩,
    e, fun x => (he _).trans ?_, fun x => (he _).trans ?_, fun p => (he _).trans ?_⟩
  · change turn 0 g (x + vertical) - vertical = _
    rw [turn_top (show (x : Space) + vertical - vertical ∈ standardSurface 0 by simp)]
    module
  · change turn 0 g (x - vertical) - vertical = _
    rw [turn_bottom (show (x : Space) - vertical + vertical ∈ standardSurface g by simp)]
    module
  · exact congrArg (· - vertical) (turn_side p.2.1)

/-- A point at the bottom of the cube of a handlebody is one of the square. -/
theorem exists_eq_sub_two {g : ℕ} {q : Space} (hq : q ∈ standardHandlebody g)
    (h : 1 + max (q 2) (q 2 / 2) ≤ 0) :
    ∃ x : standardSurface 0, (x : Space) = !₂[q 0, q 1, 0] ∧ q = x - (2 : ℝ) • vertical := by
  have h2 : q 2 = -2 := le_antisymm (by linarith [le_max_right (q 2) (q 2 / 2)])
    (hq.2.2.elim And.left fun h => by linarith [h.1])
  refine ⟨⟨!₂[q 0, q 1, 0], hq.1, hq.2.1, le_rfl, Or.inl ⟨rfl, fun i => i.elim0⟩⟩, rfl, ?_⟩
  ext k; fin_cases k <;> simp [vertical, h2]

theorem upperHalf_sub_two {x : Space} (hx : x ∈ standardSurface 0) :
    upperHalf (x - (2 : ℝ) • vertical) = x ∧ mirrored x = x := by
  have h2 : x 2 = 0 := hx.2.2.2.elim And.left fun ⟨i, _⟩ => i.elim0
  constructor <;> ext k <;> fin_cases k <;> simp [upperHalf, mirrored, vertical, h2]

theorem upperHalf_of_nonneg {x : Space} (h : 0 ≤ x 2) : upperHalf x = x + vertical := by
  have h2 : max (x 2) (x 2 / 2) = x 2 := max_eq_left (by linarith)
  ext k; fin_cases k <;> simp [upperHalf, vertical, h2, add_comm]

/-- The side of the cube is kept. -/
theorem upperHalf_side {p q : Space} (h0 : q 0 = p 0) (h1 : q 1 = p 1) (h2 : q 2 = 2 * p 2 - 1)
    (hp : p 2 ≤ 1) : upperHalf (q - vertical) = p := by
  have h : max (q 2 - 1) ((q 2 - 1) / 2) = p 2 - 1 := by
    rw [max_eq_right (by linarith), h2]; ring
  ext k; fin_cases k <;> simp [upperHalf, vertical, h0, h1, h]

/-- **`M_{s,t}` is a relative cobordism** from `F_s` to `F_t`, with the boundary that it has in
space. -/
theorem exists_baseCobordism (s t : ℕ) :
    ∃ (M : Cobordism t s) (e : M.carrier ≃ₜ baseHandlebody s t),
      (∀ x, (e (M.top x) : Space) = x + vertical) ∧
      (∀ x, (e (M.bottom x) : Space) = mirrored x - vertical) ∧
      ∀ p, (e (M.side p) : Space) = p := by
  obtain ⟨A, a, ha⟩ := exists_capCobordism t
  obtain ⟨B, b, hb, hb', hb''⟩ := exists_turnedHandlebody s
  obtain ⟨P, hP⟩ := exists_isComposite A B
  have hmc : Continuous mirrored := by unfold mirrored; fun_prop
  let u : C(A.carrier, Space) := ⟨fun x => upperHalf (a x), by fun_prop⟩
  let v : C(B.carrier, Space) := ⟨fun x => mirrored (upperHalf (b x)), by fun_prop⟩
  have ha' : ∀ x, (a (A.bottom x) : Space) = x - (2 : ℝ) • vertical := fun x =>
    (ha _).trans (by change (x : Space) - vertical - vertical = _; module)
  have hpos : ∀ {g} {q : Space}, q ∈ standardHandlebody g → 0 ≤ 1 + max (q 2) (q 2 / 2) :=
    fun {g q} hq => by
      have : -2 ≤ q 2 := hq.2.2.elim And.left fun h => by linarith [h.1]
      linarith [le_max_right (q 2) (q 2 / 2)]
  have hm : ∀ x y, u x = v y ↔ ∃ z, x = A.bottom z ∧ y = B.top z := fun x y => by
    constructor
    · intro h
      have h0 : (a x : Space) 0 = (b y : Space) 0 := (congrArg (fun q : Space => q 0) h :)
      have h1 : (a x : Space) 1 = (b y : Space) 1 := (congrArg (fun q : Space => q 1) h :)
      have h2 : 1 + max ((a x : Space) 2) ((a x : Space) 2 / 2) =
        -(1 + max ((b y : Space) 2) ((b y : Space) 2 / 2)) := congrArg (fun q : Space => q 2) h
      obtain ⟨z, hz, ez⟩ := exists_eq_sub_two (a x).2 (by linarith [hpos (b y).2])
      obtain ⟨z', hz', ez'⟩ := exists_eq_sub_two (b y).2 (by linarith [hpos (a x).2])
      obtain rfl : z = z' := Subtype.ext (by rw [hz, hz', h0, h1])
      exact ⟨z, a.injective (Subtype.ext (ez.trans (ha' z).symm)),
        b.injective (Subtype.ext (ez'.trans (hb z).symm))⟩
    · rintro ⟨z, rfl, rfl⟩
      change upperHalf (a _) = mirrored (upperHalf (b _))
      rw [ha', hb, (upperHalf_sub_two z.2).1, (upperHalf_sub_two z.2).2]
  obtain ⟨e, ht, hbo, hsi⟩ := exists_homeomorph_union hP u v
    (upperHalf.injective.comp (Subtype.val_injective.comp a.injective))
    ((Function.LeftInverse.injective mirrored_mirrored).comp
      (upperHalf.injective.comp (Subtype.val_injective.comp b.injective))) hm
  have hr : range u ∪ range v = baseHandlebody s t := by
    have hra : range (fun x => (a x : Space)) = standardHandlebody t :=
      (a.surjective.range_comp Subtype.val).trans Subtype.range_coe
    have hrb : range (fun x => (b x : Space)) = standardHandlebody s :=
      (b.surjective.range_comp Subtype.val).trans Subtype.range_coe
    rw [baseHandlebody_eq, ← hra, ← hrb, ← range_comp, ← range_comp, ← range_comp]
    rfl
  refine ⟨P, e.trans (.setCongr hr), fun x => (ht x).trans ?_, fun x => (hbo x).trans ?_,
    fun p => ?_⟩
  · change upperHalf (a (A.param _)) = _
    rw [ha]
    exact (congrArg upperHalf (add_sub_cancel_right (x : Space) vertical)).trans
      (upperHalf_of_nonneg x.2.2.2.1)
  · change mirrored (upperHalf (b (B.bottom x))) = _
    rw [hb', upperHalf_of_nonneg x.2.2.2.1]
    ext k; fin_cases k <;> simp [mirrored, vertical]; ring
  · have hp := abs_le.1 p.2.2
    rcases le_total 0 ((p : Space) 2) with h | h
    · refine ((hsi p).1 h).trans ?_
      change upperHalf (a (A.param _)) = _
      rw [ha]
      obtain ⟨c0, c1, c2⟩ := coe_sideAt p (c := 2 * (p : Space) 2 - 1) ⟨by linarith, by linarith⟩
      exact upperHalf_side c0 c1 c2 hp.2
    · refine ((hsi p).2 h).trans ?_
      change mirrored (upperHalf (b (B.side _))) = _
      rw [hb'']
      obtain ⟨c0, c1, c2⟩ := coe_sideAt p (c := 2 * (p : Space) 2 + 1) ⟨by linarith, by linarith⟩
      refine (congrArg mirrored (upperHalf_side (p := mirrored p)
        (q := mirrored (sideAt p (2 * (p : Space) 2 + 1))) c0 c1 ?_ ?_)).trans (mirrored_mirrored _)
      · change -(sideAt p _ : Space) 2 = 2 * -(p : Space) 2 - 1
        rw [c2]; ring
      · change -(p : Space) 2 ≤ 1
        linarith

end StatementNotions

end
