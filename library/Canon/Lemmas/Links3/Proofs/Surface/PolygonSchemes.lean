import Canon.Lemmas.Manifold3.SeifertIsotopy.PolygonTypes
import Canon.Published3.Surface.PolygonScheme

/-!
# Presentations of surfaces as polygons and the words of polygons

`Manifold3.SeifertIsotopy.PolygonGluing n F` says that a map `F` of the closed disc onto a surface
glues the sides of a polygon with `n` sides in pairs, and keeps an order of the corners at every
vertex. The official polygons (`Published3.PolygonScheme`) are words. Every presentation has a word,
and the official surface of this word is the presented surface. That every word has a presentation
is proved in `Canon.Lemmas.Links3.Proofs.Surface.WordPolygons`.

## Main definitions

* `Published3.Links.PolygonSchemes.IsWordOf P Q`: the word `Q` says which sides `P` glues.

## Main results

* `Published3.Links.PolygonSchemes.exists_homeomorph`: the surface of the word is the presented one.
* `Published3.Links.PolygonSchemes.exists_word_homeomorph`: every presentation is that of a word.
* `Published3.Links.PolygonSchemes.isWordOf_spherePolygon`, `isWordOf_orientablePolygon` and
  `isWordOf_crosscapPolygon`: the words of the standard polygons are the official ones.
-/

noncomputable section

open Manifold3.SeifertIsotopy Metric Set unitInterval

namespace Published3.Links.PolygonSchemes

variable {A : Type*} [DecidableEq A] {B : Type*} [TopologicalSpace B] {n : ℕ} {F : ℂ → B}

/-- The word `Q` glues every side `k` of a polygon with `n` sides to the side `p k`, backwards if
`r k` is true: two sides have the same letter exactly if they are glued, and then one of the letters
is inverted exactly if they are glued backwards. -/
structure Glues (Q : PolygonScheme A) (n : ℕ) (p : ℕ → ℕ) (r : ℕ → Bool) : Prop where
  /-- There is one letter for each side. -/
  length_eq : Q.word.length = n
  /-- The letters say which sides are glued. -/
  letter_eq_iff : ∀ (k l : ℕ) (x y : A × Bool), Q.word[k]? = some x → Q.word[l]? = some y →
    (x.1 = y.1 ↔ l = k ∨ l = p k)
  /-- The exponents say in which direction. -/
  rev_eq : ∀ (k : ℕ) (x y : A × Bool), Q.word[k]? = some x → Q.word[p k]? = some y →
    r k = (x.2 ^^ y.2)

/-- The word `Q` is the word of the presentation `P`: it glues the same sides in the same way. -/
abbrev IsWordOf (P : PolygonGluing n F) (Q : PolygonScheme A) : Prop := Glues Q n P.partner P.rev

/-- Glued sides have the same image, with their end points. -/
theorem apply_side [T2Space B] (P : PolygonGluing n F) {k : ℕ} (hk : k < n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    F (rim n (k + s)) = F (rim n (P.partner k + flipParam (P.rev k) s)) := by
  have hc : IsClosed {s : ℝ | F (rim n (k + s)) =
      F (rim n (P.partner k + flipParam (P.rev k) s))} := by
    have h := continuous_rim n
    have h' : Continuous (flipParam (P.rev k)) := by unfold flipParam; split_ifs <;> fun_prop
    exact isClosed_eq (P.continuous.comp (continuous_subtype_val.comp (h.comp (by fun_prop))))
      (P.continuous.comp (continuous_subtype_val.comp (h.comp (by fun_prop))))
  have h := hc.closure_subset_iff.2 fun s (hs : s ∈ Ioo (0 : ℝ) 1) =>
    (P.side_eq_iff k hk _ (P.partner_lt k hk) s hs _ (flipParam_mem hs _)).2 (.inr ⟨rfl, rfl⟩)
  rw [closure_Ioo zero_ne_one] at h
  exact h hs

/-- A point of the rim of the closed disc. -/
def rimPoint (n : ℕ) (t : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨rim n t, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

/-- The points of the sides of the polygon of a word. -/
theorem sidePoint_eq (Q : PolygonScheme A) (r : Fin Q.word.length) (t : I) :
    Q.sidePoint r t = rimPoint Q.word.length (r + flipParam (!(Q.word.get r).2) t) := by
  refine Subtype.ext (congrArg (fun x : ℝ => (Circle.exp (2 * Real.pi * (r + x) / _) : ℂ)) ?_)
  cases (Q.word.get r).2 <;> simp [flipParam]

/-- The point of the surface of a word under a point of the rim. -/
def rimClass (Q : PolygonScheme A) (t : ℝ) : Q.Surface := Quot.mk _ (rimPoint Q.word.length t)

variable {P : PolygonGluing n F} {Q : PolygonScheme A}

/-- The official surface glues the sides that the word glues. -/
theorem Glues.rimClass_side {p : ℕ → ℕ} {r : ℕ → Bool} (h : Glues Q n p r) {k : ℕ} (hk : k < n)
    (hl : p k < n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    rimClass Q (k + s) = rimClass Q (p k + flipParam (r k) s) := by
  obtain rfl := h.length_eq
  have hx := List.getElem?_eq_getElem hk
  have hy := List.getElem?_eq_getElem hl
  refine Quot.sound ⟨⟨k, hk⟩, ⟨p k, hl⟩, ⟨flipParam (!Q.word[k].2) s, ?_⟩,
    (h.letter_eq_iff _ _ _ _ hx hy).2 (.inr rfl), ?_, ?_⟩
  · unfold flipParam
    split_ifs
    exacts [⟨by linarith [hs.2], by linarith [hs.1]⟩, hs]
  · rw [sidePoint_eq]
    simp only [List.get_eq_getElem]
    congr 2
    cases Q.word[k].2 <;> simp [flipParam]
  · rw [sidePoint_eq, h.rev_eq k _ _ hx hy]
    simp only [List.get_eq_getElem]
    congr 2
    cases Q.word[k].2 <;> cases Q.word[p k].2 <;> simp [flipParam]

/-- The corner at an end of a side. -/
theorem rimPoint_sideCorner {k : ℕ} (hk : k < n) (e : Bool) :
    rimPoint n (sideCorner n k e) = rimPoint n (k + e.toNat) := by
  refine Subtype.ext (congrArg (fun z : Circle => (z : ℂ))
    ((rim_eq_rim_iff (Nat.zero_lt_of_lt hk)).2 ⟨-(((k + e.toNat) / n : ℕ) : ℤ), ?_⟩))
  have h : ((sideCorner n k e : ℕ) : ℝ) + n * ((k + e.toNat) / n : ℕ) = k + e.toNat := by
    exact_mod_cast Nat.mod_add_div (k + e.toNat) n
  rw [Int.cast_neg, Int.cast_natCast]
  linarith

/-- The corner at the glued end of a glued side. -/
theorem rimPoint_flipParam {k : ℕ} (hk : k < n) (b e : Bool) :
    rimPoint n (k + flipParam b e.toNat) = rimPoint n (sideCorner n k (e ^^ b)) := by
  rw [rimPoint_sideCorner hk]
  cases b <;> cases e <;> simp [flipParam]

/-- Glued half sides have the same corner in the official surface. -/
theorem Glues.rimClass_sideCorner {p : ℕ → ℕ} {r : ℕ → Bool} (h : Glues Q n p r) {k : ℕ}
    (hk : k < n) (hl : p k < n) (e : Bool) :
    rimClass Q (sideCorner n k e) = rimClass Q (sideCorner n (p k) (e ^^ r k)) := by
  have h3 := h.rimClass_side hk hl (s := e.toNat) (by cases e <;> simp)
  obtain rfl := h.length_eq
  rw [rimClass, rimClass, rimPoint_sideCorner hk, ← rimPoint_flipParam hl]
  exact h3

/-- The next corner in the cyclic order of a vertex is the same point of the official surface. -/
theorem exists_next (h : IsWordOf P Q) {c : ℕ} (hc : c < n) : ∃ c' < n, P.cls c' = P.cls c ∧
    P.place c' = (P.place c + 1) % P.deg (P.cls c) ∧ rimClass Q c' = rimClass Q c := by
  set e := P.mirror c with he
  set k := cornerSide n c e
  have hk : k < n := cornerSide_lt hc e
  have hkc : sideCorner n k e = c := sideCorner_cornerSide hc e
  have hl := P.partner_lt k hk
  set c' := sideCorner n (P.partner k) (e ^^ P.rev k) with hc'
  have hc'n : c' < n := sideCorner_lt hl _
  obtain ⟨h1, h2⟩ := P.ray_eq k hk e
  rw [hkc, ← hc'] at h1
  rw [hkc, ← hc', ← h1, ← he, show (!e ^^ e) = true by cases e <;> rfl, Bool.toNat_true] at h2
  refine ⟨c', hc'n, h1.symm, ?_, hkc ▸ (h.rimClass_sideCorner hk hl e).symm⟩
  have hp := P.place_lt c hc
  have hp' := P.place_lt c' hc'n
  rw [← h1] at hp'
  cases hb : ((!(e ^^ P.rev k)) ^^ P.mirror c') with
  | false => rw [h2, hb, Bool.toNat_false, add_zero, Nat.mod_eq_of_lt hp']
  | true =>
    -- both half sides would lie on the same ray of the same corner
    rw [hb, Bool.toNat_true] at h2
    have h3 : P.place c = P.place c' := by
      have := Nat.ModEq.add_right_cancel' 1 h2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hp'] at this
    have h4 := P.place_injective c hc c' hc'n h1 h3
    rw [← h4, ← he] at hb
    have h5 : (e ^^ P.rev k) = e := by
      revert hb
      cases e <;> cases P.rev k <;> simp
    have h6 := cornerSide_sideCorner hl (e ^^ P.rev k)
    rw [← hc', ← h4, h5] at h6
    exact absurd h6.symm (P.partner_ne k hk)

/-- The corners of one vertex are the same point of the official surface. -/
theorem rimClass_eq_of_cls_eq (h : IsWordOf P Q) {k l : ℕ} (hk : k < n) (hl : l < n)
    (hkl : P.cls k = P.cls l) : rimClass Q k = rimClass Q l := by
  have hj : ∀ j : ℕ, ∃ c < n, P.cls c = P.cls k ∧
      P.place c = (P.place k + j) % P.deg (P.cls k) ∧ rimClass Q c = rimClass Q k := fun j => by
    induction j with
    | zero => exact ⟨k, hk, rfl, (Nat.mod_eq_of_lt (P.place_lt k hk)).symm, rfl⟩
    | succ j ih =>
      obtain ⟨c, hc, h1, h2, h3⟩ := ih
      obtain ⟨c', hc', h1', h2', h3'⟩ := exists_next h hc
      exact ⟨c', hc', h1'.trans h1, by rw [h2', h1, h2, Nat.mod_add_mod, add_assoc], h3'.trans h3⟩
  obtain ⟨c, hc, h1, h2, h3⟩ := hj (P.place l + P.deg (P.cls k) - P.place k)
  have hkd := P.place_lt k hk
  have hld := P.place_lt l hl
  rw [← hkl] at hld
  rw [Nat.add_sub_cancel' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hld] at h2
  rw [← h3, P.place_injective c hc l hl (h1.trans hkl) h2]

/-- A function that agrees on glued sides agrees on the points that the word glues. -/
theorem Glues.apply_eq {p : ℕ → ℕ} {r : ℕ → Bool} (h : Glues Q n p r) {X : Type*}
    {f : closedBall (0 : ℂ) 1 → X} (hf : ∀ k < n, ∀ s ∈ Icc (0 : ℝ) 1,
      f (rimPoint n (k + s)) = f (rimPoint n (p k + flipParam (r k) s)))
    {v w : closedBall (0 : ℂ) 1} (hvw : Q.Glued v w) : f v = f w := by
  obtain rfl := h.length_eq
  obtain ⟨k, l, t, hkl, rfl, rfl⟩ := hvw
  have hx := List.getElem?_eq_getElem k.2
  have hy := List.getElem?_eq_getElem l.2
  rcases (h.letter_eq_iff _ _ _ _ hx hy).1 hkl with e | e
  · rw [Fin.ext e]
  · have h1 := hf k k.2 (flipParam (!Q.word[(k : ℕ)].2) t) (by
      unfold flipParam
      split_ifs
      exacts [⟨by linarith [t.2.2], by linarith [t.2.1]⟩, t.2])
    rw [sidePoint_eq, sidePoint_eq]
    refine h1.trans (congrArg (fun x : ℝ => f (rimPoint _ x)) ?_)
    rw [h.rev_eq k _ Q.word[(l : ℕ)] hx (by rw [← e, hy]), ← e, List.get_eq_getElem]
    cases Q.word[(k : ℕ)].2 <;> cases Q.word[(l : ℕ)].2 <;> simp [flipParam]

/-- Points that the word glues have the same image. -/
theorem apply_eq_of_glued [T2Space B] (h : IsWordOf P Q) {v w : closedBall (0 : ℂ) 1}
    (hvw : Q.Glued v w) : F v = F w :=
  h.apply_eq (f := fun v => F v) (fun _ hk _ hs => apply_side P hk hs) hvw

/-- Points of the disc have the same image exactly if they are the same point of the official
surface. -/
theorem apply_eq_iff [T2Space B] (h : IsWordOf P Q) (v w : closedBall (0 : ℂ) 1) :
    F v = F w ↔ (Quot.mk _ v : Q.Surface) = Quot.mk _ w := by
  refine ⟨fun e => ?_, fun e => congrArg
    (Quot.lift (fun v : closedBall (0 : ℂ) 1 => F v) fun _ _ => apply_eq_of_glued h) e⟩
  have hv := mem_closedBall_zero_iff.1 v.2
  have hw := mem_closedBall_zero_iff.1 w.2
  rcases hv.lt_or_eq with hv1 | hv1
  · rw [Subtype.ext (P.apply_eq_of_norm_lt v w hv1 hw e)]
  rcases hw.lt_or_eq with hw1 | hw1
  · rw [Subtype.ext (P.apply_eq_of_norm_lt w v hw1 hv e.symm)]
  have hrim : ∀ v : closedBall (0 : ℂ) 1, ‖(v : ℂ)‖ = 1 →
      ∃ k < n, ∃ s ∈ Ico (0 : ℝ) 1, v = rimPoint n (k + s) := fun v hv => by
    obtain ⟨k, hk, s, hs, e⟩ := exists_rim_eq P.pos ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
    exact ⟨k, hk, s, hs, Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) e).symm⟩
  obtain ⟨k, hk, s, hs, rfl⟩ := hrim v hv1
  obtain ⟨l, hl, u, hu, rfl⟩ := hrim w hw1
  have hvertex := rimClass_eq_of_cls_eq h hk hl
  have hside := h.rimClass_side hk (P.partner_lt k hk) (Ico_subset_Icc_self hs)
  obtain rfl := h.length_eq
  rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases hu.1.eq_or_lt with rfl | hu0
  · rw [add_zero, add_zero] at e ⊢
    exact hvertex ((P.vertex_eq_iff k hk l hl).1 e)
  · rw [add_zero] at e
    exact absurd e.symm (P.side_ne_vertex l hl k hk u ⟨hu0, hu.2⟩)
  · rw [add_zero] at e
    exact absurd e (P.side_ne_vertex k hk l hl s ⟨hs0, hs.2⟩)
  · rcases (P.side_eq_iff k hk l hl s ⟨hs0, hs.2⟩ u ⟨hu0, hu.2⟩).1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, hside]

instance (Q : PolygonScheme A) : CompactSpace Q.Surface :=
  inferInstanceAs (CompactSpace (Quot Q.Glued))

/-- **The surface of the word is the presented surface.** -/
theorem exists_homeomorph [T2Space B] (h : IsWordOf P Q) :
    ∃ e : Q.Surface ≃ₜ B, ∀ v : closedBall (0 : ℂ) 1, e (Quot.mk _ v) = F v := by
  let f : Q.Surface → B := Quot.lift (fun v => F v) fun v w e =>
    (apply_eq_iff h v w).2 (Quot.sound e)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨v⟩ ⟨w⟩ e
      exact (apply_eq_iff h v w).1 e
    · intro x
      obtain ⟨v, hv, hvx⟩ := P.exists_apply_eq x
      exact ⟨Quot.mk _ ⟨v, mem_closedBall_zero_iff.2 hv⟩, hvx⟩
  have hc : Continuous f := continuous_quot_lift _ (P.continuous.comp continuous_subtype_val)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) hc, fun _ => rfl⟩

/-- Every presentation has a word. -/
theorem exists_isWordOf (P : PolygonGluing n F) : ∃ Q : PolygonScheme ℕ, IsWordOf P Q := by
  let f : Fin n → ℕ × Bool := fun k =>
    (min (k : ℕ) (P.partner k), !(P.rev k && decide (P.partner k < k)))
  have hf : ∀ {k : ℕ} {x : ℕ × Bool}, (List.ofFn f)[k]? = some x → ∃ hk : k < n, f ⟨k, hk⟩ = x :=
    fun {k x} h => by
      obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 h
      exact ⟨by simpa using hk, by simpa using e⟩
  have hmin : ∀ {k l : ℕ}, k < n → l < n →
      (min k (P.partner k) = min l (P.partner l) ↔ l = k ∨ l = P.partner k) := fun {k l} hk hl => by
    have h1 := P.partner_partner k hk
    have h2 := P.partner_partner l hl
    constructor
    · intro h
      rcases min_choice k (P.partner k) with h3 | h3 <;>
        rcases min_choice l (P.partner l) with h4 | h4 <;> rw [h3, h4] at h
      · exact .inl h.symm
      · exact .inr (by rw [h, h2])
      · exact .inr h.symm
      · exact .inl (by rw [← h1, h, h2])
    · rintro (rfl | rfl)
      · rfl
      · rw [h1, min_comm]
  refine ⟨⟨List.ofFn f, fun x hx => ?_⟩, by simp, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    have h : (Finset.univ.filter fun l => (f k).1 = (f l).1) =
        {k, ⟨P.partner k, P.partner_lt k k.2⟩} := by
      ext l
      simpa [Fin.ext_iff] using hmin k.2 l.2
    rw [List.map_ofFn, ← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
    refine (congrArg Finset.card h).trans (Finset.card_pair fun e => ?_)
    exact P.partner_ne k k.2 (Fin.ext_iff.1 e).symm
  · intro k l x y hx hy
    obtain ⟨hk, rfl⟩ := hf hx
    obtain ⟨hl, rfl⟩ := hf hy
    exact hmin hk hl
  · intro k x y hx hy
    obtain ⟨hk, rfl⟩ := hf hx
    obtain ⟨hl, rfl⟩ := hf hy
    simp only [f, P.partner_partner k hk, P.rev_partner k hk]
    have := P.partner_ne k hk
    rcases lt_or_gt_of_ne this with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]

/-- **Every presentation is that of a word.** -/
theorem exists_word_homeomorph [T2Space B] (P : PolygonGluing n F) :
    ∃ Q : PolygonScheme ℕ, IsWordOf P Q ∧
      ∃ e : Q.Surface ≃ₜ B, ∀ v : closedBall (0 : ℂ) 1, e (Quot.mk _ v) = F v :=
  (exists_isWordOf P).imp fun _ h => ⟨h, exists_homeomorph h⟩

/-- **The two-gon of the sphere** has the official word. -/
theorem isWordOf_spherePolygon : IsWordOf spherePolygon PolygonScheme.sphere where
  length_eq := rfl
  letter_eq_iff k l x y hx hy := by
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 hy
    have hk' : k < 2 := hk
    have hl' : l < 2 := hl
    refine iff_of_true rfl ?_
    show l = k ∨ l = 1 - k
    omega
  rev_eq k x y hx hy := by
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    have hk' : k < 2 := hk
    interval_cases k <;> rfl

/-- The letters of the official word of an orientable surface. -/
theorem orientable_word (g : ℕ) : (PolygonScheme.orientable g).word =
    List.ofFn fun k : Fin (g * 4) => (((⟨k / 4, Nat.div_lt_of_lt_mul (mul_comm g 4 ▸ k.2)⟩,
      ⟨k % 2, Nat.mod_lt _ two_pos⟩) : Fin g × Fin 2), decide ((k : ℕ) % 4 < 2)) := by
  rw [List.ofFn_mul]
  refine (List.flatMap_def.trans (congrArg List.flatten List.ofFn_eq_map.symm)).trans ?_
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  simp [List.ofFn_succ, Fin.ext_iff]
  omega

/-- **The polygons of the orientable surfaces** have the official words. -/
theorem isWordOf_orientablePolygon {g : ℕ} (hg : 0 < g) :
    IsWordOf (orientablePolygon hg) (PolygonScheme.orientable g) where
  length_eq := by rw [orientable_word, List.length_ofFn, mul_comm]
  letter_eq_iff k l x y hx hy := by
    rw [orientable_word] at hx hy
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    simp only [List.getElem_ofFn, Prod.mk.injEq, Fin.mk.injEq]
    show _ ↔ l = k ∨ l = 4 * (k / 4) + (k % 4 + 2) % 4
    omega
  rev_eq k x y hx hy := by
    rw [orientable_word] at hx hy
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    simp only [List.getElem_ofFn]
    show true = (decide (k % 4 < 2) ^^ decide ((4 * (k / 4) + (k % 4 + 2) % 4) % 4 < 2))
    by_cases h : k % 4 < 2
    · rw [decide_eq_true h, decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]
      rfl

/-- The letters of the official word of a nonorientable surface. -/
theorem nonorientable_word (g : ℕ) : (PolygonScheme.nonorientable g).word =
    List.ofFn fun k : Fin (g * 2) => ((⟨k / 2, Nat.div_lt_of_lt_mul (mul_comm g 2 ▸ k.2)⟩ : Fin g),
      true) := by
  rw [List.ofFn_mul]
  refine (List.flatMap_def.trans (congrArg List.flatten List.ofFn_eq_map.symm)).trans ?_
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  simp [List.ofFn_succ, Fin.ext_iff]
  omega

/-- **The polygons of the nonorientable surfaces** have the official words. -/
theorem isWordOf_crosscapPolygon {g : ℕ} (hg : 0 < g) {f : closedBall (0 : ℂ) 1 → B}
    (hf : Continuous f) (hs : Function.Surjective f)
    (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w) :
    IsWordOf (crosscapPolygon hg hf hs hfib) (PolygonScheme.nonorientable g) where
  length_eq := by rw [nonorientable_word, List.length_ofFn, mul_comm]
  letter_eq_iff k l x y hx hy := by
    rw [nonorientable_word] at hx hy
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    simp only [List.getElem_ofFn, Fin.mk.injEq]
    show _ ↔ l = k ∨ l = if k % 2 = 0 then k + 1 else k - 1
    split_ifs <;> omega
  rev_eq k x y hx hy := by
    rw [nonorientable_word] at hx hy
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    simp only [List.getElem_ofFn]
    rfl

end Published3.Links.PolygonSchemes

end
