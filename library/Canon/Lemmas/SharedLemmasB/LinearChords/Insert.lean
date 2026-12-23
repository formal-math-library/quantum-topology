/-
A chord inserted into a linear chord diagram next to an end point of another chord.
-/
import Canon.Lemmas.SharedLemmasB.LinearChords.Strand

/-!
# Inserting a chord into a linear chord diagram

The end points of a linear chord diagram are drawn on one strand at the heights `4 i + 2`, and one
more chord is added between two free heights.  The numbers of the end points afterwards are
written out (`pos`), and the four diagrams in which one end of the new chord lies next to one of
the two ends of a chord are a four-term quadruple of linear chord diagrams
(`isFourTerm_of_inserted`).
-/

namespace SharedLemmasB

namespace LinearChords

open StrandChord StrandChord.Diagram

variable {E F F' : LinearChordDiagram} {θ : ℕ → ℕ} {r K K' : ℕ}

/-- The number of drawn chords. -/
theorem card_drawn (hθ : StrictMonoOn θ (Set.Iio (2 * E.degree))) :
    (drawn E θ).card = E.degree := by
  rw [← degree_ofRaw (isValid_drawn hθ.injOn), ofRaw_drawn hθ, degree_toStrand]

/-- A valid chord set has two end points for each chord. -/
theorem card_points {T : Finset (Sym2 (Fin 1 × ℕ))} (hT : Raw.IsValid T) :
    (Raw.points T).card = 2 * T.card := by
  unfold Raw.points
  rw [Finset.card_biUnion fun c hc c' hc' hne => hT.2 c hc c' hc' hne,
    Finset.sum_congr rfl fun c hc => by rw [Sym2.card_toFinset, if_neg (hT.1 c hc)],
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- The chords of `E`, its end points at the heights `4 i + 2`, and one more chord, from the
height `4 r` to the height `K`. -/
def inserted (E : LinearChordDiagram) (r K : ℕ) : Finset (Sym2 (Fin 1 × ℕ)) :=
  insert s((0, 4 * r), (0, K)) (drawn E fun i => 4 * i + 2)

/-- The number of the end point at the height `h` among the end points of `inserted E r K`. -/
def pos (r K h : ℕ) : ℕ := (h + 1) / 4 + (if 4 * r < h then 1 else 0) + if K < h then 1 else 0

/-- The end points after a chord is inserted. -/
theorem mem_points_inserted {x : Fin 1 × ℕ} : x ∈ Raw.points (inserted E r K) ↔
    x.2 = 4 * r ∨ x.2 = K ∨ ∃ i < 2 * E.degree, x.2 = 4 * i + 2 := by
  have h : ∀ j : ℕ, x = (0, j) ↔ x.2 = j := fun j =>
    ⟨fun e => e ▸ rfl, fun e => Prod.ext (Subsingleton.elim _ _) e⟩
  rw [inserted, Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff,
    mem_points_drawn, or_assoc]
  simp only [h]

/-- The chords after a chord is inserted are valid. -/
theorem isValid_inserted (hK : K % 4 = 1 ∨ K % 4 = 3) : Raw.IsValid (inserted E r K) := by
  refine (isValid_drawn fun i _ j _ h => by simpa using h).insert (fun h => ?_) (fun h => ?_)
    (fun h => ?_)
  · have := (Prod.mk.inj h).2
    omega
  · obtain ⟨i, -, h⟩ := mem_points_drawn.mp h
    have := (Prod.mk.inj h).2
    omega
  · obtain ⟨i, -, h⟩ := mem_points_drawn.mp h
    have := (Prod.mk.inj h).2
    omega

/-- One more chord. -/
theorem card_inserted (E : LinearChordDiagram) (r K : ℕ) :
    (inserted E r K).card = E.degree + 1 := by
  rw [inserted, Finset.card_insert_of_notMem, card_drawn fun i _ j _ h => by simpa using h]
  intro h
  obtain ⟨i, -, h⟩ := mem_points_drawn.mp (Raw.mem_points.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩)
  have := (Prod.mk.inj h).2
  omega

/-- The linear chord diagram with a chord inserted has one more chord. -/
theorem degree_of_inserted (hF : toStrand F = ofRaw (inserted E r K))
    (hK : K % 4 = 1 ∨ K % 4 = 3) : F.degree = E.degree + 1 := by
  rw [← degree_toStrand, hF, degree_ofRaw (isValid_inserted hK), card_inserted]

/-- The end points are numbered by `pos`. -/
theorem drawn_of_inserted (hF : toStrand F = ofRaw (inserted E r K)) (hr : r ≤ 2 * E.degree)
    (hK : K % 4 = 1 ∨ K % 4 = 3) (hK' : K < 8 * E.degree) :
    drawn F id = (inserted E r K).image (Sym2.map fun x => (x.1, pos r K x.2)) := by
  have h2 : ∀ x ∈ Raw.points (inserted E r K), ∀ y ∈ Raw.points (inserted E r K), x.1 = y.1 →
      x.2 < y.2 → pos r K x.2 < pos r K y.2 := by
    intro x hx y hy _ hxy
    rw [mem_points_inserted] at hx hy
    unfold pos
    rcases hx with hx | hx | ⟨i, hi, hx⟩ <;> rcases hy with hy | hy | ⟨j, hj, hy⟩ <;>
      rw [hx, hy] at hxy ⊢ <;> split_ifs <;> omega
  have hinj := Raw.injOn_of_strictMono (φ := fun x => (x.1, pos r K x.2)) (fun _ _ => rfl) h2
  have hval := (isValid_inserted (E := E) (r := r) hK).image hinj
  rw [← chords_toStrand, hF, ← ofRaw_image (φ := fun x => (x.1, pos r K x.2))
    (isValid_inserted hK) (fun _ _ => rfl) h2]
  refine chords_ofRaw hval ?_
  have hsub : Raw.points ((inserted E r K).image (Sym2.map fun x => (x.1, pos r K x.2))) =
      (Finset.range (2 * (E.degree + 1))).image fun i => ((0 : Fin 1), i) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rw [Raw.points_image] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [mem_points_inserted] at hy
      refine Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr ?_,
        Prod.ext (Subsingleton.elim _ _) rfl⟩
      show pos r K y.2 < _
      unfold pos
      rcases hy with hy | hy | ⟨i, hi, hy⟩ <;> rw [hy] <;> split_ifs <;> omega
    · rw [card_points hval, Finset.card_image_of_injOn (Raw.map_injOn hinj), card_inserted]
      exact Finset.card_image_le.trans (Finset.card_range _).le
  intro x hx h hh
  rw [hsub] at hx ⊢
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨h, Finset.mem_range.mpr (lt_trans hh (Finset.mem_range.mp hi)), rfl⟩

/-- The partners in the linear chord diagram with a chord inserted. -/
theorem pair_pos (hF : toStrand F = ofRaw (inserted E r K)) (hr : r ≤ 2 * E.degree)
    (hK : K % 4 = 1 ∨ K % 4 = 3) (hK' : K < 8 * E.degree) {h h' : ℕ}
    (hh : s(((0 : Fin 1), h), (0, h')) ∈ inserted E r K) : F.pair (pos r K h) = pos r K h' :=
  (mem_drawn_iff.1 (drawn_of_inserted hF hr hK hK' ▸ Finset.mem_image_of_mem _ hh)).2

/-- When the upper end of the inserted chord moves, the partners are carried along by every
renumbering that carries the end points along. -/
theorem pair_conj (hF : toStrand F = ofRaw (inserted E r K))
    (hF' : toStrand F' = ofRaw (inserted E r K')) (hr : r ≤ 2 * E.degree)
    (hK : K % 4 = 1 ∨ K % 4 = 3) (hK₁ : K < 8 * E.degree)
    (hK' : K' % 4 = 1 ∨ K' % 4 = 3) (hK₁' : K' < 8 * E.degree) {σ τ : ℕ → ℕ}
    (h0 : ∀ i < 2 * E.degree, τ (pos r K' (4 * i + 2)) = pos r K (4 * i + 2) ∧
      σ (pos r K (4 * i + 2)) = pos r K' (4 * i + 2))
    (h1 : τ (pos r K' (4 * r)) = pos r K (4 * r) ∧ σ (pos r K (4 * r)) = pos r K' (4 * r))
    (h2 : τ (pos r K' K') = pos r K K ∧ σ (pos r K K) = pos r K' K')
    (h3 : ∀ i, 2 * (E.degree + 1) ≤ i → τ i = i ∧ σ i = i) (i : ℕ) :
    F'.pair i = σ (F.pair (τ i)) := by
  have hd := degree_of_inserted hF hK
  have hd' := degree_of_inserted hF' hK'
  by_cases hi : i < 2 * F'.degree
  · have hi' := mem_drawn_iff.2 ⟨hi, rfl⟩
    rw [drawn_of_inserted hF' hr hK' hK₁'] at hi'
    obtain ⟨c, hc, hci⟩ := Finset.mem_image.mp hi'
    have hr1 : s(((0 : Fin 1), 4 * r), (0, K)) ∈ inserted E r K := Finset.mem_insert_self _ _
    have hr1' : s(((0 : Fin 1), 4 * r), (0, K')) ∈ inserted E r K' := Finset.mem_insert_self _ _
    have hr2 : s(((0 : Fin 1), K), (0, 4 * r)) ∈ inserted E r K := Sym2.eq_swap ▸ hr1
    have hr2' : s(((0 : Fin 1), K'), (0, 4 * r)) ∈ inserted E r K' := Sym2.eq_swap ▸ hr1'
    have e1 := pair_pos hF hr hK hK₁ hr1
    have e1' := pair_pos hF' hr hK' hK₁' hr1'
    have e2 := pair_pos hF hr hK hK₁ hr2
    have e2' := pair_pos hF' hr hK' hK₁' hr2'
    have e3 : ∀ j < 2 * E.degree, F.pair (pos r K (4 * j + 2)) = pos r K (4 * E.pair j + 2) :=
      fun j hj => pair_pos hF hr hK hK₁ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
    have e3' : ∀ j < 2 * E.degree, F'.pair (pos r K' (4 * j + 2)) = pos r K' (4 * E.pair j + 2) :=
      fun j hj => pair_pos hF' hr hK' hK₁' (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
    have key : i = pos r K' (4 * r) ∨ i = pos r K' K' ∨
        ∃ j < 2 * E.degree, i = pos r K' (4 * j + 2) := by
      have hm : ((0 : Fin 1), i) ∈ Sym2.map (fun x : Fin 1 × ℕ => (x.1, pos r K' x.2)) c := by
        rw [hci]
        exact Sym2.mem_mk_left _ _
      obtain ⟨x, hx, hxi⟩ := Sym2.mem_map.mp hm
      have hx2 := (Prod.mk.inj hxi).2
      rcases mem_points_inserted.mp (Raw.mem_points.mpr ⟨c, hc, hx⟩) with h | h | ⟨j, hj, h⟩
      · exact .inl (by rw [← hx2, h])
      · exact .inr (.inl (by rw [← hx2, h]))
      · exact .inr (.inr ⟨j, hj, by rw [← hx2, h]⟩)
    rcases key with rfl | rfl | ⟨j, hj, rfl⟩
    · rw [e1', h1.1, e1, h2.2]
    · rw [e2', h2.1, e2, h1.2]
    · rw [e3' j hj, (h0 j hj).1, e3 j hj, (h0 _ (pair_lt hj)).2]
  · rw [(F'.pair_eq_self i).2 (by omega), (h3 i (by omega)).1, (F.pair_eq_self i).2 (by omega),
      (h3 i (by omega)).2]

/-- The value of `pos` in its four cases. -/
theorem pos_cases (r K h : ℕ) : ∃ u v, pos r K h = (h + 1) / 4 + u + v ∧
    (4 * r < h ∧ u = 1 ∨ h ≤ 4 * r ∧ u = 0) ∧ (K < h ∧ v = 1 ∨ h ≤ K ∧ v = 0) := by
  refine ⟨_, _, rfl, ?_, ?_⟩ <;> split_ifs <;> omega

/-- The end of the inserted chord changes places with the end point `p`, which has the number `a`
after the chord is inserted. -/
theorem swap_pos {p a : ℕ} (ha : r ≤ p ∧ a = p + 2 ∨ p < r ∧ a = p + 1) :
    (∀ i, Equiv.swap (a - 1) a (pos r (4 * p + 3) (4 * i + 2)) = pos r (4 * p + 1) (4 * i + 2)) ∧
      Equiv.swap (a - 1) a (pos r (4 * p + 3) (4 * r)) = pos r (4 * p + 1) (4 * r) ∧
      Equiv.swap (a - 1) a (pos r (4 * p + 3) (4 * p + 3)) = pos r (4 * p + 1) (4 * p + 1) := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · obtain ⟨u₁, v₁, e₁, f₁, g₁⟩ := pos_cases r (4 * p + 1) (4 * i + 2)
    obtain ⟨u₂, v₂, e₂, f₂, g₂⟩ := pos_cases r (4 * p + 3) (4 * i + 2)
    rw [e₁, e₂, Equiv.swap_apply_def]
    split_ifs <;> omega
  · obtain ⟨u₁, v₁, e₁, f₁, g₁⟩ := pos_cases r (4 * p + 1) (4 * r)
    obtain ⟨u₂, v₂, e₂, f₂, g₂⟩ := pos_cases r (4 * p + 3) (4 * r)
    rw [e₁, e₂, Equiv.swap_apply_def]
    split_ifs <;> omega
  · obtain ⟨u₁, v₁, e₁, f₁, g₁⟩ := pos_cases r (4 * p + 1) (4 * p + 1)
    obtain ⟨u₂, v₂, e₂, f₂, g₂⟩ := pos_cases r (4 * p + 3) (4 * p + 3)
    rw [e₁, e₂, Equiv.swap_apply_def]
    split_ifs <;> omega

/-- The end of the inserted chord moves from the end point `p` to the end point `q`. -/
theorem shift_pos {p q a b : ℕ} (hp : p < q) (ha : r ≤ p ∧ a = p + 2 ∨ p < r ∧ a = p + 1)
    (hb : r ≤ q ∧ b = q + 2 ∨ q < r ∧ b = q + 1) {σ τ : ℕ → ℕ}
    (hσ : ∀ j, σ j = if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j)
    (hτ : ∀ i, τ i = if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i) :
    (∀ i, τ (pos r (4 * q + 1) (4 * i + 2)) = pos r (4 * p + 1) (4 * i + 2) ∧
      σ (pos r (4 * p + 1) (4 * i + 2)) = pos r (4 * q + 1) (4 * i + 2)) ∧
    (τ (pos r (4 * q + 1) (4 * r)) = pos r (4 * p + 1) (4 * r) ∧
      σ (pos r (4 * p + 1) (4 * r)) = pos r (4 * q + 1) (4 * r)) ∧
    (τ (pos r (4 * q + 1) (4 * q + 1)) = pos r (4 * p + 1) (4 * p + 1) ∧
      σ (pos r (4 * p + 1) (4 * p + 1)) = pos r (4 * q + 1) (4 * q + 1)) := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · obtain ⟨u₁, v₁, e₁, f₁, g₁⟩ := pos_cases r (4 * p + 1) (4 * i + 2)
    obtain ⟨u₂, v₂, e₂, f₂, g₂⟩ := pos_cases r (4 * q + 1) (4 * i + 2)
    rw [e₁, e₂, hσ, hτ]
    constructor <;> split_ifs <;> omega
  · obtain ⟨u₁, v₁, e₁, f₁, g₁⟩ := pos_cases r (4 * p + 1) (4 * r)
    obtain ⟨u₂, v₂, e₂, f₂, g₂⟩ := pos_cases r (4 * q + 1) (4 * r)
    rw [e₁, e₂, hσ, hτ]
    constructor <;> split_ifs <;> omega
  · obtain ⟨u₁, v₁, e₁, f₁, g₁⟩ := pos_cases r (4 * p + 1) (4 * p + 1)
    obtain ⟨u₂, v₂, e₂, f₂, g₂⟩ := pos_cases r (4 * q + 1) (4 * q + 1)
    rw [e₁, e₂, hσ, hτ]
    constructor <;> split_ifs <;> omega

/-- The partners after the end of the inserted chord has moved across the end point `p`. -/
theorem pair_swap {p a : ℕ} (hp : p < 2 * E.degree)
    (ha : r ≤ p ∧ a = p + 2 ∨ p < r ∧ a = p + 1) (hr : r ≤ 2 * E.degree)
    (hF : toStrand F = ofRaw (inserted E r (4 * p + 1)))
    (hF' : toStrand F' = ofRaw (inserted E r (4 * p + 3))) (i : ℕ) :
    F'.pair i = Equiv.swap (a - 1) a (F.pair (Equiv.swap (a - 1) a i)) := by
  obtain ⟨h0, h1, h2⟩ := swap_pos ha
  have hs : ∀ {x y}, Equiv.swap (a - 1) a x = y → Equiv.swap (a - 1) a y = x := fun h => by
    rw [← h, Equiv.swap_apply_self]
  refine pair_conj hF hF' hr (by omega) (by omega) (by omega) (by omega)
    (fun i _ => ⟨h0 i, hs (h0 i)⟩) ⟨h1, hs h1⟩ ⟨h2, hs h2⟩ (fun i hi => ?_) i
  rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  exact ⟨rfl, rfl⟩

/-- The four diagrams with the end of the inserted chord next to one of the ends of a chord form
a four-term quadruple. -/
theorem isFourTerm_of_inserted {p q : ℕ} (hp : p < q) (hq : q < 2 * E.degree) (hpq : E.pair p = q)
    (hr : r ≤ 2 * E.degree) {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h1 : toStrand D₁ = ofRaw (inserted E r (4 * p + 1)))
    (h2 : toStrand D₂ = ofRaw (inserted E r (4 * p + 3)))
    (h3 : toStrand D₃ = ofRaw (inserted E r (4 * q + 1)))
    (h4 : toStrand D₄ = ofRaw (inserted E r (4 * q + 3))) :
    LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄ := by
  have d1 := degree_of_inserted h1 (by omega)
  have d2 := degree_of_inserted h2 (by omega)
  have d3 := degree_of_inserted h3 (by omega)
  have d4 := degree_of_inserted h4 (by omega)
  have hab := pair_pos h1 hr (by omega) (by omega) (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (by omega), by rw [hpq]⟩))
  obtain ⟨u, v, ha, hu, hv⟩ := pos_cases r (4 * p + 1) (4 * p + 2)
  obtain ⟨u', v', hb, hu', hv'⟩ := pos_cases r (4 * p + 1) (4 * q + 2)
  generalize pos r (4 * p + 1) (4 * p + 2) = a at hab ha
  generalize pos r (4 * p + 1) (4 * q + 2) = b at hab hb
  have ha' : r ≤ p ∧ a = p + 2 ∨ p < r ∧ a = p + 1 := by omega
  have hb' : r ≤ q ∧ b = q + 2 ∨ q < r ∧ b = q + 1 := by omega
  clear ha hu hv hb hu' hv'
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℕ, ∀ j, σ j = if j = a - 1 then b - 1 else
      if a ≤ j ∧ j < b then j - 1 else j := ⟨_, fun _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℕ, ∀ i, τ i = if i = b - 1 then a - 1 else
      if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i := ⟨_, fun _ => rfl⟩
  obtain ⟨k0, k1, k2⟩ := shift_pos hp ha' hb' hσ hτ
  have h13 : ∀ i, D₃.pair i = σ (D₁.pair (τ i)) :=
    pair_conj h1 h3 hr (by omega) (by omega) (by omega) (by omega) (fun i _ => k0 i) k1 k2
      fun i hi => by
        rw [hσ, hτ, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact ⟨rfl, rfl⟩
  exact ⟨by omega, by omega, by omega, a, b, by omega, by omega, hab,
    pair_swap (by omega) ha' hr h1 h2, fun i => by rw [h13, hσ, hτ], pair_swap hq hb' hr h3 h4⟩

end LinearChords

end SharedLemmasB
