import Canon.Lemmas.StrandChord.RawFourTerm

/-!
# Resolutions at a foot

Let `C` be a set of chords on strands and `a`, `b`, `c` three more places. Joining `a` to `c` and,
just above, `a` to `b` gives a chord diagram, the resolution at `a`. The resolutions at `a` and at
`b`, with the other two places in both orders, are the four diagrams of a four-term relation with a
fixed chord from `a` to `b`.

## Main definitions

* `SharedLemmasB.StrandFourTerm.resolve`: the resolution.
* `SharedLemmasB.StrandFourTerm.IsTripod`: three places apart from the chords.

## Main results

* `SharedLemmasB.StrandFourTerm.IsTripod.exists_fourTerm`,
  `SharedLemmasB.StrandFourTerm.exists_isTripod`: the diagrams of a four-term relation are the
  resolutions at two of three places.
-/

namespace SharedLemmasB.StrandFourTerm

open StrandChord StrandChord.Diagram

variable {n : ℕ}

/-- All heights doubled. -/
def double (x : Fin n × ℕ) : Fin n × ℕ := (x.1, 2 * x.2)

/-- Doubling the heights is one-to-one. -/
theorem double_injective : Function.Injective (double (n := n)) := fun x y hxy =>
  Prod.ext (Prod.mk.inj hxy).1 (by have := (Prod.mk.inj hxy).2; omega)

/-- The chords `C` and two more, which join `a` to `c` and, just above, `a` to `b`, with all heights
doubled. -/
def resolveChords (C : Finset (Sym2 (Fin n × ℕ))) (a b c : Fin n × ℕ) :
    Finset (Sym2 (Fin n × ℕ)) :=
  insert s(double c, double a) (insert s(double b, (a.1, 2 * a.2 + 1))
    (C.image (Sym2.map double)))

/-- The chord diagram with the chords `C` and two more, which join `a` to `c` and, just above, `a`
to `b`. -/
def resolve (C : Finset (Sym2 (Fin n × ℕ))) (a b c : Fin n × ℕ) : Diagram (Fin n) :=
  ofRaw (resolveChords C a b c)

/-- The places of three feet and of chords: the feet `a`, `b`, `c` are different and no chord of `C`
ends there. -/
structure IsTripod (C : Finset (Sym2 (Fin n × ℕ))) (a b c : Fin n × ℕ) : Prop where
  /-- The chords have different ends and no common end. -/
  isValid : Raw.IsValid C
  /-- The first two feet are different. -/
  ab : a ≠ b
  /-- The last two feet are different. -/
  bc : b ≠ c
  /-- The last foot is not the first one. -/
  ca : c ≠ a
  /-- No chord ends at the first foot. -/
  not_mem_a : a ∉ Raw.points C
  /-- No chord ends at the second foot. -/
  not_mem_b : b ∉ Raw.points C
  /-- No chord ends at the third foot. -/
  not_mem_c : c ∉ Raw.points C

namespace IsTripod

variable {C : Finset (Sym2 (Fin n × ℕ))} {a b c : Fin n × ℕ}

/-- The feet in another order of the same sense. -/
theorem rotate (h : IsTripod C a b c) : IsTripod C b c a :=
  ⟨h.isValid, h.bc, h.ca, h.ab, h.not_mem_b, h.not_mem_c, h.not_mem_a⟩

/-- The feet in the order of the other sense. -/
theorem swap (h : IsTripod C a b c) : IsTripod C a c b :=
  ⟨h.isValid, h.ca.symm, h.bc.symm, h.ab.symm, h.not_mem_a, h.not_mem_c, h.not_mem_b⟩

/-- Doubling all heights keeps the chords and the feet apart. -/
theorem scale (h : IsTripod C a b c) :
    IsTripod (C.image (Sym2.map double)) (double a) (double b) (double c) := by
  have hpt : ∀ {x : Fin n × ℕ}, x ∉ Raw.points C →
      double x ∉ Raw.points (C.image (Sym2.map double)) := fun hx h => by
    rw [Raw.points_image, Finset.mem_image] at h
    obtain ⟨y, hy, hyx⟩ := h
    exact hx (double_injective hyx ▸ hy)
  exact ⟨h.isValid.image double_injective.injOn, double_injective.ne h.ab, double_injective.ne h.bc,
    double_injective.ne h.ca, hpt h.not_mem_a, hpt h.not_mem_b, hpt h.not_mem_c⟩

/-- The set of chords of the resolved diagram is valid. -/
theorem isValid_resolveChords (h : IsTripod C a b c) : Raw.IsValid (resolveChords C a b c) := by
  have hodd : ∀ {i t x}, (i, 2 * t + 1) ≠ double (n := n) x := fun h => by
    have := (Prod.mk.inj h).2
    omega
  refine (h.scale.isValid.insert hodd.symm h.scale.not_mem_b ?_).insert h.scale.ca ?_ ?_
  · intro h
    rw [Raw.points_image, Finset.mem_image] at h
    obtain ⟨y, -, hy⟩ := h
    exact hodd hy.symm
  · rw [Raw.points_insert]
    simp only [Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff, not_or]
    exact ⟨⟨h.scale.bc.symm, hodd.symm⟩, h.scale.not_mem_c⟩
  · rw [Raw.points_insert]
    simp only [Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff, not_or]
    exact ⟨⟨h.scale.ab, hodd.symm⟩, h.scale.not_mem_a⟩

/-- The resolved diagram has two more chords. -/
theorem degree_resolve (h : IsTripod C a b c) : (resolve C a b c).degree = C.card + 2 := by
  rw [resolve, degree_ofRaw h.isValid_resolveChords, resolveChords, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (Sym2.map.injective double_injective)]
  · exact fun hm => h.scale.not_mem_b (Raw.mem_points.2 ⟨_, hm, Sym2.mem_mk_left _ _⟩)
  · rw [Finset.mem_insert, Sym2.eq_iff, not_or]
    refine ⟨?_, fun hm => h.scale.not_mem_c (Raw.mem_points.2 ⟨_, hm, Sym2.mem_mk_left _ _⟩)⟩
    rintro (⟨h1, -⟩ | ⟨-, h1⟩)
    · exact h.scale.bc h1.symm
    · exact h.scale.ab h1

/-- The ends of the chords other than the two places next to `a`. -/
theorem mem_points_resolveChords {w : Fin n × ℕ} (hw : w ∈ Raw.points (resolveChords C a b c)) :
    w = (a.1, 2 * a.2) ∨ w = (a.1, 2 * a.2 + 1) ∨
      ∃ z, (z = b ∨ z = c ∨ z ∈ Raw.points C) ∧ w = (z.1, 2 * z.2) := by
  simp only [resolveChords, Raw.points_insert, Raw.points_image, Finset.mem_union,
    Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_image] at hw
  rcases hw with (h | h) | (h | h) | ⟨z, hz, h⟩
  · exact .inr (.inr ⟨c, .inr (.inl rfl), h⟩)
  · exact .inl h
  · exact .inr (.inr ⟨b, .inl rfl, h⟩)
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨z, .inr (.inr hz), h.symm⟩)

/-- **Places near a foot.** The diagram with the chords `C` and two more that end near `a` depends
only on the order of the ends on the lines. -/
theorem ofRaw_eq_resolve (h : IsTripod C a b c) {p : Fin n × ℕ → Fin n × ℕ} {s t : ℕ} (hst : s < t)
    (h1 : ∀ z, z = b ∨ z = c ∨ z ∈ Raw.points C → (p z).1 = z.1)
    (h2 : ∀ z w, z = b ∨ z = c ∨ z ∈ Raw.points C → w = b ∨ w = c ∨ w ∈ Raw.points C →
      z.1 = w.1 → z.2 < w.2 → (p z).2 < (p w).2)
    (h3 : ∀ z, z = b ∨ z = c ∨ z ∈ Raw.points C → z.1 = a.1 →
      (z.2 < a.2 → (p z).2 < s) ∧ (a.2 < z.2 → t < (p z).2)) :
    ofRaw (insert s(p c, (a.1, s)) (insert s(p b, (a.1, t)) (C.image (Sym2.map p)))) =
      resolve C a b c := by
  have hne : ∀ z, z = b ∨ z = c ∨ z ∈ Raw.points C → z ≠ a := by
    rintro z (rfl | rfl | hz) rfl
    · exact h.ab rfl
    · exact h.ca rfl
    · exact h.not_mem_a hz
  let φ : Fin n × ℕ → Fin n × ℕ := fun w => if w = (a.1, 2 * a.2) then (a.1, s) else
    if w = (a.1, 2 * a.2 + 1) then (a.1, t) else p (w.1, w.2 / 2)
  have hφ0 : φ (a.1, 2 * a.2) = (a.1, s) := if_pos rfl
  have hφ1 : φ (a.1, 2 * a.2 + 1) = (a.1, t) := by
    have : (a.1, 2 * a.2 + 1) ≠ (a.1, 2 * a.2) := fun h => by
      have := (Prod.mk.inj h).2
      omega
    exact (if_neg this).trans (if_pos rfl)
  have hφ : ∀ z, z ≠ a → φ (z.1, 2 * z.2) = p z := by
    intro z hz
    have e1 : (z.1, 2 * z.2) ≠ (a.1, 2 * a.2) := fun h => hz
      (Prod.ext (Prod.mk.inj h).1 (by have := (Prod.mk.inj h).2; omega))
    have e2 : (z.1, 2 * z.2) ≠ (a.1, 2 * a.2 + 1) := fun h => by
      have := (Prod.mk.inj h).2
      omega
    have e3 : (z.1, 2 * z.2 / 2) = z := Prod.ext rfl (by simp)
    exact ((if_neg e1).trans (if_neg e2)).trans (congrArg p e3)
  have hset : insert s(p c, (a.1, s)) (insert s(p b, (a.1, t)) (C.image (Sym2.map p))) =
      (resolveChords C a b c).image (Sym2.map φ) := by
    rw [resolveChords, Finset.image_insert, Finset.image_insert, Sym2.map_mk, Sym2.map_mk, double,
      double, double, hφ0, hφ1, hφ c (hne c (.inr (.inl rfl))), hφ b (hne b (.inl rfl)),
      Raw.image_image_map]
    congr 2
    exact Raw.image_map_congr fun z hz => (hφ z (hne z (.inr (.inr hz)))).symm
  rw [hset, resolve]
  refine ofRaw_image h.isValid_resolveChords (fun w hw => ?_) fun w hw w' hw' h5 h6 => ?_
  · rcases mem_points_resolveChords hw with rfl | rfl | ⟨z, hz, rfl⟩
    · rw [hφ0]
    · rw [hφ1]
    · rw [hφ z (hne z hz), h1 z hz]
  · rcases mem_points_resolveChords hw with rfl | rfl | ⟨z, hz, rfl⟩ <;>
      rcases mem_points_resolveChords hw' with rfl | rfl | ⟨z', hz', rfl⟩ <;>
      simp only [hφ0, hφ1] at h5 h6 ⊢
    · omega
    · exact hst
    · rw [hφ z' (hne z' hz')]
      have := (h3 z' hz' h5.symm).2 (by omega)
      omega
    · omega
    · omega
    · rw [hφ z' (hne z' hz')]
      exact (h3 z' hz' h5.symm).2 (by omega)
    · rw [hφ z (hne z hz)]
      exact (h3 z hz h5).1 (by omega)
    · rw [hφ z (hne z hz)]
      have hza : z.2 ≠ a.2 := fun e => hne z hz (Prod.ext h5 e)
      exact ((h3 z hz h5).1 (by omega)).trans hst
    · rw [hφ z (hne z hz), hφ z' (hne z' hz')]
      exact h2 z z' hz hz' h5 (by omega)

/-- A change of heights that keeps the order of the feet and of the ends of chords does not change
the resolved diagram. -/
theorem resolve_image (h : IsTripod C a b c) {φ : Fin n × ℕ → Fin n × ℕ} (h1 : ∀ z, (φ z).1 = z.1)
    (h2 : ∀ z w, z = a ∨ z = b ∨ z = c ∨ z ∈ Raw.points C →
      w = a ∨ w = b ∨ w = c ∨ w ∈ Raw.points C → z.1 = w.1 → z.2 < w.2 → (φ z).2 < (φ w).2) :
    resolve (C.image (Sym2.map φ)) (φ a) (φ b) (φ c) = resolve C a b c := by
  have key := h.ofRaw_eq_resolve (p := fun z => ((φ z).1, 2 * (φ z).2)) (s := 2 * (φ a).2)
    (t := 2 * (φ a).2 + 1) (by omega) (fun z _ => h1 z) (fun z w hz hw h3 h4 => by
      have := h2 z w (.inr hz) (.inr hw) h3 h4
      simp only
      omega) fun z hz h3 => ⟨fun h4 => by
        have := h2 z a (.inr hz) (.inl rfl) h3 h4
        simp only
        omega, fun h4 => by
        have := h2 a z (.inl rfl) (.inr hz) h3.symm h4
        simp only
        omega⟩
  have ha : double (φ a) = (a.1, 2 * (φ a).2) := Prod.ext (h1 a) rfl
  rw [resolve, ← key, resolveChords, Raw.image_image_map, ha, h1 a]
  rfl

/-- **The four diagrams of a four-term relation.** The resolutions at the feet `a` and `b` are the
diagrams of a four-term relation with the fixed chord from `a` to `b`. -/
theorem exists_fourTerm (h : IsTripod C a b c) : ∃ (D : Diagram (Fin n)) (p q r : Fin n × ℕ),
    s(p, q) ∈ D.chords ∧ D.fourTerm p q r 0 = resolve C a b c ∧
      D.fourTerm p q r 1 = resolve C a c b ∧ D.fourTerm p q r 2 = resolve C b a c ∧
      D.fourTerm p q r 3 = resolve C b c a := by
  have hv := h.isValid.insert h.ab h.not_mem_a h.not_mem_b
  set P := Raw.points (insert s(a, b) C) with hP
  have hmem : ∀ {z}, z ∈ P ↔ z = a ∨ z = b ∨ z ∈ Raw.points C := by
    intro z
    rw [hP, Raw.points_insert]
    simp [or_assoc]
  have hcP : c ∉ P := fun hc => by
    rcases hmem.1 hc with hc | hc | hc
    exacts [h.ca hc, h.bc hc.symm, h.not_mem_c hc]
  have hD : (ofRaw (insert s(a, b) C)).chords =
      insert s(Raw.rank P a, Raw.rank P b) (C.image (Sym2.map (Raw.rank P))) := by
    rw [chords_ofRaw_of_isValid hv, Raw.normalize, Finset.image_insert, Sym2.map_mk]
  let p : Fin n × ℕ → Fin n × ℕ := fun z =>
    if z = c then (c.1, 4 * (Raw.rank P c).2) else (z.1, 4 * (Raw.rank P z).2 + 2)
  have pc : p c = (c.1, 4 * (Raw.rank P c).2) := if_pos rfl
  have pz : ∀ z, z ≠ c → p z = (z.1, 4 * (Raw.rank P z).2 + 2) := fun z hz => if_neg hz
  have p1 : ∀ z, (p z).1 = z.1 := fun z => by
    by_cases hz : z = c
    · rw [hz, pc]
    · rw [pz z hz]
  have hle : ∀ {w}, c.1 = w.1 → c.2 < w.2 → (Raw.rank P c).2 ≤ (Raw.rank P w).2 := by
    intro w h1 h2
    refine Finset.card_le_card fun z hz => ?_
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.1.trans h1, hz.2.2.trans h2⟩
  have p2 : ∀ {z w}, z ∈ P ∨ z = c → w ∈ P ∨ w = c → z.1 = w.1 → z.2 < w.2 →
      (w ∈ P → (p z).2 < 4 * (Raw.rank P w).2 + 1) ∧
      (z ∈ P → 4 * (Raw.rank P z).2 + 3 < (p w).2) ∧ (p z).2 < (p w).2 := by
    intro z w hz hw h1 h2
    by_cases hzc : z = c
    · subst hzc
      have hwc : w ≠ z := by
        rintro rfl
        exact absurd h2 (lt_irrefl _)
      have := hle h1 h2
      rw [pc, pz w hwc]
      exact ⟨fun _ => by simp only; omega, fun h => absurd h hcP, by simp only; omega⟩
    · have := Raw.rank_lt_rank (hz.resolve_right hzc) h1 h2
      rw [pz z hzc]
      by_cases hwc : w = c
      · subst hwc
        rw [pc]
        exact ⟨fun h => absurd h hcP, fun _ => by simp only; omega, by simp only; omega⟩
      · rw [pz w hwc]
        exact ⟨fun _ => by simp only; omega, fun _ => by simp only; omega, by simp only; omega⟩
  have hC : (C.image (Sym2.map (Raw.rank P))).image (Sym2.map fun z => (z.1, 4 * z.2 + 2)) =
      C.image (Sym2.map p) := by
    rw [Raw.image_image_map]
    exact Raw.image_map_congr fun z hz => (pz z fun e => h.not_mem_c (e ▸ hz)).symm
  have key : ∀ {a b' c'}, IsTripod C a b' c' → a ∈ P → b' ∈ P ∨ b' = c → c' ∈ P ∨ c' = c →
      ∀ s t, s < t → 4 * (Raw.rank P a).2 + 1 ≤ s → t ≤ 4 * (Raw.rank P a).2 + 3 →
      ofRaw (insert s(p c', (a.1, s)) (insert s(p b', (a.1, t)) (C.image (Sym2.map p)))) =
        resolve C a b' c' := by
    intro a b' c' h ha hb hc s t hst hs ht
    have hz : ∀ {z}, z = b' ∨ z = c' ∨ z ∈ Raw.points C → z ∈ P ∨ z = c := by
      rintro z (rfl | rfl | hz)
      exacts [hb, hc, .inl (hmem.2 (.inr (.inr hz)))]
    exact h.ofRaw_eq_resolve hst (fun z _ => p1 z)
      (fun z w h1 h2 h3 h4 => (p2 (hz h1) (hz h2) h3 h4).2.2) fun z h1 h2 =>
        ⟨fun h3 => ((p2 (hz h1) (.inl ha) h2 h3).1 ha).trans_le hs,
          fun h3 => ht.trans_lt ((p2 (.inl ha) (hz h1) h2.symm h3).2.1 ha)⟩
  have hb : b ≠ c := h.bc
  have ha : a ≠ c := h.ca.symm
  have hset : (ofRaw (insert s(a, b) C)).chords.image (Sym2.map fun z => (z.1, 4 * z.2 + 2)) =
      insert s(p a, p b) (C.image (Sym2.map p)) := by
    rw [hD, Finset.image_insert, hC, Sym2.map_mk, pz a ha, pz b hb]
    rfl
  have haP : a ∈ P := hmem.2 (.inl rfl)
  have hbP : b ∈ P := hmem.2 (.inr (.inl rfl))
  have hadd : ∀ x y, (ofRaw (insert s(a, b) C)).addChord x y =
      ofRaw (insert s(x, y) (insert s(p a, p b) (C.image (Sym2.map p)))) := fun x y => by
    rw [addChord, hset]
  refine ⟨ofRaw (insert s(a, b) C), Raw.rank P a, Raw.rank P b, (c.1, (Raw.rank P c).2),
    hD ▸ Finset.mem_insert_self _ _, (hadd _ _).trans ?_, (hadd _ _).trans ?_,
    (hadd _ _).trans ?_, (hadd _ _).trans ?_⟩
  · rw [← key h haP (.inl hbP) (.inr rfl) _ (4 * (Raw.rank P a).2 + 2) (by omega) le_rfl (by omega),
      Sym2.eq_swap (a := p b), pc, pz a ha]
    rfl
  · rw [← key h.swap haP (.inr rfl) (.inl hbP) (4 * (Raw.rank P a).2 + 2) _ (by omega) (by omega)
      le_rfl, Finset.insert_comm, Sym2.eq_swap (a := p b), pc, pz a ha]
    rfl
  · rw [← key h.rotate.swap hbP (.inl haP) (.inr rfl) _ (4 * (Raw.rank P b).2 + 2) (by omega) le_rfl
      (by omega), pc, pz b hb]
    rfl
  · rw [← key h.rotate hbP (.inr rfl) (.inl haP) (4 * (Raw.rank P b).2 + 2) _ (by omega) (by omega)
      le_rfl, Finset.insert_comm, pc, pz b hb]
    rfl

end IsTripod

/-- The diagrams of a four-term relation of the algebra of chord diagrams are the resolutions of a
vertex at two of its feet. -/
theorem exists_isTripod {T : Fin 4 → Diagram (Fin n)} (hT : IsFourTermQuad T) :
    ∃ C a b c, IsTripod C a b c ∧ T 0 = resolve C a b c ∧ T 1 = resolve C a c b ∧
      T 2 = resolve C b a c ∧ T 3 = resolve C b c a := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  have hP : P ∈ Raw.points S := Raw.mem_points.2 ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ Raw.points S := Raw.mem_points.2 ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPm := hmod P hP
  have hQm := hmod Q hQ
  set C := S.erase s(P, Q) with hC
  have hSC : S = insert s(P, Q) C := (Finset.insert_erase hPQ).symm
  have hsub : ∀ {z}, z ∈ Raw.points C → z.2 % 4 = 2 ∧ z ≠ P ∧ z ≠ Q := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := Raw.mem_points.1 hz
    obtain ⟨hne, hcS⟩ := Finset.mem_erase.1 hc
    refine ⟨hmod z (Raw.mem_points.2 ⟨c, hcS, hzc⟩), ?_, ?_⟩
    · rintro rfl
      exact hne (hS.eq_of_mem hcS hPQ hzc (Sym2.mem_mk_left _ _))
    · rintro rfl
      exact hne (hS.eq_of_mem hcS hPQ hzc (Sym2.mem_mk_right _ _))
  have hTr : IsTripod C P Q X :=
    ⟨⟨fun c hc => hS.1 c (Finset.mem_of_mem_erase hc), fun c hc c' hc' =>
      hS.2 c (Finset.mem_of_mem_erase hc) c' (Finset.mem_of_mem_erase hc')⟩,
      fun h => hS.1 _ hPQ h, fun h => by subst h; omega, fun h => by subst h; omega,
      fun h => (hsub h).2.1 rfl, fun h => (hsub h).2.2 rfl, fun h => by have := (hsub h).1; omega⟩
  have key : ∀ {a b c}, IsTripod C a b c → a.2 % 4 = 2 → b.2 % 2 = 0 → c.2 % 2 = 0 → ∀ s t, s < t →
      a.2 - 1 ≤ s → t ≤ a.2 + 1 → ofRaw (insert s(c, (a.1, s)) (insert s(b, (a.1, t)) C)) =
        resolve C a b c := by
    intro a b c h ha hb hc s t hst hs ht
    have := h.ofRaw_eq_resolve (p := id) hst (fun _ _ => rfl) (fun _ _ _ _ _ h => h)
      fun z hz _ => by
        have hz2 : z.2 % 2 = 0 := by
          rcases hz with rfl | rfl | hz
          · exact hb
          · exact hc
          · have := (hsub hz).1
            omega
        exact ⟨fun h => by show z.2 < s; omega, fun h => by show t < z.2; omega⟩
    rwa [Sym2.map_id, Finset.image_id] at this
  refine ⟨C, P, Q, X, hTr, ?_, ?_, ?_, ?_⟩
  · rw [← key hTr hPm (by omega) (by omega) (P.2 - 1) P.2 (by omega) le_rfl (by omega),
      Sym2.eq_swap (a := Q), ← hSC]
    rfl
  · rw [← key hTr.swap hPm (by omega) (by omega) P.2 (P.2 + 1) (by omega) (by omega) le_rfl,
      Finset.insert_comm, Sym2.eq_swap (a := Q), ← hSC]
    rfl
  · rw [← key hTr.rotate.swap hQm (by omega) (by omega) (Q.2 - 1) Q.2 (by omega) le_rfl (by omega),
      ← hSC]
    rfl
  · rw [← key hTr.rotate hQm (by omega) (by omega) Q.2 (Q.2 + 1) (by omega) (by omega) le_rfl,
      Finset.insert_comm, ← hSC]
    rfl

end SharedLemmasB.StrandFourTerm
