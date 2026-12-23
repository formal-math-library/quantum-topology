/-
A cap has the shape of its plate.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapShape.Sides

/-!
# The four corners at an open chain of a cap

The four corners at the open ends of the chain of a cap are vertices of three marks, which are
told apart by the numbers of their sides.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {out : List (Fin C.size)} {lakes : Fin 3} {a z : Fin C.size}

/-- The sides at the twelve marks at the open ends of a chain, with a flag at the second dart of
its first side; `s` is the side next to that dart. -/
private def cornerKeys (s : Fin 5) : List (Fin 5 × Fin 5 × Bool) :=
  [(0, 4, false), (4, s, true), (s, 0, false), (s, 4, true), (4, 1, false), (1, s, false),
    (2, 4, false), (4, 0, false), (0, 2, false), (1, 4, false), (4, 2, false), (2, 1, false)]

/-- What the sides at twelve marks tell of them. -/
private theorem of_cornerKeys {α : Type*} {f g : α → Fin 5} {b : α → Bool} {s : Fin 5}
    (hs : s = 2 ∨ s = 3) {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ : α}
    (hk : [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₁₀, x₁₁].map (fun x => (f x, g x, b x)) =
      cornerKeys s) :
    [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₁₀, x₁₁].Nodup ∧
      (∀ d ∈ [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₁₀, x₁₁],
        (f d = 4 → (g d = 0 → d = x₇) ∧ (g d = 1 → d = x₄)) ∧
        (f d ≠ 4 → g d ≠ 4 → d = x₂ ∨ d = x₅ ∨ d = x₈ ∨ d = x₁₁)) ∧
      (s = 3 → ∀ x, (f x, g x) ∈ ([(0, 3), (2, 0), (3, 1), (1, 2)] : List (Fin 5 × Fin 5)) →
        x ∉ [x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₁₀, x₁₁]) := by
  have hnd : ∀ s : Fin 5, s = 2 ∨ s = 3 → (cornerKeys s).Nodup := by decide
  refine ⟨List.Nodup.of_map _ (hk ▸ hnd s hs), ?_, ?_⟩
  · simp [cornerKeys] at hk
    rcases hs with rfl | rfl <;> simp [hk]
  · rintro rfl x hx
    simp [cornerKeys] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [hk] at hx

namespace IsCap

variable (h : C.IsCap out lakes) (hm : C.HasClosedMarks) (ha : a ∈ out.head?)
  (hz : z ∈ out.getLast?)
include h hm ha hz

/-- The twelve marks at the open ends: four marks of the chain, the four marks facing these, and
four more that go round with them. -/
private theorem exists_corners (h0 : lakes ≠ 0) :
    ∃ t₀ t₁ t₂ t₃,
      ((C.Sector (C.boundaryMate a) (C.next a) ∧ C.Sector (C.next a) t₀ ∧
          C.Sector t₀ (C.boundaryMate a)) ∧
        (C.Sector (C.boundaryMate (C.next a)) (C.next (C.next a)) ∧
          C.Sector (C.next (C.next a)) t₁ ∧ C.Sector t₁ (C.boundaryMate (C.next a))) ∧
        (C.Sector (C.boundaryMate (C.next (C.next (C.next z)))) z ∧ C.Sector z t₂ ∧
          C.Sector t₂ (C.boundaryMate (C.next (C.next (C.next z))))) ∧
        (C.Sector (C.boundaryMate (C.next (C.next z))) (C.next (C.next (C.next z))) ∧
          C.Sector (C.next (C.next (C.next z))) t₃ ∧
          C.Sector t₃ (C.boundaryMate (C.next (C.next z))))) ∧
      (∀ x ∈ [C.boundaryMate a, C.next a, t₀, C.boundaryMate (C.next a), C.next (C.next a), t₁,
        C.boundaryMate (C.next (C.next (C.next z))), z, t₂,
        C.boundaryMate (C.next (C.next z)), C.next (C.next (C.next z)), t₃],
        C.IsLineDart x ∧ C.markDegree x = 3) ∧
      (C.capSide out a z t₀ = (firstSide lakes).castSucc ∧
        C.capSide out a z (C.boundaryMate t₀) = (0 : Fin 4).castSucc ∧
        C.capSide out a z t₁ = (1 : Fin 4).castSucc ∧
        C.capSide out a z (C.boundaryMate t₁) = (firstSide lakes).castSucc) ∧
      (C.capSide out a z t₂ = (0 : Fin 4).castSucc ∧
        C.capSide out a z (C.boundaryMate t₂) = (2 : Fin 4).castSucc ∧
        C.capSide out a z t₃ = (2 : Fin 4).castSucc ∧
        C.capSide out a z (C.boundaryMate t₃) = (1 : Fin 4).castSucc) := by
  obtain ⟨⟨qa, fa⟩, ⟨qa', fa'⟩, fs⟩ := h.capFace_names ha hz
  obtain ⟨⟨qb, fb⟩, qc, fc⟩ := fs h0
  have hao := List.mem_of_mem_head? ha
  have hzo := List.mem_of_mem_getLast? hz
  have hends := h.chain.ends a ha z hz
  simp only [decide_eq_true_eq, h0, if_false] at hends
  obtain ⟨⟨qz, fz⟩, qz', fz'⟩ := h.capFace_ends ha hz hzo
  have hmem : ∀ o ∈ out, o ∈ C.quadDarts out ∧ C.next o ∈ C.quadDarts out ∧
      C.next (C.next o) ∈ C.quadDarts out ∧ C.next (C.next (C.next o)) ∈ C.quadDarts out :=
    fun o ho => ⟨mem_quadDarts.2 ⟨o, ho, .inl rfl⟩, mem_quadDarts.2 ⟨o, ho, .inr (.inl rfl)⟩,
      mem_quadDarts.2 ⟨o, ho, .inr (.inr (.inl rfl))⟩,
      mem_quadDarts.2 ⟨o, ho, .inr (.inr (.inr rfl))⟩⟩
  obtain ⟨ma₀, ma₁, ma₂, -⟩ := hmem a hao
  obtain ⟨mz₀, -, mz₂, mz₃⟩ := hmem z hzo
  have hline : ∀ x ∈ C.quadDarts out, C.mark x = true →
      C.IsLineDart x ∧ C.IsLineDart (C.boundaryMate x) := fun x hx hu =>
    ⟨⟨hu, h.chain.kind_of_mem_quadDarts hx⟩,
      IsLineDart.boundaryMate ⟨hu, h.chain.kind_of_mem_quadDarts hx⟩⟩
  have hone : ∀ x y, C.IsLineDart x → C.mark y = true → C.next (C.boundaryMate x) = y →
      C.Sector x y := fun x y hx hy e =>
    ⟨hx.1, hy, 1, one_pos, by rw [pow_one, turn_apply, e], fun i hi hi' => by omega⟩
  -- the four corners
  have la₀ := hline a ma₀ (h.chain.mark_ends a hao).1
  have la₁ := hline _ ma₁ hends.1
  have la₂ := hline _ ma₂ (h.chain.mark_ends a hao).2
  have lz₀ := hline z mz₀ (h.chain.mark_ends z hzo).1
  have lz₂ := hline _ mz₂ (h.chain.mark_ends z hzo).2
  have lz₃ := hline _ mz₃ hends.2
  have s₀ := hone _ (C.next a) la₀.2 la₁.1.1 (by rw [boundaryMate_boundaryMate])
  have s₁ := hone _ (C.next (C.next a)) la₁.2 la₂.1.1 (by rw [boundaryMate_boundaryMate])
  have s₂ := hone _ z lz₃.2 lz₀.1.1 (by rw [boundaryMate_boundaryMate, h.chain.rim z hzo])
  have s₃ := hone _ (C.next (C.next (C.next z))) lz₂.2 lz₃.1.1
    (by rw [boundaryMate_boundaryMate])
  obtain ⟨t₀, u₀, v₀, lt₀, e₀, f₀, dx₀, dy₀, dt₀⟩ := h.exists_corner hm la₀.2 s₀ ma₁ qa qb
    (show C.capFace a z _ ≠ C.capFace a z _ by
      rw [fa, fb]; revert h0; fin_cases lakes <;> simp [firstSide])
  obtain ⟨t₁, u₁, v₁, lt₁, e₁, f₁, dx₁, dy₁, dt₁⟩ := h.exists_corner hm la₁.2 s₁ ma₂ qb qa'
    (show C.capFace a z _ ≠ C.capFace a z _ by
      rw [fb, fa']; revert h0; fin_cases lakes <;> simp [firstSide])
  obtain ⟨t₂, u₂, v₂, lt₂, e₂, f₂, dx₂, dy₂, dt₂⟩ := h.exists_corner hm lz₃.2 s₂ mz₀ qc qz
    (show C.capFace a z _ ≠ C.capFace a z _ by rw [fz, fc]; decide)
  obtain ⟨t₃, u₃, v₃, lt₃, e₃, f₃, dx₃, dy₃, dt₃⟩ := h.exists_corner hm lz₂.2 s₃ mz₃ qz' qc
    (show C.capFace a z _ ≠ C.capFace a z _ by rw [fc, fz']; decide)
  rw [fb] at e₀ f₁
  rw [fa] at f₀
  rw [fa'] at e₁
  rw [fz] at e₂
  rw [fc] at f₂ e₃
  rw [fz'] at f₃
  refine ⟨t₀, t₁, t₂, t₃, ⟨⟨s₀, u₀, v₀⟩, ⟨s₁, u₁, v₁⟩, ⟨s₂, u₂, v₂⟩, s₃, u₃, v₃⟩, ?_,
    ⟨e₀, f₀, e₁, f₁⟩, e₂, f₂, e₃, f₃⟩
  simp [la₀.2, la₁, la₂.1, lt₀, lt₁, lt₂, lt₃, lz₀.1, lz₂.2, lz₃, dx₀, dy₀, dt₀, dx₁, dy₁,
    dt₁, dx₂, dy₂, dt₂, dx₃, dy₃, dt₃, -next_apply]

omit hm in
/-- The sides of the marks of the chain at its open ends and of the marks facing them. -/
private theorem capSide_chain_ends (h0 : lakes ≠ 0) :
    (C.capSide out a z a = 4 ∧ C.capSide out a z (C.next a) = 4 ∧
      C.capSide out a z (C.next (C.next a)) = 4 ∧ C.capSide out a z z = 4 ∧
      C.capSide out a z (C.next (C.next z)) = 4 ∧
      C.capSide out a z (C.next (C.next (C.next z))) = 4) ∧
    C.capSide out a z (C.boundaryMate a) = 0 ∧
      C.capSide out a z (C.boundaryMate (C.next a)) = (firstSide lakes).castSucc ∧
      C.capSide out a z (C.boundaryMate (C.next (C.next a))) = 1 ∧
      C.capSide out a z (C.boundaryMate z) = 0 ∧
      C.capSide out a z (C.boundaryMate (C.next (C.next (C.next z)))) = 2 ∧
      C.capSide out a z (C.boundaryMate (C.next (C.next z))) = 1 := by
  obtain ⟨⟨qa, fa⟩, ⟨qa', fa'⟩, fs⟩ := h.capFace_names ha hz
  obtain ⟨⟨qb, fb⟩, qc, fc⟩ := fs h0
  have hzo := List.mem_of_mem_getLast? hz
  have hao := List.mem_of_mem_head? ha
  obtain ⟨⟨qz, fz⟩, qz', fz'⟩ := h.capFace_ends ha hz hzo
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  exacts [capSide_eq_four_iff.2 (mem_quadDarts.2 ⟨a, hao, .inl rfl⟩),
    capSide_eq_four_iff.2 (mem_quadDarts.2 ⟨a, hao, .inr (.inl rfl)⟩),
    capSide_eq_four_iff.2 (mem_quadDarts.2 ⟨a, hao, .inr (.inr (.inl rfl))⟩),
    capSide_eq_four_iff.2 (mem_quadDarts.2 ⟨z, hzo, .inl rfl⟩),
    capSide_eq_four_iff.2 (mem_quadDarts.2 ⟨z, hzo, .inr (.inr (.inl rfl))⟩),
    capSide_eq_four_iff.2 (mem_quadDarts.2 ⟨z, hzo, .inr (.inr (.inr rfl))⟩),
    by rw [capSide_of_notMem qa, fa]; rfl, by rw [capSide_of_notMem qb, fb],
    by rw [capSide_of_notMem qa', fa']; rfl, by rw [capSide_of_notMem qz, fz]; rfl,
    by rw [capSide_of_notMem qc, fc]; rfl, by rw [capSide_of_notMem qz', fz']; rfl]

/-- **The four corners at the chain**, with all their vertices of three marks. -/
theorem exists_chain_vertices (h0 : lakes ≠ 0) :
    ∃ t₀ t₁ t₂ t₃, ∃ L : List (Fin C.size),
      (L.Nodup ∧ L.length = 12 ∧ ∀ x ∈ L, C.IsLineDart x ∧ C.markDegree x = 3) ∧
      (∀ d ∈ L, (C.capSide out a z d = 4 →
        (C.capSide out a z (C.boundaryMate d) = 0 → d = z) ∧
          (C.capSide out a z (C.boundaryMate d) = 1 → d = C.next (C.next a))) ∧
        (C.capSide out a z d ≠ 4 → C.capSide out a z (C.boundaryMate d) ≠ 4 →
          d = t₀ ∨ d = t₁ ∨ d = t₂ ∨ d = t₃)) ∧
      (∀ u ∈ L, ∀ v, C.Sector u v → v ∈ L) ∧
      (lakes = 2 → ∀ x, (C.capSide out a z x, C.capSide out a z (C.boundaryMate x)) ∈
        ([(0, 3), (2, 0), (3, 1), (1, 2)] : List (Fin 5 × Fin 5)) → x ∉ L) ∧
      (C.IsLineDart t₀ ∧ C.IsLineDart t₁ ∧ C.IsLineDart t₂ ∧ C.IsLineDart t₃) ∧
      (C.capSide out a z t₀ = (firstSide lakes).castSucc ∧
        C.capSide out a z (C.boundaryMate t₀) = (0 : Fin 4).castSucc ∧
        C.capSide out a z t₁ = (1 : Fin 4).castSucc ∧
        C.capSide out a z (C.boundaryMate t₁) = (firstSide lakes).castSucc) ∧
      (C.capSide out a z t₂ = (0 : Fin 4).castSucc ∧
        C.capSide out a z (C.boundaryMate t₂) = (2 : Fin 4).castSucc ∧
        C.capSide out a z t₃ = (2 : Fin 4).castSucc ∧
        C.capSide out a z (C.boundaryMate t₃) = (1 : Fin 4).castSucc) ∧
      (C.markDegree (C.next a) = 3 ∧ C.markDegree (C.next (C.next a)) = 3 ∧
        C.markDegree z = 3 ∧ C.markDegree (C.next (C.next (C.next z))) = 3) ∧
      (C.Sector (C.next a) t₀ ∧ C.Sector t₀ (C.boundaryMate a) ∧
        C.Sector (C.next (C.next a)) t₁ ∧ C.Sector t₁ (C.boundaryMate (C.next a))) ∧
      C.Sector z t₂ ∧ C.Sector t₂ (C.boundaryMate (C.next (C.next (C.next z)))) ∧
        C.Sector (C.next (C.next (C.next z))) t₃ ∧
        C.Sector t₃ (C.boundaryMate (C.next (C.next z))) := by
  classical
  obtain ⟨t₀, t₁, t₂, t₃, ⟨⟨s₀, u₀, v₀⟩, ⟨s₁, u₁, v₁⟩, ⟨s₂, u₂, v₂⟩, s₃, u₃, v₃⟩, hB,
    ⟨e₀, f₀, e₁, f₁⟩, e₂, f₂, e₃, f₃⟩ := h.exists_corners hm ha hz h0
  obtain ⟨⟨ka₀, ka₁, ka₂, kz₀, kz₂, kz₃⟩, sa, sb, sa', sz, sc, sz'⟩ :=
    h.capSide_chain_ends ha hz h0
  let flag : Fin C.size → Bool := fun x => decide (x = C.next a ∨ C.boundaryMate x = C.next a)
  let s : Fin 5 := (firstSide lakes).castSucc
  let L : List (Fin C.size) :=
    [C.boundaryMate a, C.next a, t₀, C.boundaryMate (C.next a), C.next (C.next a), t₁,
      C.boundaryMate (C.next (C.next (C.next z))), z, t₂,
      C.boundaryMate (C.next (C.next z)), C.next (C.next (C.next z)), t₃]
  have hz3 := h.chain.next_three_ne ha (List.mem_of_mem_getLast? hz)
  have hs : s = 2 ∨ s = 3 := by revert h0; fin_cases lakes <;> simp [s, firstSide]
  have hflag : ∀ x u v, C.capSide out a z x = u → C.capSide out a z (C.boundaryMate x) = v →
      ¬(u = 4 ∧ v = s) → ¬(v = 4 ∧ u = s) → flag x = false := by
    intro x u v hu hv h₁ h₂
    simp only [flag, decide_eq_false_iff_not]
    rintro (rfl | e)
    · exact h₁ ⟨hu.symm.trans ka₁, hv.symm.trans sb⟩
    · refine h₂ ⟨hv.symm.trans (e ▸ ka₁), hu.symm.trans ?_⟩
      rw [← boundaryMate_boundaryMate x, e]
      exact sb
  have hkeys : L.map (fun x => (C.capSide out a z x, C.capSide out a z (C.boundaryMate x),
      flag x)) = cornerKeys s := by
    have hz3' : C.boundaryMate (C.next (C.next (C.next z))) ≠ C.next a := fun e => by
      have := congrArg (C.capSide out a z) e
      rw [sc, ka₁] at this
      exact absurd this (by decide)
    simp only [L, List.map_cons, List.map_nil, boundaryMate_boundaryMate]
    rw [hflag _ _ _ sa ((congrArg _ (boundaryMate_boundaryMate a)).trans ka₀)
        (by simp) (by rcases hs with e | e <;> simp [e]),
      hflag t₀ _ _ e₀ f₀ (by rcases hs with e | e <;> simp [e, s] at *) (by simp),
      hflag _ _ _ ka₂ sa' (by rcases hs with e | e <;> simp [e]) (by simp),
      hflag t₁ _ _ e₁ f₁ (by simp) (by rcases hs with e | e <;> simp [e, s] at *),
      hflag _ _ _ kz₀ sz (by rcases hs with e | e <;> simp [e]) (by simp),
      hflag t₂ _ _ e₂ f₂ (by simp) (by simp),
      hflag _ _ _ sz' ((congrArg _ (boundaryMate_boundaryMate _)).trans kz₂)
        (by simp) (by rcases hs with e | e <;> simp [e]),
      hflag t₃ _ _ e₃ f₃ (by simp) (by simp)]
    simp [cornerKeys, flag, boundaryMate_boundaryMate, ka₀, ka₁, ka₂, kz₀, kz₂, kz₃, sa, sb, sa',
      sz, sc, sz', e₀, e₁, e₂, e₃, f₀, f₁, f₂, f₃, hz3, hz3', s, -next_apply]
  obtain ⟨hnd, hL, hnotL⟩ := of_cornerKeys hs hkeys
  have hclosed : ∀ u ∈ L, ∀ v, C.Sector u v → v ∈ L := by
    intro u hu v huv
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [s₀.unique huv ▸ by simp [L], u₀.unique huv ▸ by simp [L],
      v₀.unique huv ▸ by simp [L], s₁.unique huv ▸ by simp [L],
      u₁.unique huv ▸ by simp [L], v₁.unique huv ▸ by simp [L],
      s₂.unique huv ▸ by simp [L], u₂.unique huv ▸ by simp [L],
      v₂.unique huv ▸ by simp [L], s₃.unique huv ▸ by simp [L],
      u₃.unique huv ▸ by simp [L], v₃.unique huv ▸ by simp [L]]
  refine ⟨t₀, t₁, t₂, t₃, L, ⟨hnd, rfl, hB⟩, hL, hclosed, fun e => hnotL (by simp [s, e,
      firstSide]), ⟨(hB t₀ (by simp)).1, (hB t₁ (by simp)).1, (hB t₂ (by simp)).1,
      (hB t₃ (by simp)).1⟩, ⟨e₀, f₀, e₁, f₁⟩, ⟨e₂, f₂, e₃, f₃⟩,
    ⟨(hB (C.next a) (by simp)).2, (hB (C.next (C.next a)) (by simp)).2, (hB z (by simp)).2,
      (hB (C.next (C.next (C.next z))) (by simp)).2⟩, ⟨u₀, v₀, u₁, v₁⟩, u₂, v₂, u₃, v₃⟩

end IsCap

end NormalSurfaces.Knottedness.PatternedComplex
