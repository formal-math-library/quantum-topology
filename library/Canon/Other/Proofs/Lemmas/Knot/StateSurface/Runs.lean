import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Word

/-!
# Products of runs of band paths in a free group with the sides as further letters

Each band reads a word between the letter of the side it leaves and the inverse of that of the
side it enters. If no closed run reads trivially, a product of bands without backtracking is a
reduced word, cut by the side letters into the readings of its runs.
-/

noncomputable section

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram} {α : Type*}

/-- A word in the letters, between the letters of two sides. -/
def betweenSides (a : D.Side) (g : FreeGroup α) (b : D.Side) : FreeGroup (α ⊕ D.Side) :=
  FreeGroup.of (.inr a) * FreeGroup.map Sum.inl g * (FreeGroup.of (.inr b))⁻¹

/-- The value of a band. -/
def bandValue (f : Fin D.numCrossings × Fin 4 → FreeGroup α) (x : Fin D.numCrossings × Fin 4) :
    FreeGroup (α ⊕ D.Side) :=
  betweenSides (D.side x) (f x) (D.side (D.arcPartner true x))

/-- The product of the values of a list of bands. -/
def bandsValue (f : Fin D.numCrossings × Fin 4 → FreeGroup α)
    (L : List (Fin D.numCrossings × Fin 4)) : FreeGroup (α ⊕ D.Side) :=
  (L.map (bandValue f)).prod

/-- The product of the readings in a run. -/
def runValue (f : Fin D.numCrossings × Fin 4 → FreeGroup α)
    (L : List (Fin D.numCrossings × Fin 4)) : FreeGroup α :=
  (L.map f).prod

/-- No closed run reads trivially. -/
def NoTrivialRun (f : Fin D.numCrossings × Fin 4 → FreeGroup α) : Prop :=
  ∀ x L y, D.SidesJoin x (x :: L) y → D.NoBacktrack (x :: L) →
    D.side x = D.side y → runValue f (x :: L) ≠ 1

variable [DecidableEq α] [DecidableEq D.Side]

/-- The word of a side letter, a word in the letters, an inverse side letter and what follows. -/
def sidesWord (a : D.Side) (g : FreeGroup α) (b : D.Side) (T : List ((α ⊕ D.Side) × Bool)) :
    List ((α ⊕ D.Side) × Bool) :=
  (Sum.inr a, true) :: ((g.toWord.map fun l => (Sum.inl l.1, l.2)) ++ (Sum.inr b, false) :: T)

omit [DecidableEq D.Side] in
/-- The word of a run between two different sides, or with a non-trivial reading, is reduced
before a reduced word that begins at another side. -/
theorem isReduced_sidesWord {a b : D.Side} {g : FreeGroup α} {T : List ((α ⊕ D.Side) × Bool)}
    (hab : g = 1 → a ≠ b) (hT : FreeGroup.IsReduced T)
    (hTb : ∀ l ∈ T.head?, ∃ w, w ≠ b ∧ l = (Sum.inr w, true)) :
    FreeGroup.IsReduced (sidesWord a g b T) := by
  have h2 : FreeGroup.IsReduced ((Sum.inr b, false) :: T) :=
    List.isChain_cons.2 ⟨fun l hl he => by
      obtain ⟨w, hw, rfl⟩ := hTb l hl
      exact absurd (Sum.inr_injective he).symm hw, hT⟩
  have hmid : FreeGroup.IsReduced (g.toWord.map fun l => ((Sum.inl l.1 : α ⊕ D.Side), l.2)) :=
    (List.isChain_map _).2 (FreeGroup.isReduced_toWord.imp fun x y h he => h (Sum.inl_injective he))
  refine List.isChain_cons.2 ⟨fun l hl he => ?_, List.isChain_append.2 ⟨hmid, h2, ?_⟩⟩
  · rw [List.head?_append, List.head?_map] at hl
    rcases hw : g.toWord.head? with _ | l'
    · rw [hw] at hl
      simp at hl
      subst hl
      exact absurd (Sum.inr_injective he)
        (hab (FreeGroup.toWord_eq_nil_iff.1 (List.head?_eq_none_iff.1 hw)))
    · rw [hw] at hl
      simp at hl
      subst hl
      simp at he
  · intro x hx y hy he
    rw [List.getLast?_map] at hx
    obtain ⟨x', -, rfl⟩ := Option.mem_map.1 hx
    simp at hy
    subst hy
    simp at he

omit [DecidableEq D.Side] in
/-- The word of a run between two sides represents its value. -/
theorem mk_sidesWord (a : D.Side) (g : FreeGroup α) (b : D.Side)
    (T : List ((α ⊕ D.Side) × Bool)) :
    FreeGroup.mk (sidesWord a g b T) = betweenSides a g b * FreeGroup.mk T := by
  conv_rhs => rw [betweenSides, ← FreeGroup.mk_toWord (x := g), FreeGroup.map.mk]
  simp [sidesWord, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk]

/-- The reduced word of the value of a run followed by such a word. -/
theorem toWord_eq_sidesWord {a b : D.Side} {g : FreeGroup α} {T : List ((α ⊕ D.Side) × Bool)}
    {v : FreeGroup (α ⊕ D.Side)} (hab : g = 1 → a ≠ b) (hT : FreeGroup.IsReduced T)
    (hTb : ∀ l ∈ T.head?, ∃ w, w ≠ b ∧ l = (Sum.inr w, true))
    (hv : v = betweenSides a g b * FreeGroup.mk T) : v.toWord = sidesWord a g b T := by
  rw [hv, ← mk_sidesWord, FreeGroup.toWord_mk, (isReduced_sidesWord hab hT hTb).reduce_eq]

/-- A product of bands without backtracking, cut after its first run. -/
theorem exists_sidesWord {f : Fin D.numCrossings × Fin 4 → FreeGroup α} (hf : NoTrivialRun f) :
    ∀ (L : List (Fin D.numCrossings × Fin 4)) (x : Fin D.numCrossings × Fin 4),
      D.NoBacktrack (x :: L) → ∃ L₁ y T, L₁ <+: L ∧ D.SidesJoin x (x :: L₁) y ∧
        (bandsValue f (x :: L)).toWord = sidesWord (D.side x) (runValue f (x :: L₁)) (D.side y) T ∧
        FreeGroup.IsReduced T ∧ (∀ l ∈ T.head?, ∃ w, w ≠ D.side y ∧ l = (Sum.inr w, true)) ∧
        (T = [] → L₁ = L) := by
  intro L
  induction L with
  | nil =>
    intro x hx
    refine ⟨[], D.arcPartner true x, [], List.prefix_rfl, ⟨rfl, rfl⟩, ?_, .nil, by simp,
      fun _ => rfl⟩
    exact toWord_eq_sidesWord (fun h he => hf x [] _ ⟨rfl, rfl⟩ hx he h) .nil (by simp)
      (by simp [bandsValue, runValue, bandValue, ← FreeGroup.one_eq_mk])
  | cons z L ih =>
    intro x hx
    obtain ⟨L₁, y, T, hpre, hj, hy, hT, hTy, hTnil⟩ := ih z hx.tail
    have hval : bandsValue f (z :: L) =
        betweenSides (D.side z) (runValue f (z :: L₁)) (D.side y) * FreeGroup.mk T := by
      rw [← FreeGroup.mk_toWord (x := bandsValue f _), hy, mk_sidesWord]
    have hcons : bandsValue f (x :: z :: L) = bandValue f x * bandsValue f (z :: L) := by
      simp [bandsValue]
    by_cases h : D.side (D.arcPartner true x) = D.side z
    · have hj' : D.SidesJoin x (x :: z :: L₁) y := ⟨rfl, h, hj.2⟩
      have hn : D.NoBacktrack (x :: z :: L₁) :=
        hx.prefix (List.cons_prefix_cons.2 ⟨rfl, List.cons_prefix_cons.2 ⟨rfl, hpre⟩⟩)
      refine ⟨z :: L₁, y, T, List.cons_prefix_cons.2 ⟨rfl, hpre⟩, hj', ?_, hT, hTy,
        fun e => by rw [hTnil e]⟩
      refine toWord_eq_sidesWord (fun he hs => hf x _ _ hj' hn hs he) hT hTy ?_
      rw [hcons, hval, bandValue, h]
      simp [betweenSides, runValue, map_mul, mul_assoc]
    · refine ⟨[], D.arcPartner true x, (bandsValue f (z :: L)).toWord, List.nil_prefix,
        ⟨rfl, rfl⟩, ?_, FreeGroup.isReduced_toWord, ?_, ?_⟩
      · refine toWord_eq_sidesWord (fun he hs => hf x [] _ ⟨rfl, rfl⟩ ?_ hs he)
          FreeGroup.isReduced_toWord ?_
          (by rw [hcons, FreeGroup.mk_toWord]; simp [bandValue, runValue])
        · exact hx.prefix (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩)
        · intro l hl
          rw [hy] at hl
          exact ⟨D.side z, Ne.symm h, by simpa [sidesWord, eq_comm] using hl⟩
      · intro l hl
        rw [hy] at hl
        exact ⟨D.side z, Ne.symm h, by simpa [sidesWord, eq_comm] using hl⟩
      · intro e
        simp [hy, sidesWord] at e

/-- A product of bands is not trivial. -/
theorem bandsValue_ne_one {f : Fin D.numCrossings × Fin 4 → FreeGroup α} (hf : NoTrivialRun f)
    {L : List (Fin D.numCrossings × Fin 4)} (hne : L ≠ []) (hn : D.NoBacktrack L) :
    bandsValue f L ≠ 1 := by
  obtain ⟨x, L, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨L₁, y, T, -, -, hy, -⟩ := exists_sidesWord hf L x hn
  intro h
  simp [h, sidesWord] at hy

/-- A product of bands of the value of one run is that run. -/
theorem exists_run_of_bandsValue_eq {f : Fin D.numCrossings × Fin 4 → FreeGroup α}
    (hf : NoTrivialRun f) {L : List (Fin D.numCrossings × Fin 4)} (hne : L ≠ [])
    (hn : D.NoBacktrack L) {a b : D.Side} {g : FreeGroup α} (hab : g = 1 → a ≠ b)
    (hL : bandsValue f L = betweenSides a g b) :
    ∃ x L' y, L = x :: L' ∧ D.side x = a ∧ D.side y = b ∧ D.SidesJoin x L y ∧
      runValue f L = g := by
  obtain ⟨x, L, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨L₁, y, T, -, hj, hy, -, -, hnil⟩ := exists_sidesWord hf L x hn
  rw [toWord_eq_sidesWord (T := []) hab .nil (by simp)
    (by rw [hL, ← FreeGroup.one_eq_mk, mul_one])] at hy
  simp only [sidesWord, List.cons.injEq, Prod.mk.injEq, Sum.inr.injEq,
    and_true] at hy
  obtain ⟨rfl, hy⟩ := hy
  have key : ∀ {u v : List (α × Bool)} {s t : D.Side} {T : List ((α ⊕ D.Side) × Bool)},
      (u.map fun l => (Sum.inl l.1, l.2)) ++ [(Sum.inr s, false)] =
        (v.map fun l => (Sum.inl l.1, l.2)) ++ (Sum.inr t, false) :: T →
      u = v ∧ s = t ∧ T = [] := by
    intro u
    induction u with
    | nil =>
      rintro (_ | ⟨v, vs⟩) s t T h <;> simp at h
      exact ⟨rfl, h.1, h.2⟩
    | cons u us ih =>
      rintro (_ | ⟨v, vs⟩) s t T h <;> simp at h
      obtain ⟨⟨h1, h2⟩, h⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ := ih h
      exact ⟨by rw [Prod.ext h1 h2], rfl, rfl⟩
  obtain ⟨hg, rfl, hT⟩ := key hy
  obtain rfl := hnil hT
  exact ⟨x, _, y, rfl, rfl, rfl, hj, (FreeGroup.toWord_injective hg).symm⟩

end Canon.UnorientedDiagram

end
