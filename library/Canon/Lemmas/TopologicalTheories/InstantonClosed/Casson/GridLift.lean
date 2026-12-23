/-
Lifts of squares of tuples to times of layers.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LocalSection

/-!
# Lifting squares of tuples to layer times

Let a square of irreducible tuples with relation have two opposite sides which are the paths of
one word with times scaled from zero.  If near every tuple pairs of tuples are joined continuously
by a word, a finite grid gives one word, followed along the square by continuous times, which
carries one of the other two sides to the other.  The times of a cell carry a clipped segment of
the column, so the cells of one column compose, and neighbouring columns hand over at a fixed
parameter, which the reparametrisation of the square allows.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_columnLift`: the word of a column.
* `FarTopology.InstantonClosed.Casson.exists_gridLift_of_sections`: the lift of the square.
-/

open Matrix WittenVolume SU2Rep Set Filter Topology

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {G M : ℕ}

/-- Local sections of the words: a word which is the identity at the multiples of its base times
and continuous times which carry the first of a pair of nearby tuples with relation to the
second. -/
def HasSectionOn (W : Set (Fin G × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)) : Prop :=
  ∃ (N : ℕ) (T : Fin N → TwistCurve G) (c : Fin N → ℝ)
    (u : (Fin G × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) ×
      (Fin G × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) → Fin N → ℝ),
    (∀ (r : ℝ) y, layerWord T (r • c) y = y) ∧
    ContinuousOn u ((W ∩ {y | relator y G = 1}) ×ˢ (W ∩ {y | relator y G = 1})) ∧
    ∀ p ∈ W, ∀ q ∈ W, relator p G = 1 → relator q G = 1 →
      u (p, p) = 0 ∧ layerWord T (c + u (p, q)) p = q

/-- Concatenation of times is continuous. -/
theorem continuous_finAppend (N N' : ℕ) :
    Continuous fun p : (Fin N → ℝ) × (Fin N' → ℝ) => Fin.append p.1 p.2 := by
  refine continuous_pi fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [Function.comp_def] using (continuous_apply j).comp continuous_fst
  · simpa [Function.comp_def] using (continuous_apply j).comp continuous_snd

/-- Two words which are the identity at the multiples of their base times concatenate to one. -/
theorem layerWord_append_smul {N N' : ℕ} {T : Fin N → TwistCurve G} {T' : Fin N' → TwistCurve G}
    {c : Fin N → ℝ} {c' : Fin N' → ℝ} (h : ∀ (r : ℝ) y, layerWord T (r • c) y = y)
    (h' : ∀ (r : ℝ) y, layerWord T' (r • c') y = y) (r : ℝ)
    (y : Fin G × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    layerWord (Fin.append T T') (r • Fin.append c c') y = y := by
  have e : r • Fin.append c c' = Fin.append (r • c) (r • c') := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [e, layerWord_append, h, h']

variable {Γ : ℝ × ℝ → Fin G × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}

/-- **The word of a column.**  Where each of the cells below the height `b / n` of a column has
sections, one word with continuous times carries every segment of the column, clipped at that
height, from its lower to its upper end, with its base times where the segment is empty. -/
theorem exists_columnLift {t₀ t₁ : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : ContinuousOn Γ (Icc t₀ t₁ ×ˢ Icc 0 1))
    (hr : ∀ z ∈ Icc t₀ t₁ ×ˢ Icc (0 : ℝ) 1, relator (Γ z) G = 1)
    (hcell : ∀ b < n, ∃ W, HasSectionOn (G := G) W ∧
      ∀ t ∈ Icc t₀ t₁, ∀ τ ∈ Icc ((b : ℝ) / n) ((b + 1) / n), Γ (t, τ) ∈ W)
    (b : ℕ) (hb : b ≤ n) :
    ∃ (N : ℕ) (T : Fin N → TwistCurve G) (c : Fin N → ℝ) (v : ℝ × ℝ × ℝ → Fin N → ℝ),
      (∀ (r : ℝ) y, layerWord T (r • c) y = y) ∧
      ContinuousOn v (Icc t₀ t₁ ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) ∧
      ∀ t ∈ Icc t₀ t₁, ∀ l₀ ∈ Icc (0 : ℝ) 1, ∀ l₁ ∈ Icc (0 : ℝ) 1, l₀ ≤ l₁ →
        layerWord T (v (t, l₀, l₁)) (Γ (t, min l₀ (b / n))) = Γ (t, min l₁ (b / n)) ∧
        ((l₀ = l₁ ∨ (b : ℝ) / n ≤ l₀) → v (t, l₀, l₁) = c) := by
  induction b with
  | zero =>
    refine ⟨0, Fin.elim0, Fin.elim0, fun _ => Fin.elim0, fun _ _ => layerWord_nil _ _ _,
      continuousOn_const, fun t _ l₀ h₀ l₁ h₁ _ => ⟨?_, fun _ => rfl⟩⟩
    simp [min_eq_right h₀.1, min_eq_right h₁.1]
  | succ b ih =>
    obtain ⟨N, T, c, v, hid, hv, hstep⟩ := ih (by omega)
    obtain ⟨W, ⟨N', T', c', u, hid', hu, hsec⟩, hW⟩ := hcell b (by omega)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set α : ℝ := (b : ℝ) / n
    set β : ℝ := ((b : ℝ) + 1) / n
    have hαβ : α ≤ β := div_le_div_of_nonneg_right (by linarith) hn'.le
    have hα : 0 ≤ α := by positivity
    have hβ : β ≤ 1 := by
      rw [div_le_one hn']
      exact_mod_cast hb
    set clip : ℝ → ℝ := fun l => max α (min β l)
    have hclip : ∀ l, clip l ∈ Icc α β := fun l =>
      ⟨le_max_left _ _, max_le hαβ (min_le_left _ _)⟩
    have hclipc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
    have hmemW : ∀ t ∈ Icc t₀ t₁, ∀ l, Γ (t, clip l) ∈ W ∩ {y | relator y G = 1} :=
      fun t ht l => ⟨hW t ht _ (hclip l),
        hr _ ⟨ht, hα.trans (hclip l).1, (hclip l).2.trans hβ⟩⟩
    refine ⟨N + N', Fin.append T T', Fin.append c c',
      fun z => Fin.append (v z) (c' + u (Γ (z.1, clip z.2.1), Γ (z.1, clip z.2.2))),
      layerWord_append_smul hid hid', ?_, fun t ht l₀ h₀ l₁ h₁ hle => ?_⟩
    · have hΓ : ∀ f : ℝ × ℝ × ℝ → ℝ, Continuous f →
          ContinuousOn (fun z : ℝ × ℝ × ℝ => Γ (z.1, clip (f z)))
            (Icc t₀ t₁ ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) := fun f hf =>
        hc.comp (continuous_fst.prodMk (hclipc.comp hf)).continuousOn fun z hz =>
          ⟨hz.1, hα.trans (hclip _).1, (hclip _).2.trans hβ⟩
      refine (continuous_finAppend N N').comp_continuousOn (hv.prodMk
        (continuousOn_const.add (hu.comp ((hΓ (fun z => z.2.1) (by fun_prop)).prodMk
          (hΓ (fun z => z.2.2) (by fun_prop))) fun z hz => ?_)))
      exact ⟨hmemW _ hz.1 _, hmemW _ hz.1 _⟩
    obtain ⟨hw, hbase⟩ := hstep t ht l₀ h₀ l₁ h₁ hle
    obtain ⟨hpp, hpq⟩ := hsec _ (hmemW t ht l₀).1 _ (hmemW t ht l₁).1 (hmemW t ht l₀).2
      (hmemW t ht l₁).2
    push_cast
    change (layerWord (Fin.append T T') (Fin.append _ _) (Γ (t, min l₀ β)) = Γ (t, min l₁ β)) ∧
      ((l₀ = l₁ ∨ β ≤ l₀) → _)
    have hone : ∀ y, layerWord T' c' y = y := fun y => by simpa using hid' 1 y
    refine ⟨?_, fun h => ?_⟩
    · rw [layerWord_append]
      rcases le_total l₁ α with h1 | h1
      · have e : clip l₁ = clip l₀ := by
          simp [clip, min_eq_right (h1.trans hαβ), min_eq_right ((hle.trans h1).trans hαβ),
            max_eq_left h1, max_eq_left (hle.trans h1)]
        rw [min_eq_left (h1.trans hαβ), min_eq_left ((hle.trans h1).trans hαβ), e, hpp, add_zero]
        rw [min_eq_left h1, min_eq_left (hle.trans h1)] at hw
        rw [hw, hone]
      have e1 : clip l₁ = min l₁ β := by
        rw [show clip l₁ = max α (min β l₁) from rfl, min_comm, max_eq_right (le_min h1 hαβ)]
      rcases le_total α l₀ with h2 | h2
      · have e0 : clip l₀ = min l₀ β := by
          rw [show clip l₀ = max α (min β l₀) from rfl, min_comm, max_eq_right (le_min h2 hαβ)]
        rw [hbase (Or.inr h2), show layerWord T c (Γ (t, min l₀ β)) = Γ (t, min l₀ β) by
          simpa using hid 1 _, ← e0, ← e1]
        exact hpq
      · have e0 : clip l₀ = α := by
          simp [clip, min_eq_right (h2.trans hαβ), max_eq_left h2]
        rw [min_eq_left h2, min_eq_right h1] at hw
        rw [min_eq_left (h2.trans hαβ), hw, ← e1, ← e0]
        exact hpq
    · have hl : clip l₁ = clip l₀ ∧ (l₀ = l₁ ∨ α ≤ l₀) := by
        rcases h with h | h
        · exact ⟨by rw [h], Or.inl h⟩
        · exact ⟨by simp [clip, min_eq_left h, min_eq_left (h.trans hle)], Or.inr (hαβ.trans h)⟩
      simp only [hbase hl.2, hl.1, hpp, add_zero]

/-- The parameters of a square at which given times carry the first side to the second, the times
of the first word acting first. -/
def liftStates (Γ : ℝ × ℝ → Fin G × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) {N : ℕ}
    (T₀ : Fin M → TwistCurve G) (T : Fin N → TwistCurve G) :
    Set (ℝ × (Fin M → ℝ) × (Fin N → ℝ)) :=
  {z | z.1 ∈ Icc 0 1 ∧ layerWord T z.2.2 (layerWord T₀ z.2.1 (Γ (z.1, 0))) = Γ (z.1, 1)}

/-- **Handing over to a new column.**  Times which carry every initial segment at the parameter
`t` hand over to a column with sections at `t`. -/
theorem joinedIn_liftStates_append {N N' : ℕ} {T₀ : Fin M → TwistCurve G}
    {T : Fin N → TwistCurve G} {T' : Fin N' → TwistCurve G} {c : Fin N → ℝ} {c' : Fin N' → ℝ}
    (hid' : ∀ (r : ℝ) y, layerWord T' (r • c') y = y)
    {z₀ : ℝ × (Fin M → ℝ) × (Fin N → ℝ)} {t : ℝ} {γ : ℝ → (Fin M → ℝ) × (Fin N → ℝ)}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0 = (0, c))
    (hγe : ∀ l ∈ Icc (0 : ℝ) 1, layerWord T (γ l).2 (layerWord T₀ (γ l).1 (Γ (t, 0))) = Γ (t, l))
    (hj : JoinedIn (liftStates Γ T₀ T) z₀ (t, γ 1)) {v : ℝ → Fin N' → ℝ}
    (hv : ContinuousOn v (Icc 0 1)) (hv1 : v 1 = c')
    (hve : ∀ l ∈ Icc (0 : ℝ) 1, layerWord T' (v l) (Γ (t, l)) = Γ (t, 1)) :
    JoinedIn (liftStates Γ T₀ (Fin.append T T')) (z₀.1, z₀.2.1, Fin.append z₀.2.2 c')
      (t, 0, Fin.append c (v 0)) := by
  have hone : ∀ y, layerWord T' c' y = y := fun y => by simpa using hid' 1 y
  have h1 : JoinedIn (liftStates Γ T₀ (Fin.append T T')) (z₀.1, z₀.2.1, Fin.append z₀.2.2 c')
      (t, (γ 1).1, Fin.append (γ 1).2 c') :=
    (hj.map (f := fun z : ℝ × (Fin M → ℝ) × (Fin N → ℝ) =>
      (z.1, z.2.1, Fin.append z.2.2 c')) (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk ((continuous_finAppend N N').comp
          ((continuous_snd.comp continuous_snd).prodMk continuous_const))))).mono <| by
      rintro _ ⟨z, ⟨hz, he⟩, rfl⟩
      exact ⟨hz, by rw [layerWord_append, he, hone]⟩
  have h2 : JoinedIn (liftStates Γ T₀ (Fin.append T T')) (t, 0, Fin.append c (v 0))
      (t, (γ 1).1, Fin.append (γ 1).2 c') :=
    JoinedIn.ofLine (f := fun l => (t, (γ l).1, Fin.append (γ l).2 (v l)))
      (continuousOn_const.prodMk (hγ.fst.prodMk
        ((continuous_finAppend N N').comp_continuousOn (hγ.snd.prodMk hv))))
      (by simp [hγ0]) (by simp [hv1]) <| by
      rintro _ ⟨l, hl, rfl⟩
      exact ⟨hj.target_mem.1, by rw [layerWord_append, hγe l hl, hve l hl]⟩
  exact h1.trans h2.symm

/-- **The lift of a square.**  A square of tuples with relation, near each of whose tuples words
have sections, and whose two sides at the parameters `0` and `1` are the paths of the word `T₀`
with scaled times, is lifted by one word and continuous times along a reparametrisation. -/
theorem exists_gridLift_of_sections (hc : ContinuousOn Γ (Icc 0 1 ×ˢ Icc 0 1))
    (hr : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, relator (Γ z) G = 1)
    (hsec : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∃ W, IsOpen W ∧ Γ z ∈ W ∧ HasSectionOn (G := G) W)
    (T₀ : Fin M → TwistCurve G) (σ σ' : Fin M → ℝ)
    (hbot : ∀ τ ∈ Icc (0 : ℝ) 1, Γ (0, τ) = layerWord T₀ (τ • σ) (Γ (0, 0)))
    (htop : ∀ τ ∈ Icc (0 : ℝ) 1, Γ (1, τ) = layerWord T₀ (τ • σ') (Γ (1, 0))) :
    ∃ (N : ℕ) (T : Fin N → TwistCurve G) (c : Fin N → ℝ) (u : ℝ → Fin (M + N) → ℝ) (φ : ℝ → ℝ),
      (∀ (r : ℝ) y, layerWord T (r • c) y = y) ∧ ContinuousOn u (Icc 0 1) ∧ Continuous φ ∧
      MapsTo φ (Icc 0 1) (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      u 0 = Fin.append σ c ∧ u 1 = Fin.append σ' c ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        layerWord (Fin.append T₀ T) (u t) (Γ (φ t, 0)) = Γ (φ t, 1) := by
  -- the grid
  choose W hWo hWm hWs using hsec
  obtain ⟨O, hO⟩ : ∃ O : ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) → Set (ℝ × ℝ), ∀ z,
      IsOpen (O z) ∧ Γ ⁻¹' W z.1 z.2 ∩ Icc 0 1 ×ˢ Icc 0 1 = O z ∩ Icc 0 1 ×ˢ Icc 0 1 :=
    ⟨fun z => (continuousOn_iff'.1 hc _ (hWo z.1 z.2)).choose,
      fun z => (continuousOn_iff'.1 hc _ (hWo z.1 z.2)).choose_spec⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) (fun z => (hO z).1)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩,
      ((hO ⟨z, hz⟩).2.subset ⟨hWm z hz, hz⟩).1⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hn : 0 < k + 1 := k.succ_pos
  have hn' : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hmesh : ∀ a < k + 1,
      Icc ((a : ℝ) / (k + 1 : ℕ)) (((a : ℝ) + 1) / (k + 1 : ℕ)) ⊆ Icc 0 1 := fun a ha =>
    Icc_subset_Icc (by positivity) (by rw [div_le_one hn']; exact_mod_cast ha)
  have hcell : ∀ a < k + 1, ∀ b < k + 1, ∃ V, HasSectionOn (G := G) V ∧
      ∀ t ∈ Icc ((a : ℝ) / (k + 1 : ℕ)) (((a : ℝ) + 1) / (k + 1 : ℕ)),
        ∀ τ ∈ Icc ((b : ℝ) / (k + 1 : ℕ)) (((b : ℝ) + 1) / (k + 1 : ℕ)), Γ (t, τ) ∈ V := by
    intro a ha b hb
    obtain ⟨z, hz⟩ := hball ((a : ℝ) / (k + 1 : ℕ), (b : ℝ) / (k + 1 : ℕ))
      ⟨hmesh a ha (left_mem_Icc.2 (div_le_div_of_nonneg_right (by linarith) hn'.le)),
        hmesh b hb (left_mem_Icc.2 (div_le_div_of_nonneg_right (by linarith) hn'.le))⟩
    refine ⟨W z.1 z.2, hWs z.1 z.2, fun t ht τ hτ => ?_⟩
    have hd : ∀ (e : ℕ) (s : ℝ),
        s ∈ Icc ((e : ℝ) / (k + 1 : ℕ)) (((e : ℝ) + 1) / (k + 1 : ℕ)) →
        dist s ((e : ℝ) / (k + 1 : ℕ)) < δ := fun e s hs => by
      rw [add_div] at hs
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      push_cast at hs hk ⊢
      linarith [hs.2]
    exact ((hO z).2.superset ⟨hz (max_lt (hd a t ht) (hd b τ hτ)),
      hmesh a ha ht, hmesh b hb hτ⟩).1
  -- the columns
  have hcol : ∀ a < k + 1, ∃ (N : ℕ) (T : Fin N → TwistCurve G) (c : Fin N → ℝ)
      (v : ℝ × ℝ × ℝ → Fin N → ℝ), (∀ (r : ℝ) y, layerWord T (r • c) y = y) ∧
      ContinuousOn v (Icc ((a : ℝ) / (k + 1 : ℕ)) (((a : ℝ) + 1) / (k + 1 : ℕ)) ×ˢ
        (Icc 0 1 ×ˢ Icc 0 1)) ∧
      ∀ t ∈ Icc ((a : ℝ) / (k + 1 : ℕ)) (((a : ℝ) + 1) / (k + 1 : ℕ)),
        ∀ l₀ ∈ Icc (0 : ℝ) 1, ∀ l₁ ∈ Icc (0 : ℝ) 1, l₀ ≤ l₁ →
          layerWord T (v (t, l₀, l₁)) (Γ (t, l₀)) = Γ (t, l₁) ∧
          (l₀ = l₁ → v (t, l₀, l₁) = c) := by
    intro a ha
    obtain ⟨N, T, c, v, h1, h2, h3⟩ := exists_columnLift hn
      (hc.mono (prod_mono (hmesh a ha) subset_rfl))
      (fun z hz => hr z ⟨hmesh a ha hz.1, hz.2⟩) (hcell a ha) (k + 1) le_rfl
    refine ⟨N, T, c, v, h1, h2, fun t ht l₀ h₀ l₁ h₁ hle => ?_⟩
    have h := h3 t ht l₀ h₀ l₁ h₁ hle
    rw [div_self hn'.ne', min_eq_left h₀.2, min_eq_left h₁.2] at h
    exact ⟨h.1, fun e => h.2 (Or.inl e)⟩
  -- the lift up to the column `a`
  have hlift : ∀ a ≤ k + 1, ∃ (N : ℕ) (T : Fin N → TwistCurve G) (c : Fin N → ℝ)
      (γ : ℝ → (Fin M → ℝ) × (Fin N → ℝ)), (∀ (r : ℝ) y, layerWord T (r • c) y = y) ∧
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = (0, c) ∧
      (∀ l ∈ Icc (0 : ℝ) 1, layerWord T (γ l).2
        (layerWord T₀ (γ l).1 (Γ ((a : ℝ) / (k + 1 : ℕ), 0))) = Γ ((a : ℝ) / (k + 1 : ℕ), l)) ∧
      JoinedIn (liftStates Γ T₀ T) (0, σ, c) ((a : ℝ) / (k + 1 : ℕ), γ 1) := by
    intro a ha
    induction a with
    | zero =>
      refine ⟨0, Fin.elim0, Fin.elim0, fun l => (l • σ, Fin.elim0),
        fun _ _ => layerWord_nil _ _ _, (by fun_prop), by simp,
        fun l hl => by simp [hbot l hl], ?_⟩
      simp only [Nat.cast_zero, zero_div, one_smul]
      refine JoinedIn.refl ⟨left_mem_Icc.2 zero_le_one, ?_⟩
      simp [hbot 1 (right_mem_Icc.2 zero_le_one)]
    | succ a ih =>
      obtain ⟨N, T, c, γ, hid, hγ, hγ0, hγe, hj⟩ := ih (by omega)
      obtain ⟨N', T', c', v, hid', hv, hve⟩ := hcol a (by omega)
      push_cast at hγe hj hv hve ⊢
      set s : ℝ := (a : ℝ) / ((k : ℝ) + 1)
      set s' : ℝ := ((a : ℝ) + 1) / ((k : ℝ) + 1)
      have hss : s ≤ s' := div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hI : Icc s s' ⊆ Icc 0 1 := by simpa [s, s'] using hmesh a (by omega)
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      have hone : ∀ y, layerWord T c y = y := fun y => by simpa using hid 1 y
      have hA := joinedIn_liftStates_append (c' := c') hid' hγ hγ0 hγe hj
        (v := fun l => v (s, l, 1))
        (hv.comp (by fun_prop) fun l hl => ⟨left_mem_Icc.2 hss, hl, h1⟩)
        ((hve s (left_mem_Icc.2 hss) 1 h1 1 h1 le_rfl).2 rfl)
        fun l hl => (hve s (left_mem_Icc.2 hss) l hl 1 h1 hl.2).1
      have hp : ∀ l ∈ Icc (0 : ℝ) 1, s + l * (s' - s) ∈ Icc s s' := fun l hl =>
        ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
      have hB : JoinedIn (liftStates Γ T₀ (Fin.append T T'))
          (s, 0, Fin.append c (v (s, 0, 1))) (s', 0, Fin.append c (v (s', 0, 1))) :=
        JoinedIn.ofLine
          (f := fun l => (s + l * (s' - s), 0, Fin.append c (v (s + l * (s' - s), 0, 1))))
          ((by fun_prop : Continuous fun l : ℝ => s + l * (s' - s)).continuousOn.prodMk
            (continuousOn_const.prodMk ((continuous_finAppend N N').comp_continuousOn
              (continuousOn_const.prodMk (hv.comp (by fun_prop)
                fun l hl => ⟨hp l hl, h0, h1⟩)))))
          (by simp) (by simp) <| by
          rintro _ ⟨l, hl, rfl⟩
          exact ⟨hI (hp l hl), by
            rw [layerWord_zero, layerWord_append, hone,
              (hve _ (hp l hl) 0 h0 1 h1 zero_le_one).1]⟩
      refine ⟨N + N', Fin.append T T', Fin.append c c',
        fun l => (0, Fin.append c (v (s', 0, l))), layerWord_append_smul hid hid',
        continuousOn_const.prodMk ((continuous_finAppend N N').comp_continuousOn
          (continuousOn_const.prodMk (hv.comp (by fun_prop)
            fun l hl => ⟨right_mem_Icc.2 hss, h0, hl⟩))),
        by simp [(hve s' (right_mem_Icc.2 hss) 0 h0 0 h0 le_rfl).2 rfl],
        fun l hl => by
          rw [layerWord_zero, layerWord_append, hone,
            (hve s' (right_mem_Icc.2 hss) 0 h0 l hl hl.1).1],
        hA.trans hB⟩
  -- handing over to the top side
  obtain ⟨N, T, c, γ, hid, hγ, hγ0, hγe, hj⟩ := hlift (k + 1) le_rfl
  obtain ⟨N', T', c', v, hid', hv, hve⟩ := hcol k k.lt_succ_self
  rw [div_self hn'.ne'] at hγe hj
  have he : ((k : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) = 1 := by
    rw [div_eq_one_iff_eq hn'.ne']; push_cast; rfl
  rw [he] at hv hve
  have hle : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hn']; push_cast; linarith
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hvc : ContinuousOn (fun l => v (1, l, 1)) (Icc 0 1) :=
    hv.comp (by fun_prop) fun l hl => ⟨right_mem_Icc.2 hle, hl, h1⟩
  have hv1 : v (1, 1, 1) = c' := (hve 1 (right_mem_Icc.2 hle) 1 h1 1 h1 le_rfl).2 rfl
  have hA := joinedIn_liftStates_append (c' := c') hid' hγ hγ0 hγe hj
    (v := fun l => v (1, l, 1)) hvc hv1
    fun l hl => (hve 1 (right_mem_Icc.2 hle) l hl 1 h1 hl.2).1
  have hone : ∀ y, layerWord T c y = y := fun y => by simpa using hid 1 y
  have hB : JoinedIn (liftStates Γ T₀ (Fin.append T T'))
      (1, 0, Fin.append c (v (1, 0, 1))) (1, σ', Fin.append c c') :=
    JoinedIn.ofLine (f := fun l => (1, l • σ', Fin.append c (v (1, l, 1))))
      (continuousOn_const.prodMk ((by fun_prop : Continuous fun l : ℝ => l • σ').continuousOn.prodMk
        ((continuous_finAppend N N').comp_continuousOn (continuousOn_const.prodMk hvc))))
      (by simp) (by simp [hv1]) <| by
      rintro _ ⟨l, hl, rfl⟩
      exact ⟨h1, by
        rw [← htop l hl, layerWord_append, hone,
          (hve 1 (right_mem_Icc.2 hle) l hl 1 h1 hl.2).1]⟩
  obtain ⟨p, hp⟩ := hA.trans hB
  refine ⟨N + N', Fin.append T T', Fin.append c c',
    fun t => Fin.append (p.extend t).2.1 (p.extend t).2.2, fun t => (p.extend t).1,
    layerWord_append_smul hid hid', ?_, continuous_fst.comp p.continuous_extend,
    fun t ht => ?_, by simp, by simp, by simp, by simp, fun t ht => ?_⟩
  · exact ((continuous_finAppend M (N + N')).comp
      (continuous_snd.comp p.continuous_extend)).continuousOn
  · simpa only [Path.extend_apply p ht] using (hp ⟨t, ht⟩).1
  · rw [layerWord_append]
    simpa only [Path.extend_apply p ht] using (hp ⟨t, ht⟩).2

end FarTopology.InstantonClosed.Casson

end
