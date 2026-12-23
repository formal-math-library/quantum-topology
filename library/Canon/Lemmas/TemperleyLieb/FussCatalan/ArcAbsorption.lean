/-
Arcs at a boundary of two blocks of a Fuss–Catalan diagram seen in the colour matrices.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalan.BlockGenerators
import Canon.Lemmas.TemperleyLieb.FussCatalan.LocalShapes

/-!
# Arcs at a boundary of blocks in the colour matrices

A diagram has nested arcs on its top edge at a boundary of two blocks exactly when the matrices
of the generator there only double its matrices in the colours involved. A diagram with such arcs
at the last boundary, and vertical strands at the places to the right of them, is that generator
times a diagram with a block of strands added.

## Main results

* `TemperleyLiebB.FussCatalan.HasTopArcs.genMat_mul_mat`,
  `TemperleyLiebB.FussCatalan.hasTopArcs_of_genMat_mul`: absorption of a generator.
* `TemperleyLiebB.FussCatalan.exists_mat_eq_genMat_mul`: the decomposition at the last boundary.
-/

namespace TemperleyLiebB.FussCatalan

open ColourModel ArcMatrix Sum

variable {n : ℕ}

/-- Every colouring of the boundary that is `false` outside the colour `i` comes from colourings
of the blocks. -/
theorem exists_ext_eq (i : Fin 2) (c : Fin (n * 2) ⊕ Fin (n * 2) → Bool)
    (hc : ∀ w, boundaryColour (colour 2) w ≠ i → c w = false) :
    ∃ α γ : Fin n → Bool, Sum.elim (colRestr (n * 2) (ext i (colExt γ)))
      (colRestr (n * 2) (ext i (colExt α))) = c := by
  choose r hr hcol using fun u : ℕ => exists_colour_eq i u
  have hlt : ∀ u : Fin n, (u : ℕ) * 2 + r u < n * 2 := fun u => by
    have := hr (u : ℕ)
    omega
  refine ⟨fun u => c (inr ⟨_, hlt u⟩), fun u => c (inl ⟨_, hlt u⟩), funext fun w => ?_⟩
  rcases w with x | x <;>
    simp only [Sum.elim_inl, Sum.elim_inr, colRestr, ext,
      colExt_apply _ (show (x : ℕ) / 2 < n by omega)] <;>
    split_ifs with h
  · exact congrArg (fun y => c (inl y)) (Fin.ext (colour_injOn_block 2
      (by have := hr ((x : ℕ) / 2); simp only; omega) ((hcol _).trans h.symm)))
  · exact (hc (inl x) h).symm
  · exact congrArg (fun y => c (inr y)) (Fin.ext (colour_injOn_block 2
      (by have := hr ((x : ℕ) / 2); simp only; omega) ((hcol _).trans h.symm)))
  · exact (hc (inr x) h).symm

/-- An arc between the places of colour `i` of two neighbouring blocks absorbs the cup over the
cap there. -/
theorem HasTopArc.arcMat_mul_mat {D : ColouredDiagram (colour 2) (n * 2) (n * 2)} {p q s : ℕ}
    (h : HasTopArc D.1 p q) (hps : p / 2 = s) (hqs : q / 2 = s + 1) {i : Fin 2}
    (hi : colour 2 p = i) :
    arcMat n s * mat i n n D.1 = (2 : ℤ) • mat i n n D.1 := by
  classical
  have hqi : colour 2 q = i := (h.colour_eq D.2).symm.trans hi
  obtain ⟨hp, hq, h⟩ := h
  obtain ⟨u, rfl⟩ : ∃ u : Fin n, (u : ℕ) = s := ⟨⟨s, by omega⟩, rfl⟩
  have hu : (u : ℕ) + 1 < n := by omega
  have hval : ∀ (δ : Fin n → Bool) (t : ℕ) (ht : t < n * 2), colour 2 t = i →
      ext i (colExt δ) t = δ ⟨t / 2, by omega⟩ := fun δ t ht hc => by
    rw [ext, if_pos hc, colExt_apply]
  have hfix : ∀ δ : Fin n → Bool, ∀ b, δ u = b → δ ⟨u + 1, hu⟩ = b →
      setPair u δ b = δ := fun δ b h1 h2 => funext fun t => by
    unfold setPair
    split_ifs with ht
    · rcases ht with ht | ht
      · rw [Fin.ext ht, h1]
      · rw [show t = ⟨u + 1, hu⟩ from Fin.ext ht, h2]
    · rfl
  -- the colouring of the two ends of the arc does not matter beyond their being equal
  have hset : ∀ (α γ : Fin n → Bool) (b : Bool), α u = α ⟨u + 1, hu⟩ →
      mat i n n D.1 (setPair u α b) γ = mat i n n D.1 α γ := by
    intro α γ b hα
    have key : ∀ δ δ' : Fin n → Bool, δ' u = δ' ⟨u + 1, hu⟩ →
        (∀ t : Fin n, (t : ℕ) ≠ u → (t : ℕ) ≠ u + 1 → δ t = δ' t) →
        Rel D.1 (ext i (colExt γ)) (ext i (colExt δ)) →
        Rel D.1 (ext i (colExt γ)) (ext i (colExt δ')) := by
      intro δ δ' hδ' hout hR w
      have hagree : ∀ w, w ≠ inr ⟨p, hp⟩ → w ≠ inr ⟨q, hq⟩ →
          Sum.elim (colRestr (n * 2) (ext i (colExt γ))) (colRestr (n * 2) (ext i (colExt δ'))) w =
            Sum.elim (colRestr (n * 2) (ext i (colExt γ)))
              (colRestr (n * 2) (ext i (colExt δ))) w := by
        rintro (x | x) h1 h2
        · rfl
        · simp only [Sum.elim_inr, colRestr]
          by_cases hc : colour 2 (x : ℕ) = i
          · rw [hval _ _ x.2 hc, hval _ _ x.2 hc]
            refine (hout _ (fun e => h1 ?_) fun e => h2 ?_).symm
            · exact congrArg inr (Fin.ext (colour_injOn_block 2
                (show (x : ℕ) / 2 = p / 2 by simp only at e; omega) (hc.trans hi.symm)))
            · exact congrArg inr (Fin.ext (colour_injOn_block 2
                (show (x : ℕ) / 2 = q / 2 by simp only at e; omega) (hc.trans hqi.symm)))
          · simp only [ext, if_neg hc]
      have hpq : Sum.elim (colRestr (n * 2) (ext i (colExt γ)))
            (colRestr (n * 2) (ext i (colExt δ'))) (inr ⟨p, hp⟩) =
          Sum.elim (colRestr (n * 2) (ext i (colExt γ)))
            (colRestr (n * 2) (ext i (colExt δ'))) (inr ⟨q, hq⟩) := by
        simp only [Sum.elim_inr, colRestr, hval _ _ hp hi, hval _ _ hq hqi]
        convert hδ' using 2 <;> exact Fin.ext (by simp only; omega)
      by_cases h1 : w = inr ⟨p, hp⟩
      · rw [h1, h]
        exact hpq.symm
      · by_cases h2 : w = inr ⟨q, hq⟩
        · rw [h2, show D.1.1 (inr ⟨q, hq⟩) = inr ⟨p, hp⟩ by rw [← h, D.1.2.1]]
          exact hpq
        · rw [hagree w h1 h2, hagree (D.1.1 w) (fun e => h2 ?_) (fun e => h1 ?_)]
          · exact hR w
          · rw [← D.1.2.1 w, e, h]
          · rw [← D.1.2.1 w, e, ← h, D.1.2.1]
    refine if_congr ⟨key _ _ hα fun t h1 h2 => ?_, key _ _ ?_ fun t h1 h2 => ?_⟩ rfl rfl
    · simp [setPair, h1, h2]
    · simp [setPair]
    · simp [setPair, h1, h2]
  ext α γ
  rw [arcMat_mul_apply hu, Matrix.smul_apply, smul_eq_mul]
  by_cases hα : α u = α ⟨u + 1, hu⟩
  · rw [if_pos hα, hset α γ _ hα, hset α γ _ hα, two_mul]
  · rw [if_neg hα, eq_comm, mul_eq_zero]
    refine Or.inr (if_neg fun hR => hα ?_)
    have h1 := hR (inr ⟨p, hp⟩)
    rw [h] at h1
    simp only [Sum.elim_inr, colRestr, hval _ _ hp hi, hval _ _ hq hqi] at h1
    convert h1.symm using 2 <;> exact Fin.ext (by simp only; omega)

/-- The converse: places of colour `i` of two neighbouring blocks that absorb the cup over the
cap are joined. -/
theorem hasTopArc_of_arcMat_mul {D : ColouredDiagram (colour 2) (n * 2) (n * 2)} {p q s : ℕ}
    (hp : p < n * 2) (hq : q < n * 2) (hps : p / 2 = s) (hqs : q / 2 = s + 1) {i : Fin 2}
    (hpi : colour 2 p = i) (hqi : colour 2 q = i)
    (h : arcMat n s * mat i n n D.1 = (2 : ℤ) • mat i n n D.1) : HasTopArc D.1 p q := by
  classical
  refine ⟨hp, hq, ?_⟩
  by_contra hne
  obtain ⟨u, rfl⟩ : ∃ u : Fin n, (u : ℕ) = s := ⟨⟨s, by omega⟩, rfl⟩
  have hu : (u : ℕ) + 1 < n := by omega
  let c : Fin (n * 2) ⊕ Fin (n * 2) → Bool := fun w =>
    decide (w = inr ⟨p, hp⟩ ∨ w = D.1.1 (inr ⟨p, hp⟩))
  obtain ⟨α, γ, hαγ⟩ := exists_ext_eq i c fun w hw => decide_eq_false (by
    rintro (rfl | rfl)
    · exact hw hpi
    · exact hw ((D.2 _).trans hpi))
  have hM : mat i n n D.1 α γ = 1 := if_pos fun w => by
    simp only [hαγ, c, decide_eq_decide]
    constructor <;> rintro (h1 | h1)
    · exact Or.inr (by rw [← h1, D.1.2.1])
    · exact Or.inl (by rw [← D.1.2.1 w, h1, D.1.2.1])
    · exact Or.inr (by rw [h1])
    · exact Or.inl (by rw [h1, D.1.2.1])
  have h1 := congrFun hαγ (inr ⟨p, hp⟩)
  have h2 := congrFun hαγ (inr ⟨q, hq⟩)
  simp only [Sum.elim_inr, colRestr, ext, hpi, hqi, if_true,
    colExt_apply _ (show p / 2 < n by omega), colExt_apply _ (show q / 2 < n by omega), c] at h1 h2
  have hα : α u ≠ α ⟨u + 1, hu⟩ := by
    rw [show α u = α ⟨p / 2, by omega⟩ from congrArg α (Fin.ext hps.symm),
      show α ⟨u + 1, hu⟩ = α ⟨q / 2, by omega⟩ from congrArg α (Fin.ext hqs.symm), h1, h2]
    simp only [true_or, decide_true, ne_eq]
    intro h3
    rcases of_decide_eq_true h3.symm with h4 | h4
    · simp only [inr.injEq, Fin.mk.injEq] at h4
      omega
    · exact hne h4.symm
  have h3 := congrFun (congrFun h α) γ
  rw [arcMat_mul_apply hu, if_neg hα, Matrix.smul_apply, hM] at h3
  simp at h3

open Classical in
/-- Nested arcs at a boundary absorb the generator there. -/
theorem HasTopArcs.genMat_mul_mat {D : ColouredDiagram (colour 2) (n * 2) (n * 2)} {j r : ℕ}
    (h : HasTopArcs D.1 j r) (hj : 1 ≤ j) (hr : r ≤ 2) (i : Fin 2) :
    genMat n j r i * mat i n n D.1 =
      (2 : ℤ) ^ (if IsInvolved j r i then 1 else 0) • mat i n n D.1 := by
  unfold genMat
  split_ifs with hinv
  · obtain ⟨s, hs, hc⟩ := hinv
    rw [pow_one]
    refine (h s hs).arcMat_mul_mat ?_ ?_ ((colour_mirror hj (by omega)).trans hc)
    · omega
    · omega
  · rw [pow_zero, one_smul, one_mul]

open Classical in
/-- The converse: a diagram that absorbs a generator has the arcs. -/
theorem hasTopArcs_of_genMat_mul {D : ColouredDiagram (colour 2) (n * 2) (n * 2)} {j r : ℕ}
    (hj : 1 ≤ j) (hjn : j < n) (hr : r ≤ 2)
    (h : ∀ i : Fin 2, genMat n j r i * mat i n n D.1 =
      (2 : ℤ) ^ (if IsInvolved j r i then 1 else 0) • mat i n n D.1) :
    HasTopArcs D.1 j r := fun s hs => by
  have hinv : IsInvolved j r (colour 2 (j * 2 + s)) := ⟨s, hs, rfl⟩
  have h1 := h (colour 2 (j * 2 + s))
  rw [genMat, if_pos hinv, if_pos hinv, pow_one] at h1
  exact hasTopArc_of_arcMat_mul (by omega) (by omega) (by omega) (by omega)
    (colour_mirror hj (by omega)) rfl h1

/-- **The last boundary.** A diagram on `m + 2` blocks with `r` nested arcs at the last boundary
of its top edge and vertical strands at the places to the right of them is the generator there
times a diagram on `m + 1` blocks with one block of strands added. -/
theorem exists_mat_eq_genMat_mul {m r : ℕ} (hr : r ≤ 2)
    (D : ColouredDiagram (colour 2) ((m + 2) * 2) ((m + 2) * 2))
    (harc : HasTopArcs D.1 (m + 1) r)
    (hvert : ∀ t (ht : t < (m + 2) * 2), (m + 1) * 2 + r ≤ t →
      D.1.1 (inr ⟨t, ht⟩) = inl ⟨t, ht⟩) :
    ∃ D' : ColouredDiagram (colour 2) ((m + 1) * 2) ((m + 1) * 2),
      ∀ D₁ : ColouredDiagram (colour 2) ((m + 2) * 2) ((m + 2) * 2),
      (∀ (i : Fin 2) (α β : Fin (m + 2) → Bool), mat i (m + 2) (m + 2) D₁.1 α β =
        if α (Fin.last (m + 1)) = β (Fin.last (m + 1)) then
          mat i (m + 1) (m + 1) D'.1 (α ∘ Fin.castSucc) (β ∘ Fin.castSucc) else 0) →
      ∀ i : Fin 2, mat i (m + 2) (m + 2) D.1 =
        genMat (m + 2) (m + 1) r i * mat i (m + 2) (m + 2) D₁.1 := by
  classical
  let emb : Fin ((m + 1) * 2) ⊕ Fin ((m + 1) * 2) → Fin ((m + 2) * 2) ⊕ Fin ((m + 2) * 2) :=
    Sum.elim (fun x => inl ⟨x, by omega⟩) fun x =>
      if hx : (x : ℕ) < (m + 1) * 2 - r then inr ⟨x, by omega⟩
      else inl ⟨4 * m + 3 - x, by omega⟩
  have hout : ∀ w, (∀ v, emb v ≠ w) →
      (∃ s < r, ∃ (hp : (m + 1) * 2 - 1 - s < (m + 2) * 2) (hq : (m + 1) * 2 + s < (m + 2) * 2),
        w = inr ⟨_, hp⟩ ∨ w = inr ⟨_, hq⟩) ∨
      ∃ t, (m + 1) * 2 + r ≤ t ∧ ∃ ht : t < (m + 2) * 2, w = inr ⟨t, ht⟩ ∨ w = inl ⟨t, ht⟩ := by
    rintro (x | x) hw
    · refine Or.inr ⟨x, ?_, x.2, Or.inr rfl⟩
      by_contra hlt
      by_cases hx : (x : ℕ) < (m + 1) * 2
      · exact hw (inl ⟨x, hx⟩) rfl
      · exact hw (inr ⟨4 * m + 3 - x, by omega⟩)
          ((dif_neg (by simp only; omega)).trans (congrArg inl (Fin.ext (by simp only; omega))))
    · by_cases h1 : (x : ℕ) < (m + 1) * 2 - r
      · exact absurd ((dif_pos h1).trans rfl) (hw (inr ⟨x, by omega⟩))
      · by_cases h2 : (x : ℕ) < (m + 1) * 2
        · exact Or.inl ⟨(m + 1) * 2 - 1 - x, by omega, by omega, by omega,
            Or.inl (congrArg inr (Fin.ext (by simp only; omega)))⟩
        · by_cases h3 : (x : ℕ) < (m + 1) * 2 + r
          · exact Or.inl ⟨x - (m + 1) * 2, by omega, by omega, by omega,
              Or.inr (congrArg inr (Fin.ext (by simp only; omega)))⟩
          · exact Or.inr ⟨x, by omega, x.2, Or.inl rfl⟩
  have hrange : ∀ w v, emb v = w → (∀ s < r, ∀ hp : (m + 1) * 2 - 1 - s < (m + 2) * 2,
      w ≠ inr ⟨_, hp⟩) ∧ (∀ t (ht : t < (m + 2) * 2), (m + 1) * 2 - r ≤ t → w ≠ inr ⟨t, ht⟩) ∧
      ∀ t (ht : t < (m + 2) * 2), (m + 1) * 2 + r ≤ t → w ≠ inl ⟨t, ht⟩ := by
    rintro w (x | x) rfl
    · refine ⟨fun _ _ _ => inl_ne_inr, fun _ _ _ => inl_ne_inr, fun t ht h1 h2 => ?_⟩
      simp only [emb, Sum.elim_inl, inl.injEq, Fin.mk.injEq] at h2
      omega
    · simp only [emb, Sum.elim_inr]
      split_ifs with h1 <;> refine ⟨fun s hs hp h2 => ?_, fun t ht h3 h2 => ?_,
          fun t ht h3 h2 => ?_⟩ <;>
        simp only [inl.injEq, inr.injEq, Fin.mk.injEq, reduceCtorEq] at h2 <;> omega
  have hD' := exists_restrict D emb ?mono ?col ?closed
  case mono =>
    rintro (x | x) (y | y) h <;> simp only [emb, Sum.elim_inl, Sum.elim_inr] <;>
      (try split_ifs) <;> simp only [boundaryPos] at h ⊢ <;> omega
  case col =>
    rintro (x | x)
    · rfl
    · simp only [emb, Sum.elim_inr]
      split_ifs with h1
      · rfl
      · show colour 2 (4 * m + 3 - x) = colour 2 (x : ℕ)
        have hc := colour_mirror (k := 2) (j := m + 1) (by omega)
          (show (m + 1) * 2 - 1 - (x : ℕ) < 2 by omega)
        rw [show (m + 1) * 2 - 1 - ((m + 1) * 2 - 1 - (x : ℕ)) = x by omega] at hc
        rw [show 4 * m + 3 - (x : ℕ) = (m + 1) * 2 + ((m + 1) * 2 - 1 - (x : ℕ)) by omega, hc]
  case closed =>
    intro v
    by_contra hcl
    obtain ⟨h1, h2, h3⟩ := hrange _ v rfl
    rcases hout (D.1.1 (emb v)) (fun u hu => hcl ⟨u, hu.symm⟩) with
      ⟨s, hs, hp, hq, hw | hw⟩ | ⟨t, hts, ht, hw | hw⟩ <;>
      have hv : emb v = D.1.1 _ := (D.1.2.1 _).symm.trans (congrArg D.1.1 hw)
    · obtain ⟨hp', hq', harcs⟩ := harc s hs
      exact h2 _ hq' (by omega) (hv.trans harcs)
    · obtain ⟨hp', hq', harcs⟩ := harc s hs
      exact h1 s hs hp' (hv.trans (by rw [← harcs, D.1.2.1]))
    · exact h3 t ht hts (hv.trans (hvert t ht hts))
    · exact h2 t ht (by omega) (hv.trans (by rw [← hvert t ht hts, D.1.2.1]))
  obtain ⟨D', hD'⟩ := hD'
  refine ⟨D', fun D₁ hD₁ i => ?_⟩
  set last := Fin.last (m + 1) with hlast
  let pen : Fin (m + 2) := ⟨m, by omega⟩
  have hpen : (pen : ℕ) + 1 < m + 2 := by simp only [pen]; omega
  have hpen' : (⟨(pen : ℕ) + 1, hpen⟩ : Fin (m + 2)) = last := rfl
  ext α γ
  let α' : Fin (m + 1) → Bool :=
    (if IsInvolved (m + 1) r i then setPair pen α (γ last) else α) ∘ Fin.castSucc
  have hval : ∀ {d : ℕ} (δ : Fin d → Bool) (t : ℕ) (ht : t / 2 < d),
      ext i (colExt δ) t = if colour 2 t = i then δ ⟨t / 2, ht⟩ else false := fun δ t ht => by
    rw [ext, colExt_apply _ ht]
  -- the two colourings read through the embedding
  have hemb : (Sum.elim (colRestr ((m + 2) * 2) (ext i (colExt γ)))
      (colRestr ((m + 2) * 2) (ext i (colExt α)))) ∘ emb =
      Sum.elim (colRestr ((m + 1) * 2) (ext i (colExt (γ ∘ Fin.castSucc))))
        (colRestr ((m + 1) * 2) (ext i (colExt α'))) := by
    funext v
    rcases v with x | x
    · simp only [Function.comp_apply, emb, Sum.elim_inl, colRestr,
        hval γ _ (show (x : ℕ) / 2 < m + 2 by omega),
        hval (γ ∘ Fin.castSucc) _ (show (x : ℕ) / 2 < m + 1 by omega)]
      rfl
    · have hins := fun hc : colour 2 (x : ℕ) = i => inside_iff (j := m + 1) (r := r) (by omega) hr hc
      simp only [Function.comp_apply, emb, Sum.elim_inr]
      by_cases hx : (x : ℕ) < (m + 1) * 2 - r
      · rw [dif_pos hx]
        simp only [Sum.elim_inr, colRestr, hval α _ (show (x : ℕ) / 2 < m + 2 by omega),
          hval α' _ (show (x : ℕ) / 2 < m + 1 by omega)]
        split_ifs with hc
        · simp only [α', Function.comp_apply]
          split_ifs with hinv
          · refine (if_neg ?_).symm
            simp only [pen, Fin.castSucc_mk]
            have := mt (hins hc).2 (by omega : ¬ ((m + 1) * 2 - r ≤ (x : ℕ) ∧ _))
            rw [not_and] at this
            have := this hinv
            omega
          · rfl
        · rfl
      · rw [dif_neg hx]
        have hcm : colour 2 (4 * m + 3 - x) = colour 2 (x : ℕ) := by
          have hc := colour_mirror (k := 2) (j := m + 1) (by omega)
            (show (m + 1) * 2 - 1 - (x : ℕ) < 2 by omega)
          rw [show (m + 1) * 2 - 1 - ((m + 1) * 2 - 1 - (x : ℕ)) = x by omega] at hc
          rw [show 4 * m + 3 - (x : ℕ) = (m + 1) * 2 + ((m + 1) * 2 - 1 - (x : ℕ)) by omega, hc]
        simp only [Sum.elim_inl, colRestr,
          hval γ _ (show (4 * m + 3 - (x : ℕ)) / 2 < m + 2 by omega),
          hval α' _ (show (x : ℕ) / 2 < m + 1 by omega), hcm]
        split_ifs with hc
        · simp only [α', Function.comp_apply, if_pos ((hins hc).1 ⟨by omega, by omega⟩).1]
          rw [setPair, if_pos (Or.inl (by simp only [pen, Fin.castSucc_mk]; omega))]
          exact congrArg γ (Fin.ext (by simp only [hlast, Fin.val_last]; omega))
        · rfl
  -- the arcs and strands outside the embedding
  have houtside : (∀ w, (∀ v, emb v ≠ w) → Sum.elim (colRestr ((m + 2) * 2) (ext i (colExt γ)))
        (colRestr ((m + 2) * 2) (ext i (colExt α))) (D.1.1 w) =
      Sum.elim (colRestr ((m + 2) * 2) (ext i (colExt γ)))
        (colRestr ((m + 2) * 2) (ext i (colExt α))) w) ↔
      if IsInvolved (m + 1) r i then α pen = α last else α last = γ last := by
    constructor
    · intro h
      split_ifs with hinv
      · obtain ⟨s, hs, hc⟩ := hinv
        obtain ⟨hp, hq, harcs⟩ := harc s hs
        have h1 := h (inr ⟨_, hp⟩) fun v hv => (hrange _ v hv).1 s hs hp rfl
        rw [harcs] at h1
        simp only [Sum.elim_inr, colRestr,
          hval α _ (show ((m + 1) * 2 + s) / 2 < m + 2 by omega),
          hval α _ (show ((m + 1) * 2 - 1 - s) / 2 < m + 2 by omega),
          colour_mirror (k := 2) (j := m + 1) (by omega) (show s < 2 by omega), hc, if_true] at h1
        convert h1.symm using 2 <;> apply Fin.ext <;>
          simp only [pen, hlast, Fin.val_last] <;> omega
      · obtain ⟨s, hs, hc⟩ := exists_colour_eq i (m + 1)
        have hs' : r ≤ s := by
          by_contra hlt
          exact hinv ⟨s, by omega, hc⟩
        have ht : (m + 1) * 2 + s < (m + 2) * 2 := by omega
        have h1 := h (inr ⟨_, ht⟩) fun v hv => (hrange _ v hv).2.1 _ ht (by omega) rfl
        rw [hvert _ ht (by omega)] at h1
        simp only [Sum.elim_inr, Sum.elim_inl, colRestr,
          hval α _ (show ((m + 1) * 2 + s) / 2 < m + 2 by omega),
          hval γ _ (show ((m + 1) * 2 + s) / 2 < m + 2 by omega), hc, if_true] at h1
        convert h1.symm using 2 <;> apply Fin.ext <;> simp only [hlast, Fin.val_last] <;> omega
    · intro h w hw
      have hp' : ∀ (δ : Fin (m + 2) → Bool) (t : ℕ) (h' : t / 2 < m + 2) (u : Fin (m + 2)),
          t / 2 = u → δ ⟨t / 2, h'⟩ = δ u := fun δ t h' u hu => congrArg δ (Fin.ext hu)
      rcases hout w hw with ⟨s, hs, hp, hq, hwe⟩ | ⟨t, hts, ht, hwe⟩
      · obtain ⟨hp₁, hq₁, harcs⟩ := harc s hs
        have heq : ext i (colExt α) ((m + 1) * 2 + s) =
            ext i (colExt α) ((m + 1) * 2 - 1 - s) := by
          rw [hval α _ (show ((m + 1) * 2 + s) / 2 < m + 2 by omega),
            hval α _ (show ((m + 1) * 2 - 1 - s) / 2 < m + 2 by omega),
            colour_mirror (k := 2) (j := m + 1) (by omega) (show s < 2 by omega)]
          split_ifs with hc
          · rw [if_pos ⟨s, hs, hc⟩] at h
            rw [hp' α _ _ last (by simp only [hlast, Fin.val_last]; omega),
              hp' α _ _ pen (by simp only [pen]; omega), h]
          · rfl
        rcases hwe with rfl | rfl
        · rw [harcs]
          exact heq
        · rw [show D.1.1 (inr ⟨(m + 1) * 2 + s, hq⟩) = inr ⟨_, hp⟩ by rw [← harcs, D.1.2.1]]
          exact heq.symm
      · have heq : ext i (colExt γ) t = ext i (colExt α) t := by
          rw [hval γ _ (show t / 2 < m + 2 by omega), hval α _ (show t / 2 < m + 2 by omega)]
          split_ifs with hc
          · have hn : ¬ IsInvolved (m + 1) r i := fun g => by
              have := (inside_iff (j := m + 1) (by omega) hr hc).2 ⟨g, Or.inr (by omega)⟩
              omega
            rw [if_neg hn] at h
            rw [hp' α _ _ last (by simp only [hlast, Fin.val_last]; omega),
              hp' γ _ _ last (by simp only [hlast, Fin.val_last]; omega), h]
          · rfl
        rcases hwe with rfl | rfl
        · rw [hvert t ht hts]
          exact heq
        · rw [show D.1.1 (inl ⟨t, ht⟩) = inr ⟨t, ht⟩ by rw [← hvert t ht hts, D.1.2.1]]
          exact heq.symm
  have hmat : mat i (m + 2) (m + 2) D.1 α γ =
      if (if IsInvolved (m + 1) r i then α pen = α last else α last = γ last) then
        mat i (m + 1) (m + 1) D'.1 α' (γ ∘ Fin.castSucc) else 0 := by
    unfold mat
    rw [← ite_and]
    refine if_congr ((hD' _).trans (and_congr houtside ?_)) rfl rfl
    rw [hemb]
    rfl
  rw [hmat]
  unfold genMat
  by_cases hinv : IsInvolved (m + 1) r i
  · simp only [if_pos hinv, α', show m + 1 - 1 = (pen : ℕ) by simp [pen],
      arcMat_mul_apply hpen, hpen']
    split_ifs with hα
    · have hl : ∀ b, setPair pen α b last = b := fun b =>
        if_pos (Or.inr (by simp [pen, hlast]))
      simp only [hD₁, hl]
      cases γ last <;> simp
    · rfl
  · simp only [if_neg hinv, α', one_mul, hD₁]

end TemperleyLiebB.FussCatalan
