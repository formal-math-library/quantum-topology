/-
The chords of a window on the places of its bundle.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.StrandChord.TwistInduction
import Canon.Lemmas.SkeinStructure.LoopExpansion.AxisEdges
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowBrackets

/-!
# The chords of a window

A window carries the element of one crossing of its pair, a middle part that does not depend on
the state, and the element of the other crossing of the pair with the opposite kind.  So the terms
of degree one of the two states agree, and all of it lives on the three places of the bundle.

## Main results

* `SkeinStructure.NullType.isComulSquare_left_steps`: runs of levels carry series that begin with
  one and are group-like.
* `SkeinStructure.NullType.exists_left_steps_windowShapes`: the chords of a window.
* `SkeinStructure.NullType.component_one_crossings`: the term of degree one of the two states.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra SemidirectProduct GradedCompletion
open Kontsevich (Level)
open Kontsevich.Level.Shape SkeinStructure.LoopExpansion

noncomputable section

namespace SkeinStructure.NullType

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)} {N : ℕ}

/-- The chords of a run of levels that fit into `N` places begin with one and are group-like for a
group-like associator, wherever they are carried. -/
theorem isComulSquare_left_steps (h : IsAssociator R Φ) {ls : List Level.Shape}
    {o : List (List Bool)} {d : ℕ}
    (hfit : ∀ (j : ℕ) (hj : j < ls.length), 2 * deadAt ls d j + ls[j].above.length ≤ N)
    (σ : Equiv.Perm (Fin N)) :
    component (ChordAlgebra.degreePart R (Fin N)) 0
        (permAut R (Fin N) σ (steps h N ls o d).left).val = 1 ∧
      (IsComulSquare R Φ → IsComulSquare R (permAut R (Fin N) σ (steps h N ls o d).left).val) := by
  rw [left_steps, map_list_prod, ← Units.coeHom_apply, map_list_prod]
  suffices key : ∀ Y ∈ _, component (ChordAlgebra.degreePart R (Fin N)) 0 Y = 1 ∧
      (IsComulSquare R Φ → IsComulSquare R Y) from
    ⟨component_zero_list_prod fun Y hY => (key Y hY).1,
      fun hΦ => IsComulSquare.list_prod fun Y hY => (key Y hY).2 hΦ⟩
  intro Y hY
  simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply, Units.coeHom_apply] at hY
  obtain ⟨j, rfl⟩ := hY
  simp only [Fin.getElem_fin]
  rw [← MulAut.mul_apply, ← map_mul, permAut_apply, val_pullU,
    Level.Shape.val_chordsEl h (hfit _ j.isLt), pull_pull]
  exact ⟨component_zero_pull_eq_one R _
      (Kontsevich.ParenthesizedDiagram.component_zero_value h.component_zero _),
    fun hΦ => (Kontsevich.ParenthesizedDiagram.isComulSquare_value h.component_zero hΦ _).pull _⟩

/-- The element of a crossing of the pair at the places `P`, `P + 1`. -/
def crossingEl (R : Type*) [CommRing R] [Algebra ℚ R] (N P : ℕ) (s : Bool) :
    (CompletedChordAlgebra R (Fin N))ˣ :=
  if s then rPair N P else (rPair N P)⁻¹

/-- The crossing of the other kind has the inverse element. -/
theorem crossingEl_not (P : ℕ) (s : Bool) :
    crossingEl R N P (!s) = (crossingEl R N P s)⁻¹ := by
  cases s <;> simp [crossingEl]

/-- The element of a crossing lies on its pair. -/
theorem supportedOn_crossingEl (P : ℕ) (s : Bool) :
    SupportedOn R {c : Fin N | P ≤ c.val ∧ c.val < P + 3} (crossingEl R N (P + 1) s).val := by
  have key : ∀ z : (CompletedChordAlgebra R (Fin 2))ˣ,
      SupportedOn R {c : Fin N | P ≤ c.val ∧ c.val < P + 3}
        (pullU R (BraidRep.pair N (P + 1)) z).val := fun z => by
    rw [val_pullU]
    refine (supportedOn_pull _ _).mono fun c hc => ?_
    simp only [Set.mem_ofPred_eq] at hc ⊢
    unfold BraidRep.pair at hc
    split_ifs at hc <;> first | omega | exact absurd rfl hc
  cases s
  · simp only [crossingEl, Bool.false_eq_true, if_false, rPair, ← map_inv]
    exact key _
  · simp only [crossingEl, if_true, rPair]
    exact key _

/-- The outer pair of a window is the pair at the places `P + 1`, `P + 2` of its top. -/
theorem permAut_crossingEl (h : IsAssociator R Φ) {P : ℕ} (hP : P + 2 < N) (s : Bool) :
    permAut R (Fin N) (sw N (P + 1) * sw N P * sw N (P + 1)) (crossingEl R N P s) =
      crossingEl R N (P + 1) s := by
  suffices key : permAut R (Fin N) (sw N (P + 1) * sw N P * sw N (P + 1)) (rPair N P) =
      rPair (R := R) N (P + 1) by
    cases s
    · simp only [crossingEl, Bool.false_eq_true, if_false, map_inv, key]
    · simp only [crossingEl, if_true, key]
  rw [rPair, rPair, permAut_pullU R]
  conv_rhs => rw [← h.isBraidingPair.symm, pullU_pullU]
  refine congrArg (fun f => pullU R f _) (funext fun c => ?_)
  obtain ⟨e, rfl⟩ := (sw N (P + 1) * sw N P * sw N (P + 1)).surjective c
  rw [Equiv.symm_apply_apply]
  simp only [Equiv.Perm.mul_apply]
  have h2 : (sw N (P + 1) (sw N P (sw N (P + 1) e))).val =
      if e.val = P then P + 2 else if e.val = P + 1 then P + 1
      else if e.val = P + 2 then P else e.val := by
    rcases (show e.val = P ∨ e.val = P + 1 ∨ e.val = P + 2 ∨
        (e.val ≠ P ∧ e.val ≠ P + 1 ∧ e.val ≠ P + 2) by omega) with he | he | he | ⟨he, he', he''⟩
    · rw [sw_fix (P + 1) (c := e) (by omega) (by omega), sw_apply (by omega), sw_apply (by omega),
        if_pos he]
      simp [he]
    · have h1 : (sw N (P + 1) e).val = P + 2 := by rw [sw_apply (by omega), if_pos he]
      rw [sw_fix P (by omega) (by omega), sw_apply (by omega), h1]
      simp [he]
    · have h1 : (sw N (P + 1) e).val = P + 1 := by
        rw [sw_apply (by omega), if_neg (by omega), if_pos (by omega)]
      have h3 : (sw N P (sw N (P + 1) e)).val = P := by
        rw [sw_apply (by omega), h1, if_neg (by omega), if_pos rfl]
      rw [sw_fix (P + 1) (by omega) (by omega), h3]
      simp [he]
    · rw [sw_fix (P + 1) (c := e) (by omega) (by omega), sw_fix P (c := e) he he',
        sw_fix (P + 1) (c := e) (by omega) (by omega)]
      simp [he, he', he'']
  show BraidRep.pair N P e = _
  unfold BraidRep.pair
  generalize (sw N (P + 1) (sw N P (sw N (P + 1) e))) = c at h2 ⊢
  split_ifs at h2 ⊢ <;> first | rfl | omega

/-- **The chords of a window**: the outer crossings with their opposite kinds about a middle part
that does not depend on the state, all on the three places of the bundle. -/
theorem exists_left_steps_windowShapes (h : IsAssociator R Φ) (p : Bool × Bool)
    (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) (d : ℕ) (hN : 2 * d + i + 2 < N) :
    ∃ M : (CompletedChordAlgebra R (Fin N))ˣ,
      component (ChordAlgebra.degreePart R (Fin N)) 0 M.val = 1 ∧
      (IsComulSquare R Φ → IsComulSquare R M.val) ∧
      SupportedOn R {c : Fin N | 2 * d + i ≤ c.val ∧ c.val < 2 * d + i + 3} M.val ∧
      ∀ s o, (steps h N (windowShapes p s t i hi) o d).left =
        crossingEl R N (2 * d + i + 1) (!s) * M * crossingEl R N (2 * d + i + 1) s := by
  set P := 2 * d + i with hP
  set F := assocAt h N P 1 1 1
  set α := permAut R (Fin N) (sw N (P + 1))
  set β := permAut R (Fin N) (sw N (P + 1) * sw N P)
  set γ := permAut R (Fin N) (sw N (P + 1) * sw N P * sw N (P + 1))
  refine ⟨α F * α (crossingEl R N P p.2) * β F⁻¹ * β (crossingEl R N (P + 1) p.1) * γ F,
    ?_, ?_, ?_, fun s o => ?_⟩
  rotate_right
  · simp only [windowShapes, steps, stepEl, chordsEl, stepPerm, deadBelow, mul_left, mul_right,
      left_inl, right_inl, left_inr, right_inr, map_one, MulAut.one_apply, mul_one,
      one_mul, if_true, Bool.false_eq_true, if_false, ← Nat.add_assoc (2 * d) i 1, ← hP]
    rw [← permAut_crossingEl h hN s]
    simp only [crossingEl, α, β, γ, F, map_mul, MulAut.mul_apply, mul_assoc]
    rfl
  all_goals
    -- the five factors are cabled into the bundle
    let S : Set (Fin N) := {c : Fin N | P ≤ c.val ∧ c.val < P + 3}
    let good : (CompletedChordAlgebra R (Fin N))ˣ → Prop := fun x =>
      component (ChordAlgebra.degreePart R (Fin N)) 0 x.val = 1 ∧
        (IsComulSquare R Φ → IsComulSquare R x.val) ∧ SupportedOn R S x.val
    have hmul : ∀ x y, good x → good y → good (x * y) := fun x y hx hy =>
      ⟨by rw [Units.val_mul, component_zero_mul, hx.1, hy.1, one_mul],
        fun hΦ => (hx.2.1 hΦ).mul (hy.2.1 hΦ), hx.2.2.mul hy.2.2⟩
    have hpull : ∀ {n : ℕ} (σ : Equiv.Perm (Fin N)) (f : Fin N → Option (Fin n))
        (z : (CompletedChordAlgebra R (Fin n))ˣ),
        component (ChordAlgebra.degreePart R (Fin n)) 0 z.val = 1 →
        (IsComulSquare R Φ → IsComulSquare R z.val) →
        (∀ c, f c ≠ none → σ c ∈ S) → good (permAut R (Fin N) σ (pullU R f z)) := by
      intro n σ f z h0 hz hf
      rw [permAut_pullU R]
      exact ⟨component_zero_pull_eq_one R _ h0, fun hΦ => (hz hΦ).pull _,
        (supportedOn_pull _ _).mono fun c hc => by simpa using hf _ hc⟩
    have hS : ∀ (σ : Equiv.Perm (Fin N)) c, σ = sw N (P + 1) ∨ σ = sw N (P + 1) * sw N P ∨
        σ = sw N (P + 1) * sw N P * sw N (P + 1) → c ∈ S → σ c ∈ S := by
      intro σ c hσ hc
      change P ≤ c.val ∧ c.val < P + 3 at hc
      have hsw : ∀ Q, Q = P ∨ Q = P + 1 → ∀ x : Fin N, P ≤ x.val ∧ x.val < P + 3 →
          P ≤ (sw N Q x).val ∧ (sw N Q x).val < P + 3 := fun Q hQ x hx => by
        rw [sw_apply (by omega)]
        split_ifs <;> omega
      rcases hσ with rfl | rfl | rfl
      exacts [hsw _ (Or.inr rfl) c hc, hsw _ (Or.inr rfl) _ (hsw _ (Or.inl rfl) c hc),
        hsw _ (Or.inr rfl) _ (hsw _ (Or.inl rfl) _ (hsw _ (Or.inr rfl) c hc))]
    have hF : ∀ σ, (σ = sw N (P + 1) ∨ σ = sw N (P + 1) * sw N P ∨
        σ = sw N (P + 1) * sw N P * sw N (P + 1)) → good (permAut R (Fin N) σ F) ∧
          good (permAut R (Fin N) σ F⁻¹) := by
      intro σ hσ
      have hf : ∀ c, cable N P (P + 1) (P + 1 + 1) (P + 1 + 1 + 1) c ≠ none → σ c ∈ S :=
        fun c hc => hS σ c hσ (by
          unfold cable at hc
          show P ≤ c.val ∧ c.val < P + 3
          split_ifs at hc <;> first | omega | exact absurd rfl hc)
      refine ⟨hpull σ _ _ h.component_zero id hf, ?_⟩
      simp only [F, assocAt, ← map_inv]
      exact hpull σ _ _ (component_zero_inv h.component_zero)
        (fun hΦ => IsComulSquare.of_mul_eq_one hΦ h.unit.mul_inv h.unit.inv_mul) hf
    have hr : ∀ σ Q b, (σ = sw N (P + 1) ∨ σ = sw N (P + 1) * sw N P) → (Q = P ∨ Q = P + 1) →
        good (permAut R (Fin N) σ (crossingEl R N Q b)) := by
      intro σ Q b hσ hQ
      have hf : ∀ c, BraidRep.pair N Q c ≠ none → σ c ∈ S := fun c hc =>
        hS σ c (hσ.imp id Or.inl) (by
          unfold BraidRep.pair at hc
          show P ≤ c.val ∧ c.val < P + 3
          split_ifs at hc <;> first | omega | exact absurd rfl hc)
      cases b
      · simp only [crossingEl, Bool.false_eq_true, if_false, rPair, ← map_inv]
        exact hpull σ _ _ (component_zero_inv (component_zero_rMatrix R _ _))
          (fun _ => isComulSquare_rMatrix_inv _ _) hf
      · simp only [crossingEl, if_true, rPair]
        exact hpull σ _ _ (component_zero_rMatrix R _ _) (fun _ => isComulSquare_rMatrix _ _) hf
    have key := hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hF _ (Or.inl rfl)).1
      (hr _ P p.2 (Or.inl rfl) (Or.inl rfl))) (hF _ (Or.inr (Or.inl rfl))).2)
      (hr _ (P + 1) p.1 (Or.inr rfl) (Or.inr rfl))) (hF _ (Or.inr (Or.inr rfl))).1
  exacts [key.1, key.2.1, key.2.2]

omit [Algebra ℚ R] in
/-- **The two states agree in degree one.** -/
theorem component_one_crossings {q M : (CompletedChordAlgebra R (Fin N))ˣ}
    (hq : component (ChordAlgebra.degreePart R (Fin N)) 0 q.val = 1)
    (hM : component (ChordAlgebra.degreePart R (Fin N)) 0 M.val = 1) :
    component (ChordAlgebra.degreePart R (Fin N)) 1 (q⁻¹ * M * q).val =
      component (ChordAlgebra.degreePart R (Fin N)) 1 M.val := by
  have hq' := component_zero_inv hq
  have h1 := component_one_mul_eq_add hq' hq
  rw [q.inv_mul, component_one, if_neg one_ne_zero] at h1
  rw [Units.val_mul, Units.val_mul, component_one_mul_eq_add
    (by rw [component_zero_mul, hq', hM, one_mul]) hq, component_one_mul_eq_add hq' hM,
    add_right_comm, ← h1, zero_add]

end SkeinStructure.NullType
