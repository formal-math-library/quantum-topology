/-
The change of the correction term along a sweep of the second handlebody.
-/
import Canon.Lemmas.Walker.Frames.Existence
import Canon.Lemmas.Walker.Triangle.Corner
import Canon.Lemmas.Walker.Turning.CentralTwist
import Canon.Lemmas.Walker.Turning.RealLine
import Canon.Lemmas.Walker.Turning.SlopeLines

/-!
# The sweep formula

Let the second handlebody of a splitting have the slope `(1, 1)` on one handle.  We change it to a
handlebody with the slope `(1, 0)` or `(0, 1)` there, and follow a character that extends to both
sides.  The correction terms at the two ends differ by the change of the index of the two sides and
by an explicit number, the area swept on the torus of the characters of the handle.

## Main results

* `ComparisonTheorems.Walker.IsCorrectionTerm.eq_side`: the correction term of a standard handlebody.
* `ComparisonTheorems.Walker.IsCorrectionTerm.eq_add_lineIndex_sub`: the sweep formula.
-/

open Complex Set Function
open Matrix (unitaryGroup specialUnitaryGroup)
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F}

/-- The distance from the integers is the same at two logarithms that differ by a half integer. -/
lemma sub_round_sq_congr {x y : ℝ} {m : ℤ} (h : x - y = m / 2) :
    (2 * x - round (2 * x)) ^ 2 = (2 * y - round (2 * y)) ^ 2 := by
  obtain rfl : x = y + m / 2 := by linarith
  rw [mul_add, mul_div_cancel₀ _ (two_ne_zero' ℝ), round_add_intCast]
  push_cast
  ring

section Side

variable {Γ G : Type*} [Group Γ] [Group G] {p : F →* Γ} {j : Γ →* G}
  {x : FreeGroupBasis (Fin g) G} {s : Fin g → ℤ × ℤ}

/-- **The correction term for a standard handlebody.** -/
theorem IsCorrectionTerm.eq_side {c : FreeGroupBasis (Fin (2 * g)) F}
    (ha : a = Casson.IsCassonOrientation.evenTerms c)
    (hb : b = Casson.IsCassonOrientation.oddTerms c)
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {ε χ : F →* Circle} (hε : ε ^ 2 = 1) {r : ℝ}
    (h : IsCorrectionTerm c (fun s => centralMul hε '' Q₁ s) (movedRestrictions p j id) (ε * χ) r)
    (hε' : centralMul hε '' Q₁ 0 = Q₁ 0)
    (hQ₁ : ∀ s, ∀ ρ ∈ Q₁ s, ρ (SU2Rep.commutatorProd a b g) = 1)
    (hQ₁' : ∀ s, ∀ k, ∀ ρ ∈ Q₁ s, SU2Rep.conj k ρ ∈ Q₁ s)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {l : E →ₗ[ℝ] (Additive F →+ ℝ)}
    (hc : ∀ i, Continuous fun x => l x (.ofMul (a i)))
    (hl : ∀ v, (∀ s : ℝ, abelianRep (character (s • v)) ∈ Q₁ 0) → v ∈ LinearMap.range l)
    (hl' : ∀ x y, intersectionForm a b (l x) (l y) = 0) {T : unitInterval × E → ℝ}
    (hT : IsArgument a b (fun p : unitInterval × E => l p.2)
      (fun p => normalVectors (Q₁ p.1) (character (l p.2))) T) {e y : E} (he : character (l e) = ε)
    (hy : character (l y) = χ) (hs : ∀ i, s i = (1, 0) ∨ s i = (0, 1) ∨ s i = (1, 1))
    (ha' : ∀ i, j (p (a i)) = x i ^ (s i).1) (hb' : ∀ i, j (p (b i)) = x i ^ (-(s i).2))
    (hp : Surjective p) (hj : Surjective j) :
    r = T (1, y) - T (0, 0) + logarithmForm a b (l y) -
        ∑ i with s i = (1, 0), (2 * l y (.ofMul (a i)) - round (2 * l y (.ofMul (a i)))) ^ 2 -
      (meetingAngle a b (l y) (normalVectors (Q₁ 1) χ)
          (normalVectors (movedRestrictions p j id) (ε * χ)) -
        meetingAngle a b 0 (normalVectors (Q₁ 0) 1)
          (angleSide a b 0 (fun i => (s i).1) fun i => -(s i).2)) := by
  have hR : j (p (SU2Rep.commutatorProd a b g)) = 1 := by
    rw [SU2Rep.map_commutatorProd, SU2Rep.map_commutatorProd,
      SU2Rep.commutatorProd_eq_one_of_commute]
    intro i
    rw [ha', hb']
    exact zpow_mul_comm _ _ _
  obtain ⟨-, v₂, -, -, -, hv₂, hχ, -, -⟩ := id h
  obtain ⟨y₂, rfl⟩ := mem_range_basisLogarithm x (q := j.comp p) (hj.comp hp) hv₂
  obtain ⟨C, hC⟩ := exists_isArgument_side hs ha' hb' hp hj (S := Fin g → ℝ)
    (w := fun y => basisLogarithm x (MonoidHom.id G) y)
    fun i => continuous_basisLogarithm x _ _
  have h1 := h.eq_sub_of_centralMul ha hb hε hε' hQ₁ (by
      rintro _ ⟨σ, rfl⟩
      exact (congrArg σ hR).trans (map_one σ)) hQ₁' (by
      rintro k _ ⟨σ, rfl⟩
      exact ⟨SU2Rep.conj k σ, rfl⟩) hc hl (l₂ := basisLogarithm x (j.comp p))
    (fun _ => mem_range_basisLogarithm x (q := j.comp p) (hj.comp hp)) hl'
    (intersectionForm_basisLogarithm x hR) hT hC he hy hχ
  have h2 : normalVectors (movedRestrictions p j id) 1 =
      angleSide a b 0 (fun i => (s i).1) fun i => -(s i).2 := by
    obtain ⟨B, ha'', hb''⟩ := exists_basis_evenTerms_oddTerms c
    have h2 := normalVectors_side B (fun i => (congrFun (ha.trans ha'') i).symm)
      (fun i => (congrFun (hb.trans hb'') i).symm) hs ha' hb' hp hj 0
    have h3 : character (0 : Additive F →+ ℝ) = 1 := by
      ext γ
      simp [character]
    rwa [AddMonoidHom.zero_comp, h3] at h2
  have h3 (i : Fin g) (hi : s i = (1, 0)) : basisLogarithm x (MonoidHom.id G) y₂ (.ofMul (x i)) =
      basisLogarithm x (j.comp p) y₂ (.ofMul (a i)) := by
    have h4 := ha' i
    rw [hi, zpow_one] at h4
    exact congrArg (fun γ => basisLogarithm x (MonoidHom.id G) y₂ (.ofMul γ)) h4.symm
  have h4 : ∑ i with s i = (1, 0), (2 * l y (.ofMul (a i)) - round (2 * l y (.ofMul (a i)))) ^ 2 =
      ∑ i with s i = (1, 0), (2 * basisLogarithm x (MonoidHom.id G) y₂ (.ofMul (x i)) -
        round (2 * basisLogarithm x (MonoidHom.id G) y₂ (.ofMul (x i)))) ^ 2 := by
    have h5 : character (l y - basisLogarithm x (j.comp p) y₂) ^ 2 = 1 := by
      rw [sub_eq_add_neg, character_add, character_neg_log, hχ, hy, _root_.mul_inv_rev,
        mul_inv_cancel_left, inv_pow, hε, inv_one]
    obtain ⟨m, hm⟩ := exists_eq_half h5 a
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h3 i (Finset.mem_filter.1 hi).2]
    exact sub_round_sq_congr (hm i)
  have h6 : (basisLogarithm x (MonoidHom.id G) y₂).comp (j.comp p).toAdditive =
      basisLogarithm x (j.comp p) y₂ := rfl
  have h7 : logarithmForm a b 0 = 0 := by simp [logarithmForm]
  simp only [h2, map_zero, AddMonoidHom.zero_apply, AddMonoidHom.zero_comp, mul_zero, round_zero,
    Int.cast_zero, sub_zero, h6, h7, Finset.sum_const_zero, zero_pow two_ne_zero] at h1
  rw [h1, h4]
  ring

end Side

/-- Multiplication by the trivial character. -/
theorem centralMul_one {Γ : Type*} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    centralMul (one_pow 2) ρ = ρ := by
  ext1 γ
  rw [centralMul_apply, show abelianRep (1 : Γ →* Circle) γ = 1 from map_one Gauge.torusSU2,
    one_mul]

/-- A character with a correction term for a handlebody has a logarithm that comes from it. -/
lemma IsCorrectionTerm.exists_character_comp_eq {Γ G : Type*} [Group Γ] [Group G] {p : F →* Γ}
    {j : Γ →* G} (x : FreeGroupBasis (Fin g) G) {c : FreeGroupBasis (Fin (2 * g)) F}
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {χ : F →* Circle} {r : ℝ}
    (h : IsCorrectionTerm c Q₁ (movedRestrictions p j id) χ r) (hp : Surjective p)
    (hj : Surjective j) : ∃ w : Additive G →+ ℝ, character (w.comp (j.comp p).toAdditive) = χ := by
  obtain ⟨-, v₂, -, -, -, hv₂, hχ, -, -⟩ := h
  obtain ⟨y, rfl⟩ := mem_range_basisLogarithm x (q := j.comp p) (hj.comp hp) hv₂
  exact ⟨basisLogarithm x (MonoidHom.id G) y, hχ⟩

/-- The index of a product of lines in terms of another logarithm of the same character. -/
lemma lineIndex_eq_add (B : FreeGroupBasis (Fin g ⊕ Fin g) F) (ha : ∀ i, B (Sum.inl i) = a i)
    (hb : ∀ i, B (Sum.inr i) = b i) {v ν : Additive F →+ ℝ} (hν : character ν = 1) {k : Fin g}
    (hvb : ∀ i ≠ k, v (.ofMul (b i)) = 0) {X Y : ℝ}
    (h : IsSidePoint (v (.ofMul (a k))) (v (.ofMul (b k))) X Y) {L : Set (F → ℂ)}
    (hL : ∃ V, HasMatrix a b (v + ν) V L) (A : ℝ) :
    lineIndex a b k v L
        (A + ∑ i, 8 * v (.ofMul (a i)) * (ν (.ofMul (a i)) + ν (.ofMul (b i)))) X Y =
      A + logarithmForm a b (v + ν) - logarithmForm a b ν + 4 * intersectionForm a b v ν -
        (sideAngle (v (.ofMul (a k))) (v (.ofMul (b k))) X Y +
          4 * v (.ofMul (a k)) * (v (.ofMul (a k)) + v (.ofMul (b k)))) -
        ∑ i ∈ Finset.univ.erase k, (2 * v (.ofMul (a i)) - round (2 * v (.ofMul (a i)))) ^ 2 -
        g / 2 - meetingAngle a b (v + ν) L
          (angleSide a b (v + ν) (Function.update 1 k X) (Function.update 0 k Y)) := by
  obtain ⟨W, hW⟩ := exists_hasMatrix_angleSide (B := B) (S := Unit) (funext ha).symm
    (funext hb).symm (v := fun _ => v) (X := fun _ => X) (Y := fun _ => Y) continuous_const
    continuous_const (fun _ => continuous_const) (fun i hi _ => hvb i hi) continuous_const
    fun _ => h
  have h1 : character v ^ 2 = character (v + ν) ^ 2 := by rw [character_add, hν, mul_one]
  obtain ⟨V, hV⟩ := hL
  have h2 : ∑ i, lineArgument a b k v X Y i =
      sideAngle (v (.ofMul (a k))) (v (.ofMul (b k))) X Y + ∑ i ∈ Finset.univ.erase k,
        ((2 * v (.ofMul (a i)) - round (2 * v (.ofMul (a i)))) ^ 2 - 4 * v (.ofMul (a i)) ^ 2) +
        g / 2 := by
    have h3 (i : Fin g) : lineArgument a b k v X Y i = (if i = k then
          sideAngle (v (.ofMul (a k))) (v (.ofMul (b k))) X Y
        else (2 * v (.ofMul (a i)) - round (2 * v (.ofMul (a i)))) ^ 2 -
          4 * v (.ofMul (a i)) ^ 2) + 1 / 2 := by
      rw [lineArgument]
      split_ifs <;> rfl
    simp only [h3]
    rw [Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl]
    congr 2
    · exact Finset.sum_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
    · simp [div_eq_mul_inv]
  have h3 : logarithmForm a b v = 4 * v (.ofMul (a k)) * (v (.ofMul (a k)) + v (.ofMul (b k))) +
      ∑ i ∈ Finset.univ.erase k, 4 * v (.ofMul (a i)) ^ 2 := by
    rw [logarithmForm, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hvb i (Finset.ne_of_mem_erase hi)]; ring
  rw [lineIndex, h2, meetingAngle_eq_of_sq_eq h1 (hV.of_sq_eq h1.symm) ⟨_, (hW ()).1⟩,
    angleSide_add hν, logarithmForm_add, h3, Finset.sum_sub_distrib]
  ring

/-- The angles between a Lagrangian subspace and the lines of the slopes `(1, 1)`, `(1, 0)` and
`(0, 1)` on the handle `k`, at the trivial character. -/
lemma meetingAngle_slope_sub (B : FreeGroupBasis (Fin g ⊕ Fin g) F) (ha : ∀ i, B (Sum.inl i) = a i)
    (hb : ∀ i, B (Sum.inr i) = b i) {s : Fin g → ℤ × ℤ} {k : Fin g} (hs : ∀ i ≠ k, s i = (1, 0))
    {L : Set (F → ℂ)} (hL : ∀ z ∈ L, IsCrossed (character 0) z) {V : unitaryGroup (Fin g) ℂ}
    (hV : HasMatrix a b 0 V.1 L)
    (hU : ∀ φ ∈ Icc (-(π / 2)) 0, ∀ z ∈ L,
      z ∈ angleSide a b 0 (update 1 k (Real.cos φ)) (update 0 k (Real.sin φ)) → z = 0)
    {σ : ℤ × ℤ} (hσ : σ = (1, 0) ∨ σ = (0, 1)) :
    meetingAngle a b 0 L (angleSide a b 0 (fun i => (update s k (1, 1) i).1)
        fun i => -(update s k (1, 1) i).2) - 1 / 4 =
      meetingAngle a b 0 L (angleSide a b 0 (fun i => (update s k σ i).1)
        fun i => -(update s k σ i).2) - σ.2 / 2 := by
  have h1 (τ : ℤ × ℤ) {φ r : ℝ} (hr : r ≠ 0) (h2 : Real.cos φ = r * τ.1)
      (h3 : Real.sin φ = -(r * τ.2)) :
      angleSide a b 0 (fun i => (update s k τ i).1) (fun i => -(update s k τ i).2) =
        angleSide a b 0 (update 1 k (Real.cos φ)) (update 0 k (Real.sin φ)) := by
    rw [h2, h3]
    exact angleSide_update hs hr rfl (.inl rfl)
  have hπ := Real.pi_pos
  have h2 := Real.pi_ne_zero
  have h3 : -(π / 4) / π = -(1 / 4) := by field_simp
  rw [h1 (1, 1) (φ := -(π / 4)) (r := √2 / 2) (by positivity) (by simp) (by simp)]
  rcases hσ with rfl | rfl
  · rw [h1 (1, 0) (φ := 0) one_ne_zero (by simp) (by simp)]
    have h4 := meetingAngle_angleSide_add B ha hb hL hV hU (φ := -(π / 4)) (φ' := 0)
      ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
    rw [h3, zero_div] at h4
    push_cast
    linear_combination h4
  · rw [h1 (0, 1) (φ := -(π / 2)) one_ne_zero (by simp) (by simp)]
    have h4 := meetingAngle_angleSide_add B ha hb hL hV hU (φ := -(π / 4)) (φ' := -(π / 2))
      ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩
    have h5 : -(π / 2) / π = -(1 / 2) := by field_simp
    rw [h3, h5] at h4
    push_cast
    linear_combination h4

open Casson.IsCassonOrientation

variable {Γ G : Type*} [Group Γ] [Group G]

/-- **The sweep formula.**  The first side has the representations `Q s` at the position `s`, moved
from the position `o`, and `T` is an argument of its normal vectors.  The second side has the slope
`(1, 1)` on the handle `k` at the start and the slope `σ` at the end, where the lines on this handle
are `(X₀, -X₀)` and `(X₁, Y₁)`.  The characters of the logarithms `l u₀` and `l u₁` extend to both
sides.  At the end the character and the isotopy may be multiplied by a central character `ε`. -/
theorem IsCorrectionTerm.eq_add_lineIndex_sub {c : FreeGroupBasis (Fin (2 * g)) F}
    (ha : a = evenTerms c) (hb : b = oddTerms c)
    -- the first side, in all positions
    {P : Type*} [TopologicalSpace P] {Q : P → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    (hQ : ∀ s, ∀ ρ ∈ Q s, ρ (SU2Rep.commutatorProd a b g) = 1)
    (hQ' : ∀ s k, ∀ ρ ∈ Q s, SU2Rep.conj k ρ ∈ Q s) {o : P}
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {l : E →ₗ[ℝ] (Additive F →+ ℝ)}
    (hc : ∀ i, Continuous fun x => l x (.ofMul (a i)))
    (hl : ∀ v, (∀ s : ℝ, abelianRep (character (s • v)) ∈ Q o) → v ∈ LinearMap.range l)
    (hl' : ∀ x y, intersectionForm a b (l x) (l y) = 0) {T : P × E → ℝ}
    (hT : IsArgument a b (fun q : P × E => l q.2)
      (fun q => normalVectors (Q q.1) (character (l q.2))) T)
    -- the second side at both ends
    {p : F →* Γ} (hp : Surjective p) {x : FreeGroupBasis (Fin g) G} {s : Fin g → ℤ × ℤ} {k : Fin g}
    (hs : ∀ i ≠ k, s i = (1, 0)) {j₀ j₁ : Γ →* G} (hj₀ : Surjective j₀) (hj₁ : Surjective j₁)
    (ha₀ : ∀ i, j₀ (p (a i)) = x i ^ (update s k (1, 1) i).1)
    (hb₀ : ∀ i, j₀ (p (b i)) = x i ^ (-(update s k (1, 1) i).2))
    {σ : ℤ × ℤ} (hσ : σ = (1, 0) ∨ σ = (0, 1))
    (ha₁ : ∀ i, j₁ (p (a i)) = x i ^ (update s k σ i).1)
    (hb₁ : ∀ i, j₁ (p (b i)) = x i ^ (-(update s k σ i).2))
    (hU : ∀ φ ∈ Icc (-(π / 2)) 0, ∀ z ∈ normalVectors (Q o) 1,
      z ∈ angleSide a b 0 (update 1 k (Real.cos φ)) (update 0 k (Real.sin φ)) → z = 0)
    -- the characters at both ends
    {u₀ u₁ : E} {v₀ v₁ ν : Additive F →+ ℝ} (hν : character ν = 1) (hv₀ : l u₀ = v₀ + ν)
    (hv₁ : l u₁ = v₁ + ν) (hvb₀ : ∀ i ≠ k, v₀ (.ofMul (b i)) = 0)
    (hvb₁ : ∀ i ≠ k, v₁ (.ofMul (b i)) = 0) (hvk : v₀ (.ofMul (b k)) = -v₀ (.ofMul (a k)))
    {X₀ X₁ Y₁ : ℝ} (h₀ : IsSidePoint (v₀ (.ofMul (a k))) (v₀ (.ofMul (b k))) X₀ (-X₀))
    (h₁ : IsSidePoint (v₁ (.ofMul (a k))) (v₁ (.ofMul (b k))) X₁ Y₁)
    (hXY₁ : ∃ r : ℝ, X₁ = r * σ.1 ∧ Y₁ = -(r * σ.2))
    -- the correction terms at both ends
    {γ₀ γ₁ : ℝ → P} (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁) (hγ₀' : γ₀ 0 = o) (hγ₁' : γ₁ 0 = o)
    {ε : F →* Circle} (hε : ε ^ 2 = 1) {e : E} (he : character (l e) = ε)
    (hε' : centralMul hε '' Q o = Q o) {χ₀ χ₁ : F →* Circle} (hχ₀ : character (l u₀) = χ₀)
    (hχ₁ : character (l u₁) = χ₁) {r₀ r₁ : ℝ}
    (hr₀ : IsCorrectionTerm c (fun t => Q (γ₀ t)) (movedRestrictions p j₀ id) χ₀ r₀)
    (hr₁ : IsCorrectionTerm c (fun t => centralMul hε '' Q (γ₁ t)) (movedRestrictions p j₁ id)
      (ε * χ₁) r₁) :
    r₁ = r₀ + lineIndex a b k v₁ (normalVectors (Q (γ₁ 1)) χ₁) (T (γ₁ 1, u₁) +
          ∑ i, 8 * v₁ (.ofMul (a i)) * (ν (.ofMul (a i)) + ν (.ofMul (b i)))) X₁ Y₁ -
        lineIndex a b k v₀ (normalVectors (Q (γ₀ 1)) χ₀) (T (γ₀ 1, u₀) +
          ∑ i, 8 * v₀ (.ofMul (a i)) * (ν (.ofMul (a i)) + ν (.ofMul (b i)))) X₀ (-X₀) -
        4 * v₀ (.ofMul (a k)) * (v₁ (.ofMul (a k)) + v₁ (.ofMul (b k))) -
        σ.1 * (2 * |v₁ (.ofMul (b k))| * (1 - 2 * |v₁ (.ofMul (a k))|)) +
        σ.2 * (2 * |v₁ (.ofMul (a k))| * (1 - 2 * |v₁ (.ofMul (b k))|)) := by
  obtain ⟨B, hBa, hBb⟩ := exists_basis_evenTerms_oddTerms c
  replace hBa (i : Fin g) : B (Sum.inl i) = a i := (congrFun (ha.trans hBa) i).symm
  replace hBb (i : Fin g) : B (Sum.inr i) = b i := (congrFun (hb.trans hBb) i).symm
  have hslope (τ : ℤ × ℤ) (hτ : τ = (1, 0) ∨ τ = (0, 1) ∨ τ = (1, 1)) (i : Fin g) :
      update s k τ i = (1, 0) ∨ update s k τ i = (0, 1) ∨ update s k τ i = (1, 1) := by
    rcases eq_or_ne i k with rfl | hi
    · simpa using hτ
    · simp [hi, hs i hi]
  have hone : character (0 : Additive F →+ ℝ) = 1 := by
    ext γ
    simp [character]
  have hmul (R : Set (F →* specialUnitaryGroup (Fin 2) ℂ)) : centralMul (one_pow 2) '' R = R := by
    simp only [centralMul_one, image_id']
  -- the correction terms at both ends
  have e₀ := IsCorrectionTerm.eq_side (Q₁ := fun t => Q (γ₀ t)) (ε := 1) (χ := χ₀) (r := r₀)
    (s := update s k (1, 1)) (x := x) (p := p) (j := j₀) (e := 0) (y := u₀)
    (T := fun q => T (γ₀ q.1, q.2)) ha hb (one_pow 2) (by simpa only [hmul, one_mul] using hr₀)
    (hmul _) (fun t => hQ _) (fun t => hQ' _) hc (by rwa [hγ₀']) hl'
    (hT.comp (f := fun q : unitInterval × E => (γ₀ q.1, q.2)) (by fun_prop) (fun _ => rfl)
      fun _ => rfl) (by rw [map_zero, hone]) hχ₀ (hslope _ (by simp)) ha₀ hb₀ hp hj₀
  have e₁ := hr₁.eq_side (Q₁ := fun t => Q (γ₁ t)) (T := fun q => T (γ₁ q.1, q.2)) ha hb hε
    (by rwa [hγ₁']) (fun t => hQ _) (fun t => hQ' _) hc (by rwa [hγ₁']) hl'
    (hT.comp (f := fun q : unitInterval × E => (γ₁ q.1, q.2)) (by fun_prop) (fun _ => rfl)
      fun _ => rfl) he hχ₁ (hslope _ (by rcases hσ with rfl | rfl <;> simp)) ha₁ hb₁ hp hj₁
  -- the intersection numbers
  have e₂ : intersectionForm a b v₁ ν - intersectionForm a b v₀ ν =
      v₀ (.ofMul (a k)) * (v₁ (.ofMul (a k)) + v₁ (.ofMul (b k))) := by
    have h1 := hl' u₀ u₁
    have h2 : intersectionForm a b v₀ v₁ =
        v₀ (.ofMul (a k)) * (v₁ (.ofMul (a k)) + v₁ (.ofMul (b k))) := by
      rw [intersectionForm, Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun i _ hi => by
        rw [hvb₀ i hi, hvb₁ i hi]; ring, hvk]
      ring
    rw [hv₀, hv₁] at h1
    rw [← h2, ← sub_eq_zero, ← neg_eq_zero, ← h1]
    simp only [intersectionForm, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
      AddMonoidHom.add_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the sums
  have e₃ (τ : ℤ × ℤ) {u : E} {v : Additive F →+ ℝ} (hv : l u = v + ν) :
      ∑ i with update s k τ i = (1, 0),
          (2 * l u (.ofMul (a i)) - round (2 * l u (.ofMul (a i)))) ^ 2 =
        ∑ i ∈ Finset.univ.erase k, (2 * v (.ofMul (a i)) - round (2 * v (.ofMul (a i)))) ^ 2 +
          if τ = (1, 0) then (2 * v (.ofMul (a k)) - round (2 * v (.ofMul (a k)))) ^ 2 else 0 := by
    obtain ⟨m, hm⟩ := exists_eq_half (by rw [hν, one_pow]) a
    have h1 (i : Fin g) : (2 * l u (.ofMul (a i)) - round (2 * l u (.ofMul (a i)))) ^ 2 =
        (2 * v (.ofMul (a i)) - round (2 * v (.ofMul (a i)))) ^ 2 :=
      sub_round_sq_congr (m := m i) (by rw [hv, AddMonoidHom.add_apply, hm]; ring)
    simp only [h1]
    rw [Finset.sum_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ k), update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [update_of_ne (Finset.ne_of_mem_erase hi), hs i (Finset.ne_of_mem_erase hi), if_pos rfl]
  have hX₀ : 0 < X₀ := h₀.fst_nonneg.lt_of_ne' fun h1 => by
    have h2 := h₀.ne_zero
    simp [h1] at h2
  obtain ⟨r, rfl, rfl⟩ := hXY₁
  have hr : r ≠ 0 := by
    rintro rfl
    simpa using h₁.ne_zero
  -- the normal vectors of the second side at both ends
  have n₀ : normalVectors (movedRestrictions p j₀ id) (1 * χ₀) = angleSide a b (l u₀)
      (update 1 k X₀) (update 0 k (-X₀)) := by
    obtain ⟨w, hw⟩ := hr₀.exists_character_comp_eq x hp hj₀
    rw [one_mul, ← hw, normalVectors_side B hBa hBb (hslope _ (by simp)) ha₀ hb₀ hp hj₀,
      angleSide_update (w := l u₀) hs hX₀.ne' (by rw [hw, hχ₀]) (.inl (hw.trans hχ₀.symm))]
    simp
  have n₁ : normalVectors (movedRestrictions p j₁ id) (ε * χ₁) = angleSide a b (l u₁)
      (update 1 k (r * σ.1)) (update 0 k (-(r * σ.2))) := by
    obtain ⟨w, hw⟩ := hr₁.exists_character_comp_eq x hp hj₁
    rw [← hw, normalVectors_side B hBa hBb (hslope _ (by rcases hσ with rfl | rfl <;> simp)) ha₁ hb₁
      hp hj₁, angleSide_update (w := l u₁) hs hr (by rw [hw, hχ₁, mul_pow, hε, one_mul])
      (.inr (by rcases hσ with rfl | rfl <;> simp))]
  -- the angles at the trivial character
  obtain ⟨V, hV, -⟩ := hT.2 (o, 0)
  simp only [map_zero, hone] at hV
  have hcr (z : F → ℂ) (hz : z ∈ normalVectors (Q o) 1) : IsCrossed (character 0) z :=
    hone ▸ isCrossed_of_mem_normalVectors hz
  have m₀ := meetingAngle_slope_sub B hBa hBb hs hcr (V := ⟨V, hV.mem_unitaryGroup hcr fun z hz =>
    hone ▸ hermitianForm_self_eq_zero (hQ o) hz⟩) hV hU hσ
  simp only [Icc.coe_one, Icc.coe_zero, hγ₀', hγ₁', n₀, n₁, e₃ _ hv₀, e₃ _ hv₁] at e₀ e₁
  have e₄ := lineIndex_eq_add B hBa hBb hν hvb₀ h₀ (L := normalVectors (Q (γ₀ 1)) χ₀)
    (by
      obtain ⟨V, hV, -⟩ := hT.2 (γ₀ 1, u₀)
      rw [← hv₀, ← hχ₀]
      exact ⟨V, hV⟩) (T (γ₀ 1, u₀))
  have e₅ := lineIndex_eq_add B hBa hBb hν hvb₁ h₁ (L := normalVectors (Q (γ₁ 1)) χ₁)
    (by
      obtain ⟨V, hV, -⟩ := hT.2 (γ₁ 1, u₁)
      rw [← hv₁, ← hχ₁]
      exact ⟨V, hV⟩) (T (γ₁ 1, u₁))
  rw [e₄, e₅, hvk, sideAngle_neg hX₀, ← hv₀, ← hv₁]
  rcases hσ with rfl | rfl
  · have s₁ := h₁
    simp only [Int.cast_one, mul_one, Int.cast_zero, mul_zero, neg_zero] at s₁
    replace s₁ := s₁.sideAngle_snd_zero
    simp only [if_true, Prod.mk.injEq, one_ne_zero, and_false, if_false] at e₀ e₁
    push_cast at e₁ ⊢
    simp only [mul_one, mul_zero, neg_zero] at e₁ ⊢
    linear_combination e₁ - e₀ - 4 * e₂ + s₁ - m₀
  · have s₁ := h₁
    simp only [Int.cast_one, mul_one, Int.cast_zero, mul_zero] at s₁
    replace s₁ := s₁.sideAngle_fst_zero
    simp only [Prod.mk.injEq, one_ne_zero, zero_ne_one, and_false, if_false] at e₀ e₁
    push_cast at m₀ e₁ ⊢
    simp only [mul_one, mul_zero] at e₁ ⊢
    linear_combination e₁ - e₀ - 4 * e₂ + s₁ - m₀

end ComparisonTheorems.Walker
