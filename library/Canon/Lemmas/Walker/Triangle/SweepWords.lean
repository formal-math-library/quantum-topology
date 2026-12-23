/-
The sweep formula and the indices at the corner, for the words of a splitting.
-/
import Canon.Lemmas.Walker.Assembly.Induction
import Canon.Lemmas.Walker.CorrectionSum.Standard
import Canon.Lemmas.Walker.Triangle.CornerIndex
import Canon.Lemmas.Walker.Triangle.StandardLine
import Canon.Lemmas.Walker.Triangle.SweepValue

/-!
# The sweep formula for the words of a splitting

The second side of a splitting has the slope `(1, 0)` on all handles but one.  Its slope on the last
handle changes from `(1, 1)` to `(1, 0)` or `(0, 1)`, and the characters that the two sides have in
common move along a line.  This file states the change of the correction terms, and the behaviour of
their indices near the corner between the slopes `(1, 0)` and `(0, 1)`, for the words of the
splitting.

## Main results

* `ComparisonTheorems.Walker.WordPair.det_withSlopes_add`: the determinants of the words add.
* `ComparisonTheorems.Walker.IsDetecting.exists_forall_meetCleanly`: twists make two sides meet cleanly.
* `ComparisonTheorems.Walker.WordPair.correctionTerm_mul_eq`: the sweep formula for words.
* `ComparisonTheorems.Walker.WordPair.eventually_lineIndex_corner`: the indices near the corner.
-/

open Casson.IsCassonOrientation Function Set Filter Topology SU2Rep
open Matrix (specialUnitaryGroup)
open scoped Real ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {s : Fin g → ℤ × ℤ} {j : Fin g} {e : ℝ}

/-- If the slopes on one handle add up, then so do the determinants of the words. -/
theorem WordPair.det_withSlopes_add (U : WordPair g) {a b : ℤ × ℤ}
    (ha : ∀ i, IsCoprime (update s j a i).1 (update s j a i).2)
    (hb : ∀ i, IsCoprime (update s j b i).1 (update s j b i).2)
    (hc : ∀ i, IsCoprime (update s j (a + b) i).1 (update s j (a + b) i).2) :
    (U.withSlopes _ hc).det = (U.withSlopes _ ha).det + (U.withSlopes _ hb).det := by
  obtain ⟨ε, hε⟩ := U.exists_det_withSlopes
  have h := det_slopeMatrix_update (α := classMatrix (evenTerms U.u))
    (β := classMatrix (oddTerms U.u)) (s := s) j 1 1 a b
  simp only [one_smul, one_mul] at h
  rw [hε, hε, hε, h, mul_add]

/-- Twists along detecting curves make two handlebodies meet cleanly at all common characters, if
these are finite in number. -/
theorem IsDetecting.exists_forall_meetCleanly {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂]
    {m : ℕ} {T : Fin m → HandleCurve Γ g} (hT : IsDetecting T) {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂) (hj₁ : Surjective j₁)
    (hj₂ : Surjective j₂) (hj : ∀ (f₁ : Additive G₁ →+ ℝ) (f₂ : Additive G₂ →+ ℝ),
      (∀ γ, f₁ (.ofMul (j₁ γ)) = f₂ (.ofMul (j₂ γ))) → f₁ = 0)
    (hfin : {χ : Γ →* Circle |
      abelianRep χ ∈ range (fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁) ∧
      abelianRep χ ∈ range (fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₂)}.Finite) :
    ∃ t : Fin m → ℝ, ∀ χ : Γ →* Circle,
      abelianRep χ ∈ range (fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁) →
      abelianRep χ ∈ range (fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₂) →
        MeetCleanly
          (twistProd T t '' range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁)
          (range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₂) χ := by
  have := hfin.to_subtype
  obtain ⟨t, -, ht⟩ := hT.exists_meetCleanly (κ := {χ : Γ →* Circle |
      abelianRep χ ∈ range (fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁) ∧
      abelianRep χ ∈ range (fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₂)})
    (Q₁ := fun _ => range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁)
    (Q₂ := fun _ => range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₂)
    (χ := fun k => k.1) (fun k => isRegularAt_range x₁ hj₁ k.2.1)
    (fun k => isRegularAt_range x₂ hj₂ k.2.2)
    (fun k hk => meetCleanly_of_sq_eq_one x₁ x₂ hj₁ hj₂ hj hk k.2.1 k.2.2)
    (S := fun _ => univ) fun _ => infinite_univ
  exact ⟨t, fun χ h₁ h₂ => ht ⟨χ, h₁, h₂⟩⟩

/-- The second side with the slopes `s` takes the curves of the handle `i` to powers of the
generator `i`. -/
theorem WordPair.wordHom_withSlopes (U : WordPair g) (hs : ∀ i, IsCoprime (s i).1 (s i).2)
    (i : Fin g) :
    wordHom (U.withSlopes s hs).v (U.withSlopes s hs).hv
        (PresentedGroup.mk _ (evenTerms FreeGroup.of i)) = FreeGroup.of i ^ (s i).1 ∧
      wordHom (U.withSlopes s hs).v (U.withSlopes s hs).hv
        (PresentedGroup.mk _ (oddTerms FreeGroup.of i)) = FreeGroup.of i ^ (-(s i).2) := by
  rw [wordHom_mk, wordHom_mk, ← evenTerms_slopeWord, ← oddTerms_slopeWord]
  exact ⟨FreeGroup.lift_apply_of, FreeGroup.lift_apply_of⟩

/-- **The sweep formula for the words of a splitting.**  Let `r₀` be the correction term of a common
character `χ` of slope `(1, 1)`, and `r₁` that of the character at the time `θ` of the line, where
the slope is `σ`.  They differ by indices and by a function of the values `x` and `y` of the
logarithm at the time `θ`.  The first side is moved by the twists `T`, for the times `t₀` at the
start and `t₁` at the end. -/
theorem WordPair.correctionTerm_eq_add_lineIndex (U : WordPair g) (hs : ∀ i, s i = (1, 0))
    (hdet : ∀ f : Additive (FreeGroup (Fin g)) →+ ℝ,
      (∀ i, f (.ofMul (FreeGroup.lift U.u (oddTerms FreeGroup.of i))) = 0) → f = 0)
    (hD : 0 < slopeDet U.u (update s j (1, 0)) * slopeDet U.u (update s j (0, 1)))
    (hc : ∀ i, IsCoprime (update s j (1, 1) i).1 (update s j (1, 1) i).2) {σ : ℤ × ℤ}
    (hσ : σ = (1, 0) ∨ σ = (0, 1))
    (hσ' : ∀ i, IsCoprime (update s j σ i).1 (update s j σ i).2)
    {m : ℕ} {T : Fin m → HandleCurve (SurfaceGroup g) g} {t₀ t₁ : Fin m → ℝ}
    {χ : FreeGroup (Fin (2 * g)) →* Circle} (hχ : χ ∈ slopeCharacters U.u (update s j (1, 1)))
    {v : Additive (FreeGroup (Fin (2 * g))) →+ ℝ} (hv : character v = χ ∧
      (∀ i ≠ j, v (.ofMul (oddTerms FreeGroup.of i)) = 0) ∧
      v (.ofMul (evenTerms FreeGroup.of j)) = turn (χ (evenTerms FreeGroup.of j)) ∧
      v (.ofMul (oddTerms FreeGroup.of j)) = -turn (χ (evenTerms FreeGroup.of j)))
    {x y θ : ℝ}
    (hx : x = turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (0, 1)))
    (hy : y = -turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (1, 0)))
    (h : IsSidePoint x y σ.1 (-σ.2))
    {A : ℝ × (Fin m → ℝ) → ℝ} (hA : IsArgument (evenTerms FreeGroup.of) (oddTerms FreeGroup.of)
        (fun q : ℝ × (Fin m → ℝ) => v + q.1 • handleLine U.u s j)
        (fun q => normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
          (wordHom U.u U.hu) (twistProd T q.2)) (character (v + q.1 • handleLine U.u s j))) A)
    {ψ : FreeGroup (Fin g) →* Circle} {ε : FreeGroup (Fin (2 * g)) →* Circle}
    (hψ : ψ.comp (FreeGroup.lift U.u) = ε) (hε : ε ^ 2 = 1) {r₀ r₁ : ℝ}
    (hr₀ : IsCorrectionTerm (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
      (fun q => movedRestrictions (PresentedGroup.mk {boundaryWord g}) (wordHom U.u U.hu)
        (twistProd T (q • t₀)))
      (movedRestrictions (PresentedGroup.mk {boundaryWord g})
        (wordHom (U.withSlopes _ hc).v (U.withSlopes _ hc).hv) id) χ r₀)
    (hr₁ : IsCorrectionTerm (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
      (fun q => centralMul hε '' movedRestrictions (PresentedGroup.mk {boundaryWord g})
        (wordHom U.u U.hu) (twistProd T (q • t₁)))
      (movedRestrictions (PresentedGroup.mk {boundaryWord g})
        (wordHom (U.withSlopes _ hσ').v (U.withSlopes _ hσ').hv) id)
      (ε * (χ * character (θ • handleLine U.u s j))) r₁) :
    r₁ = r₀ + lineIndex (evenTerms FreeGroup.of) (oddTerms FreeGroup.of) j
          (v + θ • handleLine U.u s j)
          (normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
            (wordHom U.u U.hu) (twistProd T t₁)) (character (v + θ • handleLine U.u s j)))
          (A (θ, t₁)) σ.1 (-σ.2) -
        lineIndex (evenTerms FreeGroup.of) (oddTerms FreeGroup.of) j v
          (normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
            (wordHom U.u U.hu) (twistProd T t₀)) χ) (A (0, t₀)) 1 (-1) -
        4 * turn (χ (evenTerms FreeGroup.of j)) * (x + y) - σ.1 * (2 * |y| * (1 - 2 * |x|)) +
        σ.2 * (2 * |x| * (1 - 2 * |y|)) := by
  obtain ⟨hvχ, hvb, hva, hvb'⟩ := hv
  obtain ⟨hℓa, hℓb, hℓb'⟩ := handleLine_standard (u := U.u) (j := j) hs
  obtain ⟨ψ₀, hψ₀⟩ := hχ.1
  obtain ⟨y₀, rfl⟩ := exists_character_eq (FreeGroupBasis.ofFreeGroup (Fin g)) ψ₀
  obtain ⟨e, rfl⟩ := exists_character_eq (FreeGroupBasis.ofFreeGroup (Fin g)) ψ
  have hp := PresentedGroup.mk_surjective {boundaryWord g}
  have hu : Surjective (wordHom U.u U.hu) := fun y =>
    let ⟨x, hx⟩ := U.su y
    ⟨PresentedGroup.mk _ x, hx⟩
  have hw (s : Fin g → ℤ × ℤ) (hs : ∀ i, IsCoprime (s i).1 (s i).2) :
      Surjective (wordHom (U.withSlopes s hs).v (U.withSlopes s hs).hv) := fun y =>
    let ⟨x, hx⟩ := (U.withSlopes s hs).sv y
    ⟨PresentedGroup.mk _ x, hx⟩
  have hR : PresentedGroup.mk {boundaryWord g} (commutatorProd (evenTerms FreeGroup.of)
      (oddTerms FreeGroup.of) g) = 1 := by
    rw [map_commutatorProd]
    exact (isStandardGenerators_surfaceGroup g).commutatorProd_eq_one
  have hx' : (v + θ • handleLine U.u s j) (.ofMul (evenTerms FreeGroup.of j)) = x := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hva, hℓa, hx, smul_eq_mul]
  have hy' : (v + θ • handleLine U.u s j) (.ofMul (oddTerms FreeGroup.of j)) = y := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hvb', hℓb, hy, smul_eq_mul]
  have key := IsCorrectionTerm.eq_add_lineIndex (a := evenTerms FreeGroup.of)
    (b := oddTerms FreeGroup.of) (c := FreeGroupBasis.ofFreeGroup (Fin (2 * g))) rfl rfl hp hR hu
    (FreeGroupBasis.ofFreeGroup (Fin g)) hdet (T := T) (x₂ := FreeGroupBasis.ofFreeGroup (Fin g))
    (s := s) (k := j) (fun i _ => hs i) (hw _ hc) (hw _ hσ') ?_ ?_ hσ ?_ ?_ (y₀ := y₀)
    (y₁ := integralClass (MonoidHom.id _) ((slopeMatrix (classMatrix (evenTerms U.u))
      (classMatrix (oddTerms U.u)) s).adjugate j)) (v := v) (ℓ := handleLine U.u s j) ?_ rfl hvb
    hℓb' (by rw [hva, hvb']) ?_ ?_ (θ := θ) (by rwa [hx', hy']) hA (t₀ := t₀) (t₁ := t₁) (ε := ε)
    hε (e := e) hψ (r₀ := r₀) (r₁ := r₁) ?_ ?_
  · rw [hx', hy', hva, hvχ] at key
    exact key
  · exact fun i => (U.wordHom_withSlopes hc i).1
  · exact fun i => (U.wordHom_withSlopes hc i).2
  · exact fun i => (U.wordHom_withSlopes hσ' i).1
  · exact fun i => (U.wordHom_withSlopes hσ' i).2
  · exact hψ₀.trans hvχ.symm
  · rw [hva]
    exact abs_le.2 ⟨(neg_half_lt_turn _).le, turn_le_half _⟩
  · rw [hℓa, hℓb, mul_comm]
    exact_mod_cast hD
  · rwa [hvχ]
  · rwa [character_add, hvχ]

/-- The sweep formula at the points where a common character of slope `(1, 1)` arrives.  There the
character, multiplied by `ε`, has the slope `σ`, so that it has the correction term `I`. -/
theorem WordPair.correctionTerm_mul_eq (U : WordPair g) (hs : ∀ i, s i = (1, 0))
    (hdet : ∀ f : Additive (FreeGroup (Fin g)) →+ ℝ,
      (∀ i, f (.ofMul (FreeGroup.lift U.u (oddTerms FreeGroup.of i))) = 0) → f = 0)
    (hD : 0 < slopeDet U.u (update s j (1, 0)) * slopeDet U.u (update s j (0, 1)))
    (hc : ∀ i, IsCoprime (update s j (1, 1) i).1 (update s j (1, 1) i).2) {σ : ℤ × ℤ}
    (hσ : σ = (1, 0) ∨ σ = (0, 1))
    (hσ' : ∀ i, IsCoprime (update s j σ i).1 (update s j σ i).2)
    {m : ℕ} {T : Fin m → HandleCurve (SurfaceGroup g) g} {t₀ t₁ : Fin m → ℝ}
    {ψ : FreeGroup (Fin g) →* Circle} {ε : FreeGroup (Fin (2 * g)) →* Circle}
    (hψ : ψ.comp (FreeGroup.lift U.u) = ε) (hε : ε ^ 2 = 1) (hεm : ε ∈ handleCharacters U.u s j)
    {I₀ I : (FreeGroup (Fin (2 * g)) →* Circle) → ℝ}
    (hI₀ : ∀ χ ∈ slopeCharacters U.u (update s j (1, 1)),
      IsCorrectionTerm (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
        (fun q => movedRestrictions (PresentedGroup.mk {boundaryWord g}) (wordHom U.u U.hu)
          (twistProd T (q • t₀)))
        (movedRestrictions (PresentedGroup.mk {boundaryWord g})
          (wordHom (U.withSlopes _ hc).v (U.withSlopes _ hc).hv) id) χ (I₀ χ))
    (hI : ∀ χ ∈ slopeCharacters U.u (update s j σ),
      IsCorrectionTerm (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
        (fun q => centralMul hε '' movedRestrictions (PresentedGroup.mk {boundaryWord g})
          (wordHom U.u U.hu) (twistProd T (q • t₁)))
        (movedRestrictions (PresentedGroup.mk {boundaryWord g})
          (wordHom (U.withSlopes _ hσ').v (U.withSlopes _ hσ').hv) id) χ (I χ))
    {χ : FreeGroup (Fin (2 * g)) →* Circle} (hχ : χ ∈ slopeCharacters U.u (update s j (1, 1)))
    {v : Additive (FreeGroup (Fin (2 * g))) →+ ℝ} (hv : character v = χ ∧
      (∀ i ≠ j, v (.ofMul (oddTerms FreeGroup.of i)) = 0) ∧
      v (.ofMul (evenTerms FreeGroup.of j)) = turn (χ (evenTerms FreeGroup.of j)) ∧
      v (.ofMul (oddTerms FreeGroup.of j)) = -turn (χ (evenTerms FreeGroup.of j)))
    {A : ℝ × (Fin m → ℝ) → ℝ} (hA : IsArgument (evenTerms FreeGroup.of) (oddTerms FreeGroup.of)
        (fun q : ℝ × (Fin m → ℝ) => v + q.1 • handleLine U.u s j)
        (fun q => normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
          (wordHom U.u U.hu) (twistProd T q.2)) (character (v + q.1 • handleLine U.u s j))) A)
    {x y θ d : ℝ}
    (hx : x = turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (0, 1)))
    (hy : y = -turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (1, 0)))
    (hx' : |x| ≤ 1 / 2) (hy' : |y| ≤ 1 / 2) (hxy : x * y ≤ 0) (hd : |d| = 1)
    (hεd : (slopeValue j σ ε : ℂ) = d)
    (hd' : (Circle.exp (2 * π * (σ.1 * y + σ.2 * x)) : ℂ) = d) :
    I (ε * (χ * character (θ • handleLine U.u s j))) =
      I₀ χ + lineIndex (evenTerms FreeGroup.of) (oddTerms FreeGroup.of) j
          (v + θ • handleLine U.u s j)
          (normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
            (wordHom U.u U.hu) (twistProd T t₁)) (character (v + θ • handleLine U.u s j)))
          (A (θ, t₁)) σ.1 (-σ.2) -
        lineIndex (evenTerms FreeGroup.of) (oddTerms FreeGroup.of) j v
          (normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
            (wordHom U.u U.hu) (twistProd T t₀)) χ) (A (0, t₀)) 1 (-1) -
        4 * turn (χ (evenTerms FreeGroup.of j)) * (x + y) - σ.1 * (2 * |y| * (1 - 2 * |x|)) +
        σ.2 * (2 * |x| * (1 - 2 * |y|)) := by
  have hdd : (d : ℂ) * d = 1 := by
    rw [← Complex.ofReal_mul, ← sq, ← sq_abs, hd, one_pow, Complex.ofReal_one]
  obtain ⟨hℓa, hℓb, -⟩ := handleLine_standard (u := U.u) (j := j) hs
  have hx₁ : (v + θ • handleLine U.u s j) (.ofMul (evenTerms FreeGroup.of j)) = x := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hv.2.2.1, hℓa, hx, smul_eq_mul]
  have hy₁ : (v + θ • handleLine U.u s j) (.ofMul (oddTerms FreeGroup.of j)) = y := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hv.2.2.2, hℓb, hy, smul_eq_mul]
  have hmem : ε * (χ * character (θ • handleLine U.u s j)) ∈
      slopeCharacters U.u (update s j σ) := by
    refine mem_slopeCharacters_update.2 ⟨mul_mem hεm (mul_mem (mem_slopeCharacters_update.1 hχ).1
      (character_handleLine_mem θ)), Circle.ext ?_⟩
    have h1 : slopeValue j σ (χ * character (θ • handleLine U.u s j)) =
        Circle.exp (2 * π * (σ.1 * y + σ.2 * x)) := by
      rw [← hv.1, ← character_add, slopeValue_apply, ← hx₁, ← hy₁]
      rcases hσ with rfl | rfl <;> simp [character]
    rw [map_mul, h1, Circle.coe_mul, hεd, hd', hdd, Circle.coe_one]
  have hsin : Real.sin (2 * π * (σ.1 * y + σ.2 * x)) = 0 := by
    have h1 := congrArg Complex.im hd'
    rwa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at h1
  refine U.correctionTerm_eq_add_lineIndex hs hdet hD hc hσ hσ' hχ hv hx hy ⟨hx', hy', hxy, ?_, ?_,
    ?_, ?_⟩ hA hψ hε (hI₀ χ hχ) (hI _ hmem)
  all_goals rcases hσ with rfl | rfl <;> simp
  · simpa using hsin
  · simpa using hsin

/-- Along its line a common character of slope `(1, 1)` arrives at the corner at most once. -/
theorem eq_of_corner {P Q x y x' y' θ θ' t : ℝ} (hP : P ≠ 0) (hQ : Q ≠ 0) (he : |e| = 1)
    (hx : x = t + θ * Q) (hy : y = -t + θ * P) (hx' : x' = t + θ' * Q) (hy' : y' = -t + θ' * P)
    (h₁ : |x| ≤ 1 / 2) (h₂ : |y| ≤ 1 / 2) (h₁' : |x'| ≤ 1 / 2) (h₂' : |y'| ≤ 1 / 2)
    (h₃ : (Circle.exp (2 * π * x) : ℂ) = -e) (h₄ : (Circle.exp (2 * π * y) : ℂ) = e)
    (h₃' : (Circle.exp (2 * π * x') : ℂ) = -e) (h₄' : (Circle.exp (2 * π * y') : ℂ) = e) :
    θ' = θ := by
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
  · rw [Complex.ofReal_one, coe_exp_eq_one_iff h₂] at h₄
    rw [Complex.ofReal_one, coe_exp_eq_one_iff h₂'] at h₄'
    exact mul_right_cancel₀ hP (by linarith)
  · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, coe_exp_eq_one_iff h₁] at h₃
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, coe_exp_eq_one_iff h₁'] at h₃'
    exact mul_right_cancel₀ hQ (by linarith)

/-- **The indices near the corner, for the words of a splitting.**  If the line of a common
character of slope `(1, 1)` goes through the corner, then the index at each other point near the
corner is the mean of the indices for the slopes `(1, 0)` and `(0, 1)` at the corner. -/
theorem WordPair.eventually_lineIndex_corner (U : WordPair g) (hs : ∀ i, s i = (1, 0))
    (hdet : ∀ f : Additive (FreeGroup (Fin g)) →+ ℝ,
      (∀ i, f (.ofMul (FreeGroup.lift U.u (oddTerms FreeGroup.of i))) = 0) → f = 0)
    (hD : 0 < slopeDet U.u (update s j (1, 0)) * slopeDet U.u (update s j (0, 1))) (he : |e| = 1)
    {m : ℕ} {T : Fin m → HandleCurve (SurfaceGroup g) g} {t : Fin m → ℝ}
    (hquad : ∀ χ : SurfaceGroup g →* Circle, abelianRep χ ∈ range (fun σ : FreeGroup (Fin g) →*
        specialUnitaryGroup (Fin 2) ℂ => σ.comp (wordHom U.u U.hu)) → (∃ γ, (χ γ : ℂ) ^ 2 ≠ 1) →
      (χ (PresentedGroup.mk _ (evenTerms FreeGroup.of j)) : ℂ) = -e →
      (χ (PresentedGroup.mk _ (oddTerms FreeGroup.of j)) : ℂ) = e →
      (∀ k ≠ j, (χ (PresentedGroup.mk _ (oddTerms FreeGroup.of k)) : ℂ) = 1) →
      ∀ z ∈ normalVectors (twistProd T t '' range fun σ : FreeGroup (Fin g) →*
        specialUnitaryGroup (Fin 2) ℂ => σ.comp (wordHom U.u U.hu)) χ,
      (∀ k ≠ j, z (PresentedGroup.mk _ (oddTerms FreeGroup.of k)) = 0) →
      0 ≤ (z (PresentedGroup.mk _ (evenTerms FreeGroup.of j)) *
        conj (z (PresentedGroup.mk _ (oddTerms FreeGroup.of j)))).re →
      ∃ c : ℂ, ∀ γ, z γ = c * ((χ γ : ℂ) ^ 2 - 1))
    {χ : FreeGroup (Fin (2 * g)) →* Circle} (hχ : χ ∈ slopeCharacters U.u (update s j (1, 1)))
    {v : Additive (FreeGroup (Fin (2 * g))) →+ ℝ} (hv : character v = χ ∧
      (∀ i ≠ j, v (.ofMul (oddTerms FreeGroup.of i)) = 0) ∧
      v (.ofMul (evenTerms FreeGroup.of j)) = turn (χ (evenTerms FreeGroup.of j)) ∧
      v (.ofMul (oddTerms FreeGroup.of j)) = -turn (χ (evenTerms FreeGroup.of j)))
    {A : ℝ × (Fin m → ℝ) → ℝ} (hA : IsArgument (evenTerms FreeGroup.of) (oddTerms FreeGroup.of)
        (fun q : ℝ × (Fin m → ℝ) => v + q.1 • handleLine U.u s j)
        (fun q => normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
          (wordHom U.u U.hu) (twistProd T q.2)) (character (v + q.1 • handleLine U.u s j))) A) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x y θ : ℝ,
      x = turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (0, 1)) →
      y = -turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (1, 0)) →
      |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → (Circle.exp (2 * π * x) : ℂ) = -e →
      (Circle.exp (2 * π * y) : ℂ) = e → ∀ θ', θ' ≠ θ → |θ' - θ| < r → ∀ X Y : ℝ,
      IsSidePoint (turn (χ (evenTerms FreeGroup.of j)) + θ' * slopeDet U.u (update s j (0, 1)))
        (-turn (χ (evenTerms FreeGroup.of j)) + θ' * slopeDet U.u (update s j (1, 0))) X Y →
      2 * lineIndex (evenTerms FreeGroup.of) (oddTerms FreeGroup.of) j
          (v + θ' • handleLine U.u s j)
          (normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
            (wordHom U.u U.hu) (twistProd T t)) (character (v + θ' • handleLine U.u s j)))
          (A (θ', t)) X Y =
        lineIndex (evenTerms FreeGroup.of) (oddTerms FreeGroup.of) j
          (v + θ • handleLine U.u s j)
          (normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
            (wordHom U.u U.hu) (twistProd T t)) (character (v + θ • handleLine U.u s j)))
          (A (θ, t)) 1 0 +
        lineIndex (evenTerms FreeGroup.of) (oddTerms FreeGroup.of) j
          (v + θ • handleLine U.u s j)
          (normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
            (wordHom U.u U.hu) (twistProd T t)) (character (v + θ • handleLine U.u s j)))
          (A (θ, t)) 0 (-1) := by
  have hD' : (0 : ℝ) < slopeDet U.u (update s j (1, 0)) * slopeDet U.u (update s j (0, 1)) := by
    exact_mod_cast hD
  obtain ⟨hℓa, hℓb, hℓb'⟩ := handleLine_standard (u := U.u) (j := j) hs
  have hx₁ (θ : ℝ) : (v + θ • handleLine U.u s j) (.ofMul (evenTerms FreeGroup.of j)) =
      turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (0, 1)) := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hv.2.2.1, hℓa, smul_eq_mul]
  have hy₁ (θ : ℝ) : (v + θ • handleLine U.u s j) (.ofMul (oddTerms FreeGroup.of j)) =
      -turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (1, 0)) := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hv.2.2.2, hℓb, smul_eq_mul]
  by_cases h : ∃ x y θ : ℝ,
      x = turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (0, 1)) ∧
      y = -turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (1, 0)) ∧
      |x| ≤ 1 / 2 ∧ |y| ≤ 1 / 2 ∧ (Circle.exp (2 * π * x) : ℂ) = -e ∧
      (Circle.exp (2 * π * y) : ℂ) = e
  · obtain ⟨x₀, y₀, θ₀, hx₀, hy₀, h₁, h₂, h₃, h₄⟩ := h
    obtain ⟨B, ha, hb⟩ := exists_basis_evenTerms_oddTerms (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
    obtain ⟨ψ₀, hψ₀⟩ := hχ.1
    obtain ⟨w₀, rfl⟩ := exists_character_eq (FreeGroupBasis.ofFreeGroup (Fin g)) ψ₀
    have key := eventually_two_mul_lineIndex_corner (a := evenTerms FreeGroup.of)
      (b := oddTerms FreeGroup.of) ha hb (PresentedGroup.mk_surjective _)
      (p := PresentedGroup.mk {boundaryWord g}) (by
        rw [map_commutatorProd]
        exact (isStandardGenerators_surfaceGroup g).commutatorProd_eq_one)
      (j := wordHom U.u U.hu) (fun y => let ⟨x, hx⟩ := U.su y; ⟨PresentedGroup.mk _ x, hx⟩)
      (FreeGroupBasis.ofFreeGroup (Fin g)) hdet he hquad (y₀ := w₀)
      (y₁ := integralClass (MonoidHom.id _) ((slopeMatrix (classMatrix (evenTerms U.u))
        (classMatrix (oddTerms U.u)) s).adjugate j)) (v := v) (ℓ := handleLine U.u s j)
      (hψ₀.trans hv.1.symm) rfl hv.2.1 hℓb' (by rwa [hℓa, hℓb, mul_comm]) (θ := θ₀)
      (by rwa [hx₁, ← hx₀]) (by rwa [hy₁, ← hy₀])
      ((congrArg (fun r : ℝ => (Circle.exp (2 * π * r) : ℂ)) ((hx₁ θ₀).trans hx₀.symm)).trans h₃)
      ((congrArg (fun r : ℝ => (Circle.exp (2 * π * r) : ℂ)) ((hy₁ θ₀).trans hy₀.symm)).trans h₄)
      (A := fun q => A (q, t))
      (hA.comp (f := fun q => (q, t)) (by fun_prop) (fun _ => rfl) fun _ => rfl)
    obtain ⟨r₀, hr₀, key⟩ := Metric.eventually_nhds_iff.1 key
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr x y θ hx hy h₁' h₂' h₃' h₄' θ' hθ hθ' X Y hXY
    obtain rfl : θ = θ₀ := eq_of_corner (left_ne_zero_of_mul hD'.ne') (right_ne_zero_of_mul hD'.ne')
      he hx₀ hy₀ hx hy h₁ h₂ h₁' h₂' h₃ h₄ h₃' h₄'
    exact key (hθ'.trans hr.2) hθ X Y (by rwa [hx₁, hy₁])
  · exact Eventually.of_forall fun r x y θ hx hy h₁ h₂ h₃ h₄ =>
      (h ⟨x, y, θ, hx, hy, h₁, h₂, h₃, h₄⟩).elim

end ComparisonTheorems.Walker
