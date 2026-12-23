/-
The change of the correction term along a line of characters, for twisted handlebodies.
-/
import Canon.Lemmas.Walker.Exchange.StratifiedFamily
import Canon.Lemmas.Walker.Sweep.CentralTwist
import Canon.Lemmas.Walker.Turning.SweepFormula

/-!
# The sweep formula along a line of characters

The representations of the first handlebody of a splitting are moved by twists.  The characters of
this handlebody that extend to the second one move along a line, from a handlebody with the slope
`(1, 1)` on one handle to one with the slope `(1, 0)` or `(0, 1)` there.

## Main result

* `ComparisonTheorems.Walker.IsCorrectionTerm.eq_add_lineIndex`
-/

open Complex Set Function
open Matrix (unitaryGroup specialUnitaryGroup)
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g : ℕ} {F Γ G G₂ : Type*} [Group F] [Group Γ] [Group G] [Group G₂] {a b : Fin g → F}

/-- **The sweep formula along a line of characters.**  The first handlebody `j` is moved by the
twists `T`, for the times `t₀` at the start and `t₁` at the end.  The second one has the slope
`(1, 1)` on the handle `k` at the start and the slope `σ` at the end.  The characters of the
logarithms `v` and `v + θ • ℓ` extend to both sides, and the first handlebody has an argument `A`
along this line.  At the end the character and the isotopy may be multiplied by a central character
`ε`. -/
theorem IsCorrectionTerm.eq_add_lineIndex {c : FreeGroupBasis (Fin (2 * g)) F}
    (ha : a = evenTerms c) (hb : b = oddTerms c) {p : F →* Γ} (hp : Surjective p)
    (hR : p (SU2Rep.commutatorProd a b g) = 1)
    -- the first side and its positions
    {j : Γ →* G} (hj : Surjective j) (x : FreeGroupBasis (Fin g) G)
    (hdet : ∀ y : Additive G →+ ℝ, (∀ i, y (.ofMul (j (p (b i)))) = 0) → y = 0) {m : ℕ}
    {T : Fin m → HandleCurve Γ g}
    -- the second sides
    {x₂ : FreeGroupBasis (Fin g) G₂} {s : Fin g → ℤ × ℤ} {k : Fin g} (hs : ∀ i ≠ k, s i = (1, 0))
    {j₀ j₁ : Γ →* G₂} (hj₀ : Surjective j₀) (hj₁ : Surjective j₁)
    (ha₀ : ∀ i, j₀ (p (a i)) = x₂ i ^ (update s k (1, 1) i).1)
    (hb₀ : ∀ i, j₀ (p (b i)) = x₂ i ^ (-(update s k (1, 1) i).2))
    {σ : ℤ × ℤ} (hσ : σ = (1, 0) ∨ σ = (0, 1))
    (ha₁ : ∀ i, j₁ (p (a i)) = x₂ i ^ (update s k σ i).1)
    (hb₁ : ∀ i, j₁ (p (b i)) = x₂ i ^ (-(update s k σ i).2))
    -- the line of characters
    {y₀ y₁ : Additive G →+ ℝ} {v ℓ : Additive F →+ ℝ}
    (hv : character (y₀.comp (j.comp p).toAdditive) = character v)
    (hℓ : y₁.comp (j.comp p).toAdditive = ℓ) (hvb : ∀ i ≠ k, v (.ofMul (b i)) = 0)
    (hℓb : ∀ i ≠ k, ℓ (.ofMul (b i)) = 0) (hvk : v (.ofMul (b k)) = -v (.ofMul (a k)))
    (hvk' : |v (.ofMul (a k))| ≤ 1 / 2) (hPQ : 0 < ℓ (.ofMul (a k)) * ℓ (.ofMul (b k))) {θ : ℝ}
    (h : IsSidePoint ((v + θ • ℓ) (.ofMul (a k))) ((v + θ • ℓ) (.ofMul (b k))) σ.1 (-σ.2))
    {A : ℝ × (Fin m → ℝ) → ℝ} (hA : IsArgument a b (fun q : ℝ × (Fin m → ℝ) => v + q.1 • ℓ)
      (fun q => normalVectors (movedRestrictions p j (twistProd T q.2)) (character (v + q.1 • ℓ)))
      A)
    -- the correction terms
    {t₀ t₁ : Fin m → ℝ} {ε : F →* Circle} (hε : ε ^ 2 = 1) {e : Additive G →+ ℝ}
    (he : character (e.comp (j.comp p).toAdditive) = ε) {r₀ r₁ : ℝ}
    (hr₀ : IsCorrectionTerm c (fun t => movedRestrictions p j (twistProd T (t • t₀)))
      (movedRestrictions p j₀ id) (character v) r₀)
    (hr₁ : IsCorrectionTerm c
      (fun t => centralMul hε '' movedRestrictions p j (twistProd T (t • t₁)))
      (movedRestrictions p j₁ id) (ε * character (v + θ • ℓ)) r₁) :
    r₁ = r₀ + lineIndex a b k (v + θ • ℓ)
          (normalVectors (movedRestrictions p j (twistProd T t₁)) (character (v + θ • ℓ)))
          (A (θ, t₁)) σ.1 (-σ.2) -
        lineIndex a b k v (normalVectors (movedRestrictions p j (twistProd T t₀)) (character v))
          (A (0, t₀)) 1 (-1) -
        4 * v (.ofMul (a k)) * ((v + θ • ℓ) (.ofMul (a k)) + (v + θ • ℓ) (.ofMul (b k))) -
        σ.1 * (2 * |(v + θ • ℓ) (.ofMul (b k))| * (1 - 2 * |(v + θ • ℓ) (.ofMul (a k))|)) +
        σ.2 * (2 * |(v + θ • ℓ) (.ofMul (a k))| * (1 - 2 * |(v + θ • ℓ) (.ofMul (b k))|)) := by
  obtain ⟨B, hBa, hBb⟩ := exists_basis_evenTerms_oddTerms c
  replace hBa : a = fun i => B (.inl i) := ha.trans hBa
  replace hBb : b = fun i => B (.inr i) := hb.trans hBb
  let Q (t : Fin m → ℝ) : Set (F →* specialUnitaryGroup (Fin 2) ℂ) :=
    movedRestrictions p j (twistProd T t)
  have hQ₀ : Q 0 = movedRestrictions p j id := by
    have h1 := (isStratifiedIsotopy_twistProd T 0).zero
    simp only [zero_mul] at h1
    exact congrArg (fun φ : Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ) =>
      movedRestrictions p j φ) h1
  -- an argument of the first side for all its characters
  let l := basisLogarithm x (j.comp p)
  have hl (x y) : intersectionForm a b (l x) (l y) = 0 := intersectionForm_basisLogarithm _
    (by rw [MonoidHom.comp_apply, hR, map_one]) _ _
  obtain ⟨V, hV⟩ := (isStratifiedFamily_twistProd T).exists_hasMatrix hBa hBb hp hR hj x
    (S := (Fin m → ℝ) × (Fin g → ℝ)) (τ := Prod.fst) continuous_fst
    (w := fun q => basisLogarithm x (.id G) q.2) (v := fun q => l q.2)
    (fun i => (continuous_basisLogarithm x _ _).comp continuous_snd) fun _ _ => rfl
  obtain ⟨A', hA'⟩ := exists_isArgument hV
  -- the line of characters
  let u (t : ℝ) : Fin g → ℝ := (fun i => y₀ (.ofMul (x i))) + t • fun i => y₁ (.ofMul (x i))
  let ν : Additive F →+ ℝ := y₀.comp (j.comp p).toAdditive - v
  have hν : character ν = 1 := character_sub_eq_one hv
  have hu (t : ℝ) : l (u t) = v + t • ℓ + ν := by
    rw [map_add, map_smul, basisLogarithm_eq_comp, basisLogarithm_eq_comp, hℓ]
    simp only [ν]
    abel
  have e₁ := (hA.add hν fun i => by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply]
    fun_prop).sub_eq_sub (hA'.comp (f := fun q : ℝ × (Fin m → ℝ) => (q.2, u q.1)) (by fun_prop)
      (fun q => hu q.1) fun q => by rw [hu, character_add, hν, mul_one]) (θ, t₁) (0, t₀)
  -- the two sides are transverse at the trivial character
  have hU : ∀ φ ∈ Icc (-(π / 2)) 0, ∀ z ∈ normalVectors (Q 0) 1,
      z ∈ angleSide a b 0 (update 1 k (Real.cos φ)) (update 0 k (Real.sin φ)) → z = 0 := by
    intro φ hφ z hz h1
    rw [hQ₀, normalVectors_movedRestrictions_one x hp hj] at hz
    obtain ⟨y, w, hz⟩ := hz
    have h2 (y : Fin g → ℝ) (hy : ∀ i, l y (.ofMul (b i)) = 0) : l y = 0 :=
      congrArg (fun f : Additive G →+ ℝ => f.comp (j.comp p).toAdditive)
        (hdet (basisLogarithm x (.id G) y) hy)
    have h3 : l (fun i => y₁ (.ofMul (x i))) = ℓ := by rw [basisLogarithm_eq_comp, hℓ]
    rcases mul_pos_iff.1 hPQ with h4 | h4
    · exact eq_zero_of_mem_angleSide hl h2 (x₀ := fun i => y₁ (.ofMul (x i)))
        (by rwa [h3]) (by rw [h3]; exact h4.1) (by rw [h3]; exact h4.2) hφ hz h1
    · exact eq_zero_of_mem_angleSide hl h2 (x₀ := -fun i => y₁ (.ofMul (x i)))
        (fun i hi => by rw [map_neg, h3, AddMonoidHom.neg_apply, hℓb i hi, neg_zero])
        (by rw [map_neg, h3]; exact neg_pos.2 h4.1) (by rw [map_neg, h3]; exact neg_pos.2 h4.2)
        hφ hz h1
  have h₀ : IsSidePoint (v (.ofMul (a k))) (v (.ofMul (b k))) 1 (-1) := by
    rw [hvk]
    exact ⟨hvk', by rwa [abs_neg], by nlinarith [sq_nonneg (v (.ofMul (a k)))], zero_le_one,
      by norm_num, .inl one_ne_zero, by rw [mul_neg, Real.sin_neg]; ring⟩
  have hε₀ : centralMul hε '' Q 0 = Q 0 := by
    subst he
    have h1 : character e ^ 2 = 1 :=
      MonoidHom.ext ((hj.comp hp).forall.2 fun γ => DFunLike.congr_fun hε γ)
    have h2 : (character e).comp j ^ 2 = 1 :=
      MonoidHom.ext fun γ => DFunLike.congr_fun h1 (j γ)
    rw [hQ₀]
    refine (movedRestrictions_centralMul p j h1 h2 hε id).symm.trans ?_
    simp only [id, centralMul_centralMul]
    rfl
  have hQ (t : Fin m → ℝ) : ∀ ρ ∈ Q t, ρ (SU2Rep.commutatorProd a b g) = 1 := by
    rintro _ ⟨ρ, rfl⟩
    rw [MonoidHom.comp_apply, hR, map_one]
  have hQ' (t : Fin m → ℝ) (A) : ∀ ρ ∈ Q t, SU2Rep.conj A ρ ∈ Q t := by
    rintro _ ⟨ρ, rfl⟩
    exact ⟨SU2Rep.conj A ρ, congrArg (·.comp p)
      ((isStratifiedFamily_twistProd T).map_conj t A (ρ.comp j))⟩
  have e₂ := IsCorrectionTerm.eq_add_lineIndex_sub ha hb hQ hQ' (o := 0) (l := l) (T := A')
    (u₀ := u 0) (u₁ := u θ) (v₀ := v) (v₁ := v + θ • ℓ) (X₀ := 1) (X₁ := σ.1) (Y₁ := -σ.2)
    (γ₀ := fun t => t • t₀) (γ₁ := fun t => t • t₁) (e := fun i => e (.ofMul (x i)))
    (fun i => continuous_basisLogarithm x _ _)
    (fun v hv => mem_range_basisLogarithm x (q := j.comp p) (hj.comp hp) (by rwa [hQ₀] at hv))
    hl hA' hp hs hj₀ hj₁ ha₀ hb₀ hσ ha₁ hb₁ hU hν (by rw [hu, zero_smul, add_zero]) (hu θ) hvb
    (fun i hi => by simp [hvb i hi, hℓb i hi]) hvk h₀ h ⟨1, by simp, by simp⟩ (by fun_prop)
    (by fun_prop) (zero_smul _ _) (zero_smul _ _) hε (by rw [basisLogarithm_eq_comp, he]) hε₀
    (by rw [hu, zero_smul, add_zero, character_add, hν, mul_one])
    (by rw [hu, character_add, hν, mul_one]) hr₀ hr₁
  simp only [Function.comp_apply, zero_smul, add_zero] at e₁
  simp only [lineIndex, one_smul] at e₂ ⊢
  rw [e₂]
  linear_combination -e₁

end ComparisonTheorems.Walker
