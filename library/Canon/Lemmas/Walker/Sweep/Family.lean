/-
The bent sides are a smooth family of maps of representations.
-/
import Canon.Lemmas.Walker.Perturbation.Twist
import Canon.Lemmas.Walker.Sweep.Path

/-!
# The family of bent sides

The bent side at time `s` is the map that sends a representation `σ` of a free group with the basis
`x` to the representation of the surface group with the values `bendBy δ e s (σ (x i))` and
`(bendBy δ (-e) s (σ (x i)))⁻¹` on the handle `i`, and `σ (x k)`, `1` on all others.  This is a
smooth family of maps that commute with conjugation.  At time `0` it is the restriction of
representations along a map of groups.

## Main results

* `ComparisonTheorems.Walker.Sweep.exists_contDiff_sideRep`: the general case.
* `ComparisonTheorems.Walker.Sweep.exists_contDiff_bentSide`
* `ComparisonTheorems.Walker.Sweep.sideRep_eq_comp`: restrictions.
-/

open Matrix SU2Rep WittenVolume Function
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {Γ G : Type*} [Group Γ] [Group G] {g : ℕ} {a b : Fin g → Γ} {i : Fin g} {x : Fin g → G}

/-- If the values on the handle `i` are smooth functions of the time and the matrix entries, they
give a smooth family of representations. -/
theorem exists_contDiff_sideRep (hab : IsStandardGenerators a b)
    {P Q : ℝ → specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ}
    (hPQ : ∀ s A, Commute (P s A) (Q s A))
    (hP : ∃ F : ℝ × (Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ F ∧
      ∀ s (A : specialUnitaryGroup (Fin 2) ℂ),
        F (s, fun p q => A.1 p q) = fun p q => (P s A).1 p q)
    (hQ : ∃ F : ℝ × (Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ F ∧
      ∀ s (A : specialUnitaryGroup (Fin 2) ℂ),
        F (s, fun p q => A.1 p q) = fun p q => (Q s A).1 p q) (γ : Γ) :
    ∃ (k : ℕ) (δ : Fin k → G) (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ s (σ : G →* specialUnitaryGroup (Fin 2) ℂ),
        F (s, fun l p q => (σ (δ l)).1 p q) =
          fun p q => (sideRep hab i (P s) (Q s) (σ ∘ x) γ).1 p q := by
  obtain ⟨w, rfl⟩ := surjective_lift_standardTuple hab γ
  obtain ⟨W, hW, hWu⟩ := exists_contDiff_lift w
  obtain ⟨F, hF, hFs⟩ := hP
  obtain ⟨F', hF', hFs'⟩ := hQ
  let E : ℝ × (Fin g → Fin 2 → Fin 2 → ℂ) → Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ := fun z r =>
    if r.2 = 0 then if r.1 = i then F (z.1, z.2 i) else z.2 r.1
    else if r.1 = i then F' (z.1, z.2 i) else fun p q => (1 : Matrix (Fin 2) (Fin 2) ℂ) p q
  have hi : ContDiff ℝ ∞ fun z : ℝ × (Fin g → Fin 2 → Fin 2 → ℂ) => (z.1, z.2 i) :=
    contDiff_fst.prodMk ((contDiff_apply ℝ _ i).comp contDiff_snd)
  have hE : ContDiff ℝ ∞ E := by
    refine contDiff_pi.2 fun r => ?_
    simp only [E]
    split_ifs
    exacts [hF.comp hi, (contDiff_apply ℝ _ r.1).comp contDiff_snd, hF'.comp hi, contDiff_const]
  refine ⟨g, x, fun z => W (E z), hW.comp hE, fun s σ => ?_⟩
  have h1 : sideRep hab i (P s) (Q s) (σ ∘ x) (FreeGroup.lift (standardTuple a b) w) =
      FreeGroup.lift (sideTuple i (P s) (Q s) (σ ∘ x)) w := by
    rw [← sideRep_comp hab (hPQ s _)]
    exact DFunLike.congr_fun (FreeGroup.ext_hom ((sideRep hab i (P s) (Q s) (σ ∘ x)).comp
      (FreeGroup.lift (standardTuple a b))) (FreeGroup.lift _) fun r => by simp) w
  rw [h1, ← hWu]
  refine congrArg W (funext fun r => ?_)
  obtain ⟨k, l⟩ := r
  rcases eq_or_ne k i with rfl | hk
  · fin_cases l
    · simpa [E, sideTuple] using hFs s (σ (x k))
    · simpa [E, sideTuple] using hFs' s (σ (x k))
  · fin_cases l <;> simp [E, sideTuple, hk]

/-- **The bent sides are a smooth family** of maps of representations. -/
theorem exists_contDiff_bentSide (hab : IsStandardGenerators a b) {δ e : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (he : |e| = 1) (γ : Γ) :
    ∃ (k : ℕ) (η : Fin k → G) (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ s (σ : G →* specialUnitaryGroup (Fin 2) ℂ),
        F (s, fun l p q => (σ (η l)).1 p q) = fun p q =>
          (sideRep hab i (bendBy δ e s) (fun A => (bendBy δ (-e) s A)⁻¹) (σ ∘ x) γ).1 p q := by
  obtain ⟨F, hF, hFs⟩ := exists_contDiff_bendBy (e := -e) hδ hδ' (by rwa [abs_neg])
  obtain ⟨W, hW, hWu⟩ := exists_contDiff_lift ((FreeGroup.of (0 : Fin 1))⁻¹)
  refine exists_contDiff_sideRep hab (fun s => (isCommutingPair_bendBy hδ hδ' he s).commute)
    (exists_contDiff_bendBy hδ hδ' he)
    ⟨fun z => W fun _ => F z, hW.comp (contDiff_pi.2 fun _ => hF), fun s A => ?_⟩ γ
  refine (congrArg W (funext fun _ => hFs s A)).trans ((hWu fun _ => bendBy δ (-e) s A).trans ?_)
  simp

/-- The bent side commutes with conjugation. -/
theorem bentSide_conj (hab : IsStandardGenerators a b) {δ e : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : |e| = 1) (s : ℝ) (B : specialUnitaryGroup (Fin 2) ℂ)
    (σ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    sideRep hab i (bendBy δ e s) (fun A => (bendBy δ (-e) s A)⁻¹) (SU2Rep.conj B σ ∘ x) =
      SU2Rep.conj B (sideRep hab i (bendBy δ e s) (fun A => (bendBy δ (-e) s A)⁻¹) (σ ∘ x)) :=
  sideRep_conj hab (isCommutingPair_bendBy hδ hδ' he s) B (σ ∘ x)

/-- The restriction of `σ` along a map `j` of groups is of the form `sideRep`, if the values of `σ`
on `j (a i)` and `j (b i)` are functions of that on `x i`. -/
theorem sideRep_eq_comp (hab : IsStandardGenerators a b) {j : Γ →* G}
    {P Q : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ}
    {σ : G →* specialUnitaryGroup (Fin 2) ℂ} (ha : ∀ k ≠ i, j (a k) = x k)
    (hb : ∀ k ≠ i, j (b k) = 1) (hP : P (σ (x i)) = σ (j (a i))) (hQ : Q (σ (x i)) = σ (j (b i)))
    (h : Commute (P (σ (x i))) (Q (σ (x i)))) : sideRep hab i P Q (σ ∘ x) = σ.comp j := by
  refine hab.hom_ext_tuple ((sideRep_comp hab h).trans (funext fun ⟨k, l⟩ => ?_))
  rcases eq_or_ne k i with rfl | hk
  · fin_cases l <;> simp [sideTuple, standardTuple, hP, hQ]
  · fin_cases l <;> simp [sideTuple, standardTuple, hk, ha, hb]

/-- **The start of the path.**  At time `0` the bent side is the restriction along `j`, for
`j (a i) = x i` and `j (b i) = (x i)⁻¹`. -/
theorem bentSide_zero (hab : IsStandardGenerators a b) {j : Γ →* G} (ha : ∀ k, j (a k) = x k)
    (hb : ∀ k ≠ i, j (b k) = 1) (hi : j (b i) = (x i)⁻¹) (δ e : ℝ)
    (σ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    sideRep hab i (bendBy δ e 0) (fun A => (bendBy δ (-e) 0 A)⁻¹) (σ ∘ x) = σ.comp j :=
  sideRep_eq_comp hab (fun k _ => ha k) hb (by simp [ha]) (by simp [hi])
    (by simp)

end ComparisonTheorems.Walker.Sweep
