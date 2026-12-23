/-
The two ends of the sweep are handlebodies moved by a central character.
-/
import Canon.Lemmas.Walker.Sweep.CentralTwist
import Canon.Lemmas.Walker.Sweep.Moebius
import Canon.Lemmas.Walker.Sweep.Side

/-!
# The ends of the sweep as handlebodies

At the end of the sweep the second handlebody is bent into the pairs `(A, e)` and `(-e, A⁻¹)` on one
handle, where `e` is `1` or `-1`.  Up to multiplication by characters with values `1` and `-1` these
are the restrictions of the representations of the handlebodies with the slopes `(1, 0)` and
`(0, 1)` on this handle.

## Main results

* `ComparisonTheorems.Walker.Sweep.exists_sideRep_fst_eq_centralMul`
* `ComparisonTheorems.Walker.Sweep.exists_sideRep_snd_eq_centralMul`
-/

open Function Matrix SU2Rep

namespace ComparisonTheorems.Walker.Sweep

variable {Γ G₂ : Type*} [Group Γ] [Group G₂] {g : ℕ} {a b : Fin g → Γ} {i : Fin g} {e : ℝ}
  {ε : Γ →* Circle} {j : Γ →* G₂}

/-- At the ends the slides have the values of a central character. -/
theorem slide_eq_abelianRep (he : |e| = 1) (hε : ε ^ 2 = 1) {γ : Γ} (h : (ε γ : ℂ) = e)
    (A : specialUnitaryGroup (Fin 2) ℂ) : slide e A = abelianRep ε γ := by
  refine Subtype.ext ?_
  rw [coe_abelianRep_of_sq hε, h]
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
  · simp
  · simp [coe_negOne]

/-- The values of a character with values `1` and `-1` are their own inverses. -/
theorem abelianRep_mul_self (hε : ε ^ 2 = 1) (γ : Γ) : abelianRep ε γ * abelianRep ε γ = 1 := by
  simpa [centralMul_apply] using DFunLike.congr_fun (centralMul_centralMul hε 1) γ

/-- The bent side is a handlebody moved by a central character if it is one on the handle `i`. -/
theorem sideRep_eq_centralMul (hab : IsStandardGenerators a b) {x : FreeGroupBasis (Fin g) G₂}
    {P Q : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ} {η : G₂ →* Circle}
    (hε : ε ^ 2 = 1) (hη : η ^ 2 = 1) (hηk : ∀ k ≠ i, η (x k) = ε (a k)) (hk : ∀ k ≠ i, ε (b k) = 1)
    (hja : ∀ k ≠ i, j (a k) = x k) (hjb : ∀ k ≠ i, j (b k) = 1)
    {τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ} (hPQ : Commute (P (τ (x i))) (Q (τ (x i))))
    (hP : P (τ (x i)) = abelianRep ε (a i) * centralMul hη τ (j (a i)))
    (hQ : Q (τ (x i)) = abelianRep ε (b i) * centralMul hη τ (j (b i))) :
    sideRep hab i P Q (τ ∘ x) = centralMul hε ((centralMul hη τ).comp j) := by
  refine hab.hom_ext_tuple ?_
  rw [sideRep_comp hab hPQ]
  funext ⟨k, l⟩
  rcases eq_or_ne k i with rfl | hki <;> fin_cases l
  · simp [sideTuple, centralMul_apply, hP]
  · simp [sideTuple, centralMul_apply, hQ]
  · have h2 : abelianRep η (x k) = abelianRep ε (a k) := congrArg Gauge.torusSU2 (hηk k hki)
    simp [sideTuple, centralMul_apply, hja k hki, hki, h2, ← mul_assoc, abelianRep_mul_self hε]
  · have h2 : abelianRep ε (b k) = 1 := (congrArg Gauge.torusSU2 (hk k hki)).trans (map_one _)
    simp [sideTuple, centralMul_apply, hjb k hki, hki, h2]

/-- **The first end of the sweep** is the handlebody of the slope `(1, 0)`, moved by a central
character. -/
theorem exists_sideRep_fst_eq_centralMul (hab : IsStandardGenerators a b) (he : |e| = 1)
    (x : FreeGroupBasis (Fin g) G₂) (hja : ∀ k, j (a k) = x k) (hjb : ∀ k, j (b k) = 1)
    (hε : ε ^ 2 = 1) (hi : (ε (b i) : ℂ) = e) (hk : ∀ k ≠ i, ε (b k) = 1) :
    ∃ (η : G₂ →* Circle) (hη : η ^ 2 = 1), ∀ τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ,
      sideRep hab i id (slide e) (τ ∘ x) = centralMul hε ((centralMul hη τ).comp j) := by
  have hη : x.lift (fun k => ε (a k)) ^ 2 = 1 := x.ext_hom _ _ fun k => by
    simpa using DFunLike.congr_fun hε (a k)
  refine ⟨_, hη, fun τ => sideRep_eq_centralMul hab hε hη (fun k _ => by simp) hk (fun k _ => hja k)
    (fun k _ => hjb k) (commute_slide (Commute.refl _) e) ?_ ?_⟩
  · have h1 : abelianRep (x.lift fun k => ε (a k)) (x i) = abelianRep ε (a i) :=
      congrArg Gauge.torusSU2 (by simp)
    rw [hja, centralMul_apply, h1, ← mul_assoc, abelianRep_mul_self hε, one_mul]
    rfl
  · rw [hjb, map_one, mul_one, slide_eq_abelianRep he hε hi]

/-- **The second end of the sweep** is the handlebody of the slope `(0, 1)` on the handle `i`, moved
by a central character. -/
theorem exists_sideRep_snd_eq_centralMul (hab : IsStandardGenerators a b) (he : |e| = 1)
    (x : FreeGroupBasis (Fin g) G₂) (hai : j (a i) = 1) (hbi : j (b i) = (x i)⁻¹)
    (hja : ∀ k ≠ i, j (a k) = x k) (hjb : ∀ k ≠ i, j (b k) = 1) (hε : ε ^ 2 = 1)
    (hi : (ε (a i) : ℂ) = -e) (hk : ∀ k ≠ i, ε (b k) = 1) :
    ∃ (η : G₂ →* Circle) (hη : η ^ 2 = 1), ∀ τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ,
      sideRep hab i (slide (-e)) (fun A => A⁻¹) (τ ∘ x) =
        centralMul hε ((centralMul hη τ).comp j) := by
  have hη : x.lift (update (fun k => ε (a k)) i (ε (b i))) ^ 2 = 1 := x.ext_hom _ _ fun k => by
    rcases eq_or_ne k i with rfl | hki
    · simpa using DFunLike.congr_fun hε (b k)
    · simpa [hki] using DFunLike.congr_fun hε (a k)
  refine ⟨_, hη, fun τ => sideRep_eq_centralMul hab hε hη (fun k hki => by simp [hki]) hk hja hjb
    (commute_slide (Commute.refl _).inv_left (-e)).symm ?_ ?_⟩
  · rw [hai, map_one, mul_one, slide_eq_abelianRep (by rwa [abs_neg]) hε
      (by rw [hi, Complex.ofReal_neg])]
  · have h1 : abelianRep (x.lift (update (fun k => ε (a k)) i (ε (b i)))) (x i) =
        abelianRep ε (b i) := congrArg Gauge.torusSU2 (by simp)
    rw [hbi, map_inv, centralMul_apply, h1, abelianRep_mul_comm hε (b i) (τ (x i)),
      _root_.mul_inv_rev, mul_inv_cancel_left]

end ComparisonTheorems.Walker.Sweep
