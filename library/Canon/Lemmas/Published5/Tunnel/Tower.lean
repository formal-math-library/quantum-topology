import Canon.Lemmas.Published5.Tunnel.Existence
import Canon.Lemmas.Subfactor.JonesTowerStructure

/-!
# Extending a Jones tower downwards

Let `L` be a Jones tower of `Q ⊆ R` of von Neumann algebras on one Hilbert space, and let `R` be a
basic construction of `P ⊆ Q`. Then `P` followed by the levels of `L` is a Jones tower of `P ⊆ Q`
(`Published5.isJonesTower_cons`).
-/

namespace Published5

open VonNeumannAlgebra Subfactor

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A sequence with one more term in front. -/
def cons {α : Type*} (a : α) (s : ℕ → α) : ℕ → α
  | 0 => a
  | k + 1 => s k

variable {P Q R : VonNeumannAlgebra H} {e : H →L[ℂ] H} {L : ℕ → VonNeumannAlgebra H}
  {f : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

/-- **Extending a Jones tower downwards.** Let `L`, `f`, `tr` be a Jones tower of `Q ⊆ R` of von
Neumann algebras on one Hilbert space, and let `R` with the projection `e` be a basic construction
of `P ⊆ Q`. Then `P`, followed by the levels `L`, is a Jones tower of `P ⊆ Q`. -/
theorem isJonesTower_cons (h : IsJonesTower Q R (fun k => (L k).toStarSubalgebra) f tr)
    (h0 : L 0 = Q) (h1 : L 1 = R) (htr : R.IsTrace (fun x => tr x)) (hP : P.IsIIOneFactor)
    (hPQ : P ≤ Q) (hfin : jonesIndex P Q ≠ ⊤) (hb : IsBasicConstruction P Q R e) :
    IsJonesTower P Q (fun k => (cons P L k).toStarSubalgebra)
      (cons 0 (cons e fun k => f (k + 1))) tr := by
  subst h0 h1
  have ha := h.isAlgebraic
  have hfac := h.isIIOneFactor_fst
  refine isJonesTower_of_isAlgebraicJonesTower hP hfac hPQ hfin
    ⟨?_, ha.tr_one, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩ ⟨StarAlgEquiv.refl ℂ _, fun x => Iff.rfl, ?_⟩
  · rintro (_ | k)
    · exact hPQ
    · exact ha.mono k
  · rintro (_ | k) x hx y hy
    · exact ha.tr_mul_comm 0 x (hPQ hx) y (hPQ hy)
    · exact ha.tr_mul_comm k x hx y hy
  · rintro (_ | k) x hx hx0
    · exact ha.tr_star_mul_self_pos 0 x (hPQ hx) hx0
    · exact ha.tr_star_mul_self_pos k x hx hx0
  · rintro (_ | k)
    · exact hb.isStarProjection
    · exact ha.e_isStarProjection k
  · rintro (_ | k)
    · exact hb.mul_mul_eq _ (htr.of_le h.le)
    · exact ha.e_mul_mul_e k
  · rintro (_ | k)
    · exact hb.span_eq
    · exact ha.span_eq k
  · have hf1 : tr (f 1) = (((jonesIndex P (L 0)).toReal⁻¹ : ℝ) : ℂ) := by
      obtain ⟨s, hs, hs'⟩ := ha.exists_tau_pos
      rw [← hb.jonesIndex_eq, h.jonesIndex_eq, hs', Complex.ofReal_re,
        ENNReal.toReal_ofReal (inv_nonneg.2 hs.le), inv_inv]
    have hmarkov := hb.markov _ htr
    have he : tr e = (((jonesIndex P (L 0)).toReal⁻¹ : ℝ) : ℂ) := by
      have h2 := hmarkov 1 (one_mem _)
      rwa [one_mul, htr.map_one, mul_one] at h2
    rintro (_ | k) x hx
    · exact (hmarkov x hx).trans (by rw [← he]; rfl)
    · exact (ha.markov k x hx).trans (by rw [hf1, ← he]; rfl)
  · exact fun τ hτ x => hτ.eq_of_isFactor hfac.1 (htr.of_le h.le) x.2

end Published5
