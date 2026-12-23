/-
The height filtrations given by the first rows of coset matrices.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.RowFiltration
import Canon.Lemmas.TwistedAlexander.Detection.FiniteInverse

/-!
# First rows as height filtrations

For a character `ψ` of a normal subgroup `N` of finite index with right coset representatives, the
filtration of a division closure by the first row of coset matrices is a height filtration of the
rational group ring, for the height `g ↦ ψ (g * t⁻¹)` with `t` the representative of `g`.  It is
shifted by translations from `N`, and every translate of an approximable element is a limit of the
group ring for it.

## Main results

* `TwistedAlexanderB.Detection.exists_heightFiltration`: the filtration and its height.
* `TwistedAlexanderB.Detection.exists_sub_mem_rowHeight`: translates of approximable elements are
  limits.
-/

noncomputable section

open MonoidAlgebra VirtualFibring

namespace TwistedAlexanderB.Detection

variable {Γ D : Type*} [Group Γ] [DivisionRing D] [CharZero D] (ι : Γ →* D)

/-- The rational group ring inside the division ring. -/
def ratHom : MonoidAlgebra ℚ Γ →+* D :=
  MonoidAlgebra.liftNCRingHom (Rat.castHom D) ι fun q g => Rat.cast_commute q (ι g)

theorem ratHom_single (g : Γ) (q : ℚ) : ratHom ι (single g q) = (q : D) * ι g :=
  MonoidAlgebra.liftNC_single _ _ g q

theorem ratHom_of (g : Γ) : ratHom ι (of ℚ Γ g) = ι g := by
  rw [of_apply, ratHom_single, Rat.cast_one, one_mul]

/-- The values of the rational group ring lie in the division closure of the whole group. -/
theorem ratHom_mem (a : MonoidAlgebra ℚ Γ) : ratHom ι a ∈ divClosure ι (⊤ : Subgroup Γ) :=
  cosetSpan_le_divClosure bot_le
    (map_mem_cosetSpan_bot (ratHom ι) (ratHom_of ι) fun g _ => Subgroup.mem_top g)

/-- The rational group ring inside the division closure of the whole group. -/
def closureHom : MonoidAlgebra ℚ Γ →+* divClosure ι (⊤ : Subgroup Γ) :=
  (ratHom ι).codRestrict _ (ratHom_mem ι)

variable {ι} (hι : CosetIndependent ι) {N : Subgroup Γ} (R : Transversal N (⊤ : Subgroup Γ))

variable (ι) in
/-- The filtration by first rows, on the division closure of the whole group. -/
def rowHeight (ψ : RealChars N) (r : ℝ) : AddSubgroup (divClosure ι (⊤ : Subgroup Γ)) :=
  (R.rowFiltration hι ψ r).comap (divClosure ι (⊤ : Subgroup Γ)).subtype.toAddMonoidHom

include hι in
/-- **The height filtration of a character of a normal subgroup of finite index.** -/
theorem exists_heightFiltration :
    ∃ rep : Γ → Γ, (∀ g, g * (rep g)⁻¹ ∈ N) ∧ (∀ k ∈ N, ∀ g, rep (k * g) = rep g) ∧
      ∀ ψ : RealChars N, IsHeightFiltration (closureHom ι) (fun g => charEval ψ (g * (rep g)⁻¹))
        (rowHeight ι hι R ψ) := by
  choose rep hrep hrepN using fun g : Γ => R.exists_rep g (Subgroup.mem_top g)
  have hiff : ∀ (ψ : RealChars N) r (a : MonoidAlgebra ℚ Γ),
      closureHom ι a ∈ rowHeight ι hι R ψ r ↔
        ∀ g ∈ a.coeff.support, ∀ u ∈ R.reps, g * u⁻¹ ∈ N → r ≤ charEval ψ (g * u⁻¹) :=
    fun ψ r a => R.map_mem_rowFiltration_iff hι (ratHom ι) (ratHom_of ι)
      fun g _ => Subgroup.mem_top g
  refine ⟨rep, hrepN, fun k hk g => R.eq_of_mem _ (hrep _) _ (hrep g) ?_, fun ψ =>
    ⟨fun r r' h _ hx => R.rowFiltration_mono hι h hx, fun a => ?_, ⟨0, fun a r ha g hg => ?_⟩,
      fun a r ha => ?_, fun d hd => Subtype.ext (R.eq_zero_of_forall_mem_rowFiltration hι hd)⟩⟩
  · have h := N.mul_mem (N.mul_mem (N.inv_mem (hrepN (k * g))) hk) (hrepN g)
    simpa [mul_assoc] using h
  · obtain ⟨l, hl⟩ := R.exists_coe_le_cosetVal (ι := ι) (ψ := ψ) (closureHom ι a : D)
    refine ⟨-l, fun r d hd => ?_⟩
    rw [sub_neg_eq_add]
    exact R.mul_mem_rowFiltration hι hd (closureHom ι a).2 hl
  · simpa using (hiff ψ r a).1 ha g hg _ (hrep g) (hrepN g)
  · refine (hiff ψ r a).2 fun g hg => ?_
    obtain ⟨b, hb, hgb⟩ := ha g hg
    exact (hiff ψ r b).1 hb g hgb

include hι in
/-- Translations from `N` shift the filtration. -/
theorem exists_single_mul_mem_rowHeight (ψ : RealChars N) {k : Γ} (hk : k ∈ N) :
    ∃ C, ∀ r, ∀ d ∈ rowHeight ι hι R ψ r,
      closureHom ι (single k 1) * d ∈ rowHeight ι hι R ψ (r - C) := by
  refine ⟨-charEval ψ k, fun r d hd => ?_⟩
  show ratHom ι (single k 1) * (d : D) ∈ R.rowFiltration hι ψ (r - -charEval ψ k)
  rw [sub_neg_eq_add, ratHom_single, Rat.cast_one, one_mul]
  exact R.map_mul_mem_rowFiltration hι hd hk

include hι in
/-- Every translate of an approximable element is a limit of the rational group ring. -/
theorem exists_sub_mem_rowHeight {ψ : RealChars N} {x : divClosure ι (⊤ : Subgroup Γ)}
    (hx : R.IsApproximable ι ψ (x : D)) (g : Γ) (r : ℝ) :
    ∃ a, closureHom ι (single g 1) * x - closureHom ι a ∈ rowHeight ι hι R ψ r := by
  obtain ⟨t, ht, hgt⟩ := R.exists_rep g (Subgroup.mem_top g)
  obtain ⟨a, -, ha⟩ := R.exists_sub_map_mem_rowFiltration hι (ratHom ι) (ratHom_of ι) hx ht
    (r - charEval ψ (g * t⁻¹))
  refine ⟨single (g * t⁻¹) 1 * a, ?_⟩
  show ratHom ι (single g 1) * (x : D) - ratHom ι (single (g * t⁻¹) 1 * a) ∈
    R.rowFiltration hι ψ r
  have h := R.map_mul_mem_rowFiltration hι ha hgt
  rw [sub_add_cancel, mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel_right] at h
  simpa only [map_mul, ratHom_single, Rat.cast_one, one_mul] using h

end TwistedAlexanderB.Detection
