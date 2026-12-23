/-
The square of the adjoint representation of `sl₂` at a root of unity.
-/
import Canon.Lemmas.Tilting.LowRank.CartanData
import Canon.Lemmas.Tilting.LowRank.FrobeniusPerron
import Canon.Lemmas.Tilting.Vector.Eigenvalue
import Canon.Lemmas.Tilting.Vector.RankOne
import Canon.Lemmas.Tilting.Vector.RankOneForm

/-!
# The square of the adjoint representation of `sl₂`

* `Tilting.quantumGroupCategory.exists_adjoint_square`: at a root of unity `q` of order at least
  `6`, the square of the adjoint representation `V` of the quantum group of `sl₂` has a simple
  summand besides the unit object and `V`, on which the braiding is `q`.
-/

namespace Tilting

open QuantumGroup CartanDatum CategoryTheory MonoidalCategory

/-- At a root of unity `q` of order at least `6`, the square of the adjoint representation `V` of
the quantum group of `sl₂` has a simple summand besides the unit object and `V`, on which the
braiding is `q`. -/
theorem quantumGroupCategory.exists_adjoint_square {q : ℂ} (hq : 6 ≤ orderOf q) {ω : Fin 1 → ℤ}
    (hω : ω 0 = 2) :
    ∃ (s : ℂˣ) (_ : BraidedCategory (quantumGroupCategory (typeA 1) (s ^ (typeA 1).index)))
      (θ : 𝟭 (quantumGroupCategory (typeA 1) (s ^ (typeA 1).index)) ≅ 𝟭 _)
      (V Y : quantumGroupCategory (typeA 1) (s ^ (typeA 1).index)) (f : Y ⟶ V ⊗ V),
      (s : ℂ) ^ 4 = q ∧ quantumGroupCategory.IsRMatrixRibbon (typeA 1) s θ ∧
      orderOf ((s ^ (typeA 1).index) ^ 2) = orderOf q ∧
      quantumGroupCategory.HasHighestWeight (typeA 1) _ ω V ∧ Simple Y ∧
      IsEmpty (Y ≅ 𝟙_ _) ∧ IsEmpty (Y ≅ V) ∧ f ≠ 0 ∧ f ≫ (β_ V V).hom = q • f := by
  obtain rfl : ω = fun _ => 2 := funext fun i => by rw [Subsingleton.elim i 0, hω]
  have hC : (typeA 1).IsSimple := isSimple_typeA le_rfl
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq q (n := 4) (by decide)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide)] at hz
    rw [← hz, orderOf_eq_zero_iff'.2 fun m hm => by rw [zero_pow hm.ne']; exact zero_ne_one] at hq
    exact absurd hq (by decide)
  let s : ℂˣ := Units.mk0 z hz0
  have hs : (((s ^ (typeA 1).index) ^ 2 : ℂˣ) : ℂ) = q := by
    rw [index_of_rank_one]
    push_cast
    rw [zpow_ofNat, ← pow_mul]
    exact hz
  have ho : orderOf ((s ^ (typeA 1).index) ^ 2) = orderOf q := by rw [← orderOf_units, hs]
  have hx (m : ℕ) (hm : m ≤ 4) :
      (fun _ => (m : ℤ)) ∈ (typeA 1).alcove (orderOf ((s ^ (typeA 1).index) ^ 2)) := by
    rw [ho]
    exact (mem_alcove_iff_of_rank_one hC).2 ⟨Int.natCast_nonneg m, by omega⟩
  obtain ⟨b, -, θ, hR, -⟩ := quantumGroupCategory.exists_isRMatrixRibbon_isRibbon (typeA 1) hC.1 s
  obtain ⟨hF, T, hT, hinj, -, ⟨u⟩⟩ :=
    quantumGroupCategory.exists_simple_family hC _ (hx 2 (by decide))
  let L (m : ℕ) := (quantumGroupCategory.functor (typeA 1) _).obj (T fun _ => m)
  have hL (m : ℕ) (hm : m ≤ 4) : quantumGroupCategory.HasHighestWeight (typeA 1) _
      (fun _ => (m : ℤ)) (L m) := ⟨_, (hT _ (hx m hm)).1, ⟨Iso.refl _⟩⟩
  have hne (m : ℕ) (hm : m < 4) : IsEmpty (L 4 ≅ L m) := ⟨fun e => by
    have := congrFun (hinj _ (hx 4 le_rfl) _ (hx m hm.le) ⟨e⟩) 0
    exact hm.ne' (Int.ofNat_inj.1 this)⟩
  have h4 : (fun _ => ((4 : ℕ) : ℤ)) =
    (fun _ => ((2 : ℕ) : ℤ)) + fun _ : Fin 1 => ((2 : ℕ) : ℤ) := rfl
  have h1 := quantumGroupCategory.finrank_hom_tensor_self_of_hasHighestWeight hC s
    (h4 ▸ hx 4 le_rfl) (hL 2 (by decide)) (h4 ▸ hL 4 le_rfl)
  have := Module.nontrivial_of_finrank_pos (R := ℂ) (h1.trans_gt one_pos)
  obtain ⟨f, hf⟩ := exists_ne (0 : L 4 ⟶ L 2 ⊗ L 2)
  refine ⟨s, b, θ, L 2, L 4, f, hz, hR, ho, hL 2 (by decide), (hT _ (hx 4 le_rfl)).2,
    ⟨fun e => (hne 0 (by decide)).false (e ≪≫ u)⟩, hne 2 (by decide), hf, ?_⟩
  have h2 := quantumGroupCategory.comp_braiding_of_hasHighestWeight hC s (h4 ▸ hx 4 le_rfl)
    (hL 2 (by decide)) (h4 ▸ hL 4 le_rfl) hR f
  rw [h2, hC.scaledWeightForm_of_rank_one, ← hz]
  rfl

end Tilting
