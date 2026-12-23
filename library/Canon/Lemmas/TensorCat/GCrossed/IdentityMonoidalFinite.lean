/-
Finitely many monoidal structures on the identity functor of a fusion category, up to monoidal
isomorphism.
-/
import Canon.Lemmas.Ocneanu.MonoidalGaugeFinite
import Canon.Lemmas.Ocneanu.MonoidalGaugeFunctor
import Canon.Lemmas.TensorCat.GCrossed.TwistedHalfBraiding

/-!
# Rigidity of the monoidal structures of the identity functor

On the identity functor of a fusion category over an algebraically closed field of
characteristic zero there are, up to monoidal isomorphism, only finitely many monoidal
structures (`TensorCat.exists_bound_isMonoidalIso_id`): Ocneanu rigidity in degree two.  The
monoidal structures are the invertible monoidal gauges, and a monoidal isomorphism between two
of them is a natural automorphism of the identity functor that rescales one into the other, so
this is `TensorCat.Ocneanu.exists_finset_monoidal_gauge` and the pigeonhole principle.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Ocneanu

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

include k in
/-- **Ocneanu rigidity in degree two.**  On the identity functor of a fusion category over an
algebraically closed field of characteristic zero there are, up to monoidal isomorphism, only
finitely many monoidal structures: among `M + 1` of them two are monoidally isomorphic. -/
theorem exists_bound_isMonoidalIso_id [CharZero k] :
    ∃ M : ℕ, ∀ m : Fin (M + 1) → (𝟭 C).Monoidal,
      ∃ i j, i ≠ j ∧ IsMonoidalIso (𝟭 C) (𝟭 C) (m i) (m j) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  obtain ⟨s, -, hs⟩ := exists_finset_monoidal_gauge k C
  refine ⟨s.card, fun m => ?_⟩
  have h : ∀ i, ∃ y ∈ s, ∃ r : (End (𝟭 C))ˣ,
      rescaleAct ((r : End (𝟭 C)), ((r⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)), y) =
        (Gauge.ofMonoidal (m i) : Gauge C) := fun i =>
    hs _ (Gauge.ofMonoidal (m i)).isUnit (Gauge.isMonoidal_ofMonoidal (m i))
  choose y hy r hr using h
  obtain ⟨i, j, hij, hyij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨y i, hy i⟩ : s)) (by simp)
  refine ⟨i, j, hij, Gauge.exists_iso_isMonoidal_of_rescaleAct (m i) (m j) (r j * (r i)⁻¹) ?_⟩
  have hy' : y i = y j := congrArg Subtype.val hyij
  have hi : y i = rescaleAct ((((r i)⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)),
      ((((r i)⁻¹)⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)), (Gauge.ofMonoidal (m i) : Gauge C)) := by
    rw [← hr i, ← rescaleAct_mul, inv_mul_cancel, inv_one, Units.val_one, rescaleAct_one]
  rw [rescaleAct_mul, ← hi, hy', hr j]

end TensorCat
