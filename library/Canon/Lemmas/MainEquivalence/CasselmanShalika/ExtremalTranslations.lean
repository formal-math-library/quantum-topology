import Canon.Lemmas.LanglandsSatake.Pinning.LowestClassChart
import Canon.Lemmas.LanglandsStatement.Satake.CellWindow
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitBounds

/-!
# Extremal translations and loops of the unipotent radical

Let `κ` be a dominant cocharacter and `u` a loop of the unipotent radical.  If `u⁻¹ t ^ κ` lies in
the closure of the orbit of `t ^ κ`, or `t ^ (-κ) u` in that of the orbit of `t ^ (-κ)`, then `u` is
an arc.

## Main results

* `HopfAlgebra.BorelTorus.mem_range_of_neg_mul_mem_closure`,
  `HopfAlgebra.BorelTorus.mem_range_of_inv_mul_mem_closure`: these statements.
-/

noncomputable section

universe u

open AlgebraicGeometry LanglandsSatake

namespace HopfAlgebra.BorelTorus

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} (hH : IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
  {κ m : X →+ ℤ} (hκ : P.IsDominant κ) {u : LoopGroup k H k}
  (hu : ∀ a ∈ P.radical, u.val.ofConv a = 0)

include hH hκ hu

/-- **Loops of the unipotent radical at the lowest translation** of an orbit. -/
theorem mem_range_of_neg_mul_mem_closure (h : P.grassmannianPoint (-κ) ∈ P.arcOrbit m)
    (hx : loopQuotientPoint k H (CommAlgCat.of k k) ((P.loopPoint κ)⁻¹ * u) ∈
      closure (P.arcOrbit m)) : u ∈ (ArcGroup.toLoopGroup k H k).range := by
  obtain ⟨m₀, ⟨hm₀, h₀⟩, -⟩ := P.existsUnique_mem_arcOrbit hH (P.grassmannianPoint m)
  rw [arcOrbit_eq_of_mem P h₀] at h hx
  have h₁ := (lowest_translation hH P hm₀ ((neg_neg κ).symm ▸ hκ) h).2 (-κ) (by simp [DominanceLE])
    _ ⟨_, P.conj_loopPoint_radical (-κ) hu, by rw [loopPoint_neg]; exact congrArg _ (by group)⟩ hx
  have h₂ := loopQuotientPoint_ground_eq_iff.1 h₁
  rw [loopPoint_neg, mul_inv_rev, inv_inv, mul_inv_cancel_right] at h₂
  exact inv_mem_iff.1 h₂

/-- **Loops of the unipotent radical at the highest translation** of an orbit. -/
theorem mem_range_of_inv_mul_mem_closure (h : P.grassmannianPoint κ ∈ P.arcOrbit m)
    (hx : loopQuotientPoint k H (CommAlgCat.of k k) (u⁻¹ * P.loopPoint κ) ∈
      closure (P.arcOrbit m)) : u ∈ (ArcGroup.toLoopGroup k H k).range := by
  rw [← arcOrbit_eq_of_mem P h, P.closure_arcOrbit_eq hH hκ] at hx
  obtain ⟨l, ⟨hl, hlκ⟩, hxl⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨N, hN⟩ := P.exists_radicalLoops
  have h₁ := dominanceLE_of_mem_closure hH hl (grassmannianPoint_mem_arcOrbit P _)
    ((P.semiInfiniteOrbit_inter_closure_arcOrbit hH κ hl).1.1
      ⟨_, ⟨_, (hN _).1 (inv_mem ((hN _).2 hu)), rfl⟩, subset_closure hxl⟩)
  obtain rfl : κ = l := sub_eq_zero.1 ((P.twoRho_nonneg_and_eq_zero hH hlκ).2 (by rwa [neg_sub]))
  refine mem_range_of_neg_mul_mem_closure hH hκ hu (m := -κ) (grassmannianPoint_mem_arcOrbit P _)
    (subset_closure ?_)
  have h₂ := (mem_arcOrbit_neg_iff P).2 hxl
  rwa [mul_inv_rev, inv_inv] at h₂

end HopfAlgebra.BorelTorus

end
