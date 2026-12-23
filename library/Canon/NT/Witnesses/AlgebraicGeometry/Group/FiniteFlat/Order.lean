import Canon.Models.GroupSchemeOrder
import Canon.AlgebraicGeometry.Group.FiniteFlat.Order

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace NT.Witnesses.AlgebraicGeometry.Group.FiniteFlat.Order

variable {S : Scheme.{u}}

/-- `μ_n` over any `S` has order `n`: `μ_n ⟶ S` is finite, flat, of finite presentation, and
`O_{μ_n}` is free of rank `n` over `O_S` (a basis is `1, T, …, T^{n-1}`).  The scheme `μ_n` over `S`
is the base change to `S` of the spectrum of the group algebra `Γ(S, O_S)[ℤ/n]`, which itself lies
over `Spec Γ(S, O_S)` only. -/
theorem hasOrder_mu (n : ℕ) [NeZero n] : GroupScheme.HasOrder (GroupScheme.mu S n).X n :=
  ⟨Canon.Models.GroupSchemeOrder.isFinite_mu S n, Canon.Models.GroupSchemeOrder.flat_mu S n,
    Canon.Models.GroupSchemeOrder.locallyOfFinitePresentation_mu S n,
    Canon.Models.GroupSchemeOrder.finrank_mu S n⟩

/-- The group scheme `μ_2 = Spec ℤ[T]/(T² - 1)` of square roots of unity over `Spec ℤ` has order
`2`: `#μ_n = n` at `n = 2` (Poonen, *Rational points on varieties*, Definition 5.1.9). -/
theorem hasOrder_mu_two_int : GroupScheme.HasOrder (GroupScheme.mu (Spec (.of ℤ)) 2).X 2 :=
  hasOrder_mu 2

/-- Over `Spec ℤ`, `#μ_2 = 2`. -/
theorem order_mu_two_int : GroupScheme.order (GroupScheme.mu (Spec (.of ℤ)) 2).X = 2 := by
  have : Nonempty (Spec (.of ℤ)) := inferInstance
  obtain ⟨s⟩ := this
  have hs : {r | GroupScheme.HasOrder (GroupScheme.mu (Spec (.of ℤ)) 2).X r} = {2} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hasOrder_mu_two_int, fun r h =>
      (h.finrank_eq s).symm.trans (hasOrder_mu_two_int.finrank_eq s)⟩
  rw [GroupScheme.order, hs, csInf_singleton]

end NT.Witnesses.AlgebraicGeometry.Group.FiniteFlat.Order
