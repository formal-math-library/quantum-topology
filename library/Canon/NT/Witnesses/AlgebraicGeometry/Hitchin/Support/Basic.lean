import Canon.AlgebraicGeometry.Hitchin.Support.Basic
import Canon.AlgebraicGeometry.Hitchin.Support.Basic.Sanity

open CategoryTheory AlgebraicGeometry

namespace NT.Witnesses.AlgebraicGeometry.Hitchin.Support.Basic

/-- The point case of Ngô's decomposition by support (§7.4.5) is inhabited. -/
theorem nonempty_pointDecomposition :
    Nonempty (HitchinSupportSanity.constD.SupportDecomposition HitchinSupportSanity.t₀
      HitchinSupportSanity.K₀) :=
  ⟨HitchinSupportSanity.pointDecomposition⟩

end NT.Witnesses.AlgebraicGeometry.Hitchin.Support.Basic
