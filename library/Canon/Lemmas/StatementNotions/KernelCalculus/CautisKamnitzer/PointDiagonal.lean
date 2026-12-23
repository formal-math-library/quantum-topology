/-
The diagonal of the point `Y₀`.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.PointVariety

/-!
# The diagonal of the point

There is one chain of length zero, so the sheaf of the diagonal of `Y₀ × Y₀` is the structure
sheaf, no function being cut out, and it is the line of weight zero.
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

noncomputable section

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable (N : ℕ) (d : ℤ) (w : Fin 2 → ℤ)

/-- The sheaf of the diagonal of the point is the line of weight zero. -/
def diagonalSheafZeroLineIso : diagonalSheaf (Nat.zero_le N) d w ≅ pointLikeLine _ 0 :=
  (isoOfSiteValues (F := 𝟭 _)
      (G := ((chartDiagram (Nat.zero_le N) d w).prod (chartDiagram (Nat.zero_le N) d w)).twist 0)
      fun A => NatIso.ofComponents (fun M => valueIso _ M (A := A)
          (B := (⟨A.pos, A.wt - 0⟩ : Site _)) (sub_zero A.wt).symm)
        fun φ => valueIso_naturality _ φ _).app _ ≪≫
    (nonempty_twist_diagonalSheaf_iso_pointLikeLine N d w 0).some

end KernelCalculus.CautisKamnitzer

end
