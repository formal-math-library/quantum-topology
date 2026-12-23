import Canon.MicrolocalSheaf.MicroSupport
import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# The constant sheaf on the diagonal

The initial condition of the sheaf quantisation of an isotopy of `Ṫ*M` is the constant sheaf on
the diagonal of `M × M`, compared with a kernel on `M × M × J` along the slice at time zero.
-/

universe w u

open CategoryTheory TopologicalSpace

noncomputable section

namespace MicrolocalSheaf

variable (k : Type u) [Ring k] (M : Type u) [TopologicalSpace M]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M)))]

/-- The constant sheaf `k_Δ` on the diagonal of `M × M`, as an object in degree zero of the derived
category: the direct image of the constant sheaf `k_M` along `x ↦ (x, x)`.

Original citation: Kashiwara, Schapira, Sheaves on Manifolds.
See more: standard notion (Guillermou, Sheaves and symplectic geometry of cotangent bundles, arXiv:1905.07341,
Section 1.1, the kernel of the identity). -/
def diagonalConstantSheaf :
    DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M))) :=
  (DerivedCategory.singleFunctor _ 0).obj
    ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) (TopCat.ofHom
        ⟨fun x => (x, x), by fun_prop⟩ : TopCat.of M ⟶ TopCat.of (M × M))).obj
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{u} k)).obj
        (ModuleCat.of k k)))

/-- The inclusion `M × M ⟶ M × M × J` of the slice at time zero.

See more: standard notion (Guillermou–Kashiwara–Schapira, Sheaf quantization of Hamiltonian isotopies and
applications to non-displaceability problems, §3). -/
def timeZeroSlice (J : Opens ℝ) (h : (0 : ℝ) ∈ J) :
    TopCat.of (M × M) ⟶ TopCat.of (M × M × J) :=
  TopCat.ofHom ⟨fun z => (z.1, z.2, ⟨0, h⟩), by fun_prop⟩

end MicrolocalSheaf
