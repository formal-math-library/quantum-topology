import Canon.Soergel.Basic

/-!
# Forgetting variables of a complex of bimodules

`Soergel.BimoduleComplex.restrictVariables f M` is the complex `M` on which the `i`-th variable
acts as the `f i`-th one.
-/

namespace Soergel

variable {k : Type} [CommRing k] {m n : ℕ}

/-- A complex of graded bimodules over the polynomial ring in `n` variables, regarded as a
complex of graded bimodules over the polynomial ring in `m` variables along a map `f` of the
indices: the module, its grading and its differential are unchanged, and the `i`-th variable
acts on both sides as the variable `f i` did. -/
def BimoduleComplex.restrictVariables (f : Fin m → Fin n) (M : BimoduleComplex k n) :
    BimoduleComplex k m where
  carrier := M.carrier
  xl i := M.xl (f i)
  xr i := M.xr (f i)
  xl_comm i j := M.xl_comm (f i) (f j)
  xr_comm i j := M.xr_comm (f i) (f j)
  xl_xr_comm i j := M.xl_xr_comm (f i) (f j)
  piece := M.piece
  isInternal := M.isInternal
  xl_mem i := M.xl_mem (f i)
  xr_mem i := M.xr_mem (f i)
  d := M.d
  d_xl i := M.d_xl (f i)
  d_xr i := M.d_xr (f i)
  d_mem := M.d_mem
  d_comp_d := M.d_comp_d

end Soergel
