import Canon.Models.CoherentNerve.OpenBoxCube

universe u

namespace Canon.Models.CoherentNerve

open CategoryTheory Simplicial HomotopicalAlgebra SSet SimplicialCategory

/-- The source object `0` of the thickening of `[n]`. -/
abbrev thick0 (n : ℕ) : SimplicialThickening (ULift.{u} (Fin (n + 1))) :=
  SimplicialThickening.mk (ULift.up 0)

/-- The target object `n` of the thickening of `[n]`. -/
abbrev thickLast (n : ℕ) : SimplicialThickening (ULift.{u} (Fin (n + 1))) :=
  SimplicialThickening.mk (ULift.up (Fin.last n))

/-- An inner vertex `i` of `[n]` as a point of the open interval `(0, n)`. -/
def innerPoint {n : ℕ} (i : Fin (n + 1)) (h0 : 0 < i) (hn : i < Fin.last n) :
    Set.Ioo (ULift.up.{u} (0 : Fin (n + 1))) (ULift.up (Fin.last n)) :=
  ⟨ULift.up i, h0, hn⟩

/-- The open box `Map_{ℭ[Λⁿᵢ]}(0, n)` inside the mapping space `Map(0, n)` of Mathlib's
thickening of `[n]`, for an inner vertex `i`. -/
noncomputable def thickeningOpenBox {n : ℕ} (i : Fin (n + 1)) (h0 : 0 < i)
    (hn : i < Fin.last n) : (sHom (thick0.{u} n) (thickLast n)).Subcomplex :=
  (cubeOpenBox (innerPoint i h0 hn)).preimage
    (thickeningHomIso (thick0 n) (thickLast n) (Fin.zero_le _)).hom

/-- A chain of paths `p₀ ⊆ ⋯ ⊆ p_m` from `0` to `n` lies in the open box at `i` exactly when
`i ∈ p₀`, or some interior vertex `b ≠ i` is missing from `p_m` or lies in `p₀`. -/
lemma mem_thickeningOpenBox_iff {n : ℕ} (i : Fin (n + 1)) (h0 : 0 < i)
    (hn : i < Fin.last n) {m : ℕ} (x : (sHom (thick0.{u} n) (thickLast n)) _⦋m⦌) :
    x ∈ (thickeningOpenBox i h0 hn).obj _ ↔
      ULift.up i ∈ (x.obj 0).I ∨
        ∃ b : Set.Ioo (ULift.up.{u} (0 : Fin (n + 1))) (ULift.up (Fin.last n)),
          b ≠ innerPoint i h0 hn ∧ (b.1 ∉ (x.obj (Fin.last m)).I ∨ b.1 ∈ (x.obj 0).I) :=
  mem_cubeOpenBox_iff (innerPoint i h0 hn) _

/-- The inclusion of the open box into `Map(0, n)` of the thickening of `[n]` is anodyne (HTT
1.1.5.10): it is the preimage of the inclusion of an open box into a cube, which is anodyne. -/
theorem anodyneExtensions_thickeningOpenBox {n : ℕ} (i : Fin (n + 1)) (h0 : 0 < i)
    (hn : i < Fin.last n) : anodyneExtensions (thickeningOpenBox.{u} i h0 hn).ι :=
  anodyneExtensions_preimage_ι _ _ (anodyneExtensions_cubeOpenBox _)

/-- Every map from the open box into a Kan complex extends to the whole of `Map(0, n)` of the
thickening of `[n]`. -/
theorem exists_extension_thickeningOpenBox {n : ℕ} (i : Fin (n + 1)) (h0 : 0 < i)
    (hn : i < Fin.last n) {Z : SSet.{u}} [KanComplex Z]
    (f : (thickeningOpenBox.{u} i h0 hn : SSet.{u}) ⟶ Z) :
    ∃ g : sHom (thick0.{u} n) (thickLast n) ⟶ Z, (thickeningOpenBox i h0 hn).ι ≫ g = f :=
  exists_extension_of_anodyne (anodyneExtensions_thickeningOpenBox i h0 hn) f

end Canon.Models.CoherentNerve
