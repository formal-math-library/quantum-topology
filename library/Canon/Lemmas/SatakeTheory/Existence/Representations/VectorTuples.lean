import Canon.Lemmas.SatakeTheory.Existence.Representations.DegreeZeroFactor

/-!
# Tuples of representations

Maps of tuples of representations, as complexes in degree zero, are determined by their values on
vectors, and these values compose.

## Main definitions and results

* `SatakeTheory.vectorTuple V`: the tuple.
* `SatakeTheory.onVectors F`: the values on vectors.
* `SatakeTheory.vectorTuple_hom_ext`, `SatakeTheory.onVectors_comp`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul DerivedGeometry.ComoduleTuple InfinityCat
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H] {l m n : ℕ}
  {U : Fin l → FDComod.{u, u} k H} {V : Fin m → FDComod.{u, u} k H}
  {W : Fin n → FDComod.{u, u} k H}

/-- A tuple of representations, as complexes in degree zero. -/
abbrev vectorTuple (V : Fin m → FDComod.{u, u} k H) : ComoduleTuple k H :=
  tup fun a => degreeZero (V a)

/-- Vectors as elements of degree zero. -/
def zeroElems (v : ∀ a, (V a).carrier) (a : Fin m) : (degreeZero (V a)).toDGModule.Homog :=
  ⟨0, v a, (toZero (V a) (v a)).2⟩

/-- The values of a map of tuples on vectors. -/
def onVectors (F : vectorTuple V ⟶ vectorTuple W) (v : ∀ a, (V a).carrier) (j : Fin n) :
    (W j).carrier :=
  (F.1.maps j).toFun (zeroElems v)

/-- Multilinear maps agree if they do on vectors. -/
theorem toFun_eq_of_vectors {S : Finset (Fin m)} {N : ComoduleComplex k H}
    {φ ψ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
    {f : DerivedGeometry.MultilinearMap φ (fun a => (degreeZero (V a)).toDGModule) S N.toDGModule}
    {g : DerivedGeometry.MultilinearMap ψ (fun a => (degreeZero (V a)).toDGModule) S N.toDGModule}
    (h : ∀ v, f.toFun (zeroElems v) = g.toFun (zeroElems v))
    (x : ∀ a, (degreeZero (V a)).toDGModule.Homog) : f.toFun x = g.toFun x := by
  by_cases hx : ∀ a ∈ S, (x a).degree = 0
  · have e : ∀ a ∈ S, x a = zeroElems (fun a => (x a).val) a := fun a ha =>
      DGModule.Homog.ext (hx a ha) rfl
    exact (f.congr' e).trans ((h _).trans (g.congr' e).symm)
  · obtain ⟨a, ha, hne⟩ := not_forall₂.1 hx
    have key : ∀ {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
        (f : DerivedGeometry.MultilinearMap φ (fun a => (degreeZero (V a)).toDGModule) S
          N.toDGModule), f.toFun x = 0 := fun f =>
      (evalAt_apply (M := fun a => degreeZero (V a)) f x).symm.trans
        (_root_.MultilinearMap.map_coord_zero _ ⟨a, ha⟩ (Subtype.ext (val_eq_zero hne)))
    rw [key f, key g]

/-- **Maps of tuples of representations** agree if their values on vectors do. -/
theorem vectorTuple_hom_ext {F G : vectorTuple V ⟶ vectorTuple W}
    (hI : F.1.indexHom = G.1.indexHom) (h : ∀ v, onVectors F v = onVectors G v) : F = G := by
  obtain ⟨⟨φ, I, f⟩, hf⟩ := F
  obtain ⟨⟨ψ, J, g⟩, hg⟩ := G
  obtain rfl : I = J := hI
  exact hom_ext rfl fun j => toFun_eq_of_vectors fun v => congrFun (h v) j

/-- The values on vectors of a composite. -/
theorem comp_toFun_zeroElems {Y : ComoduleTuple k H} (F : vectorTuple U ⟶ vectorTuple V)
    (G : vectorTuple V ⟶ Y) (u : ∀ a, (U a).carrier) (j : Fin Y.index.card) :
    ((F ≫ G).1.maps j).toFun (zeroElems u) = (G.1.maps j).toFun (zeroElems (onVectors F u)) := by
  change ((crossing _ _ _).negOnePow : ℤ) • (G.1.maps j).toFun _ = (G.1.maps j).toFun _
  rw [show crossing _ _ _ = 0 by simp [crossing, zeroElems], Int.negOnePow_zero, Units.val_one,
    one_smul]
  refine congrArg (G.1.maps j).toFun (funext fun a => DGModule.Homog.ext ?_ rfl)
  change ∑ b ∈ fibre F.1.indexHom a, (zeroElems u b).degree = 0
  exact Finset.sum_eq_zero fun _ _ => rfl

/-- The values on vectors compose. -/
theorem onVectors_comp (F : vectorTuple U ⟶ vectorTuple V) (G : vectorTuple V ⟶ vectorTuple W)
    (u : ∀ a, (U a).carrier) : onVectors (F ≫ G) u = onVectors G (onVectors F u) :=
  funext fun j => comp_toFun_zeroElems F G u j

end SatakeTheory
