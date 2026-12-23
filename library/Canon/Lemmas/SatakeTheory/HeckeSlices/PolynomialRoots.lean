import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootedPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.LinesOnAtlas
import Canon.Lemmas.SatakeTheory.HeckeKernel.FirstRoots

/-!
# Square roots of lines over polynomial rings

The lines over a polynomial ring are free, and its units are constants.  So every point of a stack
over a polynomial ring has a square root of a line, and this is unique.

## Main results

* `LanglandsStatement.exists_squareRootPoint`
* `LanglandsStatement.exists_squareRootPoint_iso`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation SatakeTheory.HeckeKernel

namespace LanglandsStatement

variable {k : Type u} [Field k] {Y : ClassicalPrestack k} {L : StackLine Y} {n : ℕ}

/-- **Square roots of lines exist** over polynomial rings. -/
theorem exists_squareRootPoint {y : Y.obj} (i : Y.p.obj y ≅ .of k (MvPolynomial (Fin n) k)) :
    ∃ e : (squareRootGerbe L).obj, (squareRootGerbeProj L).obj e = y := by
  obtain ⟨l, hl⟩ := exists_span_singleton_of_iso i (L.module y)
  exact ⟨SquareRootPoint.ofGenerator y l hl, rfl⟩

/-- **Square roots of lines are unique** over polynomial rings. -/
theorem exists_squareRootPoint_iso [IsAlgClosed k] {e e' : (squareRootGerbe L).obj}
    (i : (squareRootGerbe L).p.obj e ≅ .of k (MvPolynomial (Fin n) k))
    (φ : (squareRootGerbeProj L).obj e ≅ (squareRootGerbeProj L).obj e') :
    ∃ ψ : e ≅ e', (squareRootGerbeProj L).map ψ.hom = φ.hom := by
  let P : SquareRootPoint L := e
  let Q : SquareRootPoint L := e'
  let f : P.point ⟶ Q.point := φ.hom
  have : IsIso f := inferInstanceAs (IsIso φ.hom)
  let j : Y.p.obj Q.point ≅ .of k (MvPolynomial (Fin n) k) := (Y.p.mapIso φ).symm ≪≫ i
  obtain ⟨δ, hδ⟩ := exists_span_singleton_of_iso (A := Y.p.obj P.point) i P.root
  obtain ⟨ε, hε⟩ := exists_span_singleton_of_iso j Q.root
  have hl := span_square_self P hδ
  have hl' := span_singleton_map_eq_top L hl f
  -- the squares of the generators differ by a constant, and this has a square root
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1
    (span_square_self Q hε ▸ Submodule.mem_top (x := L.map f (P.square δ δ)))
  obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.1
    (hl' ▸ Submodule.mem_top (x := Q.square ε ε))
  have hu : IsUnit v := .of_mul_eq_one w (smul_left_injective_of_span_eq_top hl' (by
    rw [mul_smul, hw, hv, one_smul]))
  obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_isUnit j hu
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  rw [map_pow, sq] at hv hu
  obtain ⟨μ, hμ, -⟩ := SquareRootPoint.exists_hom_ofGenerator (he := hl) P (𝟙 _) δ hδ
    (L.map_id _ _).symm
  obtain ⟨ν, hν, -⟩ := SquareRootPoint.exists_hom_ofGenerator (he := hl) Q f (algebraMap k _ s • ε)
    (by rw [Submodule.span_singleton_smul_eq (isUnit_of_mul_isUnit_left hu), hε])
    (by rw [LinearMap.map_smul₂, map_smul, smul_smul, hv])
  have : IsIso μ.point := hμ ▸ IsIso.id _
  have : IsIso ν.point := hν ▸ ‹IsIso f›
  have := isIso_of_isIso_point μ
  have := isIso_of_isIso_point ν
  let ψ : P ≅ Q := (asIso μ).symm ≪≫ asIso ν
  exact ⟨ψ, (Category.id_comp _).symm.trans <| (congrArg (· ≫ _) hμ.symm).trans <|
    (congrArg SquareRootPoint.Hom.point (IsIso.hom_inv_id_assoc μ ν)).trans hν⟩

end LanglandsStatement

end
