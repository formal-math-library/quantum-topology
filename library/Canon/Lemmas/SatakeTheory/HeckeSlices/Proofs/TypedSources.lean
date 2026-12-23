import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootedPoint
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModificationClass
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TypedModifications

/-!
# The bundles before modifications of one class

A bundle over a field with a square root of a line maps to the bundles before the modifications of
the same class, with their roots, over larger algebraically closed fields.

## Main results

* `SatakeTheory.HeckeSlices.exists_hom_point_eq`: maps of points over an algebraically closed
  field lift to square roots of a line.
* `SatakeTheory.HeckeSlices.exists_hom_typedResult`: maps to the bundles before modifications.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.Transforms

namespace SatakeTheory.HeckeSlices

section Roots

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Roots over an algebraically closed field**: a map of points lifts to given square roots of a
line. -/
theorem exists_hom_point_eq {P Q : SquareRootPoint L} (hQ : IsField (X.p.obj Q.point))
    (hQ' : letI := hQ.toField; IsAlgClosed (X.p.obj Q.point)) (χ : P.point ⟶ Q.point) :
    ∃ m : P ⟶ Q, m.point = χ := by
  obtain ⟨N, hN, sq, hs, m, rfl⟩ := LanglandsSpectral.exists_squareRootPoint_push P χ
  let _ : Field (X.p.obj Q.point) := hQ.toField
  have : IsAlgClosed (X.p.obj Q.point) := hQ'
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free (X.p.obj Q.point) N)
  obtain ⟨e'⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free (X.p.obj Q.point) Q.root)
  have h1 : Submodule.span (X.p.obj Q.point) {e'.symm 1} = ⊤ :=
    Submodule.eq_top_iff'.2 fun z => Submodule.mem_span_singleton.2 ⟨e' z, by
      rw [← map_smul, smul_eq_mul, mul_one, e'.symm_apply_apply]⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (Presentation.span_square_self Q h1 ▸
    Submodule.mem_top (x := sq (e.symm 1) (e.symm 1)))
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_eq_mul_self c
  have h2 (x y : N) : sq x y = (e x * e y) • sq (e.symm 1) (e.symm 1) := by
    have h (x : N) : x = e x • e.symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
    conv_lhs => rw [h x, h y]
    rw [LinearMap.map_smul₂, map_smul, smul_smul]
  let f : N →ₗ[X.p.obj Q.point] Q.root :=
    { toFun := fun x => (e x * z) • e'.symm 1
      map_add' := fun x y => by rw [map_add, add_mul, add_smul]
      map_smul' := fun r x => by rw [map_smul, smul_eq_mul, mul_assoc, mul_smul]; rfl }
  have h3 (r : X.p.obj Q.point) (x : N) : f (r • x) = (X.p.map (𝟙 Q.point)).hom r • f x := by
    rw [X.p.map_id]
    exact f.map_smul r x
  have h4 (x y : N) : L.map (𝟙 Q.point) (sq x y) = Q.square (f x) (f y) := by
    rw [L.map_id, h2, ← hc, smul_smul]
    show _ = Q.square ((e x * z) • e'.symm 1) ((e y * z) • e'.symm 1)
    rw [LinearMap.map_smul₂, map_smul, smul_smul]
    congr 1
    ring
  obtain ⟨n, hn, -⟩ := LanglandsSpectral.exists_squareRootPoint_hom
    (P := ⟨Q.point, N, hN, sq, hs⟩) (Q := Q) (𝟙 Q.point) f.toAddMonoidHom h3 h4
  exact ⟨m ≫ n, (congrArg (m.point ≫ ·) hn).trans (Category.comp_id _)⟩

end Roots

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {σ : DiscFrame hV hs hx b.torsor} {ρ : MatrixRealisation k H} {N : ℕ}
  {Γ : Over (Spec (CommRingCat.of k))} {i : Γ ⟶ ρ.latticeAmbient N k} {U : Γ.left.Opens}
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Maps to the bundles before modifications** of the class of a given one. -/
theorem exists_hom_typedResult {y : (squareRootGerbe L).obj}
    {φ : (b.algebra : Type u) →ₐ[k] BunPoint.algebra y.point}
    {off : MapOver (graphsComplementι (paramTuple (oneTuple x) φ))
      (b.torsor.pullback (offToBase (oneTuple x) φ)) (BunPoint.torsor y.point)}
    {w : (typedRoots σ i U L).obj} (hw : IsField (Hecke.heckePt w.point.obj).algebra)
    (hw' : letI := hw.toField; IsAlgClosed (Hecke.heckePt w.point.obj).algebra)
    {j : BunPoint.algebra y.point ⟶ (Hecke.heckePt w.point.obj).algebra}
    (hj : j.hom.comp φ = (Hecke.modification w.point.obj).map)
    (h : (torsorGrassmannian (hopfGroup k H)).map j (modificationClass σ ⟨φ, _, off⟩) =
      modificationClass σ (Hecke.modification w.point.obj)) :
    ∃ e : y ⟶ (typedResult σ i U L).obj w, BunPoint.Hom.map e.point = j ∧
      (Hecke.modification w.point.obj).off.hom ≫ (BunPoint.Hom.torsor e.point).hom =
        (offMap (oneTuple x) b.torsor hj).hom ≫ off.hom := by
  obtain ⟨_, m, hm⟩ := isPush_of_map_modificationClass σ j hj h
  let χ : BunPoint.Hom y.point ⟨(Hecke.heckePt w.point.obj).algebra, _⟩ := ⟨j, m⟩
  obtain ⟨e, he⟩ := exists_hom_point_eq (P := y) (Q := (typedResult σ i U L).obj w) hw hw' χ
  refine ⟨e, ?_, ?_⟩
  · rw [he]
  · rw [he]
    exact hm

end SatakeTheory.HeckeSlices

end
