import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.Components
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.NilpotentField
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.FieldCover

/-!
# Fields with stable lattices along a Schubert cell

Let a coherent D-module on the lattice ambient be equivariant for the jets.  If near `t^ν` some
`d` vector fields, triangular for brackets and independent there, act locally nilpotently on its
sections, then it has fields with stable lattices near every point of the cell of `ν`: the
translations by jets move `t^ν` to every closed point of the cell and fix the module, and every
other point of the cell specialises to a closed one.

## Main results

* `MatrixRealisation.exists_hasFieldLattices_of_mem_schubertPoints`: at the points of the orbit.
* `MatrixRealisation.exists_hasFieldLattices_of_mem_schubertCell`: at every point of the cell.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands Semipurity SatakePackage.Semipurity

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement

open SatakePackage

attribute [local instance] sectionsAlgebra zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {N d : ℕ}
  {ν : X →+ ℤ} {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

omit [IsAlgClosed k] [CharZero k] in
/-- An automorphism carries a point of an open into the preimage of the open by its inverse. -/
theorem hom_mem_preimage_inv {Y : Over (Spec (CommRingCat.of k))} (e : Y ≅ Y) {U : Y.left.Opens}
    {x : Y.left} (hx : x ∈ U) : e.hom.left x ∈ e.inv.left ⁻¹ᵁ U := by
  change e.inv.left (e.hom.left x) ∈ U
  rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, e.hom_inv_id]

/-- **Fields with stable lattices at the points of an orbit.** -/
theorem exists_hasFieldLattices_of_mem_schubertPoints (hM : IsCoherentDModule M)
    (hinv : IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M)
    {W : (ρ.latticeAmbient N k).left.Opens} (hW : IsAffineOpen W)
    (v : Fin d → vectorFields (ρ.latticeAmbient N k) W)
    (hnil : ∀ a, IsNilpotentOn (v a) M)
    (hbr : ∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun l => (v l).1) '' Set.Ioi a))
    (f : Fin d → Γ((ρ.latticeAmbient N k).left, W))
    (hf : ρ.loopClosedPoint N (P.loopPoint ν) ∈ (ρ.latticeAmbient N k).left.basicOpen
      (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det)
    {y : (ρ.latticeAmbient N k).left} (hy : y ∈ ρ.schubertPoints P N ν) :
    ∃ U : (ρ.latticeAmbient N k).left.Opens, IsAffineOpen U ∧ y ∈ U ∧ HasFieldLattices M d U := by
  have := ρ.smooth_latticeAmbient N k
  obtain ⟨U, hU, hxU, hlat⟩ := exists_hasFieldLattices_of_nilpotent hM hW v hnil hbr f hf
  obtain ⟨-, φ, rfl⟩ := ρ.exists_jetTranslation_of_mem_schubertPoints N P hy
  let σ := ρ.jetTranslation N φ
  obtain ⟨i⟩ := ρ.nonempty_iso_transport_jetTranslation N φ hinv
    hM.isQuasicoherent
  have : IsIso σ.inv.left := inferInstanceAs (IsIso ((Over.forget _).map σ.inv))
  exact ⟨σ.inv.left ⁻¹ᵁ U, hU.preimage_of_isIso σ.inv.left, hom_mem_preimage_inv σ hxU,
    hlat.image σ i.symm⟩

/-- **Fields with stable lattices at every point of a Schubert cell.** -/
theorem exists_hasFieldLattices_of_mem_schubertCell [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) (hν : P.IsDominant ν) (hM : IsCoherentDModule M)
    (hinv : IsInvariantAlong (ρ.ambientAction N) (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M)
    {W : (ρ.latticeAmbient N k).left.Opens} (hW : IsAffineOpen W)
    (v : Fin d → vectorFields (ρ.latticeAmbient N k) W)
    (hnil : ∀ a, IsNilpotentOn (v a) M)
    (hbr : ∀ a b, a < b → (v b).1 * (v a).1 - (v a).1 * (v b).1 ∈
      Submodule.span k ((fun l => (v l).1) '' Set.Ioi a))
    (f : Fin d → Γ((ρ.latticeAmbient N k).left, W))
    (hf : ρ.loopClosedPoint N (P.loopPoint ν) ∈ (ρ.latticeAmbient N k).left.basicOpen
      (Matrix.of fun a b => vectorFieldDerivation (v a) (f b)).det)
    {x : (ρ.latticeAmbient N k).left} (hx : x ∈ ρ.schubertCell P N ν) :
    ∃ U : (ρ.latticeAmbient N k).left.Opens, IsAffineOpen U ∧ x ∈ U ∧ HasFieldLattices M d U := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  obtain ⟨y, ⟨hyx, hyY⟩, hy⟩ := nonempty_inter_closedPoints
    (show (closure {x} ∩ ρ.schubertCell P N ν).Nonempty from ⟨x, subset_closure rfl, hx⟩)
    (isClosed_closure.isLocallyClosed.inter (ρ.isLocallyClosed_schubertCell P ν))
  obtain ⟨U, hU, hyU, hlat⟩ := exists_hasFieldLattices_of_mem_schubertPoints hM hinv hW v hnil hbr
    f hf ((ρ.schubertCell_inter_closedPoints hG P hν).subset ⟨hyY, hy⟩)
  exact ⟨U, hU, (specializes_iff_mem_closure.2 hyx).mem_open U.2 hyU, hlat⟩

end SatakePackage.LanglandsStatement.MatrixRealisation
