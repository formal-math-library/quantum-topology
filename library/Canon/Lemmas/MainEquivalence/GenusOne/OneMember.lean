import Canon.Lemmas.MainEquivalence.Connected.ClassFamily
import Canon.Lemmas.MainEquivalence.GenusOne.IrreducibleSections
import Canon.Lemmas.MainEquivalence.GenusOne.RigidBundle
import Canon.Lemmas.MainEquivalence.GenusOne.UniqueConnection
import Canon.Lemmas.MainEquivalence.GenusZero.IrreducibleSystems
import Canon.Lemmas.MainEquivalence.Slice.CoordinateFrames

/-!
# Irreducible local systems of one class in genus at most one

On a curve of genus at most one the bundle of an irreducible local system of a semisimple group has
no deformations and only one connection. So each class has at most one irreducible local system.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_hom_of_curveGenus_le_one`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG
  HopfAlgebra MainEquivalence Module TensorProduct
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection Hom)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation

namespace ClassicalLanglands.LocalSystemPoint

/-- A connection on a bundle gives one on each bundle to which it maps. -/
theorem exists_connection {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G]
    [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] (A : LocalSystemPoint X G)
    {b : BunPoint X G} (m : A.toBunPoint ⟶ b) :
    ∃ c : b.torsor.ConnectionAlongFst, Nonempty (A ⟶ ⟨b, c⟩) := by
  obtain ⟨e, he⟩ := m.torsor.exists_commutes _ (whisker_exchange _ _) (whisker_exchange _ _)
    A.connection.iso
  exact ⟨⟨e, he.isIdOnSection (whisker_exchange _ _).symm _ _ _ _ A.connection.iso_diag⟩,
    ⟨⟨m, he⟩⟩⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- A closed point of the stack of local systems is isomorphic to one over the ground field. -/
theorem exists_hom_of_bijective (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) :
    ∃ P c, Nonempty (A ⟶ ⟨⟨.of k k, P⟩, c⟩) ∧ Nonempty ((⟨⟨.of k k, P⟩, c⟩ : LocalSystemPoint X
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) ⟶ A) := by
  let i := AlgEquiv.ofBijective (Algebra.ofId k A.toBunPoint.algebra) hA
  obtain ⟨⟨⟨R, P⟩, c⟩, m, hm⟩ := A.exists_lift (S := .of k k) (CommAlgCat.ofHom i.symm.toAlgHom)
  obtain rfl : R = .of k k :=
    IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) (CommAlgCat.ofHom i.symm.toAlgHom) m
  obtain ⟨χ, -⟩ := LocalSystemPoint.existsUnique_factor m (𝟙 A) (CommAlgCat.ofHom i.toAlgHom)
    (CommAlgCat.hom_ext (AlgHom.ext fun a ↦ by
      obtain ⟨x, rfl⟩ := hA.2 a
      exact (AlgHom.commutes _ x).trans (AlgHom.commutes _ x).symm))
  exact ⟨P, c, ⟨m⟩, ⟨χ⟩⟩

/-- A connection on a bundle gives one on each bundle to whose family on two charts its family
maps. -/
theorem exists_connection_of_hom [IsAlgClosed k] [Algebra.FinitePresentation k H]
    {C : TwoChartCover X.hom}
    {b : BunPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (W : Restriction C A.toBunPoint) (W' : Restriction C b) {f : A.toBunPoint.algebra ⟶ b.algebra}
    (φ : TwoChartTorsor.Hom f.hom W.family W'.family) :
    ∃ c : b.torsor.ConnectionAlongFst, Nonempty (A ⟶ ⟨b, c⟩) :=
  let ⟨t, _⟩ := W.exists_hom_eq W' φ
  A.exists_connection ⟨f, t⟩

end ClassicalLanglands.LocalSystemPoint

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- The adjoint bundle of an irreducible local system of a semisimple group on a curve of genus at
most one has no first cohomology and no forms. -/
theorem surjective_scaledCech_of_isIrreducible [Algebra.FinitePresentation k H]
    [LieAlgebra.IsKilling k (PointDerivation k H)] (hG : IsReductive k H) (hX : curveGenus X ≤ 1)
    {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields} (hE : E.IsDual)
    {F : Type u} [Field F] [Algebra k F] {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
    (hψ : TwoChartCurve.IsFunctionField ψ) (hF : CurveField.genus k F = curveGenus X)
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))} {c : P.ConnectionAlongFst}
    (hP : (⟨⟨.of k k, P⟩, c⟩ : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver
      (Spec (CommRingCat.of k)))).IsIrreducible) {T : TwoChartTorsor H C.toTwoChartCurve k} {q₀ q₁}
    (hT : IsRealisation P T q₀ q₁) {n : ℕ} (e : Basis (Fin n) k (adjointComodule k H)) :
    Function.Surjective (T.scaledCech (adjointCoeff e) 1) ∧
      ∀ v, T.scaledCech (adjointCoeff e) E.g v = 0 → v = 0 := by
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  obtain hX | hX : curveGenus X = 0 ∨ curveGenus X = 1 := by lia
  · have : Subsingleton (adjointComodule k H) :=
      subsingleton_pointDerivation_of_isIrreducible hG hX Function.bijective_id hP
    have : IsEmpty (Fin n) := ⟨fun i ↦ e.ne_zero i (Subsingleton.elim _ _)⟩
    exact ⟨fun v ↦ ⟨0, Subsingleton.elim _ _⟩, fun v _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨φ₀, -, hφ₀⟩ := hE.exists₀
    obtain ⟨φ₁, -, hφ₁⟩ := hE.exists₁
    have h (v) (hv : T.scaledCech (adjointCoeff e) 1 v = 0) : v = 0 :=
      eq_zero_of_curveGenus_eq_one hG hX (A := ⟨⟨.of k k, P⟩, c⟩) Function.bijective_id hP hφ₀ hφ₁
        ⟨T, q₀, q₁, hT⟩ hv
    obtain ⟨K, -⟩ := exists_isConnectionOf E
      (⟨T, q₀, q₁, hT⟩ : Restriction C (⟨.of k k, P⟩ : BunPoint X _)) c
    have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
    exact ⟨K.surjective_scaledCech hψ hc hφ₀ hφ₁ (hF.trans hX) h,
      fun v ↦ TwoChartTorsor.eq_zero_of_scaledCech_eq_zero hψ hc hφ₀ hφ₁ (hF.trans hX) h⟩

/-- **On a curve of genus at most one a class has at most one irreducible local system.** -/
theorem nonempty_hom_of_curveGenus_le_one [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hG : IsReductive k H) (hX : curveGenus X ≤ 1)
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    (hB : Function.Bijective (algebraMap k B.toBunPoint.algebra))
    (h : A.toBunPoint.SameClass B.toBunPoint) (hA' : A.IsIrreducible) (hB' : B.IsIrreducible) :
    Nonempty (A ⟶ B) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨C, E, F, _, _, _, ψ, -, hE, hψ, -, hF⟩ := exists_coordinateFrame X
  obtain ⟨P, c, ⟨m⟩, -⟩ := LocalSystemPoint.exists_hom_of_bijective hA
  obtain ⟨P', c', ⟨m'⟩, ⟨n'⟩⟩ := LocalSystemPoint.exists_hom_of_bijective hB
  obtain ⟨T, q₀, q₁, hT⟩ := exists_isRealisation_family C (R := k) P
  obtain ⟨T', q₀', q₁', hT'⟩ := exists_isRealisation_family C (R := k) P'
  let e := finBasis k (adjointComodule k H)
  obtain ⟨hW, -⟩ := surjective_scaledCech_of_isIrreducible hG hX hE hψ hF (hA'.of_hom m) hT e
  obtain ⟨hW', hW''⟩ :=
    surjective_scaledCech_of_isIrreducible hG hX hE hψ hF (hB'.of_hom m') hT' e
  obtain ⟨w, _, _, -, ⟨i⟩, ⟨i'⟩⟩ := BunPoint.SameClass.exists_isVersalFamily (E := ⟨.of k k, P⟩)
    (E' := ⟨.of k k, P'⟩) C hG Function.bijective_id
    ((BunPoint.joined_of_hom hA Function.bijective_id m.toBunHom).sameClass.symm.trans
      (h.trans (BunPoint.joined_of_hom hB Function.bijective_id m'.toBunHom).sameClass))
  obtain ⟨g, hg, hgT⟩ := (TwoChartTorsor.isSubmersive_of_surjective hW).exists_forall_nonempty_hom
    hμ ((restriction C w).hom ⟨T, q₀, q₁, hT⟩ i)
  obtain ⟨g', hg', hgT'⟩ :=
    (TwoChartTorsor.isSubmersive_of_surjective hW').exists_forall_nonempty_hom hμ
      ((restriction C w).hom ⟨T', q₀', q₁', hT'⟩ i')
  obtain ⟨a, ha, hy⟩ := AlgHom.exists_forall_exists_comp_eq (Algebra.ofId k w.algebra)
    (algebraMap k w.algebra).injective (mul_ne_zero hg hg')
  obtain ⟨y, -, hy⟩ := hy (AlgHom.id k k) ha
  rw [map_mul] at hy
  obtain ⟨r⟩ := hgT y (left_ne_zero_of_mul hy)
  obtain ⟨r'⟩ := hgT' y (right_ne_zero_of_mul hy)
  obtain ⟨s, -⟩ := r.exists_factor (χ := AlgHom.id k k) (AlgHom.id_comp _).symm r'
  -- the connection of the first local system on the bundle of the second
  obtain ⟨c'', ⟨n⟩⟩ := LocalSystemPoint.exists_connection_of_hom (A := ⟨⟨.of k k, P⟩, c⟩)
    (b := ⟨.of k k, P'⟩) ⟨T, q₀, q₁, hT⟩ ⟨T', q₀', q₁', hT'⟩ (f := 𝟙 (CommAlgCat.of k k)) s
  obtain ⟨K, hK⟩ := exists_isConnectionOf E
    (⟨T', q₀', q₁', hT'⟩ : Restriction C (⟨.of k k, P'⟩ : BunPoint X _)) c''
  obtain ⟨K', hK'⟩ := exists_isConnectionOf E
    (⟨T', q₀', q₁', hT'⟩ : Restriction C (⟨.of k k, P'⟩ : BunPoint X _)) c'
  obtain ⟨h₀, h₁⟩ := TwoChartTorsor.FamilyConnection.conn_eq (T := T') K K' hW''
  obtain ⟨i, -⟩ := exists_hom_of_isHorizontal (σ := ⟨⟨.of k k, P'⟩, c''⟩) (τ := ⟨⟨.of k k, P'⟩, c'⟩)
    hK hK' hE (f := 𝟙 (CommAlgCat.of k k)) (φ := Hom.id T')
      ⟨fun a ↦ by simp [← h₀, Hom.id, Hom.hom₀], fun a ↦ by simp [← h₁, Hom.id, Hom.hom₁]⟩
  exact ⟨m ≫ n ≫ i ≫ n'⟩

end SatakeTheory.MainEquivalence

end
