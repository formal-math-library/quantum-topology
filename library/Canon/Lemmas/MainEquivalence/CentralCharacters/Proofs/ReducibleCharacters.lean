import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ClosedPointMaps
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.LiftedSystems
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.TypePowers
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.DatumUnits
import Canon.Lemmas.MainEquivalence.Groups.IsogenyKilling
import Canon.Lemmas.MainEquivalence.Isogeny.ReducibleLifts

/-!
# Characters of the centre at reducible local systems

Let `G` be simply connected, and let a character of its centre live at a reducible local system of
the dual group.  The local system lifts to the dual group of the quotient of `G` with the multiples
of its type as characters.  The left adjoints of the Langlands functors of both groups are fully
faithful there, so the character is trivial on the kernel of the quotient.

## Main result

* `SatakeTheory.MainEquivalence.exists_eq_centreCharacter_zpow`: characters are powers of types.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack HopfAlgebra
open scoped MonObj
open _root_.MainEquivalence (finite_quotient_simpleRoots)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]

/-- **A character of the centre that lives at a reducible local system** is a power of its type. -/
theorem exists_eq_centreCharacter_zpow (hG : IsReductive k H) {P : Pinning k H Λ}
    (hGd : IsReductive k Hd) {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    (D : LanglandsDatum X P Pd)
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj} (hf : IsLocalSystemDictionary D.η f)
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤)
    (hZ : SchemeTorsor.IsCentralPoint (centreMap P)) {J : Type u} [Finite J]
    {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)} {b : C.P.Base}
    (hC : IsCellDatumOf Pd.toBorelTorus C b)
    [LieAlgebra.IsKilling k (PointDerivation k Hd)]
    (hM : HasSmallerInvertibleUnits X P.simpleRoots.ncard)
    {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    (hA' : ¬ A.IsIrreducible) {x : Λ} (hx : HasType b A x) {χ : CentrePoints P →* kˣ}
    (hχ : ¬ D.IsKilledAt f (D.projector hZ χ) A) : ∃ n : ℤ, χ = centreCharacter P x ^ n := by
  have := finite_quotient_simpleRoots hG P hP
  have : Finite (CentrePoints P) := finite_centre hG hP
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨y, rfl⟩ := exists_eq_centreCharacter χ
  -- the quotient whose characters are those of the torus that are multiples of `x` modulo roots
  have hle : AddSubgroup.closure P.simpleRoots ≤
    AddSubgroup.closure P.simpleRoots ⊔ AddSubgroup.zmultiples x := le_sup_left
  have := finite_quotient_of_le hle
  obtain ⟨H₂, Λ₂, Hd₂, _, _, _, _, _, _, _, _, _, _, _, P₂, Pd₂, φ, g, φd, hG₂, hGd₂, hdual₂, h, hd,
    hg⟩ := exists_isIsogeny_range hG hGd hdual (AddSubgroup.subset_closure.trans hle)
  obtain ⟨w, rfl⟩ := hg.ge (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x))
  obtain ⟨a, ha, ⟨m⟩⟩ := hx.exists_reduction hGd hGd₂ hd hC
  obtain ⟨m'⟩ := nonempty_hom_symm hA ha m
  have hj := isCentralPoint_kernelInclusion hG h
  obtain ⟨D₂, r, p, v, t, hr, _, hv, -, hp⟩ :=
    exists_quotientComparison hG hGd hdual hP D hG₂ hGd₂ hdual₂ h hd hj
  obtain ⟨f₂, hf₂⟩ := exists_isLocalSystemDictionary (X := X) hGd₂ D₂.isClassifyingStack
  have ha' : ¬ a.bundle.IsIrreducible := fun h' => hA' (h'.of_hom m')
  have := hd.isKilling hGd₂ hGd
  have hn : P₂.simpleRoots.ncard = P.simpleRoots.ncard := by
    rw [← h.image_simpleRoots hG, Set.ncard_image_of_injective _ h.injective]
  have hy := mem_range_of_not_isKilledAt h h.simpleRoots_subset hj hZ hGd hGd₂ hr hf hf₂ (hv _) hp
    ha.isField (D.hasUnitAt_of_not_isIrreducible hG hGd hdual hf hM ha.isField ha')
    (D₂.hasUnitAt_of_not_isIrreducible hG₂ hGd₂ hdual₂ hf₂ (hn ▸ hM) ha.isField
      (not_isIrreducible_small hGd hGd₂ hd ha'))
    fun h' => hχ ((pointImages_localSystemPoint_le hGd D.isClassifyingStack m').trans h')
  rw [hg, AddSubgroup.mem_sup] at hy
  obtain ⟨r, hr, _, ⟨n, rfl⟩, rfl⟩ := hy
  exact ⟨n, centreCharacter_eq_zpow_iff.2 (by simpa using hr)⟩

end SatakeTheory.MainEquivalence
