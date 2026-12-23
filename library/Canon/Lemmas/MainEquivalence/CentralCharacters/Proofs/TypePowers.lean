import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.LivingCharacters
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.DatumExists
import Canon.Lemmas.MainEquivalence.Groups.CentralQuotient
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.IsogenyComparison
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TrivialKernel
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.SimplyConnected

/-!
# Types of local systems and characters of the centre

Let `G` be simply connected, and let a character of its centre live at a local system of the dual
group.  The quotient of `G` by the kernel of this character has a Langlands functor, too, and the
comparison of both shows that the local system lifts to the dual group of the quotient.  So its type
is a power of the character.

## Main results

* `SatakeTheory.MainEquivalence.exists_quotientComparison`: the comparison with a quotient.
* `SatakeTheory.MainEquivalence.exists_centreCharacter_eq_zpow`: types are powers of characters.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral Limits
  DerivedGeometry.Prestack HopfAlgebra MonoidalCategory SatakeTheory.CoarseFunctor
open scoped MonObj
open _root_.MainEquivalence (IsIsogeny finite_quotient_simpleRoots)

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

/-- A quotient of a finite quotient is finite. -/
theorem finite_quotient_of_le {A : Type*} [AddCommGroup A] {S T : AddSubgroup A} (h : S ≤ T)
    [Finite (A ⧸ S)] : Finite (A ⧸ T) :=
  .of_surjective (QuotientAddGroup.map S T (.id A) h) fun a => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨a, rfl⟩

/-- Types along maps of local systems. -/
theorem HasType.of_hom {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd]
    [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] {J : Type u}
    {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)} {b : C.P.Base}
    {A B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} {x : Λ} (h : HasType b B x)
    (m : A ⟶ B) : HasType b A x :=
  let ⟨T, i, hT⟩ := h
  ⟨T, m.toBunHom ≫ i, hT⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) (D : LanglandsDatum X P Pd)

include hG hGd hdual hP

/-- **A quotient of a simply connected group** has a Langlands functor, and its left adjoint
compares with that of the group. -/
theorem exists_quotientComparison {H₂ Λ₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂]
    [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] [AddCommGroup Λ₂]
    [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] [CommRing Hd₂] [HopfAlgebra k Hd₂]
    [Algebra.FiniteType k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₂)] (hG₂ : IsReductive k H₂)
    {P₂ : Pinning k H₂ Λ₂} (hGd₂ : IsReductive k Hd₂) {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
    (hdual₂ : P₂.IsDual Pd₂)
    {φ : H₂ →ₐc[k] H} {φd : Hd →ₐc[k] Hd₂} {g : Λ₂ →+ Λ} (h : IsIsogeny P P₂ φ g)
    (hd : IsIsogeny Pd₂ Pd φd g.toIntLinearMap.dualMap.toAddMonoidHom)
    (hj : SchemeTorsor.IsCentralPoint (kernelInclusion P g)) :
    ∃ (D₂ : LanglandsDatum X P₂ Pd₂) (r : D₂.BG ⟶ D.BG) (p : D₂.Crystals ⥤ D.Crystals)
      (v : D.e ⟶ hoPull (localSystemsMap X r) ⋙ D₂.e ⋙ p)
      (t : hoPull (localSystemsMap X r) ⋙ D₂.e ⋙ p ⟶ D.e),
      IsInducedClassifyingMap φd D₂.η D.η r ∧ p.Additive ∧
      (∀ E, p.IsUniversalArrowTo (v.app E)) ∧
      (∀ E, v.app E ≫ t.app E = (centreAverage k (centralAction hj fun z =>
        bunCentre_mem_lineStabiliser hj z D.isDetLine)).app (D.e.obj E)) ∧
      ∀ M z, (centralAction hj (fun z => bunCentre_mem_lineStabiliser hj z D.isDetLine) z).app
        (p.obj M) = 𝟙 _ := by
  obtain ⟨D₂, hθ⟩ := exists_langlandsDatum hG₂ hGd₂ hdual₂ D.isLocallyFreeOfRank D.nonempty_iso
  obtain ⟨r, hr⟩ := exists_inducedMap D₂.isClassifyingStack D.isClassifyingStack φd
  obtain ⟨e, v, t, hv, ht, -⟩ := exists_isogenyComparison hG hG₂ hGd hGd₂ hdual₂ h hd D D₂
    hθ.symm hr (areNaturallyEquivalentOver_of_isIsogeny hG hGd hdual hP D.isClassifyingStack
      D.isSatakeMap hG₂ hGd₂ hdual₂ h hd _ D₂.isClassifyingStack hr D₂.isSatakeMap) hj
  exact ⟨D₂, r, _, v, t, hr, inferInstance, hv, ht, fun M z =>
    centralAction_app_pullHalfTwisted hG hG₂ h hj _ e z M⟩

variable
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj} (hf : IsLocalSystemDictionary D.η f) (hZ : SchemeTorsor.IsCentralPoint (centreMap P))
  {J : Type u} [Finite J] {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)}
  {b : C.P.Base} (hC : IsCellDatumOf Pd.toBorelTorus C b)
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hA : IsClosedPoint A) {x : Λ}
  (hx : HasType b A x) {χ : CentrePoints P →* kˣ} (hχ : ¬ D.IsKilledAt f (D.projector hZ χ) A)

include hf hC hA hx hχ

/-- **The type of a local system** is a power of each character that lives there. -/
theorem exists_centreCharacter_eq_zpow : ∃ n : ℤ, centreCharacter P x = χ ^ n := by
  have := finite_quotient_simpleRoots hG P hP
  have : Finite (CentrePoints P) := finite_centre hG hP
  obtain ⟨y, rfl⟩ := exists_eq_centreCharacter χ
  -- the quotient whose characters are those of the torus that are multiples of `y` modulo roots
  have hle : AddSubgroup.closure P.simpleRoots ≤
    AddSubgroup.closure P.simpleRoots ⊔ AddSubgroup.zmultiples y := le_sup_left
  have := finite_quotient_of_le hle
  obtain ⟨H₂, Λ₂, Hd₂, _, _, _, _, _, _, _, _, _, _, _, P₂, Pd₂, φ, g, φd, hG₂, hGd₂, hdual₂, h, hd,
    hg⟩ := exists_isIsogeny_range hG hGd hdual (AddSubgroup.subset_closure.trans hle)
  obtain ⟨w, rfl⟩ := hg.ge (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y))
  have hj := isCentralPoint_kernelInclusion hG h
  obtain ⟨D₂, r, p, v, t, hr, _, -, ht, -⟩ :=
    exists_quotientComparison hG hGd hdual hP D hG₂ hGd₂ hdual₂ h hd hj
  obtain ⟨c, hc, ⟨m⟩⟩ := exists_reduction_of_not_isKilledAt h h.simpleRoots_subset hj hZ hGd hGd₂ hr
    hf ht hA hχ
  obtain ⟨J₂, _, C₂, b₂, hC₂⟩ := exists_isCellDatumOf hGd₂ Pd₂.toBorelTorus
  obtain ⟨l, hl⟩ := exists_hasType hC₂ hGd₂ (A := c.small) hc
  have h₁ := QuotientAddGroup.eq_iff_sub_mem.1
    (hx.mk_eq hC hGd hdual hA ((HasType.of_small hGd hGd₂ hd hC hC₂ hl).of_hom m))
  obtain ⟨s, hs, _, ⟨n, rfl⟩, hn⟩ := AddSubgroup.mem_sup.1 (hg.le ⟨l, rfl⟩)
  refine ⟨n, centreCharacter_eq_zpow_iff.2 ?_⟩
  convert add_mem h₁ hs using 1
  rw [← hn]
  abel

end SatakeTheory.MainEquivalence

end
