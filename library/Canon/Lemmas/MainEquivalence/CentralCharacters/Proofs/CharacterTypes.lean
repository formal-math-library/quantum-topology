import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.FaithfulProjectors
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ProductCharacters
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ReducibleCharacters
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.CentralInvariance
import Canon.Lemmas.MainEquivalence.GenusZero.PositiveGenus

/-!
# Characters of the centre and classes of local systems

Let `G` be simply connected.  The type of a local system of the dual group is a character of the
torus of `G`, so it restricts to a character of the centre.  Let characters of the centre live at
two local systems.  If their product lives at the local system of `G × G` with these parts, then the
two types are one power of the two characters.

This holds if the left adjoints of the Langlands functors are fully faithful.  Then each character
that lives at a local system is a power of its type.  It also holds if one of the characters is
faithful and occurs in the value of a section.  So, if `G` is of type `A` and the class of a local
system has no reducible members, the centre acts on its values by one faithful character, and a
member of the class has maps from the vacuum object.

## Main results

* `SatakeTheory.MainEquivalence.exists_eq_centreCharacter_zpow_of_not_isKilledAt`: characters that
  live at a local system are powers of its type.
* `SatakeTheory.MainEquivalence.exists_faithful_character`: classes without reducible members.
* `SatakeTheory.MainEquivalence.exists_not_hasNoMapsAt`: members with maps from the vacuum object.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral HopfAlgebra TensorProduct
open scoped MonObj
open _root_.MainEquivalence (IsTypeA finite_quotient_simpleRoots isReductive_tensorProduct)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)

section Product

variable [Algebra.FiniteType k (H ⊗[k] H)] [Algebra.FiniteType k (Hd ⊗[k] Hd)]
  {J : Type u} [Finite J] {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)}
  {b : C.P.Base} (hC : IsCellDatumOf Pd.toBorelTorus C b)
  (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤)
  {A B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}

include hG hGd hdual hC hP in
/-- **The types of two local systems** are one power of two characters of the centre, if the pair of
these characters lives at a local system of the product with the two as its parts. -/
theorem exists_zpow_of_isProduct (hA : IsClosedPoint A) (hB : IsClosedPoint B) {x y : Λ}
    (hx : HasType b A x) (hy : HasType b B y) {l m : Λ}
    (h : ∀ {Q : Pinning k (H ⊗[k] H) (Λ × Λ)} {Qd : Pinning k (Hd ⊗[k] Hd) (Module.Dual ℤ (Λ × Λ))},
      _root_.MainEquivalence.IsProduct P P Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _) →
      _root_.MainEquivalence.IsProduct Pd Pd Qd (LinearMap.fst ℤ Λ Λ).dualMap.toAddMonoidHom
        (LinearMap.snd ℤ Λ Λ).dualMap.toAddMonoidHom →
      ∀ (hZ : SchemeTorsor.IsCentralPoint (centreMap Q)) [Finite (CentrePoints Q)],
        ∃ (D : LanglandsDatum X Q Qd)
          (f : Over.mk (nerveMap (localSystemAlgebras X (Hd ⊗[k] Hd)) ≫
            animatedAlgebras.ofAlgebraFunctor k) ⟶ D.LS.obj)
          (a : Reduction (FDComod.includeLeftBialgHom k Hd Hd) X)
          (b : Reduction (FDComod.includeRightBialgHom k Hd Hd) X), IsLocalSystemDictionary D.η f ∧
            IsClosedPoint a.small ∧ Nonempty (A ⟶ a.bundle) ∧ Nonempty (B ⟶ b.bundle) ∧
              a.small = b.small ∧
                ¬ D.IsKilledAt f (D.projector hZ (centreCharacter Q (l, m))) a.small) :
    ∃ n : ℤ, centreCharacter P x = centreCharacter P l ^ n ∧
      centreCharacter P y = centreCharacter P m ^ n := by
  have := finite_quotient_simpleRoots hG P hP
  obtain ⟨Q, hQ⟩ := _root_.MainEquivalence.exists_isProduct hG hG P P
    (j₁ := .inl Λ Λ) (j₂ := .inr Λ Λ) (by
      rw [AddMonoidHom.coprod_inl_inr]
      exact Function.bijective_id)
  obtain ⟨Qd, hQd⟩ := _root_.MainEquivalence.exists_isProduct hGd hGd Pd Pd
    (j₁ := (LinearMap.fst ℤ Λ Λ).dualMap.toAddMonoidHom)
    (j₂ := (LinearMap.snd ℤ Λ Λ).dualMap.toAddMonoidHom) (bijective_coprod_dualMap Λ Λ)
  obtain ⟨hGG, _⟩ := isReductive_tensorProduct hG hG
  obtain ⟨hGGd, _⟩ := isReductive_tensorProduct hGd hGd
  have hP' := hQ.closure_positiveCoroots hP hP
  have := finite_quotient_simpleRoots hGG Q hP'
  have : Finite (CentrePoints Q) := finite_centre hGG hP'
  obtain ⟨D, f, a, a', hf, ha, ⟨i⟩, ⟨j⟩, hab, hχ⟩ := h hQ hQd (isCentralPoint_centreHom hGG Q)
  obtain ⟨K, _, E, c, hE⟩ := exists_isCellDatumOf hGGd Qd.toBorelTorus
  obtain ⟨z, hz⟩ := exists_hasType hE hGGd (A := a.small) ha
  obtain ⟨n, hn⟩ := exists_centreCharacter_eq_zpow hGG hGGd
    (hQ.isDual hG hG hGd hGd hdual hdual hQd) hP' D hf (isCentralPoint_centreHom hGG Q) hE ha hz hχ
  have hn' : z - n • (l, m) ∈ (AddSubgroup.closure P.simpleRoots).prod
      (AddSubgroup.closure P.simpleRoots) := by
    refine (AddSubgroup.closure_le _).2 ?_ (centreCharacter_eq_zpow_iff.1 hn)
    rw [hQ.simpleRoots_eq]
    rintro _ (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩)
    · exact ⟨AddSubgroup.subset_closure hα, zero_mem _⟩
    · exact ⟨zero_mem _, AddSubgroup.subset_closure hα⟩
  have h₁ := QuotientAddGroup.eq_iff_sub_mem.1 (hx.mk_eq hC hGd hdual hA
    ((HasType.of_includeLeft hGd hQd hC hE hz).of_hom i))
  have h₂ := QuotientAddGroup.eq_iff_sub_mem.1 (hy.mk_eq hC hGd hdual hB
    ((HasType.of_includeRight hGd hQd hC hE (hab ▸ hz : HasType c a'.small z)).of_hom j))
  exact ⟨n, centreCharacter_eq_zpow_iff.2 (by simpa using add_mem h₁ hn'.1),
    centreCharacter_eq_zpow_iff.2 (by simpa using add_mem h₂ hn'.2)⟩

end Product

variable (D : LanglandsDatum X P Pd)
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj} (hf : IsLocalSystemDictionary D.η f)
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}

section Living

variable {J : Type u} [Finite J] {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)}
  {b : C.P.Base} (hC : IsCellDatumOf Pd.toBorelTorus C b)
  (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤)
  (hZ : SchemeTorsor.IsCentralPoint (centreMap P))
  {B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} {x y : Λ}
  {χ ψ : CentrePoints P →* kˣ}

include hG hGd hdual hC hP hf

/-- **The types of two local systems** are one power of characters that live there, if the second
character is faithful and occurs in the value of a section. -/
theorem exists_zpow_of_section {m : ℕ} {ν : Fin m → Λ} (hν : IsTypeA P ν) (hX : 1 ≤ curveGenus X)
    (hA : IsClosedPoint A) (hB : IsClosedPoint B) (hx : HasType b A x) (hy : HasType b B y)
    (hχ : ¬ D.IsKilledAt f (D.projector hZ χ) A) (hψ : Function.Injective ψ) {N : D.Sheaves}
    (hN : IsPointSheaf D.LS (localSystemPoint f B).pt N) {v : D.unit ⟶ N}
    (hv : D.projector hZ ψ ≫ LanglandsDatum.ofSection v ≠ 0) :
    ∃ n : ℤ, centreCharacter P x = χ ^ n ∧ centreCharacter P y = ψ ^ n := by
  have := finite_quotient_simpleRoots hG P hP
  have : Finite (CentrePoints P) := finite_centre hG hP
  have : Algebra.FiniteType k (H ⊗[k] H) := .trans (S := H) inferInstance inferInstance
  have : Algebra.FiniteType k (Hd ⊗[k] Hd) := .trans (S := Hd) inferInstance inferInstance
  obtain ⟨l, rfl⟩ := exists_eq_centreCharacter χ
  obtain ⟨m, rfl⟩ := exists_eq_centreCharacter ψ
  exact exists_zpow_of_isProduct hG hGd hdual hC hP hA hB hx hy fun hQ hQd hZ' _ =>
    exists_reduction_prod hG hGd hdual hG hGd hdual hQ hQd rfl hf hf hZ hZ hZ' hν hP hX hA hB
      (x := (l, m)) hχ hψ hN hv

/-- **A character that lives at a local system** is a power of its type, if the left adjoints of the
Langlands functors are fully faithful. -/
theorem exists_eq_centreCharacter_zpow_of_not_isKilledAt
    [LieAlgebra.IsKilling k (PointDerivation k Hd)]
    (hM : HasSmallerInvertibleUnits X P.simpleRoots.ncard) (hT : HasInvertibleUnits X P Pd)
    (hA : IsClosedPoint A) (hx : HasType b A x) (hχ : ¬ D.IsKilledAt f (D.projector hZ χ) A) :
    ∃ n : ℤ, χ = centreCharacter P x ^ n := by
  have := finite_quotient_simpleRoots hG P hP
  have : Finite (CentrePoints P) := finite_centre hG hP
  have : Algebra.FiniteType k (H ⊗[k] H) := .trans (S := H) inferInstance inferInstance
  have : Algebra.FiniteType k (Hd ⊗[k] Hd) := .trans (S := Hd) inferInstance inferInstance
  have : IsIso D.adj.unit := hT _ _ _ _ _ _ _ D.isLocallyFreeOfRank D.nonempty_iso
    D.isClassifyingStack D.isDetLine D.isSatakeMap D.isVacuumCoefficient D.preservesSmallColimits
    D.hasLanglandsLaws _ D.adj
  obtain ⟨n, hn⟩ := exists_centreCharacter_eq_zpow hG hGd hdual hP D hf hZ hC hA hx hχ
  refine LanglandsDatum.exists_eq_centreCharacter_zpow_of_not_isKilledAt hG hGd hdual hC hP
    (D.isFiniteFrom_of_isIrreducible hG hGd hdual hf)
    (fun _ => D.hasUnitAt_of_not_isIrreducible hG hGd hdual hf hM)
    (fun _ _ => D.hasUnitAt_of_sameClass hG hGd hdual hf hM hP)
    (fun _ hA hA' _ hx _ => exists_eq_centreCharacter_zpow hG hGd hdual D hf hP hZ hC hM hA hA' hx)
    hA hx hn hχ fun B hB y hy hψ => ?_
  obtain ⟨l, rfl⟩ := exists_eq_centreCharacter χ
  obtain ⟨n, h₁, h₂⟩ := exists_zpow_of_isProduct hG hGd hdual hC hP hA hB hx hy fun hQ hQd hZ' _ =>
    exists_reduction_prod_of_isIso hG hGd hdual hG hGd hdual hQ hQd rfl hf hf hZ hZ hZ' hA hB
      (x := (l, l)) hχ hψ
  rw [h₁, h₂]

end Living

section Anisotropic

variable {m : ℕ} {ν : Fin (m + 1) → Λ} (hν : IsTypeA P ν)
  (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) (hA : IsAnisotropic A)

include hG hGd hdual hf hν hP hA

/-- **At a local system of a class without reducible members** the centre acts on the values by one
faithful character. -/
theorem exists_faithful_character (hZ : SchemeTorsor.IsCentralPoint (centreMap P)) {N : D.Sheaves}
    (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N) :
    ∃ χ : CentrePoints P →* kˣ, Function.Injective χ ∧
      ∀ (i : ℤ) (a : D.Value N i) z, (D.centreAction hZ z).app D.vacuum ≫ a = (χ z : k) • a := by
  have hX := one_le_curveGenus hGd hdual hP hA.1 (hν.range_eq ▸ Set.range_nonempty ν)
    hA.isIrreducible
  obtain ⟨J, _, C, b, hC⟩ := exists_isCellDatumOf hGd Pd.toBorelTorus
  obtain ⟨χ, hχ, h⟩ := LanglandsDatum.exists_character_values hG hGd hdual hC hP (hZ := hZ)
    (fun _ hA _ hx _ => exists_centreCharacter_eq_zpow hG hGd hdual hP D hf hZ hC hA hx)
    (fun _ _ hA hB _ _ hx hy _ _ hχ hψ _ hN _ => exists_zpow_of_section hG hGd hdual D hf hC hP hZ
      hν hX hA hB hx hy hχ hψ hN) hν hA
  obtain ⟨G, adj, i⟩ := hN
  exact ⟨χ, hχ, h N ⟨G, adj, _, i⟩⟩

/-- **Each class without reducible members** has a member with maps from the vacuum object. -/
theorem exists_not_hasNoMapsAt [LieAlgebra.IsKilling k (PointDerivation k Hd)]
    (hM : HasSmallerInvertibleUnits X P.simpleRoots.ncard) :
    ∃ B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      IsClosedPoint B ∧ A.toBunPoint.SameClass B.toBunPoint ∧ ¬ D.HasNoMapsAt f B := by
  have hX := one_le_curveGenus hGd hdual hP hA.1 (hν.range_eq ▸ Set.range_nonempty ν)
    hA.isIrreducible
  have hZ : SchemeTorsor.IsCentralPoint (centreMap P) := isCentralPoint_centreHom hG P
  obtain ⟨J, _, C, b, hC⟩ := exists_isCellDatumOf hGd Pd.toBorelTorus
  exact LanglandsDatum.exists_not_hasNoMapsAt hG hGd hdual hC hP (hZ := hZ)
    (fun _ hA _ hx _ => exists_centreCharacter_eq_zpow hG hGd hdual hP D hf hZ hC hA hx)
    (fun _ _ hA hB _ _ hx hy _ _ hχ hψ _ hN _ => exists_zpow_of_section hG hGd hdual D hf hC hP hZ
      hν hX hA hB hx hy hχ hψ hN) hν (D.isFiniteFrom_of_isIrreducible hG hGd hdual hf)
    (fun _ => D.hasUnitAt_of_not_isIrreducible hG hGd hdual hf hM)
    (fun _ _ => D.hasUnitAt_of_sameClass hG hGd hdual hf hM hP)
    (fun _ hA hA' _ hx _ => exists_eq_centreCharacter_zpow hG hGd hdual D hf hP hZ hC hM hA hA' hx)
    hf (fun _ => projector_ne_zero hG hGd D hZ hX hν hP) hA

end Anisotropic

end SatakeTheory.MainEquivalence

end
