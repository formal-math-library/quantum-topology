import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.PairedCharacters
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ReducibleMembers
import Canon.Lemmas.MainEquivalence.CentralCharacters.TypeMultiples
import Canon.Lemmas.MainEquivalence.Centre.Proofs.PinnedCentre
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.PointRank
import Canon.Lemmas.MainEquivalence.UnitMaps.Proofs.DecidingSections

/-!
# The characters of the centre that live at a local system

Let `G` be simply connected.  The type of a local system of the dual group is a character of the
torus, and restricts to a character of the centre of `G`.  Suppose that it is a power of each
character that lives there, and that the types of two local systems are one power of characters
`χ` and `ψ` that live there, if `ψ` is faithful and occurs in the value of a section.

In a class without reducible members, the characters that live at a member are powers of its type.
If `G` is of type `A`, there is at most one of them, and it is faithful.  If characters that live at
reducible local systems are powers of their types, too, then each class without reducible members
has a member with maps from the vacuum object.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.exists_character_values`: one faithful character.
* `SatakeTheory.MainEquivalence.LanglandsDatum.exists_eq_centreCharacter_zpow_of_not_isKilledAt`:
  powers of types.
* `SatakeTheory.MainEquivalence.LanglandsDatum.exists_not_hasNoMapsAt`: members with maps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry.Prestack HopfAlgebra
open scoped MonObj IsMulCommutative

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}

/-- The characters of a finite centre are those of the torus modulo roots. -/
theorem centreCharacter_eq_zpow_iff [Finite (Λ ⧸ AddSubgroup.closure P.simpleRoots)] {x y : Λ}
    {n : ℤ} : centreCharacter P x = centreCharacter P y ^ n ↔
      x - n • y ∈ AddSubgroup.closure P.simpleRoots := by
  let F := AddMonoidHom.mk' (fun a : Λ ⧸ AddSubgroup.closure P.simpleRoots =>
    Additive.ofMul (pointCharacter (k := k) a)) pointCharacter_add
  have hF : Function.Injective F :=
    (injective_iff_map_eq_zero F).2 fun a h => eq_zero_of_pointCharacter_eq_one h
  rw [← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.mk_zsmul, ← hF.eq_iff, map_zsmul]
  rfl

/-- A map that is not zero has an isotypic part that is not zero. -/
theorem exists_centreAverage_comp_ne_zero {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {F : Type*} [CommGroup F] [Finite F] (ρ : F →* CatCenter C) {M N : C} {a : M ⟶ N} (ha : a ≠ 0) :
    ∃ χ : F →* kˣ, (centreAverage k (twistAction ρ χ)).app M ≫ a ≠ 0 := by
  by_contra! h
  have := Fintype.ofFinite (F →* kˣ)
  have h₁ := congrArg (fun β : CatCenter C => β.app M ≫ a)
    (sum_centreAverage_twistAction (k := k) ρ)
  simp only [finsum_eq_sum_of_fintype] at h₁
  rw [show (∑ ψ, centreAverage k (twistAction ρ ψ)).app M =
    ∑ ψ, (centreAverage k (twistAction ρ ψ)).app M from NatTrans.app_sum _ _ _,
    Preadditive.sum_comp, Finset.sum_eq_zero fun ψ _ => h ψ] at h₁
  exact ha (h₁.trans (Category.id_comp _)).symm

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
  {J : Type u} [Finite J] {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)}
  {b : C.P.Base} (hC : IsCellDatumOf Pd.toBorelTorus C b)
  (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤)
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} {x : Λ}

include hG hGd hdual hC hP in
/-- **In a class without reducible members** a character is a power of the type of a member, if the
type is a power of it. -/
theorem HasType.exists_eq_zpow (hx : HasType b A x) (hA : IsAnisotropic A)
    {χ : CentrePoints P →* kˣ} {n : ℤ} (h : centreCharacter P x = χ ^ n) :
    ∃ m : ℤ, χ = centreCharacter P x ^ m := by
  have := _root_.MainEquivalence.finite_quotient_simpleRoots hG P hP
  obtain ⟨y, rfl⟩ := exists_eq_centreCharacter χ
  exact (hx.exists_zsmul_sub_mem hG hGd hdual hC hP hA.1 hA.2 (centreCharacter_eq_zpow_iff.1 h)).imp
    fun m => centreCharacter_eq_zpow_iff.2

namespace LanglandsDatum

variable {D : LanglandsDatum X P Pd}
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj} {hZ : SchemeTorsor.IsCentralPoint (centreMap P)}
  (hone : ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))), IsClosedPoint A →
    ∀ x, HasType b A x → ∀ χ : CentrePoints P →* kˣ, ¬ D.IsKilledAt f (D.projector hZ χ) A →
      ∃ n : ℤ, centreCharacter P x = χ ^ n)
  (hpair : ∀ A B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))), IsClosedPoint A →
    IsClosedPoint B → ∀ x y, HasType b A x → HasType b B y → ∀ χ ψ : CentrePoints P →* kˣ,
      ¬ D.IsKilledAt f (D.projector hZ χ) A → Function.Injective ψ →
        ∀ N, IsPointSheaf D.LS (localSystemPoint f B).pt N → ∀ v : D.unit ⟶ N,
          D.projector hZ ψ ≫ ofSection v ≠ 0 →
            ∃ n : ℤ, centreCharacter P x = χ ^ n ∧ centreCharacter P y = ψ ^ n)
  {m : ℕ} {ν : Fin (m + 1) → Λ} (hν : _root_.MainEquivalence.IsTypeA P ν)

section Anisotropic

include hG hGd hdual hC hP hone hpair hν

/-- **In a class without reducible members** one character lives at a member with maps from the
vacuum object.  It is faithful, and occurs in the value of a section. -/
theorem exists_character (hA : IsAnisotropic A) (h : ¬ D.HasNoMapsAt f A) :
    ∃ ψ : CentrePoints P →* kˣ, Function.Injective ψ ∧
      (∃ N, IsPointSheaf D.LS (localSystemPoint f A).pt N ∧ ∃ v : D.unit ⟶ N,
        D.projector hZ ψ ≫ ofSection v ≠ 0) ∧
      ∀ χ : CentrePoints P →* kˣ, ¬ D.IsKilledAt f (D.projector hZ χ) A → χ = ψ := by
  have : Finite (CentrePoints P) := finite_centre hG hP
  obtain ⟨x, hx⟩ := exists_hasType hC hGd hA.1
  have hx' : Function.Injective (centreCharacter P x) :=
    hx.injective hC hG hGd hdual hν hP hA.1 hA.2
  obtain ⟨N, hN⟩ := exists_isPointSheaf hGd D (f := f) A
  obtain ⟨v, hv⟩ := not_forall.1 (mt (hasNoMapsAt_of_isPointSheaf hG hGd D hA.1 hN) h)
  obtain ⟨ψ, hψ⟩ := exists_centreAverage_comp_ne_zero (k := k) (D.centreAction hZ) hv
  have hψ' : ¬ D.IsKilledAt f (D.projector hZ ψ) A := by
    obtain ⟨G, adj, i⟩ := id hN
    exact fun h₀ => hψ (h₀ N ⟨G, adj, _, i⟩ 0 _)
  obtain ⟨n, hn⟩ := hone A hA.1 x hx ψ hψ'
  have hi : Function.Injective ψ := fun z w h => hx' (by
    rw [hn, MonoidHom.zpow_apply, MonoidHom.zpow_apply, h])
  refine ⟨ψ, hi, ⟨N, hN, v, hψ⟩, fun χ hχ => MonoidHom.ext fun z => ?_⟩
  obtain ⟨l, h₁, h₂⟩ := hpair A A hA.1 hA.1 x x hx hx χ ψ hχ hi N hN v hψ
  obtain ⟨r, hr⟩ := hx.exists_eq_zpow hG hGd hdual hC hP hA h₁
  obtain ⟨s, hs⟩ := hx.exists_eq_zpow hG hGd hdual hC hP hA h₂
  have e₁ : centreCharacter P x z = χ z ^ l := DFunLike.congr_fun h₁ z
  have e₂ : centreCharacter P x z = ψ z ^ l := DFunLike.congr_fun h₂ z
  have e₃ : χ z = centreCharacter P x z ^ r := DFunLike.congr_fun hr z
  have e₄ : ψ z = centreCharacter P x z ^ s := DFunLike.congr_fun hs z
  have e₅ : χ z ^ s = ψ z ^ r := by rw [e₃, e₄, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [e₃, e₂, ← zpow_mul, mul_comm, zpow_mul, ← e₅, ← zpow_mul, mul_comm, zpow_mul, ← e₁, ← e₄]

/-- **At a local system of a class without reducible members** the centre acts on all values by one
faithful character, if the group is simply connected of type `A`. -/
theorem exists_character_values (hA : IsAnisotropic A) :
    ∃ χ : CentrePoints P →* kˣ, Function.Injective χ ∧
      ∀ N, pointImages D.LS (localSystemPoint f A).pt N → ∀ (i : ℤ) (a : D.Value N i) z,
        (D.centreAction hZ z).app D.vacuum ≫ a = (χ z : k) • a := by
  have : Finite (CentrePoints P) := finite_centre hG hP
  by_cases h : D.HasNoMapsAt f A
  · obtain ⟨x, hx⟩ := exists_hasType hC hGd hA.1
    exact ⟨_, hx.injective hC hG hGd hdual hν hP hA.1 hA.2, fun N hN i a z => by
      rw [h N hN i a, Limits.comp_zero, smul_zero]⟩
  · obtain ⟨ψ, hψ, -, h₁⟩ := exists_character hG hGd hdual hC hP hone hpair hν hA h
    exact ⟨ψ, hψ, fun N hN i a z => D.centreAction_app_comp hZ
      (fun χ hχ => by_contra fun h => hχ (h₁ χ h)) hN i a z⟩

end Anisotropic

variable
  (hfin : ∀ C : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))), C.IsIrreducible →
    Algebra.Smooth k C.toBunPoint.algebra →
      ∀ (Q : StableHomotopy (isStableCategory_qcoh _) ⥤ D.Sheaves)
        (_ : StableHomotopy.map _ _ (underlyingPullback (localSystemMap f C)) ⊣ Q) (i : ℤ),
        IsFiniteFrom (Q ⋙ D.e) (D.vacuum⟦i⟧) (hoObj (structureSheaf _)))
  (hred : ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
    IsField A.toBunPoint.algebra → ¬ A.IsIrreducible → HasUnitAt D.e f A)
  (hmix : ∀ A B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
    IsClosedPoint A → A.IsIrreducible → IsClosedPoint B → ¬ B.IsIrreducible →
      A.toBunPoint.SameClass B.toBunPoint → HasUnitAt D.e f A)
  (hpow : ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))), IsClosedPoint A →
    ¬ A.IsIrreducible → ∀ x, HasType b A x → ∀ χ : CentrePoints P →* kˣ,
      ¬ D.IsKilledAt f (D.projector hZ χ) A → ∃ n : ℤ, χ = centreCharacter P x ^ n)

include hG hGd hdual hC hP hfin hred hmix hpow in
/-- **A character that lives at a local system** is a power of its type, if the type is a power of
it and equal to those of the other local systems at which it lives. -/
theorem exists_eq_centreCharacter_zpow_of_not_isKilledAt (hA : IsClosedPoint A) (hx : HasType b A x)
    {χ : CentrePoints P →* kˣ} {n : ℤ} (hn : centreCharacter P x = χ ^ n)
    (hχ : ¬ D.IsKilledAt f (D.projector hZ χ) A)
    (h : ∀ B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))), IsClosedPoint B →
      ∀ y, HasType b B y → ¬ D.IsKilledAt f (D.projector hZ χ) B →
        centreCharacter P x = centreCharacter P y) :
    ∃ n : ℤ, χ = centreCharacter P x ^ n := by
  have : Finite (CentrePoints P) := finite_centre hG hP
  by_cases hA' : IsAnisotropic A
  · exact hx.exists_eq_zpow hG hGd hdual hC hP hA' hn
  obtain ⟨B, hB, hB', hk⟩ : ∃ B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      IsClosedPoint B ∧ ¬ B.IsIrreducible ∧ ¬ D.IsKilledAt f (D.projector hZ χ) B := by
    by_cases hi : A.IsIrreducible
    · simp only [IsAnisotropic, hA, true_and, not_forall] at hA'
      obtain ⟨B, hB, hAB, hB'⟩ := hA'
      exact exists_reducible_not_isKilledAt hGd hfin hred (D.projector_comp_self hZ χ) hmix hdual hP
        hA hi hB hB' hAB hχ
    · exact ⟨A, hA, hi, hχ⟩
  obtain ⟨y, hy⟩ := exists_hasType hC hGd hB
  rw [h B hB y hy hk]
  exact hpow B hB hB' y hy χ hk

include hG hGd hdual hC hP hone hpair hν hred hmix

/-- **A character that lives at a local system** occurs in the value of a section. -/
theorem exists_section (hA : IsClosedPoint A) {χ : CentrePoints P →* kˣ}
    (hχ : ¬ D.IsKilledAt f (D.projector hZ χ) A) :
    ∃ N, IsPointSheaf D.LS (localSystemPoint f A).pt N ∧ ∃ v : D.unit ⟶ N,
      D.projector hZ χ ≫ ofSection v ≠ 0 := by
  have : Finite (CentrePoints P) := finite_centre hG hP
  by_cases hA' : IsAnisotropic A
  · obtain ⟨ψ, -, h, h₁⟩ := exists_character hG hGd hdual hC hP hone hpair hν hA' fun h₀ =>
      hχ fun N hN i a => by rw [h₀ N hN i a, Limits.comp_zero]
    rwa [h₁ χ hχ]
  have hu : HasUnitAt D.e f A := by
    by_cases hi : A.IsIrreducible
    · simp only [IsAnisotropic, hA, true_and, not_forall] at hA'
      obtain ⟨B, hB, hAB, hB'⟩ := hA'
      exact hmix A B hA hi hB hB' hAB
    · exact hred A hA.isField hi
  obtain ⟨N, hN⟩ := exists_isPointSheaf hGd D (f := f) A
  obtain ⟨i, a, ha⟩ := D.exists_comp_ne_zero hGd (D.projector_comp_self hZ χ) hχ hN
  obtain rfl : i = 0 := by_contra fun hi => ha (by
    rw [(finrank_value_of_hasUnitAt hG hGd D hA hN hu).2 i hi a, Limits.comp_zero])
  obtain ⟨G, adj, j⟩ := id hN
  obtain ⟨v, hv⟩ := (D.e.map_bijective_of_iso (Iso.refl D.unit) ((shiftFunctorZero _ ℤ).app N)
    (hu _ ⟨G, adj, _, j⟩ 0)).2 (a ≫ (shiftFunctorZero D.Crystals ℤ).hom.app _)
  exact ⟨N, hN, v, by rwa [ofSection, hv, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]⟩

include hfin hpow

/-- **A class without reducible members** has a member with maps from the vacuum object, if faithful
characters of the centre occur in the vacuum object. -/
theorem exists_not_hasNoMapsAt (hf : IsLocalSystemDictionary D.η f)
    (hne : ∀ χ : CentrePoints P →* kˣ, Function.Injective χ → D.projector hZ χ ≠ 0)
    (hA : IsAnisotropic A) :
    ∃ B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      IsClosedPoint B ∧ A.toBunPoint.SameClass B.toBunPoint ∧ ¬ D.HasNoMapsAt f B := by
  have : Finite (CentrePoints P) := finite_centre hG hP
  have := _root_.MainEquivalence.finite_quotient_simpleRoots hG P hP
  have key (χ : CentrePoints P →* kˣ) (hχ : Function.Injective χ) :=
    exists_not_isKilledAt hGd hf hfin hred (D.projector_comp_self hZ χ) (hne χ hχ)
  have pair {B E : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
      (hB : IsClosedPoint B) (hE : IsClosedPoint E) {y w : Λ} (hy : HasType b B y)
      (hw : HasType b E w) {χ ψ : CentrePoints P →* kˣ}
      (hχ : ¬ D.IsKilledAt f (D.projector hZ χ) B) (hψ : ¬ D.IsKilledAt f (D.projector hZ ψ) E)
      (hi : Function.Injective ψ) :
      ∃ n : ℤ, centreCharacter P y = χ ^ n ∧ centreCharacter P w = ψ ^ n :=
    let ⟨N, hN, v, hv⟩ := exists_section hG hGd hdual hC hP hone hpair hν hred hmix hE hψ
    hpair B E hB hE y w hy hw χ ψ hχ hi N hN v hv
  obtain ⟨x, hx⟩ := exists_hasType hC hGd hA.1
  have hx' : Function.Injective (centreCharacter P x) :=
    hx.injective hC hG hGd hdual hν hP hA.1 hA.2
  -- the type `x` and the type `y` of a local system at which it lives are powers of each other
  obtain ⟨B, hB, hBx⟩ := key _ hx'
  obtain ⟨y, hy⟩ := exists_hasType hC hGd hB
  obtain ⟨n, hn⟩ := hone B hB y hy _ hBx
  obtain ⟨r, hr⟩ := exists_eq_centreCharacter_zpow_of_not_isKilledAt hG hGd hdual hC hP hfin hred
    hmix hpow hB hy hn hBx fun B' hB' y' hy' h => by
      obtain ⟨_, h₁, h₂⟩ := pair hB hB' hy hy' hBx h hx'
      rw [h₁, h₂]
  have e (z) : centreCharacter P x z = centreCharacter P y z ^ r := DFunLike.congr_fun hr z
  have e' (z) : centreCharacter P y z = centreCharacter P x z ^ n := DFunLike.congr_fun hn z
  -- so a power of `x` is faithful and lives at a local system of the type `x`
  have hr' : Function.Injective (centreCharacter P x ^ r) := fun z w h => hx' (by
    have h : centreCharacter P x z ^ r = centreCharacter P x w ^ r := h
    rw [e, e w, e', e', ← zpow_mul, mul_comm, zpow_mul, h, ← zpow_mul, mul_comm, zpow_mul])
  obtain ⟨E, hE, hEx⟩ := key _ hr'
  obtain ⟨w, hw⟩ := exists_hasType hC hGd hE
  obtain ⟨l, hl, hl'⟩ := pair hB hE hy hw hBx hEx hr'
  have h : centreCharacter P x = centreCharacter P w ^ (1 : ℤ) := MonoidHom.ext fun z => by
    have e₁ : centreCharacter P y z = centreCharacter P x z ^ l := DFunLike.congr_fun hl z
    have e₂ : centreCharacter P w z = (centreCharacter P x z ^ r) ^ l := DFunLike.congr_fun hl' z
    rw [MonoidHom.zpow_apply, zpow_one, e₂, ← zpow_mul, mul_comm, zpow_mul, ← e₁, ← e]
  exact ⟨E, hE, hx.sameClass hC hGd hdual hP hA.1 hE hw (QuotientAddGroup.eq_iff_sub_mem.2
    (by simpa using centreCharacter_eq_zpow_iff.1 h)),
    fun h₀ => hEx fun N hN i a => by rw [h₀ N hN i a, Limits.comp_zero]⟩

end LanglandsDatum

end SatakeTheory.MainEquivalence

end
