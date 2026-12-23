import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.OpenPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ProProjective
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleLifts
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalFamily
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenChartValues
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Devissage

/-!
# Extending maps of crystals from an affine open

Let two affine opens `W₀`, `W₁` cover a smooth separated scheme of finite type and meet in the locus
where a function `s` on `W₁` is invertible. A map over `W₀` from the crystal of the D-module of
operators, with zeros or poles along the zeros of `s`, to a crystal extends to the scheme after the
order of the zeros grows.

## Main results

* `SatakeTheory.CoarseFunctor.exists_extension_of_adjunction`: extension in triangulated categories.
* `SatakeTheory.CoarseFunctor.exists_map_comp_eq_zero_of_isZero`: maps to crystals that vanish on the
  open.

-/

universe w u

open AlgebraicGeometry CategoryTheory InfinityCat Limits Opposite Pretriangulated SSet Simplicial
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory.CoarseFunctor

-- the order of `ℤ` as in the files on systems of D-modules
attribute [local instance high] SemilatticeInf.toPartialOrder

/-- **Extension along an exact localisation.** Let an exact functor have a fully faithful right
adjoint. If maps from the terms of a system to the objects that it kills vanish on a lower term,
then maps between its values out of the system extend from a lower term. -/
theorem exists_extension_of_adjunction {C D : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.Full] [R.Faithful]
    (hL : IsExactFunctor L) (P : ℤ ⥤ C)
    (hP : ∀ Z, IsZero (L.obj Z) → ∀ (n : ℤ) (f : P.obj n ⟶ Z),
      ∃ (m : ℤ) (h : m ≤ n), P.map (homOfLE h) ≫ f = 0)
    {n : ℤ} {K : C} (v : L.obj (P.obj n) ⟶ L.obj K) :
    ∃ (m : ℤ) (h : m ≤ n) (φ : P.obj m ⟶ K), L.map φ = L.map (P.map (homOfLE h)) ≫ v := by
  obtain ⟨Z, c, d, hT⟩ := distinguished_cocone_triangle (adj.unit.app K)
  have hi : IsIso (L.map (adj.unit.app K)) := by
    have : IsIso (L.map (adj.unit.app K) ≫ adj.counit.app (L.obj K)) :=
      (congrArg (fun f => IsIso f) (adj.left_triangle_components K)).mpr (IsIso.id _)
    exact IsIso.of_isIso_comp_right _ (adj.counit.app (L.obj K))
  obtain ⟨δ, h⟩ := hL _ hT
  obtain ⟨m, h, e⟩ := hP Z (Triangle.isZero₃_of_isIso₁ _ h hi) n (adj.homEquiv _ _ v ≫ c)
  obtain ⟨φ, hφ⟩ : ∃ φ : P.obj m ⟶ K,
      P.map (homOfLE h) ≫ adj.homEquiv _ _ v = φ ≫ adj.unit.app K :=
    Triangle.coyoneda_exact₂ _ hT _ ((Category.assoc _ _ _).trans e)
  refine ⟨m, h, φ, (adj.homEquiv _ _).injective ?_⟩
  rw [adj.homEquiv_naturality_left, hφ, adj.homEquiv_unit, ← adj.unit_naturality]

/-- Maps from a pro-projective system to a complex, seen through an equivalence of the derived
category, vanish on a lower term if the maps to its cohomology do. -/
theorem exists_map_comp_eq_zero_of_iso {A C : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] [Category* C] [Preadditive C] {E : DerivedCategory A ⥤ C}
    [E.IsEquivalence] (P : ℤ ⥤ A)
    (hP : ∀ (n : ℤ) {Q : A} (q : Q ⟶ P.obj n), Epi q →
      ∃ (m : ℤ) (h : m ≤ n) (l : P.obj m ⟶ Q), l ≫ q = P.map (homOfLE h))
    {Z : DerivedCategory A} {K : C} (i : E.obj Z ≅ K)
    (hZ : ∀ (n : ℤ) (f : P.obj n ⟶ (DerivedCategory.homologyFunctor A 0).obj Z),
      ∃ (m : ℤ) (h : m ≤ n), P.map (homOfLE h) ≫ f = 0)
    {n : ℤ} (f : E.obj ((DerivedCategory.singleFunctor A 0).obj (P.obj n)) ⟶ K) :
    ∃ (m : ℤ) (h : m ≤ n),
      E.map ((DerivedCategory.singleFunctor A 0).map (P.map (homOfLE h))) ≫ f = 0 := by
  obtain ⟨m, h, e⟩ := exists_map_comp_eq_zero_of_lifts P hP hZ (E.preimage (f ≫ i.inv))
  refine ⟨m, h, ?_⟩
  rw [← cancel_mono i.inv, zero_comp, Category.assoc, ← E.map_preimage (f ≫ i.inv), ← E.map_comp, e,
    E.map_zero]

/-- A crystal with zero restriction to an open part has no homology at its charts. -/
theorem vanishesOn_of_isZero {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
    {F : (QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : IsZero ((sheafPullback (openDeRham W)).obj (hoObj F))) : VanishesOn W F := by
  intro c _ _ hc n
  obtain ⟨q, hq, -⟩ := openOver_lift W c.2 hc
  let j := (Scheme.schemePoints (CommRingCat.of k)).map (openι W)
  let c' : ReductionPoint (openOver W) := ⟨c.1, q⟩
  have e : c = (ReductionPoint.map (openι W)).obj c' := Sigma.ext rfl (heq_of_eq hq.symm)
  have h := valueTuple_pullback_deRhamMap (ClassicalPrestack.ofFunctorMap j) F
    ((ofReductionPoint _).obj c')
  rw [e, ← Functor.comp_obj, map_ofReductionPoint, Functor.comp_obj, ← h]
  exact (Tori.isZero_iff_forall_homologyVanishes _).1 hF _ n

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k] (X : (smoothSeparatedFiniteType k).FullSubcategory)
  [X.obj.left.IsSeparated] [HasDerivedCategory.{w} (DModule X.obj)]
  {E : DerivedCategory (DModule X.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : IsCrystalComparison X E)
  {W₀ W₁ : X.obj.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
  (hW : W₀ ⊔ W₁ = ⊤) {s : Γ(X.obj.left, W₁)} (hs : X.obj.left.basicOpen s = W₀ ⊓ W₁)

include hW

/-- **Maps from the crystals of operators with zeros outside an affine open** to a crystal that
vanishes on this open are zero when the order of the zeros grows. -/
theorem exists_map_comp_eq_zero_of_isZero
    {E : DerivedCategory (DModule X.obj) ⥤
      StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
    (hE : IsCrystalComparison X E)
    {K : StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
    (hK : IsZero ((sheafPullback (openDeRham W₀)).obj K)) {n : ℤ}
    (f : E.obj ((DerivedCategory.singleFunctor _ 0).obj ((poleModules hs.ge h₀ h₁).obj n)) ⟶ K) :
    ∃ (m : ℤ) (h : m ≤ n), E.map ((DerivedCategory.singleFunctor _ 0).map
      ((poleModules hs.ge h₀ h₁).map (homOfLE h))) ≫ f = 0 := by
  have : E.IsEquivalence := hE.isEquivalence
  let i : E.obj (E.objPreimage K) ≅ K := E.objObjPreimageIso K
  exact exists_map_comp_eq_zero_of_iso (poleModules hs.ge h₀ h₁)
    (fun n _ q hq => exists_poleModules_lift h₀ h₁ hW hs n q hq) i
    (fun n f => exists_poleModules_map_comp_eq_zero h₀ h₁ hW hs
      ((hE.vanishesOn_iff i W₀).1 (vanishesOn_of_isZero hK) 0 W₀ h₀ le_rfl) n f) f

end SatakeTheory.CoarseFunctor

end
