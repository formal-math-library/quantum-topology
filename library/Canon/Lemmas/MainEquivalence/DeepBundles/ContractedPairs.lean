import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Trivialisations
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.Reduction.SmoothBundle

/-!
# Paths between isomorphisms of bundles

Two bundles of a subgroup have induced bundles over one algebra `A`. If each isomorphism of these is
joined to one of the bundles of the subgroup by a family over `A[t]`, so are the maps of bundles.

## Main results

* `MainEquivalence.exists_iso_induced`: bundles over an induced bundle.
* `MainEquivalence.exists_contractedPair_of_forall`: contractions of families on the charts give
  contractions of bundles.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry HopfAlgebra TensorProduct Opposite
open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace LanglandsSpectral

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {π : L →ₐc[k] H} {C : TwoChartCurve k} {R : CommAlgCat.{u} k}

/-- A map along a map of groups over the identity is a reduction. -/
theorem ChartFamily.MapAlong.exists_familyAlong_eq
    {T : TwoChartTorsor L C R} {U : TwoChartTorsor H C R}
    (κ : ChartFamily.MapAlong π ⟨R, T⟩ ⟨R, U⟩) (h : κ.base = 𝟙 _) :
    ∃ q : FamilyAlong π T U, q.hom₀.toAlgHom = κ.map.hom₀.toAlgHom ∧
      q.hom₁.toAlgHom = κ.map.hom₁.toAlgHom := by
  obtain ⟨f, κ⟩ := κ
  obtain rfl : f = 𝟙 R := h
  have key {A : Type u} [CommRing A] [Algebra k A] {V : AffineTorsor k L (R ⊗[k] A)}
      {W : AffineTorsor k H (R ⊗[k] A)}
      (w : HomAlong π (Algebra.TensorProduct.map (AlgHom.id k R) (AlgHom.id k A)) V W) :
      ∃ v : HomAlong π (AlgHom.id k (R ⊗[k] A)) V W, v.toAlgHom = w.toAlgHom :=
    ⟨⟨w.toAlgHom, w.coact_apply, fun b ↦ (w.map_algebraMap b).trans
      (congrArg _ (DFunLike.congr_fun Algebra.TensorProduct.map_id b))⟩, rfl⟩
  obtain ⟨q₀, h₀⟩ := key κ.hom₀
  obtain ⟨q₁, h₁⟩ := key κ.hom₁
  obtain ⟨q, h⟩ := key κ.hom
  exact ⟨⟨q₀, q₁, q, by rw [h, h₀]; exact κ.comm₀, by rw [h, h₁]; exact κ.comm₁⟩, h₀, h₁⟩

/-- A reduction followed by a map along a map of groups. -/
theorem FamilyHomAlong.exists_comp_eq {K : Type u} [CommRing K]
    [HopfAlgebra k K] {σ : H →ₐc[k] K} {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] {f : A →ₐ[k] B} {T : TwoChartTorsor L C A} {E : TwoChartTorsor H C A}
    {V : TwoChartTorsor K C B} (κ : FamilyHomAlong σ f E V) (e : FamilyAlong π T E) :
    ∃ μ : FamilyHomAlong (σ.comp π) f T V,
      μ.hom₀.toAlgHom = κ.hom₀.toAlgHom.comp e.hom₀.toAlgHom ∧
        μ.hom₁.toAlgHom = κ.hom₁.toAlgHom.comp e.hom₁.toAlgHom := by
  have key {B₁ B₂ : Type u} [CommRing B₁] [Algebra k B₁] [CommRing B₂] [Algebra k B₂]
      {ψ : B₁ →ₐ[k] B₂} {T' : AffineTorsor k L B₁} {E' : AffineTorsor k H B₁}
      {V' : AffineTorsor k K B₂} (v : HomAlong π (AlgHom.id k B₁) T' E') (w : HomAlong σ ψ E' V') :
      ∃ u : HomAlong (σ.comp π) ψ T' V', u.toAlgHom = w.toAlgHom.comp v.toAlgHom := by
    refine ⟨⟨w.toAlgHom.comp v.toAlgHom, fun a ↦ ?_, fun b ↦ ?_⟩, rfl⟩
    · rw [AlgHom.comp_apply, w.coact_apply, v.coact_apply]
      induction T'.coaction.coact a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x h => rfl
    · simp [v.map_algebraMap, w.map_algebraMap]
  obtain ⟨μ₀, h₀⟩ := key e.hom₀ κ.hom₀
  obtain ⟨μ₁, h₁⟩ := key e.hom₁ κ.hom₁
  obtain ⟨μ, h⟩ := key e.hom κ.hom
  refine ⟨⟨μ₀, μ₁, μ, ?_, ?_⟩, h₀, h₁⟩
  · rw [h, h₀, AlgHom.comp_assoc, e.comm₀, ← AlgHom.comp_assoc, κ.comm₀, AlgHom.comp_assoc]
  · rw [h, h₁, AlgHom.comp_assoc, e.comm₁, ← AlgHom.comp_assoc, κ.comm₁, AlgHom.comp_assoc]

end LanglandsSpectral

namespace MainEquivalence

section Induced

variable {k : CommRingCat.{u}} {X G G' : Over (Spec k)} [GrpObj G] [GrpObj G'] (π : G ⟶ G')
  [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- A map from an induced bundle is one from the base change of the bundle. -/
theorem exists_iso_induced {M : BunPoint X G} {y : BunPoint X G'}
    (v : (inducedFunctor X π).obj M ⟶ y) :
    ∃ (W : SchemeTorsor G (MonoidalCategory.tensorObj X ((algSpec k).obj (op y.algebra))))
      (w : M ⟶ ⟨y.algebra, W⟩) (z : y ≅ (inducedFunctor X π).obj ⟨y.algebra, W⟩),
      w.map = v.map ∧ z.hom.map = 𝟙 _ ∧ z.inv.map = 𝟙 _ ∧
        v ≫ z.hom = (inducedFunctor X π).map w := by
  let w : M ⟶ ⟨y.algebra,
      M.torsor.pullback (MonoidalCategory.whiskerLeft X ((algSpec k).map v.map.op))⟩ :=
    ⟨v.map, .ofPullback _ _⟩
  have key {A D E : BunPoint X G'} (m : A ⟶ D) (n : A ⟶ E) (g : D.algebra ⟶ E.algebra)
      (h : n.map = m.map ≫ g) : ∃! χ : D ⟶ E, χ.map = g ∧ m ≫ χ = n := by
    have : (BunPoint.toAlgebra X G').IsStronglyCocartesian m.map m :=
      BunPoint.isStronglyCocartesian m
    have : (BunPoint.toAlgebra X G').IsHomLift (m.map ≫ g) n :=
      h ▸ IsHomLift.map (BunPoint.toAlgebra X G') n
    obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := Functor.IsStronglyCocartesian.universal_property
      (BunPoint.toAlgebra X G') m.map m g (m.map ≫ g) rfl n
    exact ⟨χ, ⟨(@IsHomLift.eq_of_isHomLift _ _ _ _ (BunPoint.toAlgebra X G') _ _ g χ h₁).symm, h₂⟩,
      fun χ' h' ↦ hu χ' ⟨h'.1 ▸ IsHomLift.map (BunPoint.toAlgebra X G') χ', h'.2⟩⟩
  obtain ⟨z, ⟨hz, hvz⟩, -⟩ := key v ((inducedFunctor X π).map w) (𝟙 _) (Category.comp_id _).symm
  obtain ⟨z', ⟨hz', hvz'⟩, -⟩ := key ((inducedFunctor X π).map w) v (𝟙 _) (Category.comp_id _).symm
  refine ⟨_, w, ⟨z, z', ?_, ?_⟩, rfl, hz, hz', hvz⟩
  · refine (key v v (𝟙 _) (Category.comp_id _).symm).unique ⟨?_, ?_⟩ ⟨rfl, Category.comp_id _⟩
    · exact (congrArg₂ (· ≫ ·) hz hz').trans (Category.comp_id _)
    · rw [reassoc_of% hvz, hvz']
  · refine (key _ ((inducedFunctor X π).map w) (𝟙 _) (Category.comp_id _).symm).unique ⟨?_, ?_⟩
      ⟨rfl, Category.comp_id _⟩
    · exact (congrArg₂ (· ≫ ·) hz' hz).trans (Category.comp_id _)
    · rw [reassoc_of% hvz', hvz]

end Induced

section Pair

variable {k H L : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {π : L →ₐc[k] H} [IsAffineHom ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]

/-- A contraction of families gives one of bundles. -/
theorem exists_contractedPair_of_forall {M M' : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {y : BunPoint X ((Spec (.of L)).asOver (Spec (.of k)))}
    (v : (inducedFunctor X (groupMap π)).obj M ⟶ y)
    (v' : (inducedFunctor X (groupMap π)).obj M' ⟶ y)
    (h : ∀ {W W' : TwoChartTorsor H C.toTwoChartCurve y.algebra}
      (_ : TwoChartTorsor.Hom v.map.hom (restriction C M).family W)
      (_ : TwoChartTorsor.Hom v'.map.hom (restriction C M').family W')
      (q : FamilyAlong π (restriction C y).family W)
      (q' : FamilyAlong π (restriction C y).family W'),
      ∃ (b : TwoChartTorsor.Hom (AlgHom.id k y.algebra) W W')
        (V : TwoChartTorsor H C.toTwoChartCurve (Polynomial y.algebra))
        (c : TwoChartTorsor.Hom Polynomial.CAlgHom W' V)
        (a₀ : TwoChartTorsor.Hom ((Polynomial.aeval (0 : y.algebra)).restrictScalars k) V W')
        (a₁ : TwoChartTorsor.Hom ((Polynomial.aeval (1 : y.algebra)).restrictScalars k) V W')
        (κ : FamilyHomAlong π Polynomial.CAlgHom (restriction C y).family V),
        (a₁.map₀.comp c.map₀ = AlgHom.id k _ ∧ a₁.map₁.comp c.map₁ = AlgHom.id k _) ∧
        (a₀.map₀.comp κ.hom₀.toAlgHom = b.map₀.comp q.hom₀.toAlgHom ∧
          a₀.map₁.comp κ.hom₁.toAlgHom = b.map₁.comp q.hom₁.toAlgHom) ∧
        a₁.map₀.comp κ.hom₀.toAlgHom = q'.hom₀.toAlgHom ∧
          a₁.map₁.comp κ.hom₁.toAlgHom = q'.hom₁.toAlgHom) :
    ∃ (P Q : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      (j : P.algebra ≃ₐ[k] Polynomial y.algebra) (i : Q.algebra ≃ₐ[k] y.algebra)
      (f : (inducedFunctor X (groupMap π)).obj M ⟶ (inducedFunctor X (groupMap π)).obj P)
      (f' : M' ⟶ P) (a₁ : (inducedFunctor X (groupMap π)).obj P ⟶ y)
      (a₀ : P ⟶ Q) (g : M ⟶ Q),
      f ≫ a₁ = v ∧ (inducedFunctor X (groupMap π)).map f' ≫ a₁ = v' ∧
      f ≫ (inducedFunctor X (groupMap π)).map a₀ = (inducedFunctor X (groupMap π)).map g ∧
      (∀ x, j (f.map.hom x) = Polynomial.C (v.map.hom x)) ∧
      (∀ x, j (f'.map.hom x) = Polynomial.C (v'.map.hom x)) ∧
      (∀ x, a₁.map.hom x = (j x).eval 1) ∧ ∀ x, i (a₀.map.hom x) = (j x).eval 0 := by
  obtain ⟨W, w, z, hw, hz, hz', hv⟩ := exists_iso_induced (groupMap π) v
  obtain ⟨W', w', z', hw', hz₁, hz₁', hv'⟩ := exists_iso_induced (groupMap π) v'
  let A := restriction C y
  let B := restriction C (⟨y.algebra, W⟩ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))
  let B' := restriction C (⟨y.algebra, W'⟩ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))
  obtain ⟨κ₁, hκ₁⟩ := exists_isRestrictionAlong A B z.hom
  obtain ⟨κ₂, hκ₂⟩ := exists_isRestrictionAlong A B' z'.hom
  obtain ⟨q, hq₀, hq₁⟩ := κ₁.exists_familyAlong_eq (hκ₁.base.trans hz)
  obtain ⟨q', hq₂, hq₃⟩ := κ₂.exists_familyAlong_eq (hκ₂.base.trans hz₁)
  obtain ⟨b, V, c, a₀, a₁, κ, ⟨e₀, e₁⟩, ⟨e₂, e₃⟩, e₄, e₅⟩ := h (hw ▸ (restriction C M).hom B w)
    (hw' ▸ (restriction C M').hom B' w') q q'
  obtain ⟨E, q₀, q₁, hV⟩ := exists_isRealisation_torsor V
  let P : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k (Polynomial y.algebra), E⟩
  let D : Restriction C P := ⟨V, q₀, q₁, hV⟩
  obtain ⟨ρ, hρ⟩ :=
    exists_isRestrictionAlong_of_mapAlong A D ⟨CommAlgCat.ofHom Polynomial.CAlgHom, κ⟩
  obtain ⟨tc, hc⟩ := B'.exists_hom_eq D (f := CommAlgCat.ofHom Polynomial.CAlgHom) c
  obtain ⟨t₀, h₀⟩ := D.exists_hom_eq B'
    (f := CommAlgCat.ofHom ((Polynomial.aeval (0 : y.algebra)).restrictScalars k)) a₀
  obtain ⟨t₁, h₁⟩ := D.exists_hom_eq B'
    (f := CommAlgCat.ofHom ((Polynomial.aeval (1 : y.algebra)).restrictScalars k)) a₁
  obtain ⟨tb, hb⟩ := B.exists_hom_eq B' (f := 𝟙 _) b
  let N : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨y.algebra, W'⟩
  let fc : N ⟶ P := ⟨_, tc⟩
  let f₀ : P ⟶ N := ⟨_, t₀⟩
  let f₁ : P ⟶ N := ⟨_, t₁⟩
  let fb : (⟨y.algebra, W⟩ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ N := ⟨𝟙 _, tb⟩
  have hp (s : y.algebra) : CommAlgCat.ofHom Polynomial.CAlgHom ≫
      CommAlgCat.ofHom ((Polynomial.aeval s).restrictScalars k) = 𝟙 y.algebra :=
    CommAlgCat.hom_ext (AlgHom.ext fun a ↦ Polynomial.aeval_C s a)
  have k₁ : ρ ≫ (inducedFunctor X (groupMap π)).map f₁ = z'.hom := by
    refine (hρ.comp (B' := B') f₁).left_unique ?_
    convert hκ₂ using 1
    rw [h₁]
    exact ChartFamily.MapAlong.ext_of_eq ((hp 1).trans (hκ₂.base.trans hz₁).symm)
      (e₄.trans hq₂) (e₅.trans hq₃)
  have k₀ : ρ ≫ (inducedFunctor X (groupMap π)).map f₀ =
      z.hom ≫ (inducedFunctor X (groupMap π)).map fb := by
    refine (hρ.comp (B' := B') f₀).left_unique ?_
    convert hκ₁.comp (B' := B') fb using 1
    rw [h₀, hb]
    exact ChartFamily.MapAlong.ext_of_eq
      ((hp 0).trans (congrArg (· ≫ 𝟙 _) (hκ₁.base.trans hz)).symm)
      (e₂.trans (congrArg _ hq₀)) (e₃.trans (congrArg _ hq₁))
  have kc : fc ≫ f₁ = 𝟙 N := by
    refine SatakeTheory.CoarseFunctor.Presentation.Restriction.eq_of_maps_eq B' B' (hp 1) ?_
    rw [B'.hom_comp D B' fc f₁, B'.hom_id]
    refine TwoChartTorsor.Hom.maps_ext (congrArg CommAlgCat.Hom.hom (hp 1))
      (fun a ↦ (DFunLike.congr_fun ?_ a).trans (DFunLike.congr_fun e₀ a))
      fun a ↦ (DFunLike.congr_fun ?_ a).trans (DFunLike.congr_fun e₁ a)
    · exact congrArg₂ AlgHom.comp (congrArg TwoChartTorsor.Hom.map₀ h₁)
        (congrArg TwoChartTorsor.Hom.map₀ hc)
    · exact congrArg₂ AlgHom.comp (congrArg TwoChartTorsor.Hom.map₁ h₁)
        (congrArg TwoChartTorsor.Hom.map₁ hc)
  refine ⟨P, N, .refl, .refl, v ≫ ρ, w' ≫ fc, (inducedFunctor X (groupMap π)).map f₁ ≫ z'.inv, f₀,
    w ≫ fb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% k₁, Iso.hom_inv_id, Category.comp_id]
  · rw [← Functor.map_comp_assoc, Category.assoc, kc, Category.comp_id, ← hv', Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, k₀, reassoc_of% hv, Functor.map_comp]
  · exact fun x ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hρ.base.symm) (v.map.hom x)
  · exact fun x ↦ congrArg Polynomial.C (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hw') x)
  · exact fun x ↦ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hz₁') _).trans
      (congrFun (Polynomial.coe_aeval_eq_eval (1 : y.algebra)) x)
  · exact fun x ↦ congrFun (Polynomial.coe_aeval_eq_eval (0 : y.algebra)) x

end Pair

end MainEquivalence

end
