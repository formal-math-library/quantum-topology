import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartSign
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartSubobjects
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.HalfTwistedTStructure
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Quotients of crystals with support in a chart

Let `N` be a half-twisted crystal in the heart on the stack of bundles, and `b` a chart of the gerbe
of square roots. A quotient of the module of `N` on `b` with support in a closed subset comes from a
quotient of `N` if the diagonal and minus the diagonal meet all components of the inverse image of
this subset in the self-intersection of the chart.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_quotient_of_map`: crystals on a gerbe of square roots.
* `SatakeTheory.MainEquivalence.exists_quotient_halfTwisted`: half-twisted crystals on the stack of
  bundles.
* `SatakeTheory.MainEquivalence.exists_quotient_cohomology`: the same for cohomology modules.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite Limits
open Pretriangulated Triangulated
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Frame LanglandsStatement

/-- Smooth ring maps preserve radical ideals. -/
theorem RingHom.Smooth.isRadical_map {A B : Type u} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : f.Smooth) {I : Ideal A} (hI : I.IsRadical) : (I.map f).IsRadical := by
  algebraize [f]
  have : IsReduced (A ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).1 hI
  have := SatakeTheory.isReduced_of_smooth (A ⧸ I) (TensorProduct A (A ⧸ I) B)
  exact (Ideal.isRadical_iff_quotient_reduced _).2 (isReduced_of_injective
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I)
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).injective)

/-- Quotients in the heart lift along a functor that lifts triangles in the heart. -/
theorem CategoryTheory.Triangulated.TStructure.exists_quotient_lift {C D : Type*} [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] {E : C ⥤ D} {t : TStructure C} {t' : TStructure D}
    {N : C}
    (h : ∀ (K J) (i : K ⟶ E.obj N) (q : E.obj N ⟶ J) (δ : J ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk i q δ ∈ distTriang D → t'.IsLE K 0 → t'.IsGE K 0 → t'.IsLE J 0 → t'.IsGE J 0 →
        ∃ (K' J' : C) (i' : K' ⟶ N) (q' : N ⟶ J') (δ' : J' ⟶ K'⟦(1 : ℤ)⟧) (j : E.obj J' ≅ J),
          Triangle.mk i' q' δ' ∈ distTriang C ∧ t.IsLE K' 0 ∧ t.IsGE K' 0 ∧ t.IsLE J' 0 ∧
            t.IsGE J' 0 ∧ E.map q' ≫ j.hom = q)
    {R : Type*} [Ring R] (T : D ⥤ ModuleCat R) {P : T.obj (E.obj N) → Prop}
    (h' : ∃ (K J : D) (i : K ⟶ E.obj N) (q : E.obj N ⟶ J) (δ : J ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk i q δ ∈ distTriang D ∧ t'.IsLE K 0 ∧ t'.IsGE K 0 ∧ t'.IsLE J 0 ∧ t'.IsGE J 0 ∧
        ∀ x, (T.map q).hom x = 0 ↔ P x) :
    ∃ (K J : C) (i : K ⟶ N) (q : N ⟶ J) (δ : J ⟶ K⟦(1 : ℤ)⟧), Triangle.mk i q δ ∈ distTriang C ∧
      t.IsLE K 0 ∧ t.IsGE K 0 ∧ t.IsLE J 0 ∧ t.IsGE J 0 ∧
        ∀ x, (T.map (E.map q)).hom x = 0 ↔ P x := by
  obtain ⟨K, J, i, q, δ, hT, hK, hK', hJ, hJ', hx⟩ := h'
  obtain ⟨K', J', i', q', δ', j, hT', h₁, h₂, h₃, h₄, rfl⟩ := h K J i q δ hT hK hK' hJ hJ'
  refine ⟨K', J', i', q', δ', hT', h₁, h₂, h₃, h₄, fun x => Iff.trans ?_ (hx x)⟩
  rw [T.map_comp]
  exact (_root_.map_eq_zero_iff _ (T.mapIso j).toLinearEquiv.injective).symm

namespace SatakeTheory.MainEquivalence

open AlgebraicGeometry ClassicalLanglands SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Triangles of crystals on the gerbe with a half-twisted middle term are half-twisted. -/
theorem exists_triangle_halfTwisted (hG : HopfAlgebra.IsReductive k H)
    {L : StackLine (bunStack X (hopfGroup k H))} (t : TStructure (HoHalfTwisted L))
    (ht : ∀ n N,
      (t.le n N ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m > n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N))) ∧
      (t.ge n N ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m < n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N)))) :
    ∃ t' : TStructure (StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)),
      (∀ n F, (t'.le n F ↔ ∀ (w : (squareRootGerbe L).obj)
            [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
          (squareRootGerbe L).HasInfinitesimalLifting w →
            ∀ m > n, IsZero ((chartCohomology w m).obj F)) ∧
        (t'.ge n F ↔ ∀ (w : (squareRootGerbe L).obj)
            [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
          (squareRootGerbe L).HasInfinitesimalLifting w →
            ∀ m < n, IsZero ((chartCohomology w m).obj F))) ∧
      ∀ (N : HoHalfTwisted L) (K J) (i : K ⟶ (onGerbe L).obj N) (q : (onGerbe L).obj N ⟶ J)
        (δ : J ⟶ K⟦(1 : ℤ)⟧), Triangle.mk i q δ ∈ distTriang _ → t'.IsLE K 0 → t'.IsGE K 0 →
        t'.IsLE J 0 → t'.IsGE J 0 →
        ∃ (K' J' : HoHalfTwisted L) (i' : K' ⟶ N) (q' : N ⟶ J') (δ' : J' ⟶ K'⟦(1 : ℤ)⟧)
          (j : (onGerbe L).obj J' ≅ J), Triangle.mk i' q' δ' ∈ distTriang _ ∧ t.IsLE K' 0 ∧
            t.IsGE K' 0 ∧ t.IsLE J' 0 ∧ t.IsGE J' 0 ∧ (onGerbe L).map q' ≫ j.hom = q := by
  have hA := isStableCategory_halfTwisted L
  have hB := Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham
  have := hA.quasicategory
  have := hB.quasicategory
  obtain ⟨Λ, a, h, ha⟩ := Vanishing.exists_coordinateAtlas hG L
  have (l : Λ) := (h l).2.1
  obtain ⟨t', ht'⟩ := exists_tStructure_chartCohomology a (fun x _ p => by
    obtain ⟨b, m, hm, hp, l, hl⟩ := ha x p
    exact ⟨l, b, m, hl, hm, hp⟩)
    (ClassicalPrestack.hasFibreProducts_squareRootGerbe_bunStack L) fun l => (h l).1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hA) (hD := hB)
    (preservesSmallColimits_halfTwisted_ι L)
  obtain ⟨_, _⟩ : (onGerbe L).Full ∧ (onGerbe L).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  refine ⟨t', ht', fun N K J i q δ hT hK hK' hJ hJ' => ?_⟩
  let c : CatCenter (StableHomotopy hB) := (squareRootGerbe L).hoCentre (gerbeCentre L)
  have h₁ (A : HoHalfTwisted L) : c.app ((onGerbe L).obj A) = -𝟙 _ := by
    obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective A
    let _ := InfinityCat.hoPreadditive hB
    exact (mem_halfTwisted_iff_involution L x.1).1 x.2
  have h₂ (N : StableHomotopy hB) (hN : c.app N = -𝟙 N) :
      ∃ A, Nonempty ((onGerbe L).obj A ≅ N) := by
    obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective N
    let _ := InfinityCat.hoPreadditive hB
    exact ⟨SSet.hoObj ⟨x, (mem_halfTwisted_iff_involution L x).2 hN⟩, ⟨Iso.refl _⟩⟩
  have hle (n A) : t.le n A ↔ t'.le n ((onGerbe L).obj A) := (ht n A).1.trans (ht' n _).1.symm
  have hge (n A) : t.ge n A ↔ t'.ge n ((onGerbe L).obj A) := (ht n A).2.trans (ht' n _).2.symm
  obtain ⟨K', J', l, j, i', q', δ', h, hq⟩ :=
    TStructure.exists_triangle_of_negated t' c (onGerbe L) h₁ h₂ hK hJ' hT
  exact ⟨K', J', i', q', δ', j, h, ⟨(hle 0 K').2 ((t'.le 0).prop_of_iso l.symm hK.le)⟩,
    ⟨(hge 0 K').2 ((t'.ge 0).prop_of_iso l.symm hK'.ge)⟩,
    ⟨(hle 0 J').2 ((t'.le 0).prop_of_iso j.symm hJ.le)⟩,
    ⟨(hge 0 J').2 ((t'.ge 0).prop_of_iso j.symm hJ'.ge)⟩, hq⟩

end SatakeTheory.MainEquivalence

attribute [local instance] SmoothCrystals.functionsModule

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- The pullbacks of a map along two equal maps of charts agree. -/
theorem exists_chartPull_comp_eq {b c : X.obj} {g g' : b ⟶ c} (h : g = g')
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} {W : ChartCrystal b}
    (f : (toChart b).obj F ⟶ W) :
    ∃ θ : (chartPull g').obj W ⟶ (chartPull g).obj W, (chartPull g').map f ≫ θ =
      eqToHom (Functor.congr_obj (toChart_chartPull_eq g g') F) ≫ (chartPull g).map f := by
  subst h
  exact ⟨𝟙 _, by simp⟩

/-- The pullbacks of a map out of a half-twisted crystal along the identity and along minus one
agree. -/
theorem exists_chartPull_eq {L : StackLine X} {b : (squareRootGerbe L).obj} {g g' : b ⟶ b}
    (hg : g = 𝟙 b) (hg' : g' = 𝟙 b ∨ g' = (gerbeNeg L).hom.app b)
    {N : StableHomotopy (isStableCategory_halfTwisted L)} {W : ChartCrystal b}
    (f : (toChart b).obj ((StableHomotopy.map _ _ (halfTwisted L).ι).obj N) ⟶ W) :
    ∃ θ : (chartPull g').obj W ⟶ (chartPull g).obj W, (chartPull g').map f ≫ θ =
      eqToHom (Functor.congr_obj (toChart_chartPull_eq g g') _) ≫ (chartPull g).map f := by
  obtain h | rfl := hg'
  · exact exists_chartPull_comp_eq (hg.trans h.symm) f
  · subst hg
    obtain ⟨θ, hθ⟩ := exists_chartPull_gerbeNeg L b N
    refine ⟨θ.app W ≫ eqToHom (Functor.congr_obj (chartPull_id b).symm W), ?_⟩
    rw [← Category.assoc, θ.naturality f, hθ, Functor.congr_hom (chartPull_id b) f]
    simp

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {b c : X.obj} [Algebra.Smooth k (X.p.obj b)] [Algebra.Smooth k (X.p.obj c)]
  (hl : X.HasInfinitesimalLifting b)
  (t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)))
  (ht : ∀ n F, (t.le n F ↔ ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)],
      X.HasInfinitesimalLifting w → ∀ m > n, IsZero ((chartCohomology w m).obj F)) ∧
    (t.ge n F ↔ ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)],
      X.HasInfinitesimalLifting w → ∀ m < n, IsZero ((chartCohomology w m).obj F)))
  {F : StableHomotopy (isStableCategory_qcoh X.deRham)} [t.IsLE F 0] [t.IsGE F 0]

include hl ht in
/-- Maps of modules on a chart are maps of crystals. -/
theorem exists_chartMap {M : ModuleCat.{u} (differentialOperators k (X.p.obj b))}
    (r : (chartValues b).obj ((toChart b).obj F) ⟶ M) :
    ∃ (W : ChartCrystal b)
      (_ : (chartOperators b).obj W ≅ (DerivedCategory.singleFunctor _ 0).obj M)
      (f : (toChart b).obj F ⟶ W), ∀ x, ((chartValues b).map f).hom x = 0 ↔ r.hom x = 0 := by
  obtain ⟨_, _⟩ := isGE_isLE_chartOperators hl t ht (F := F)
  obtain ⟨f, hf⟩ := DerivedCategory.exists_map_of_homology r
  obtain ⟨W, j, f', h⟩ := (chartOperators b).exists_lift_map (DerivedCategory.homologyFunctor _ 0) f
  exact ⟨W, j, f', fun x => (h x).trans (hf x)⟩

section Gerbe

variable {L : StackLine X} {b c : (squareRootGerbe L).obj}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj b)]
  [Algebra.Smooth k ((squareRootGerbe L).p.obj c)]

/-- **Quotients of modules with support in a closed subset** of a chart come from quotients of
half-twisted crystals if the diagonal and minus the diagonal meet all components of the inverse
image of the subset in the self-intersection of the chart. -/
theorem exists_quotient_of_map (hl : (squareRootGerbe L).HasInfinitesimalLifting b)
    (hb : ∀ x : (squareRootGerbe L).obj, ∃ (c : (squareRootGerbe L).obj) (m : x ⟶ c) (n : b ⟶ c),
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : (squareRootGerbe L).obj} (f : x ⟶ y) (g : b ⟶ y),
          ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (t : TStructure (StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)))
    (ht : ∀ n F, (t.le n F ↔ ∀ (w : (squareRootGerbe L).obj)
          [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m > n, IsZero ((chartCohomology w m).obj F)) ∧
      (t.ge n F ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m < n, IsZero ((chartCohomology w m).obj F)))
    {m n : b ⟶ c} (hc : ∀ {y : (squareRootGerbe L).obj} (f g : b ⟶ y),
      ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (hm : ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth)
    (hn : ((squareRootGerbe L).p.map n).hom.toRingHom.Smooth)
    {I : Ideal ((squareRootGerbe L).p.obj b)} (hI : I.IsRadical)
    (hE : ∀ q ∈ (I.map ((squareRootGerbe L).p.map m).hom).minimalPrimes, ∃ e : c ⟶ b,
      m ≫ e = 𝟙 b ∧ (n ≫ e = 𝟙 b ∨ n ≫ e = (gerbeNeg L).hom.app b) ∧
        q ⊔ RingHom.ker ((squareRootGerbe L).p.map e).hom ≠ ⊤)
    {N : StableHomotopy (isStableCategory_halfTwisted L)}
    [t.IsLE ((StableHomotopy.map _ _ (halfTwisted L).ι).obj N) 0]
    [t.IsGE ((StableHomotopy.map _ _ (halfTwisted L).ι).obj N) 0]
    {M : ModuleCat.{u} (differentialOperators k ((squareRootGerbe L).p.obj b))}
    (hM : ∀ x : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0) {ι : Type*}
    (ψ : Submodule.torsionBySet ((squareRootGerbe L).p.obj b) M I →ₗ[(squareRootGerbe L).p.obj b]
      ι →₀ (squareRootGerbe L).p.obj b ⧸ I) (hψ : Function.Injective ψ)
    (r : (chartValues b).obj ((toChart b).obj ((StableHomotopy.map _ _ (halfTwisted L).ι).obj N)) ⟶
      M) :
    ∃ (K J : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham))
      (i : K ⟶ (StableHomotopy.map _ _ (halfTwisted L).ι).obj N)
      (q : (StableHomotopy.map _ _ (halfTwisted L).ι).obj N ⟶ J) (δ : J ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk i q δ ∈ distTriang _ ∧ t.IsLE K 0 ∧ t.IsGE K 0 ∧ t.IsLE J 0 ∧ t.IsGE J 0 ∧
        ∀ x, ((chartValues b).map ((toChart b).map q)).hom x = 0 ↔ r.hom x = 0 := by
  obtain ⟨W, j, f, hf⟩ := exists_chartMap hl t ht r
  have hE' : ∀ q ∈ (I.map ((squareRootGerbe L).p.map m).hom).minimalPrimes,
      ∃ e : {e : c ⟶ b // m ≫ e = 𝟙 b ∧ (n ≫ e = 𝟙 b ∨ n ≫ e = (gerbeNeg L).hom.app b)},
        q.map ((squareRootGerbe L).p.map e.1).hom ≠ ⊤ := fun q hq => by
    obtain ⟨e, he, he', h⟩ := hE q hq
    refine ⟨⟨e, he, he'⟩, fun h' => h ?_⟩
    have hs : Function.Surjective ((squareRootGerbe L).p.map e).hom := fun x =>
      ⟨((squareRootGerbe L).p.map m).hom x, by
        have := congrArg (fun g => ((squareRootGerbe L).p.map g).hom x) he
        rwa [(squareRootGerbe L).p.map_comp, (squareRootGerbe L).p.map_id] at this⟩
    exact (Ideal.comap_map_of_surjective' _ hs q).symm.trans
      ((congrArg (Ideal.comap _) h').trans Ideal.comap_top)
  obtain ⟨K, J, i, q, δ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_quotient hl hb hc hm hn t ht
    (fun e : {e : c ⟶ b // m ≫ e = 𝟙 b ∧ (n ≫ e = 𝟙 b ∨ n ≫ e = (gerbeNeg L).hom.app b)} => e.1)
    (fun e => by rw [e.2.1, (squareRootGerbe L).p.map_id]; exact .id _)
    (hm.isRadical_map hI) hE' hM ψ hψ j f fun e => exists_chartPull_eq e.2.1 e.2.2 f
  exact ⟨K, J, i, q, δ, h₁, h₂, h₃, h₄, h₅, fun x => (h₆ x).trans (hf x)⟩

end Gerbe

end SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

open AlgebraicGeometry ClassicalLanglands SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Quotients of half-twisted crystals with support in a closed subset of a chart**: such a
quotient of the module on the chart comes from a quotient of the crystal if the diagonal and minus
the diagonal meet all components of the inverse image of the subset in the self-intersection of the
chart. -/
theorem exists_quotient_halfTwisted (hG : HopfAlgebra.IsReductive k H)
    {L : StackLine (bunStack X (hopfGroup k H))} (t : TStructure (HoHalfTwisted L))
    (ht : ∀ n N,
      (t.le n N ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m > n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N))) ∧
      (t.ge n N ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m < n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N))))
    {b c : (squareRootGerbe L).obj} [Algebra.Smooth k ((squareRootGerbe L).p.obj b)]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c)]
    (hl : (squareRootGerbe L).HasInfinitesimalLifting b) {m n : b ⟶ c}
    (hc : ∀ {y : (squareRootGerbe L).obj} (f g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {I : Ideal ((squareRootGerbe L).p.obj b)} (hI : I.IsRadical)
    (hE : ∀ q ∈ (I.map ((squareRootGerbe L).p.map m).hom).minimalPrimes, ∃ e : c ⟶ b,
      m ≫ e = 𝟙 b ∧ (n ≫ e = 𝟙 b ∨ n ≫ e = (gerbeNeg L).hom.app b) ∧
        q ⊔ RingHom.ker ((squareRootGerbe L).p.map e).hom ≠ ⊤)
    {N : HoHalfTwisted L} [t.IsLE N 0] [t.IsGE N 0]
    {M : ModuleCat.{u} (differentialOperators k ((squareRootGerbe L).p.obj b))}
    (hM : ∀ x : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0) {ι : Type*}
    (ψ : Submodule.torsionBySet ((squareRootGerbe L).p.obj b) M I →ₗ[(squareRootGerbe L).p.obj b]
      ι →₀ (squareRootGerbe L).p.obj b ⧸ I) (hψ : Function.Injective ψ)
    (r : (chartValues b).obj ((toChart b).obj ((onGerbe L).obj N)) ⟶ M) :
    ∃ (K J : HoHalfTwisted L) (i : K ⟶ N) (q : N ⟶ J) (δ : J ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk i q δ ∈ distTriang _ ∧ t.IsLE K 0 ∧ t.IsGE K 0 ∧ t.IsLE J 0 ∧ t.IsGE J 0 ∧
        ∀ x, ((chartValues b).map ((toChart b).map ((onGerbe L).map q))).hom x = 0 ↔
          r.hom x = 0 := by
  obtain ⟨t', ht', h⟩ := exists_triangle_halfTwisted hG t ht
  have hN : t'.IsLE ((onGerbe L).obj N) 0 := ⟨(ht' 0 _).1.2 ((ht 0 N).1.1 (t.le_of_isLE N 0))⟩
  have hN' : t'.IsGE ((onGerbe L).obj N) 0 := ⟨(ht' 0 _).2.2 ((ht 0 N).2.1 (t.ge_of_isGE N 0))⟩
  have hb := exists_smooth_coproduct_of_lifting hG L hl
  have hm : ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth := smooth_of_coproduct hl hc
  have hn : ((squareRootGerbe L).p.map n).hom.toRingHom.Smooth :=
    smooth_of_coproduct hl fun f g => by
      obtain ⟨s, hs, hs'⟩ := hc g f
      exact ⟨s, hs.symm, fun s' h => hs' s' h.symm⟩
  exact TStructure.exists_quotient_lift (h N) (toChart b ⋙ chartValues b)
    (exists_quotient_of_map hl hb t' ht' hc hm hn hI hE hM ψ hψ r)

/-- Zeros of a map do not depend on the choice of a functor up to isomorphism. -/
theorem hom_eq_zero_iff {A R : Type*} [Category* A] [Ring R] {F G : A ⥤ ModuleCat R}
    (e : F ≅ G) {X Y : A} (f : X ⟶ Y) (y : G.obj X) :
    (F.map f).hom ((e.inv.app X).hom y) = 0 ↔ (G.map f).hom y = 0 := by
  have h : (F.map f).hom ((e.inv.app X).hom y) = (e.inv.app Y).hom ((G.map f).hom y) :=
    (congrArg (fun g => g.hom y) (e.inv.naturality f)).symm
  rw [h, map_eq_zero_iff _ ((ModuleCat.mono_iff_injective (e.inv.app Y)).1 inferInstance)]

/-- **Quotients of half-twisted crystals with support in a closed subset of a chart**, for the
cohomology modules. -/
theorem exists_quotient_cohomology (hG : HopfAlgebra.IsReductive k H)
    {L : StackLine (bunStack X (hopfGroup k H))} (t : TStructure (HoHalfTwisted L))
    (ht : ∀ n N,
      (t.le n N ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m > n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N))) ∧
      (t.ge n N ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
        (squareRootGerbe L).HasInfinitesimalLifting w →
          ∀ m < n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj N))))
    {b c : (squareRootGerbe L).obj} [Algebra.Smooth k ((squareRootGerbe L).p.obj b)]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c)]
    (hl : (squareRootGerbe L).HasInfinitesimalLifting b) {m n : b ⟶ c}
    (hc : ∀ {y : (squareRootGerbe L).obj} (f g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {I : Ideal ((squareRootGerbe L).p.obj b)} (hI : I.IsRadical)
    (hE : ∀ q ∈ (I.map ((squareRootGerbe L).p.map m).hom).minimalPrimes, ∃ e : c ⟶ b,
      m ≫ e = 𝟙 b ∧ (n ≫ e = 𝟙 b ∨ n ≫ e = (gerbeNeg L).hom.app b) ∧
        q.map ((squareRootGerbe L).p.map e).hom ≠ ⊤)
    {N : HoHalfTwisted L} [t.IsLE N 0] [t.IsGE N 0]
    {M : ModuleCat.{u} (differentialOperators k ((squareRootGerbe L).p.obj b))}
    (hM : ∀ x : M, ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0) {ι : Type*}
    (ψ : Submodule.torsionBySet ((squareRootGerbe L).p.obj b) M I →ₗ[(squareRootGerbe L).p.obj b]
      ι →₀ (squareRootGerbe L).p.obj b ⧸ I) (hψ : Function.Injective ψ)
    (r : (chartCohomology b 0).obj ((onGerbe L).obj N) ⟶ M) :
    ∃ (J : HoHalfTwisted L) (q : N ⟶ J), t.IsLE J 0 ∧ t.IsGE J 0 ∧
      ∀ x, ((chartCohomology b 0).map ((onGerbe L).map q)).hom x = 0 ↔ r.hom x = 0 := by
  obtain ⟨e⟩ := nonempty_chartOperators_iso b
  let e' : toChart b ⋙ chartValues b ≅ chartCohomology b 0 :=
    Functor.isoWhiskerRight e (DerivedCategory.homologyFunctor _ 0)
  have h := exists_quotient_halfTwisted hG t ht hl hc hI (fun q hq => by
    obtain ⟨e, he, he', h⟩ := hE q hq
    refine ⟨e, he, he', fun h' => h ?_⟩
    rw [← top_le_iff, ← Ideal.map_top ((squareRootGerbe L).p.map e).hom, ← h', Ideal.map_sup]
    refine sup_le le_rfl (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
    have hx : ((squareRootGerbe L).p.map e).hom x = 0 := hx
    rw [Ideal.mem_comap, hx]
    exact zero_mem _) hM ψ hψ (e'.hom.app ((onGerbe L).obj N) ≫ r)
  obtain ⟨K, J, i, q, δ, -, -, -, hJ, hJ', hq⟩ := h
  refine ⟨J, q, hJ, hJ', fun x => ?_⟩
  refine (hom_eq_zero_iff e' ((onGerbe L).map q) x).symm.trans ((hq _).trans ?_)
  have h : (e'.hom.app ((onGerbe L).obj N)).hom ((e'.inv.app ((onGerbe L).obj N)).hom x) = x :=
    congrArg (fun g => g.hom x) (e'.inv_hom_id_app ((onGerbe L).obj N))
  exact Iff.of_eq (congrArg (r.hom · = 0) h)

end SatakeTheory.MainEquivalence

end
