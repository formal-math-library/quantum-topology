import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunCharts
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StepHomology
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StepVanishing
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.BundleCharts
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ChartImages
import Canon.Lemmas.MainEquivalence.PrincipalSteps.Proofs.ImageBound
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleDegrees
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwistedRetracts
import Canon.Lemmas.MainEquivalence.TwoCharts.Proofs.CommonPointDegrees
import Canon.Lemmas.MainEquivalence.ZeroSections.Proofs.TorsionCrystals
import Canon.MainEquivalence.SplitStep

/-!
# Maps to crystals of bounded degrees

Let one open part of a stack come from another by adding the zero sections of contracting charts,
with bounds for the number of principal pieces and for the common points of these charts.  A crystal
that vanishes on the smaller part and has cohomology on one of the charts then has a nonzero map to
such a crystal in degrees bounded by these numbers only.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_ne_zero_of_chartHomology`: crystals on a prestack.
* `SatakeTheory.MainEquivalence.exists_hom_ne_zero_of_stepHomology`: half-twisted crystals on the
  stack of bundles.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Triangulated ClassicalLanglands DerivedGeometry
open DerivedGeometry.ClassicalPrestack LanglandsStatement SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth ContractingChart.smooth_point ContractingChart.CommonPoint.commRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Objects that represent maps after a functor have a universal arrow. -/
theorem exists_arrow_of_representableBy {A B : Type*} [Category* A] [Category* B] {P : A ⥤ B}
    {M : A} {W : B} (ρ : (P.op ⋙ yoneda.obj W).RepresentableBy M) :
    ∃ ε : P.obj M ⟶ W, ∀ N, Function.Bijective fun φ : N ⟶ M => P.map φ ≫ ε :=
  ⟨ρ.homEquiv (𝟙 M), fun N => by
    have h : (fun φ : N ⟶ M => P.map φ ≫ ρ.homEquiv (𝟙 M)) = ρ.homEquiv :=
      funext fun φ => (ρ.homEquiv_eq φ).symm
    exact h ▸ ρ.homEquiv.bijective⟩

section Prestack

variable {X : ClassicalPrestack k}
  (hX : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)), ∃ (t b : X.obj) (m : x ⟶ b) (_ : t ⟶ b),
    (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
        Algebra.Smooth k (X.p.obj t) ∧ X.HasInfinitesimalLifting t)
  (hp : ∀ a b : Chart X, HaveSmoothCoproduct a.1 b.1)
  (hb : ∀ (b : Chart X) (x : X.obj), ∃ (c : X.obj) (m : x ⟶ c) (n : b.1 ⟶ c),
    (X.p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : X.obj} (f : x ⟶ y) (g : b.1 ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  {U U' : ObjectProperty X.obj} (hU : X.IsOpenPart U) (hU' : X.IsOpenPart U') {N : ℕ}
  (hN : X.IsPrincipalStep N U U') {𝒞 : Set X.ContractingChart}
  (h₁ : ∀ c ∈ 𝒞, U' c.point ∧
    (∀ (y : X.obj) (f : c.point ⟶ y), U y ↔ c.zeroIdeal.map (X.p.map f).hom = ⊤) ∧
      ∃ d, Nonempty (CoordinateSystem k c.base (Fin d)))
  (h₂ : ∀ x : X.obj, Function.Bijective (algebraMap k (X.p.obj x)) → U' x → ¬U x →
    ∃ c ∈ 𝒞, Nonempty (c.point ⟶ x)) {r : ℕ}
  (h₃ : ∀ c ∈ 𝒞, ∀ c' ∈ 𝒞, ∃ p : c.CommonPoint c', ringKrullDim p.core ≤ r)

include hX hp hb hU hU' hN h₁ h₂ h₃ in
/-- **Crystals that vanish on an open part** and have cohomology on one of the contracting charts
around it have nonzero maps to such crystals of bounded degrees. -/
theorem exists_hom_ne_zero_of_chartHomology {c : X.ContractingChart} (hc : c ∈ 𝒞)
    {T : StableHomotopy (isStableCategory_qcoh X.deRham)} (hT : ZeroOver {a | U a} T)
    (h₀ : ¬IsZero ((chartHomology (contractingChart c)).obj T)) :
    ∃ G : StableHomotopy (isStableCategory_qcoh X.deRham), ZeroOver {a | U a} G ∧
      (∀ (w : Chart X) (j : ℤ), r + 1 + N < j → IsZero ((chartHomology w).obj (G⟦j⟧))) ∧
        ∃ f : T ⟶ G, f ≠ 0 := by
  obtain ⟨hcU, hcU', d, ⟨hd⟩⟩ := h₁ c hc
  have hs (i : Chart X) : Algebra.Smooth k (X.p.obj i.1) := i.2.1
  have hzero (F : StableHomotopy (isStableCategory_qcoh X.deRham)) :=
    zeroOver_iff_vanishingOn (fun i : Chart X => i.1) (fun x _ p => by
      obtain ⟨t, b, m, n, hm, hp, ht, ht'⟩ := hX x p
      exact ⟨⟨t, ht, ht'⟩, b, m, ⟨n⟩, hm, hp⟩) hU F
  obtain ⟨J, hJ, hJ', φ, hφ⟩ := exists_hom_ne_zero_of_vanishingOn c hd hcU'
    ((hzero T).1 hT (contractingChart c)) fun h => h₀
      ((isZero_chartHomology_iff c.point c.hasInfinitesimalLifting T).2 h)
  obtain ⟨G, ⟨ρ⟩, hG⟩ := exists_chartImage (hb (contractingChart c)) J
  -- the direct image of `J` vanishes on the open part
  have hG₀ : ZeroOver {a | U a} G := (hzero G).2 fun i x f hf hx => by
    obtain ⟨y, m, n, hy, -, hn⟩ := hp ⟨x, smooth_of_smooth_map hf,
      CoarseFunctor.hasInfinitesimalLifting_of_smooth i.2.2 f hf⟩ (contractingChart c)
    obtain ⟨σ⟩ := hG m n hy
    have h : IsZero ((chartRestriction x).obj G) := (IsZero.iff_id_eq_zero _).2
      (σ.homEquiv.injective ((hJ y n hn (hU.of_hom m hx)).eq_of_tgt _ _))
    exact h.of_iso (CoarseFunctor.Frame.nonempty_iso_pointRestriction f G.as.as).some
  -- it is bounded on the contracting charts, so on the charts of the larger part
  have hG₁ (c') (hc' : c' ∈ 𝒞) (j : ℤ) (hj : r + 1 < j) :
      IsZero ((chartHomology (contractingChart c')).obj (G⟦j⟧)) := by
    obtain ⟨-, hcU₁, d', ⟨hd'⟩⟩ := h₁ c' hc'
    obtain ⟨p, hpr⟩ := h₃ c hc c' hc'
    obtain ⟨w, m, n, hw, hm, hn⟩ := hp (contractingChart c) (contractingChart c')
    obtain ⟨σ⟩ := hG n m fun f g => by simpa only [and_comm] using hw g f
    obtain ⟨ε, hε⟩ := exists_arrow_of_representableBy σ
    obtain ⟨e⟩ := nonempty_chartModule_shift_iso c'.point G j
    exact (isZero_chartHomology_iff c'.point c'.hasInfinitesimalLifting _).2
      ((isZero_homology_of_commonPoint p hpr hd hd' hcU' hcU₁ hm hn hw hJ hJ'
        ((hzero G).1 hG₀ (contractingChart c')) hε hj).of_iso e)
  have hG₂ (w : X.obj) [Algebra.Smooth k (X.p.obj w)] (hw : X.HasInfinitesimalLifting w)
      (hw' : U' w) (j : ℤ) (hj : j > r + 1) : IsZero ((chartModule w).obj (G⟦j⟧)) := by
    refine (isZero_chartHomology_iff w hw _).1 (isZero_chartHomology_of_forall_mem hX hp hU hU'
      (𝒞 := contractingChart '' 𝒞) (fun x hx hx' hxU => ?_) ?_ ?_ (w := ⟨w, inferInstance, hw⟩) hw')
    · obtain ⟨c, hc, hx⟩ := h₂ x hx hx' hxU
      exact ⟨_, ⟨c, hc, rfl⟩, hx⟩
    · refine (hzero _).2 fun i => ?_
      obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u}
        (hC := isStableCategory_qcoh X.deRham) (hD := isStableCategory_qcoh _)
        (F := CoarseFunctor.Frame.pointRestriction X i.1)
        (Prestack.preservesSmallColimits_underlyingPullback_field _)
      exact (vanishingOn U i.1).prop_of_iso (((chartRestriction i.1).commShiftIso j).app G).symm
        ((vanishingOn U i.1).le_shift j _ ((hzero G).1 hG₀ i))
    · rintro _ ⟨c', hc', rfl⟩
      exact hG₁ c' hc' j hj
  obtain ⟨ε, hε⟩ := exists_arrow_of_representableBy ρ
  obtain ⟨ψ, hψ⟩ := (hε T).2 φ
  refine ⟨G, hG₀, fun w j hj => ?_, ψ, fun h => hφ ?_⟩
  · have := w.2.1
    exact (isZero_chartHomology_iff w.1 w.2.2 _).2 (isZero_chartModule_of_chartImage hN hU hU' hcU
      (fun y => hp y (contractingChart c)) hJ hG hG₂ w.1 w.2.2 hj)
  · obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
      (hC := isStableCategory_qcoh X.deRham) (hD := isStableCategory_qcoh _)
      (F := CoarseFunctor.Frame.pointRestriction X (contractingChart c).1)
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
    exact hψ.symm.trans ((congrArg (· ≫ ε) ((congrArg _ h).trans (Functor.map_zero ..))).trans
      zero_comp)

end Prestack

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Half-twisted crystals on the stack of bundles** have nonzero maps to such crystals of bounded
degrees, if a truncation splits off cohomology on one of the contracting charts. -/
theorem exists_hom_ne_zero_of_stepHomology (hH : HopfAlgebra.IsReductive k H)
    (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
    {U U' : ObjectProperty (squareRootGerbe L).obj} (hU : (squareRootGerbe L).IsOpenPart U)
    (hU' : (squareRootGerbe L).IsOpenPart U') {N : ℕ}
    (hN : (squareRootGerbe L).IsPrincipalStep N U U')
    {𝒞 : Set (squareRootGerbe L).ContractingChart} (h₁ : ∀ c ∈ 𝒞, U' c.point ∧
      (∀ (y : (squareRootGerbe L).obj) (f : c.point ⟶ y),
        U y ↔ c.zeroIdeal.map ((squareRootGerbe L).p.map f).hom = ⊤) ∧
      ∃ d, Nonempty (CoordinateSystem k c.base (Fin d)))
    (h₂ : ∀ x : (squareRootGerbe L).obj,
      Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj x)) → U' x → ¬U x →
        ∃ c ∈ 𝒞, Nonempty (c.point ⟶ x)) {r : ℕ}
    (h₃ : ∀ c ∈ 𝒞, ∀ c' ∈ 𝒞, ∃ p : c.CommonPoint c', ringKrullDim p.core ≤ r)
    {τ : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
    (hτ : ∀ n F, τ.ge n F ↔ ZeroOver {a | U a} ((ofHalfTwisted L).obj F))
    {c : (squareRootGerbe L).ContractingChart} (hc : c ∈ 𝒞)
    {F : StableHomotopy (isStableCategory_halfTwisted L)}
    (hF : ¬IsZero ((stepHomology τ (contractingChart c)).obj F)) :
    ∃ G, (halfTwistedTStructure hH L).le (r + 1 + N) G ∧ ∃ f : F ⟶ G, f ≠ 0 := by
  obtain ⟨I, a, ha, hal, hI⟩ := exists_smooth_gerbeCharts hH X L
  obtain ⟨Z, hZ, hZ', f, hf⟩ := exists_hom_ne_zero_of_chartHomology (fun x p => by
      obtain ⟨i, b, m, ⟨n⟩, hm, hp⟩ := hI x p
      exact ⟨a i, b, m, n, hm, hp, ha i, hal i⟩)
    (fun a b => by
      have := a.2.1
      have := b.2.1
      exact CoarseFunctor.haveSmoothCoproduct L a.2.2 b.2.2)
    (fun b x => by
      have := b.2.1
      exact CoarseFunctor.exists_smooth_coproduct_of_lifting hH L b.2.2 x)
    hU hU' hN h₁ h₂ h₃ hc ((hτ 1 _).1 (τ.isGE_truncGE_obj F 1 1 le_rfl).ge) hF
  obtain ⟨G, ⟨e⟩, g, hg⟩ := exists_retract_ofHalfTwisted hf
  have hG : τ.IsGE G 1 := ⟨(hτ 1 G).2 (hZ.of_retract e)⟩
  refine ⟨G, ((isReadOn_halfTwistedTStructure hH L).le_iff _ _).2 fun w j hj => ?_,
    (τ.truncGEπ 1).app F ≫ g, fun h => hg (τ.from_truncGE_obj_ext (h.trans comp_zero.symm))⟩
  exact (IsZero.of_mono ((e.map (shiftFunctor _ j)).map (chartHomology w)).i (hZ' w j hj)).of_iso
    ((chartHomology w).mapIso (((ofHalfTwisted L).commShiftIso j).app G))

end SatakeTheory.MainEquivalence

end
