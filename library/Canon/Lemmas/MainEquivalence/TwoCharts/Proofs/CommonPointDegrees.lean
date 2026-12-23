import Canon.Lemmas.MainEquivalence.Truncation.Proofs.TorsionCharts
import Canon.Lemmas.MainEquivalence.TwoCharts.CommonPoints
import Canon.Lemmas.MainEquivalence.TwoCharts.Proofs.DirectImageBound
import Canon.Lemmas.MainEquivalence.TwoCharts.ZeroSection
import Canon.Lemmas.MainEquivalence.TwoCharts.ZeroSectionRank

/-!
# Direct images between contracting charts

Let two contracting charts have a coproduct that is smooth over both, and let their common points
contract to an algebra of dimension at most `r`. The direct image to the second chart of a crystal
on the zero section of the first one in nonpositive degrees lies in degrees at most `r + 1`.

## Main results

* `SatakeTheory.MainEquivalence.isZero_homology_of_commonPoint`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth ContractingChart.smooth_point ContractingChart.CommonPoint.commRing
  ContractingChart.CommonPoint.algebra ContractingChart.CommonPoint.core_finiteType

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {c c' : X.ContractingChart}

/-- **The direct image between contracting charts** of a crystal on the zero section in nonpositive
degrees lies in degrees at most `r + 1`, if the common points of the charts contract to an algebra
of dimension at most `r`. -/
theorem isZero_homology_of_commonPoint (p : c.CommonPoint c') {r : ℕ}
    (hr : let _ := p.commRing; ringKrullDim p.core ≤ r)
    {d d' : ℕ} (x : CoordinateSystem k c.base (Fin d)) (x' : CoordinateSystem k c'.base (Fin d'))
    {U : ObjectProperty X.obj}
    (hU : ∀ (y : X.obj) (f : c.point ⟶ y), U y ↔ c.zeroIdeal.map (X.p.map f).hom = ⊤)
    (hU' : ∀ (y : X.obj) (f : c'.point ⟶ y), U y ↔ c'.zeroIdeal.map (X.p.map f).hom = ⊤)
    {w : X.obj} {m : c.point ⟶ w} {n : c'.point ⟶ w} (hm : smoothPointMaps X m)
    (hn : smoothPointMaps X n)
    (hw : ∀ {y : X.obj} (f : c.point ⟶ y) (g : c'.point ⟶ y), ∃! t : w ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {J : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec c.point)))}
    (hJ : vanishingOn U c.point J) (hJ₀ : ∀ i : ℤ, 0 < i →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj ((toComplex c.point).obj J)))
    {K : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec c'.point)))}
    (hK : vanishingOn U c'.point K) {ε : (pointPullback n).obj K ⟶ (pointPullback m).obj J}
    (hε : ∀ F, Function.Bijective fun φ : F ⟶ K => (pointPullback n).map φ ≫ ε) {i : ℤ}
    (hi : r + 1 < i) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj ((toComplex c'.point).obj K)) := by
  have hI : (c.zeroIdeal.map (X.p.map m).hom).radical =
      (c'.zeroIdeal.map (X.p.map n).hom).radical := radical_eq_of_map_eq_top_iff fun y f => by
    rw [← map_comp_eq, ← map_comp_eq, ← hU, ← hU']
  by_cases hne : c.zeroIdeal.map (X.p.map m).hom = ⊤
  · have h₀ : IsZero ((pointPullback m).obj J) := hJ w m hm ((hU w m).2 hne)
    have : Subsingleton ((pointPullback n).obj K ⟶ (pointPullback m).obj J) :=
      ⟨fun _ _ => h₀.eq_of_tgt _ _⟩
    exact (toComplex c'.point ⋙ DerivedCategory.homologyFunctor _ i).map_isZero
      ((IsZero.iff_id_eq_zero K).2 ((hε K).1.subsingleton.elim _ _))
  have hcn : c'.n ≤ c.n := ContractingChart.n_le_of_radical_eq hn hm hI.symm fun h =>
    hne (Ideal.radical_eq_top.1 (hI.trans (Ideal.radical_eq_top.2 h)))
  obtain ⟨t, ⟨h₁, h₂⟩, -⟩ := hw p.fst p.snd
  obtain ⟨ht, ht'⟩ := p.surjective_map hw h₁ h₂
  have : Algebra.Smooth k (X.p.obj w) :=
    RingHom.smooth_algebraMap.1 ((X.p.map m).hom.comp_algebraMap ▸
      (RingHom.smooth_algebraMap.2 c.smooth_point).comp hm)
  have hm₁ : (X.p.map t).hom.comp (X.p.map m).hom = (X.p.map p.fst).hom := by
    rw [← h₁, Functor.map_comp]
    rfl
  have hn₁ : (X.p.map t).hom.comp (X.p.map n).hom = (X.p.map p.snd).hom := by
    rw [← h₂, Functor.map_comp]
    rfl
  obtain ⟨g, hg⟩ := c.exists_comp_zeroSection (p.proj.comp (X.p.map p.fst).hom) fun a ha =>
    (congrArg p.proj (p.map_fst ha)).trans (map_zero _)
  obtain ⟨g', hg'⟩ := c'.exists_comp_zeroSection (p.proj.comp (X.p.map p.snd).hom) fun a ha =>
    (congrArg p.proj (p.map_snd ha)).trans (map_zero _)
  obtain ⟨y⟩ := c.nonempty_coordinateSystem x
  obtain ⟨y'⟩ := c'.nonempty_coordinateSystem x'
  have h := isLE_of_path x c'.surjective_zeroSection (n := (X.p.map n).hom) ht (by
      rw [ht', c'.ker_zeroSection, Ideal.radical_idem, Ideal.radical_sup, hI, sup_idem,
        Ideal.radical_idem])
    p.eval_zero_path p.eval_one_path (fun a => DFunLike.congr_fun hm₁ a ▸ p.path_fst a)
    (fun a => DFunLike.congr_fun hn₁ a ▸ p.path_snd a) (hm₁ ▸ hg) (hn₁ ▸ hg')
    c.surjective_zeroSection y x' y' hr (c.ker_zeroSection ▸ supportedOn_of_vanishingOn hU hJ)
    ((DerivedCategory.isLE_iff _ _).2 hJ₀)
    (c'.ker_zeroSection ▸ supportedOn_of_vanishingOn hU' hK)
    (fun F h => @Function.Injective.subsingleton _ _ _ (hε F).1 h) (by lia)
  exact (DerivedCategory.isLE_iff _ _).1 h i hi

end SatakeTheory.MainEquivalence

end
