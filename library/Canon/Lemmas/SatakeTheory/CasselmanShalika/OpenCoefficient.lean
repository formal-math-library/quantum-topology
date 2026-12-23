import Canon.Lemmas.SatakeTheory.CasselmanShalika.AffineFibres
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ArcPoints
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ConjugateArcs
import Canon.Lemmas.SatakeTheory.CasselmanShalika.OrbitCostalk
import Canon.Lemmas.SatakeTheory.CasselmanShalika.TranslatedPairs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LatticeSupports

/-!
# Twisted products over the orbit of the first lattice

Let `A` be the intersection cohomology module of the dominant cocharacter `ν`, and let `B` be a
module of the Satake category.  The pairs of the lattices of `n t ^ ν` and `t ^ (-l) v t ^ l`, for
arcs `n` and `v` of the unipotent radical, are the translates by `n` of pairs whose first lattice
is that of `t ^ ν`.  So the twisted cohomology of the twisted product of `A` and `B` on these pairs
is the coefficient of `B` at the weight `ν`, shifted by `ν (2ρ)`.

## Main results

* `SatakeTheory.nonempty_holPull_pair_iso`: twisted products at the first lattice `t ^ ν`.
* `SatakeTheory.nonempty_push_twistedProduct_iso_coefficient`: the twisted cohomology.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands HopfAlgebra
  ClassicalLanglands.ProperComparison LanglandsSatake LanglandsStatement Opposite
  PositiveGradedBialgebra DerivedCategory
open SatakeTheory.OneLabel
open scoped TensorProduct

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod smooth_prodVariety
  quasiCompact_prodVariety

private theorem eq_comp_lift {C : Type*} [Category* C] {A A' B B' S Z : C} [HasBinaryProduct B B']
    {z : Z ⟶ B ⨯ B'} {c : Z ⟶ S} {p : Z ⟶ A} {p' : Z ⟶ A'} {i : S ⟶ A} {i' : S ⟶ A'} {f : A ⟶ B}
    {f' : A' ⟶ B'} {g : S ⟶ B} {g' : S ⟶ B'} (hz : z ≫ prod.fst = p ≫ f)
    (hz' : z ≫ prod.snd = p' ≫ f') (hp : c ≫ i = p) (hp' : c ≫ i' = p') (hg : i ≫ f = g)
    (hg' : i' ≫ f' = g') : z = c ≫ prod.lift g g' := by
  subst hp hp' hg hg'
  refine prod.hom_ext ?_ ?_
  · rw [hz, Category.assoc, Category.assoc, prod.lift_fst]
  · rw [hz', Category.assoc, Category.assoc, prod.lift_snd]

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} (hH : IsReductive k H) {ρ : MatrixRealisation k H} {N : ℕ}
  {l ν : X →+ ℤ}
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} {m m' a : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}

include hH P in
/-- Twisted products at the first lattice `t ^ ν`. -/
theorem nonempty_holPull_pair_iso (hν : P.IsDominant ν) (hN : ρ.IsBounded N (P.loopPoint ν))
    (hA : ρ.IsIntersectionCohomology P (a + N) ν A) (hB : ρ.IsSatakeModule P a B)
    (hE : IsHolonomicDModule (((twistedProduct ρ a (a + N)).obj A).obj B))
    {R : CommAlgCat.{u} k} [_root_.IsReduced R] {g h : LoopGroup k H R}
    (hg : pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) (P.loopPoint ν) = g)
    (hg' : HasLevel ρ (a + N) g) (hh : HasLevel ρ a h) (hgh : HasLevel ρ (a + N) (g * h))
    {Y : SmoothVariety k} {d : ℕ} [SmoothOfRelativeDimension d Y.obj.hom]
    (p : Y.obj ⟶ (algSpec (.of k)).obj (op R)) {x : Y ⟶ ambientPair ρ (a + N) (a + N)}
    (hx : x.hom = p ≫ prod.lift (loopPointOver hg') (loopPointOver hgh))
    {y : Y ⟶ ambientVariety ρ a} (hy : y.hom = p ≫ loopPointOver hh) :
    Nonempty ((Q.holPull x).obj (moduleComplex (ambientPair ρ (a + N) (a + N)) hE) ≅
      ((Q.holPull y).obj (moduleComplex (ambientVariety ρ a) hB.1))⟦-(ν P.twoRho)⟧) := by
  subst hg
  have : Algebra.Smooth k H := hH.1
  have : IsDomain H := isDomain_of_connectedSpace k H
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  obtain ⟨c, hc, hprod⟩ := exists_pairChart ρ a hH P hN
  have hν₀ : HasLevel ρ N (P.loopPoint ν) := hasLevel_iff_isBounded.2 hN
  have hν₁ := hν₀.mono (Nat.le_add_left N a)
  -- the first lattices lie in the chart and in the orbit
  have hg₀ := map_comp_loopPointOver (R := .of k k) (CommAlgCat.ofHom (Algebra.ofId k R) : _ ⟶ R)
    hν₁ hg' rfl
  have hr (z) : (loopPointOver hg').left z = ρ.loopClosedPoint (a + N) (P.loopPoint ν) := by
    rw [← hg₀, Over.comp_left, Scheme.Hom.comp_apply]
    refine Eq.trans ?_ (congrArg (fun f => f.base (IsLocalRing.closedPoint k))
      (windowPoint_eq_loopPoint hν₁))
    exact congrArg (windowPoint hν₁) (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  obtain ⟨l, hl⟩ : ∃ l : (algSpec (.of k)).obj (op R) ⟶ c.base,
      l ≫ c.lattice = loopPointOver hg' := by
    have h : Set.range (loopPointOver hg').left ⊆ Set.range c.lattice.left := by
      rintro _ ⟨z, rfl⟩
      rw [hr]
      exact hc
    exact ⟨Over.homMk (IsOpenImmersion.lift c.lattice.left _ h) (by
      rw [← Over.w c.lattice, IsOpenImmersion.lift_fac_assoc, Over.w]),
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  obtain ⟨v, hv₁, hv₂⟩ := c.exists_jet hH P (hν₀.map (Algebra.ofId k R)) hh l hl
  let q : Y ⟶ c.baseVariety := ObjectProperty.homMk (p ≫ l)
  let j : c.baseVariety ⟶ ambientVariety ρ (a + N) := ObjectProperty.homMk c.lattice
  have hq : (q ≫ j).hom = p ≫ loopPointOver hg' :=
    (Category.assoc _ _ _).trans (congrArg (p ≫ ·) hl)
  have := smoothOfRelativeDimension_toPoint Y d
  obtain ⟨e⟩ := nonempty_holPull_iso_of_range_subset_schubertCell Q d hA.2.1 hA hH hν (q ≫ j) (by
    rintro _ ⟨z, rfl⟩
    refine (congrArg (· ∈ ρ.schubertCell P (a + N) ν) (?_ : _ = ρ.loopClosedPoint (a + N)
      (P.loopPoint ν))).mpr ((ρ.schubertCell_inter_closedPoints hH P hν).superset
        ⟨P.loopPoint ν, ⟨hasLevel_iff_isBounded.1 hν₁, 1, by simp⟩, rfl⟩).1
    exact (congrArg (fun f : Y.obj ⟶ _ => f.left z) hq).trans (hr _))
  obtain ⟨i⟩ := PairChart.nonempty_holPull_twistedProduct_iso I hprod hA.2.1
    (isZeroOn_compl_latticeLocus hH hN hA) hB.1 hB.2.2 hE q (p ≫ v)
    (x := x) (by
      rw [hx]
      refine (congrArg (p ≫ ·) hv₂.symm).trans ?_
      simp only [prod.comp_lift_assoc, Category.assoc]
      rfl) (y := y)
    ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) hv₁).trans hy.symm))
    (r := ν P.twoRho - d) (d := d) e
  rw [sub_add_cancel] at i
  exact ⟨i⟩

variable [P.radical.IsHopfIdeal k] (E : ExponentialTwists Q)
  {u : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m))}
  (hu : IsUniversalArc P.radicalGrading l u) {f : P.simpleRoots → H ⧸ P.radical}
  (hf : ∀ α, f α ∈ P.radicalGrading α.1) (hl : P.IsDominant l)
  {v : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m'))}
  (hv : IsUniversalArc P.radicalGrading ν v)

include hH hu hf hl hv in
/-- **The twisted cohomology over the orbit of the first lattice** is the coefficient of the second
factor. -/
theorem nonempty_push_twistedProduct_iso_coefficient (hν : P.IsDominant ν)
    (hN : ρ.IsBounded N (P.loopPoint ν)) (hA : ρ.IsIntersectionCohomology P (a + N) ν A)
    (hB : ρ.IsSatakeModule P a B)
    (hE : IsHolonomicDModule (((twistedProduct ρ a (a + N)).obj A).obj B))
    (h₁ : HasLevel ρ (a + N) (P.arcLoop ν v)) (h₂ : HasLevel ρ (a + N) (P.movedArc l 0 u))
    (h₃ : HasLevel ρ a (P.movedArc l ν u))
    (z : prodVariety (algebraVariety (affineAlgebra k m')) (algebraVariety (affineAlgebra k m)) ⟶
      ambientPair ρ (a + N) (a + N))
    (hz₁ : z.hom ≫ prod.fst = prod.fst ≫ loopPointOver h₁)
    (hz₂ : z.hom ≫ prod.snd = prod.snd ≫ loopPointOver h₂) :
    Nonempty ((Q.holPush (toPoint _)).obj ((E.twist _ (pullFunction (prodVarietySnd _ _)
      (algebraFunction (BorelTorus.arcResidue f l u)))).obj ((Q.holPull z).obj
        (moduleComplex (ambientPair ρ (a + N) (a + N)) hE))) ≅
      ((coefficient E (BorelTorus.arcResidue f l u) h₃).obj
        (moduleComplex (ambientVariety ρ a) hB.1))⟦ν P.twoRho⟧) := by
  classical
  have : Algebra.Smooth k H := hH.1
  let S : CommAlgCat.{u} k := .of k (affineAlgebra k m ⊗[k] affineAlgebra k m')
  have : Algebra.Smooth k S := .comp k (affineAlgebra k m) _
  let iY : affineAlgebra k m ⟶ S := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let iV : affineAlgebra k m' ⟶ S := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  -- the translation of the arcs
  obtain ⟨g, hres, hg⟩ := BorelTorus.exists_movedArc_mul_eq_mul hH hl hf v⁻¹
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_height hH
  obtain ⟨e, he, hd⟩ := hu.exists_translation hdeg g
  let φ : affineAlgebra k m ⟶ S :=
    CommAlgCat.ofHom (e.toAlgHom.comp Algebra.TensorProduct.includeLeft)
  have hd : IsDeep P.radicalGrading l ((pointsMap k _ (PowerSeries.mapAlgHom φ.hom) u)⁻¹ *
      (pointsMap k _ (PowerSeries.mapAlgHom iV.hom) g *
        pointsMap k _ (PowerSeries.mapAlgHom iY.hom) u)) := hd
  -- the family over the product
  obtain ⟨κ, hκ₁, hκ₂⟩ := exists_prodVariety_iso (affineAlgebra k m) (affineAlgebra k m')
  let b := κ.hom ≫ algebraVarietyMap φ
  have hb : IsPullback (toSchemeHom b) (toSchemeHom (prodVarietyFst _ _))
      (toSchemeHom (toPoint _)) (toSchemeHom (toPoint _)) := by
    rw [← hκ₁]
    exact (isPullback_algebraVarietyMap e he).of_iso
      (((smoothSeparated k).ι ⋙ Over.forget _).mapIso κ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (congrArg toSchemeHom (κ.inv_hom_id_assoc _)).symm)
      ((Category.comp_id _).trans (congrArg toSchemeHom (κ.inv_hom_id_assoc _)).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hF : pullFunction (prodVarietySnd _ _) (algebraFunction (BorelTorus.arcResidue f l u)) =
      pullFunction b (algebraFunction (BorelTorus.arcResidue f l u)) := by
    have h (ψ : affineAlgebra k m ⟶ S) (F : affineAlgebra k m) :
        pullFunction (κ.hom ≫ algebraVarietyMap ψ) (algebraFunction F) =
          pullFunction κ.hom (algebraFunction (ψ F)) := by
      refine Eq.trans ?_ (congrArg (pullFunction κ.hom) (pullFunction_algebraFunction ψ F))
      exact congrArg (fun f => f.hom (algebraFunction F))
        (Scheme.Hom.comp_appTop (toSchemeHom κ.hom) (toSchemeHom (algebraVarietyMap ψ)))
    have h₁ := arcResidue_eq_add_of_isDeep hH φ iY hd hf
    rw [← BorelTorus.map_arcResidue l iV.hom g, hres, map_zero, add_zero] at h₁
    have h₂ := h φ (BorelTorus.arcResidue f l u)
    have h₃ := h iY (BorelTorus.arcResidue f l u)
    rw [h₁, ← h₃, show κ.hom ≫ algebraVarietyMap iY = prodVarietySnd _ _ from hκ₂] at h₂
    exact h₂.symm
  -- the pairs over the second factor
  let t (R : CommAlgCat.{u} k) : LoopGroup k H R :=
    pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) (P.loopPoint ν)
  have ht : t (affineAlgebra k m) * P.movedArc l ν u = P.movedArc l 0 u := by
    simp only [t, BorelTorus.movedArc, add_zero, BorelTorus.loopPoint_add, map_mul]
    group
  have hν₁ := (hasLevel_iff_isBounded.2 hN).mono (Nat.le_add_left N a)
  have hν₂ (R : CommAlgCat.{u} k) : HasLevel ρ (a + N) (t R) := hν₁.map (Algebra.ofId k R)
  have h₄ : HasLevel ρ (a + N) (t (affineAlgebra k m) * P.movedArc l ν u) := by
    rw [ht]
    exact h₂
  let x : algebraVariety (affineAlgebra k m) ⟶ ambientPair ρ (a + N) (a + N) :=
    ObjectProperty.homMk (prod.lift (loopPointOver (hν₂ _)) (loopPointOver h₄))
  have : SmoothOfRelativeDimension m (algebraVariety (affineAlgebra k m)).obj.hom :=
    smoothOfRelativeDimension_affineSpaceOver k m
  obtain ⟨i⟩ := nonempty_holPull_pair_iso hH (Q := Q) hν hN hA hB hE (R := affineAlgebra k m) rfl
    (hν₂ _) h₃ h₄ (Y := algebraVariety (affineAlgebra k m)) (d := m) (𝟙 _) (x := x)
    (Category.id_comp _).symm (y := ObjectProperty.homMk (loopPointOver h₃))
    (Category.id_comp _).symm
  have hm : (m' : ℤ) = ν P.twoRho := BorelTorus.natCast_eq_of_isUniversalArc hH hν hv
  obtain ⟨r⟩ := nonempty_push_twist_pull_iso E hb
    (algebraFunction (BorelTorus.arcResidue f l u)) i (n' := ν P.twoRho) (by rw [hm]; ring)
  obtain ⟨j⟩ : Nonempty ((Q.holPull z).obj (moduleComplex (ambientPair ρ (a + N) (a + N)) hE) ≅
      (Q.holPull (b ≫ x)).obj (moduleComplex (ambientPair ρ (a + N) (a + N)) hE)) := by
    let p {R : CommAlgCat.{u} k} (ψ : R ⟶ S) (n : Points k (H ⧸ P.radical) (PowerSeries R)) :=
      pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom ψ.hom) n
    have hlevel (c : ArcGroup k H S) {x : LoopGroup k H S} (hx : HasLevel ρ (a + N) x) :
        HasLevel ρ (a + N) (ArcGroup.toLoopGroup k H S c * x) := by
      have h := (hasLevel_one (ρ := ρ) (R := S) 0).mul_toLoopGroup c
      rw [one_mul] at h
      exact h.mul hx
    have h₅ : HasLevel ρ (a + N) (P.movedArc l 0 (p iY u)) := by
      rw [← BorelTorus.pointsMap_movedArc]
      exact h₂.map iY.hom
    have h₆ : HasLevel ρ (a + N) (P.movedArc l 0 (p φ u)) := by
      rw [← BorelTorus.pointsMap_movedArc]
      exact h₂.map φ.hom
    have h₇ : HasLevel ρ (a + N) (P.movedArc l 0 (p iV g * p iY u)) := by
      rw [hg]
      exact hlevel _ h₅
    refine nonempty_holPull_twistedProduct_iso_of_arc hH (P := P)
      (MatrixRealisation.IsIntersectionCohomology.isSatakeModule hH P ρ hν hA) hB hE
      (subgroupPoints P.radical (p iV v)) (hν₂ S) h₇ (hlevel _ (hν₂ S)) (hlevel _ h₇) κ.hom.hom
      ?_ ?_
    · have e₁ := map_comp_loopPointOver φ (hν₂ _) (hν₂ S) (by
        simp only [t]
        rw [← pointsMap_comp k H (LaurentSeries.mapCoeffAlgHom φ.hom),
          ← LaurentSeries.mapCoeffAlgHom_comp, Subsingleton.elim (φ.hom.comp (Algebra.ofId k _))])
      have e₂ := map_comp_loopPointOver φ h₄ h₆ (by rw [ht, BorelTorus.pointsMap_movedArc])
      rw [loopPointOver_movedArc_eq hH hl hd h₆ h₇] at e₂
      refine (Category.assoc _ _ _).trans (congrArg (κ.hom.hom ≫ ·) ?_)
      exact (prod.comp_lift _ _ _).trans (congrArg₂ prod.lift e₁ e₂)
    · have e₁ := map_comp_loopPointOver iV h₁ (hlevel (subgroupPoints P.radical (p iV v)) (hν₂ S))
        (BorelTorus.pointsMap_arcLoop iV ν v)
      have e₂ := map_comp_loopPointOver iY h₂ (hlevel (subgroupPoints P.radical (p iV v)) h₇) (by
        rw [BorelTorus.pointsMap_movedArc, hg, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
          mul_inv_cancel, map_one, map_one, map_one, one_mul])
      have k₁ : κ.hom.hom ≫ (algSpec (.of k)).map iV.op = prod.fst := congrArg (·.hom) hκ₁
      have k₂ : κ.hom.hom ≫ (algSpec (.of k)).map iY.op = prod.snd := congrArg (·.hom) hκ₂
      exact eq_comp_lift hz₁ hz₂ k₁ k₂ e₁ e₂
  obtain ⟨c⟩ := Q.nonempty_holPullComp b x
  rw [hF]
  exact ⟨(Q.holPush _).mapIso ((E.twist _ _).mapIso (j ≪≫ c.symm.app _)) ≪≫ r⟩

end SatakeTheory

end
