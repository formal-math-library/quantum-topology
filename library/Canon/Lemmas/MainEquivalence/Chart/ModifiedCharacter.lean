import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.Translation
import Canon.Lemmas.MainEquivalence.Chart.NormalisedFrames
import Canon.Lemmas.MainEquivalence.Chart.PointSections
import Canon.Lemmas.MainEquivalence.Hecke.FramedExpansions
import Canon.Lemmas.MainEquivalence.OpenCell.BasedRootData
import Canon.Lemmas.MainEquivalence.Torsors.ChartGenerators
import Canon.Lemmas.MainEquivalence.Torsors.PairResidues
import Canon.Lemmas.MainEquivalence.Torsors.RhoPairs
import Canon.Lemmas.MainEquivalence.VacuumCharacter.CoordinateProducts

/-!
# The character of a modification

The character of `Bun_N` changes under a modification of bundles by the sum of the residues of the
simple coordinates of its loops, if the frames at the points are normalised. We show this over the
ground field: sections of the two bundles on a chart differ by a map to the Borel subgroup, which is
regular off the points and a loop times arcs at these, so the linear forms of the simple roots are
residues there.

## Main results

* `LanglandsStatement.TorusFrame.apply_sub_eq_sum`: the linear form of one simple root.
* `LanglandsStatement.IsRootCharacter.exists_differentials_of_bijective`: the character.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement HopfAlgebra CurveField
open LanglandsStatement.Modification MainEquivalence PositiveGradedBialgebra
open SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.OpenWindow HopfAlgebra.BorelTorus
open AlgebraicGeometry.SchemeTorsor (MapOver)
open ClassicalLanglands.FunctionField (ofOverlap fromOverlap ofChart)
open SatakeTheory.PointFibre (ratPoint)
open Multiplicative (ofAdd)
open scoped LaurentSeries PowerSeries TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- A map from a curve to power series is injective if it does not kill all differentials. -/
theorem PowerSeries.injective_of_pullbackForm_ne_zero {k B : Type*} [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [Ring.DimensionLEOne B] {φ : B →ₐ[k] k⟦X⟧}
    {η : Ω[B⁄k]} (hη : pullbackForm φ η ≠ 0) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  by_contra! h
  obtain ⟨b, hb, hb₀⟩ := h
  have hp : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hm : (RingHom.ker φ).IsMaximal := hp.isMaximal fun h => hb₀ (by
    rw [← Ideal.mem_bot, ← h]
    exact hb)
  have hc (b : B) : ∃ c : k, φ b = C c := by
    let _ := Ideal.Quotient.field (RingHom.ker φ)
    have : Module.Finite k (B ⧸ RingHom.ker φ) := finite_of_finite_type_of_isJacobsonRing _ _
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := k) (K := B ⧸ RingHom.ker φ)).2 (Ideal.Quotient.mk _ b)
    refine ⟨c, sub_eq_zero.1 ?_⟩
    rw [show (C c : k⟦X⟧) = φ (algebraMap k B c) from (φ.commutes c).symm, ← map_sub]
    exact Ideal.Quotient.eq.1 hc.symm
  refine hη ?_
  clear hη
  induction KaehlerDifferential.span_range_derivation k B ▸ Submodule.mem_top (x := η) using
    Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hc v
    rw [pullbackForm_D, hc]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [pullbackForm_smul, hx, mul_zero]

/-- The residue of a series scaled by a power series and its inverse. -/
theorem LaurentSeries.coeff_mul_of_mul_eq_one {k : Type*} [CommRing k] {t p : k⟦X⟧}
    (h : t * p = 1) (c : k) (y : k⸨X⸩) (r : k⟦X⟧) :
    (((t : k⸨X⸩) * ((HahnSeries.C c : k⸨X⸩) * y) + (r : k⸨X⸩)) * (p : k⸨X⸩)).coeff (-1) =
      c * y.coeff (-1) := by
  have h₁ : (t : k⸨X⸩) * (p : k⸨X⸩) = 1 := by rw [← PowerSeries.coe_mul, h, PowerSeries.coe_one]
  have h₂ : ((t : k⸨X⸩) * ((HahnSeries.C c : k⸨X⸩) * y) + (r : k⸨X⸩)) * (p : k⸨X⸩) =
      (HahnSeries.C c : k⸨X⸩) * y + ((r * p : k⟦X⟧) : k⸨X⸩) := by
    rw [PowerSeries.coe_mul]
    linear_combination ((HahnSeries.C c : k⸨X⸩) * y) * h₁
  rw [h₂, HahnSeries.coeff_add, PowerSeries.coeff_coe, if_pos (by omega), add_zero,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base} {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}

namespace TorusFrame

variable {w : TorusFrame F} {Q : BunPoint X (hopfGroup k (H ⧸ P.borel))} {J : Type u} [Fintype J]
  {G : J → SatakeTheory.MainEquivalence.FramedPoint Q} {A : CommAlgCat.{u} k}
  {M : Modification A (fun j => (G j).point) Q.torsor} (hG : IsReductive k H)
  (hD : D.torus = P.torus) (hpos : ∀ i ∈ D.lpos, D.P.root i ∈ P.positiveRoots)
  (hinj : Function.Injective P.toBorelTorus.productHom)
  (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) {i : b.support} {ξ a : H ⧸ P.borel}
  (ha : IsSimpleRootCoordinate P (D.P.root i) ξ a) {κ : k} (hκ : D.HasRootValue P a i κ)
  (hA : Function.Bijective (algebraMap k A)) (z : A →ₐ[k] k) {h : Q.torsor.tot ⟶ F.tot}
  (hF : h ≫ F.proj = Q.torsor.proj ≫ fst _ _)
  (hh : Q.torsor.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ borelProjection r) ≫ F.act)
  {η : b.support → Ω[w.curve.A₁⁄k]} {S : Finset w.curve.A₁} {u : w.curve.A₁ → w.curve.A₁}
  (hη : η i = ∑ v ∈ S, u v • KaehlerDifferential.D k _ v)
  {s₁ : (Spec (.of w.curve.A₁)).asOver (Spec (.of k)) ⟶ Q.torsor.tot}
  {s₁' : (Spec (.of w.curve.A₁)).asOver (Spec (.of k)) ⟶ M.source.tot}
  (hs₁ : s₁ ≫ Q.torsor.proj = s₁' ≫ M.source.proj ≫ X ◁ algHomEquivSpec M.map)
  (hs₁' : s₁' ≫ M.source.proj ≫ fst _ _ = w.cover.ι₁) (hh₁ : s₁ ≫ h = w.sect₁)

include hG hD hpos hinj hr ha hκ hA hF hh hη hs₁ hs₁' hh₁

/-- **Residues of the coordinate of a simple root** at a normalised framed point. -/
theorem placeResidue_coordinate {j : J} {g : LoopGroup k (H ⧸ P.borel) A}
    (hM : (G j).HasClass M (loopTorsorClass k (H ⧸ P.borel) A g)) {x : ι → A⸨X⸩}
    (hg : subgroupPoints P.borel g = (D.lpos.map fun i => D.x i (x i)).prod)
    (hN : w.IsNormalised η ((G j).seriesFrame ≫ h))
    {m : (Spec (.of (FunctionField X))).asOver (Spec (.of k)) ⟶ hopfGroup k (H ⧸ P.borel)}
    (hm : M.IsMovedBy (algHomEquivSpec (fromOverlap w.cover) ≫ algHomEquivSpec w.curve.i₁ ≫ s₁)
      (algHomEquivSpec (fromOverlap w.cover) ≫ algHomEquivSpec w.curve.i₁ ≫ s₁') m) :
    (ofOverlap w.cover (w.curve.coord k))⁻¹ ∈ (FunctionField.place
        (ratPoint (movedPoint (A := .of k k) (G j).point (z.comp M.map)))).ring ∧
      placeResidue (FunctionField.place (ratPoint (movedPoint (A := .of k k) (G j).point
        (z.comp M.map)))) (algHomEquivSpec.symm m a • ∑ v ∈ S, ofChart w.cover (u v) •
          KaehlerDifferential.D k _ (ofChart w.cover v)) = κ * z ((x i).coeff (-1)) := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨φ, θ, hθ, hθ'⟩ := hN.map (CommAlgCat.ofHom (z.comp M.map) : Q.algebra ⟶ .of k k)
  have hφ : Function.Injective φ := by
    have := w.curve.finiteType₁
    exact PowerSeries.injective_of_pullbackForm_ne_zero (η := η i)
      (right_ne_zero_of_mul_eq_one (hθ' i))
  have hφF : algHomEquivSpec φ ≫ w.cover.ι₁ =
      algHomEquivSpec (PowerSeries.mapAlgHom (z.comp M.map)) ≫
        (G j).seriesFrame ≫ Q.torsor.proj ≫ fst _ _ := by
    have := congrArg (· ≫ F.proj) hθ
    simp only [Category.assoc, F.act_proj, lift_fst_assoc, w.sect₁_proj, hF] at this
    exact this.symm
  obtain ⟨e, π, b, b', he, hP, heπ, hπ, hb, hm⟩ :=
    hM.exists_expansion_eq hA z hφ hφF hs₁ hs₁' hm
  refine ⟨(hP _).2 ⟨φ w.curve.s, (he _).symm.trans (congrArg e ?_)⟩, ?_⟩
  · refine (inv_eq_of_mul_eq_one_right ?_).symm
    exact (map_mul (ofOverlap w.cover) _ _).symm.trans
      ((congrArg _ (w.curve.coord k).mul_inv).trans (map_one _))
  have hξ : algHomEquivSpec.symm b ξ = θ (ofAdd (D.P.root i)) :=
    ha.symm_character_apply hG hinj hr (F.eq_of_lift_act_eq (a := algHomEquivSpec φ ≫ w.sect₁) (by
      refine Eq.trans ?_ hθ
      have := congrArg (· ≫ h) hb
      simp only [Category.assoc, hh, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, hh₁] at this
      exact this.symm))
  obtain ⟨h₁, h₂⟩ := ha.pointHom_of_hasRootValue hG hD hpos hκ hg
  obtain ⟨ρ, hρ⟩ := ha.exists_symm_mul_mul_apply b b' (LaurentSeries.ofPowerSeriesAlgHom k k)
    (f := (LaurentSeries.mapCoeffAlgHom z).comp (pointHom g))
    ((congrArg (LaurentSeries.mapCoeffAlgHom z) h₁).trans (map_one _))
  have h₃ : e (algHomEquivSpec.symm m a) = algHomEquivSpec.symm (algHomEquivSpec e ≫ m) a := by
    have := algHomEquivSpec_comp e (algHomEquivSpec.symm m)
    rw [Equiv.apply_symm_apply] at this
    rw [← this, Equiv.symm_apply_apply]
    rfl
  have h₄ : (LaurentSeries.mapCoeffAlgHom z).comp (pointHom g) a =
      HahnSeries.C κ * LaurentSeries.mapCoeffAlgHom z (x i) := by
    refine (congrArg (LaurentSeries.mapCoeffAlgHom z) (h₂.trans (Algebra.smul_def _ _))).trans ?_
    refine (map_mul _ _ _).trans (congrArg (· * _) ?_)
    exact (AlgHom.commutes _ κ).trans (HahnSeries.ofPowerSeries_C κ)
  rw [placeResidue_smul_sum he hP heπ hπ S u _, ← hη, h₃, hm, hρ, hξ, h₄]
  exact LaurentSeries.coeff_mul_of_mul_eq_one (hθ' i) κ _ ρ

/-- **The linear form of a simple root at the transitions of a modification** is the sum of the
residues of the coordinates of the loops. -/
theorem apply_sub_eq_sum {l : ι → Module.Dual k w.curve.A} {p : RootPair X D b} (hp : w.IsPair l p)
    (hz : ∀ i y, p.zeros i y = 0) (hκ₀ : κ ≠ 0)
    (hω : ∑ v ∈ S, ofChart w.cover (u v) • KaehlerDifferential.D k _ (ofChart w.cover v) =
      -κ • fromOverlap w.cover (w.point (ofAdd (D.P.root i))) • p.form i)
    (hy : AreApart fun j => (G j).point) {g : J → LoopGroup k (H ⧸ P.borel) A}
    (hM : ∀ j, (G j).HasClass M (loopTorsorClass k (H ⧸ P.borel) A (g j))) {x : J → ι → A⸨X⸩}
    (hg : ∀ j, subgroupPoints P.borel (g j) = (D.lpos.map fun i => D.x i (x j i)).prod)
    (hN : ∀ j, w.IsNormalised η ((G j).seriesFrame ≫ h)) {h' : M.source.tot ⟶ F.tot}
    (hh' : M.source.act ≫ h' = lift (fst _ _ ≫ h') (snd _ _ ≫ borelProjection r) ≫ F.act)
    (hoff : M.off.hom ≫ h' = Q.torsor.pullbackFst _ ≫ h)
    {s₀ : (Spec (.of w.curve.A₀)).asOver (Spec (.of k)) ⟶ Q.torsor.tot}
    {s₀' : (Spec (.of w.curve.A₀)).asOver (Spec (.of k)) ⟶ M.source.tot}
    (hs₀ : s₀ ≫ Q.torsor.proj = s₀' ≫ M.source.proj ≫ X ◁ algHomEquivSpec M.map)
    (hs₀' : s₀' ≫ M.source.proj ≫ fst _ _ = w.cover.ι₀) (hh₀ : s₀ ≫ h = w.sect₀)
    (hh₀' : s₀' ≫ h' = w.sect₀) {β β' : H ⧸ P.borel →ₐ[k] w.curve.A}
    (hβ : algHomEquivSpec w.curve.i₁ ≫ s₁ =
      lift (algHomEquivSpec w.curve.i₀ ≫ s₀) (algHomEquivSpec β) ≫ Q.torsor.act)
    (hβ' : algHomEquivSpec w.curve.i₁ ≫ s₁' =
      lift (algHomEquivSpec w.curve.i₀ ≫ s₀') (algHomEquivSpec β') ≫ M.source.act)
    (hξ : β ξ = w.point (ofAdd (D.P.root i))) :
    l i (β' a - β a) = ∑ j, z ((x j i).coeff (-1)) := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨V, hV, hV', hη'⟩ := exists_opens_avoiding hA (fun j => (G j).point)
    (CommAlgCat.ofHom M.map) (CommAlgCat.ofHom z)
  have hV₀ : ∀ j s, (paramTuple (fun j => (G j).point) M.map j).left s ∉ V := hV
  obtain ⟨m₀, m₁, hm₀, hm₁, hm⟩ := exists_isMovedBy_generic w.cover hV₀
    (hη' _ not_isClosed_genericPoint) hs₀ hs₀' hβ hβ'
  have hξ₀ : algHomEquivSpec.symm m₀ ξ = 1 := by
    refine ha.symm_character_eq_one hG hinj hr (F.eq_of_lift_act_eq
      (a := algHomEquivSpec (fromOverlap w.cover) ≫ algHomEquivSpec w.curve.i₀ ≫ w.sect₀) ?_)
    have := hm₀.map_eq hoff hh'
    rw [F.action.act_one_point]
    simp only [Category.assoc, hh₀, hh₀'] at this
    exact this.symm
  have hs (β : H ⧸ P.borel →ₐ[k] w.curve.A) (q : H ⧸ P.borel) : algHomEquivSpec.symm
      (algHomEquivSpec (fromOverlap w.cover) ≫ algHomEquivSpec β) q =
        fromOverlap w.cover (β q) := by
    rw [← algHomEquivSpec_comp, Equiv.symm_apply_apply]
    rfl
  have key : fromOverlap w.cover (β' a - β a) = -algHomEquivSpec.symm m₀ a -
      fromOverlap w.cover (w.point (ofAdd (D.P.root i))) * -algHomEquivSpec.symm m₁ a := by
    have := congrArg (fun m => algHomEquivSpec.symm m a) hm
    simp only [ha.symm_mul_coordinate, hs, hξ, hξ₀] at this
    rw [map_sub]
    linear_combination -this
  have hc := (hy.map (CommAlgCat.ofHom (z.comp M.map) : Q.algebra ⟶ .of k k)).place_injective
  have hres (j : J) := placeResidue_coordinate hG hD hpos hinj hr ha hκ hA z hF hh hη hs₁ hs₁' hh₁
    (hM j) (hg j) (hN j) hm₁
  rw [hp.eq_sum_placeResidue hz hc (fun j => (hres j).1) i ?_ ?_ key]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h₁ := (hres j).2
    have h₂ : algHomEquivSpec.symm m₁ a • -κ • fromOverlap w.cover (w.point (ofAdd (D.P.root i))) •
        p.form i = κ • -algHomEquivSpec.symm m₁ a • ofOverlap w.cover
          (1 ⊗ₜ w.point (ofAdd (D.P.root i))) • p.form i := by
      rw [smul_comm, neg_smul, neg_smul, smul_neg]
      rfl
    rw [hω, h₂, map_smul, smul_eq_mul] at h₁
    exact mul_left_cancel₀ hκ₀ h₁
  · intro y hy hy'
    obtain ⟨t, rfl⟩ := FunctionField.exists_place_eq y
    have := w.cover.isOpenPair_ι.left
    refine neg_mem (IsMovedBy.apply_mem_ring hV₀ hs₀ hs₀'
      (g := algHomEquivSpec (fromOverlap w.cover) ≫ algHomEquivSpec w.curve.i₀) ?_ (m := m₀) ?_
      (hV' t hy') (w.cover.isAffineOpen₀.range_fromSpec.ge ((coord_mem_ring_iff _ t).1.1 hy)) a)
    · have := w.cover.isPullback_ι.w
      rw [Category.assoc, this, genericValue_eq, genericValue_left]
    · rwa [Category.assoc, Category.assoc]
  · intro y hy hy'
    obtain ⟨t, rfl⟩ := FunctionField.exists_place_eq y
    have := w.cover.isOpenPair_ι.right
    refine neg_mem (IsMovedBy.apply_mem_ring hV₀ hs₁ hs₁'
      (g := algHomEquivSpec (fromOverlap w.cover) ≫ algHomEquivSpec w.curve.i₁) ?_ (m := m₁) ?_
      (hV' t hy') (w.cover.isAffineOpen₁.range_fromSpec.ge ((coord_mem_ring_iff _ t).2.1 hy)) a)
    · rw [Category.assoc, genericValue_eq, genericValue_left]
    · rwa [Category.assoc, Category.assoc]

end TorusFrame

variable (hG : IsReductive k H) {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hF : IsRhoTorsor P.toBorelTorus θ F)
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
  (hχ : IsRootCharacter P F χ) (hD : D.torus = P.torus) (hb : P.HasBasedRootDatum D.P b)
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hinj : Function.Injective P.toBorelTorus.productHom)
  (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) (w : TorusFrame F)

include hG hθω hF hχ hD hb hlpos

/-- **The character of a modification**, over the ground field: it changes by the sum of the
residues of the simple coordinates of the loops, if the frames are normalised. -/
theorem IsRootCharacter.exists_differentials_of_bijective :
    ∃ η : b.support → Ω[w.curve.A₁⁄k], (∀ i, Submodule.span w.curve.A₁ {η i} = ⊤) ∧
      ∀ {J : Type u} [Fintype J] {E E' : BundlesOfType X (groupMap r) (constantType F)}
        (_ : Function.Bijective (algebraMap k E'.right.algebra))
        (G : J → SatakeTheory.MainEquivalence.FramedPoint E.right) (_ : AreApart fun j => (G j).point)
        (_ : ∀ j, w.IsNormalised η ((G j).seriesFrame ≫ E.toType ≫ F.pullbackFst _))
        (f : E.right.algebra →ₐ[k] E'.right.algebra)
        (a : MapOver (graphsComplementι (paramTuple (fun j => (G j).point) f))
          (E.right.torsor.pullback (offToBase _ f)) E'.right.torsor)
        (_ : a.hom ≫ E'.toType ≫ F.pullbackFst _ =
          E.right.torsor.pullbackFst _ ≫ E.toType ≫ F.pullbackFst _)
        {x : J → ι → E'.right.algebra⸨X⸩} {g : J → LoopGroup k (H ⧸ P.borel) E'.right.algebra}
        (_ : ∀ j, subgroupPoints P.borel (g j) = (D.lpos.map fun i => D.x i (x j i)).prod)
        (_ : ∀ j, (G j).HasClass (⟨f, E'.right.torsor, a⟩ : Modification _ _ E.right.torsor)
          (loopTorsorClass k (H ⧸ P.borel) _ (g j))),
        lineValue χ ((constantTypeFunctor hinj hr F).obj E') =
          f (lineValue χ ((constantTypeFunctor hinj hr F).obj E)) +
            ∑ j, ∑ i : b.support, (x j i).coeff (-1) := by
  classical
  obtain ⟨ξ, a, l, hl, hv⟩ := hχ.exists_linearForm w.twoCharts hG hr
  have : Finite ι := Set.finite_univ_iff.1 ((D.lneg.finite_toSet.union D.lpos.finite_toSet).subset
    fun i _ ↦ (em _).symm.imp (D.mem_lneg_iff i).2 id)
  have hi (i : b.support) : D.P.root i ∈ P.simpleRoots :=
    hb.image_support ▸ Set.mem_image_of_mem _ i.2
  have hpos (i) (h : i ∈ D.lpos) : D.P.root i ∈ P.positiveRoots :=
    (hb.isReduced_and_positiveRoots_eq hG).2 ▸ Set.mem_image_of_mem _ ((hlpos i).1 h)
  have hκ (i : b.support) : ∃ κ : k, κ ≠ 0 ∧ D.HasRootValue P (a ⟨_, hi i⟩) i κ :=
    (hl ⟨_, hi i⟩).1.exists_hasRootValue hG hD hpos
      ((hlpos i).2 (b.isPos_of_mem_support i.2)) rfl
  choose κ hκ₀ hκ using hκ
  let L (j : ι) : Module.Dual k w.curve.A :=
    if h : D.P.root j ∈ P.simpleRoots then l ⟨_, h⟩ else 0
  have hLi (i : b.support) : L i = l ⟨_, hi i⟩ := dif_pos (hi i)
  have hL (j) : w.coboundaries (D.P.root j) ≤ LinearMap.ker (L j) := by
    dsimp only [L]
    split_ifs with h
    · have h₀ {z} (hz : ∃ o₀ o₁, z = w.curve.i₀ o₀ - w.point (ofAdd (D.P.root j)) *
          w.curve.i₁ o₁) : l ⟨_, h⟩ z = 0 := ((hl ⟨_, h⟩).2.2 z).2 hz
      refine sup_le ?_ ?_
      · rintro _ ⟨z, rfl⟩
        exact h₀ ⟨z, 0, by simp⟩
      · rintro _ ⟨z, rfl⟩
        exact h₀ ⟨0, -z, by simp⟩
    · rw [LinearMap.ker_zero]
      exact le_top
  obtain ⟨p, hp, hz⟩ := TorusFrame.exists_isPair_of_isRhoTorsor hG hθω hF hb hL
    fun i h => hLi ⟨i, h⟩ ▸ (hl _).2.1
  have hω (i : b.support) := exists_formGenerator w.cover (smul_ne_zero (neg_ne_zero.2 (hκ₀ i))
      (smul_ne_zero (w.fromOverlap_point_ne_zero (D.P.root i)) (p.form_ne_zero i)))
    fun y => hp.formDivisor_smul_eq_zero hz i (neg_ne_zero.2 (hκ₀ i))
  choose S u hS hu using hω
  refine ⟨fun i => ∑ v ∈ S i, u i v • KaehlerDifferential.D k _ v, hS, ?_⟩
  intro J _ E E' hA G hy hN f a' ha' x g hg hM
  let z := (AlgEquiv.ofBijective (Algebra.ofId k E'.right.algebra) hA).symm.toAlgHom
  have hz' : Function.Injective z := AlgEquiv.injective _
  have hsum (q : P.simpleRoots → k) : ∑ᶠ α, q α = ∑ i : b.support, q ⟨_, hi i⟩ := by
    rw [← finsum_eq_sum_of_fintype]
    refine (finsum_eq_of_bijective (fun i : b.support => (⟨_, hi i⟩ : P.simpleRoots)) ⟨?_, ?_⟩
      fun _ => rfl).symm
    · exact fun i j h => Subtype.ext (D.P.root.injective (congrArg Subtype.val h))
    · rintro ⟨α, hα⟩
      obtain ⟨i, hi, rfl⟩ := hb.image_support.ge hα
      exact ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨s₀, s₁, β, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    w.exists_sectionsAt_point hG hinj hr (fun α => (hl α).1) hv E (z.comp f)
  obtain ⟨s₀', s₁', β', h₀', h₁', h₂', h₃', h₄', -, h₆'⟩ :=
    w.exists_sectionsAt_point hG hinj hr (fun α => (hl α).1) hv E' z
  refine hz' ?_
  rw [map_add, h₆', ← AlgHom.comp_apply, h₆, hsum, hsum, map_sum]
  simp only [map_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hE : (E.toType ≫ F.pullbackFst _) ≫ F.proj = E.right.torsor.proj ≫ fst _ _ := by
    rw [Category.assoc, SchemeTorsor.pullbackFst_proj, reassoc_of% E.toType_proj, whiskerLeft_fst]
  have hs {B : Type u} [CommRing B] [Algebra k B]
      {q : (Spec (.of B)).asOver (Spec (.of k)) ⟶ X}
      {s : (Spec (.of B)).asOver (Spec (.of k)) ⟶ E.right.torsor.tot}
      {s' : (Spec (.of B)).asOver (Spec (.of k)) ⟶ E'.right.torsor.tot}
      (h : s ≫ E.right.torsor.proj =
        lift q (algHomEquivSpec ((Algebra.ofId k B).comp (z.comp f))))
      (h' : s' ≫ E'.right.torsor.proj = lift q (algHomEquivSpec ((Algebra.ofId k B).comp z))) :
      s ≫ E.right.torsor.proj = s' ≫ E'.right.torsor.proj ≫ X ◁ algHomEquivSpec f := by
    rw [h, reassoc_of% h', lift_whiskerLeft, ← algHomEquivSpec_comp]
    rfl
  have key := TorusFrame.apply_sub_eq_sum (M := ⟨f, E'.right.torsor, a'⟩) hG hD hpos hinj hr
    (hl ⟨_, hi i⟩).1 (hκ i) hA z (h := E.toType ≫ F.pullbackFst _) hE E.act_toType_pullbackFst rfl
    (hs h₁ h₁') (by rw [reassoc_of% h₁', lift_fst]) h₃ hp hz (hκ₀ i) (hu i) hy hM hg hN
    (h' := E'.toType ≫ F.pullbackFst _) E'.act_toType_pullbackFst ha' (hs h₀ h₀')
    (by rw [reassoc_of% h₀', lift_fst]) h₂ h₂' h₄ h₄' (h₅ _)
  rw [hLi, map_sub, sub_eq_iff_eq_add'] at key
  exact key

end LanglandsStatement

end
