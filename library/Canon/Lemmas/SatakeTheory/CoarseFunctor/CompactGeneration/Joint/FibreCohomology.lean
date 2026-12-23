import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.ConstantVersal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.CoproductBundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.TargetChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalData

/-!
# Cohomology of forms on the coproduct of two charts of the gerbe

Let `p` be the chart of framed bundles in the gerbe of square roots of a line on the stack of
bundles, and `b` a smooth chart with coordinates and a constant Lie algebra.  On the coproduct of
`p` and `b` the forms with values in a good bundle and in the operators from `b` have finitely
generated cohomology over the differential operators of `b`, if the good bundle is contracted at
the points of `b` where the bundle has no frame.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.finite_homology_of_isGerbeChart`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry LanglandsStatement
open HopfAlgebra (IsSelfPairing)
open LanglandsSpectral (FrameScheme)
open SatakeTheory.CoarseFunctor.FamilyDerivation (ofSource ofTarget)
open SatakeTheory.CoarseFunctor.Fibres SatakeTheory.CoarseFunctor.Presentation
open SatakeTheory.CoarseFunctor.Point (IsContracting)

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] rightModule rightModule_smulCommClass rightModule_isHorizontalSMul
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ} {c : Fin n → Fin n → H}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {p b d : SquareRootPoint L}
  {i : p ⟶ d} {j : b ⟶ d}

/-- **Finitely generated cohomology of forms on the coproduct of two charts.**  The constants of the
chart of framed bundles are the matrices on the frame, the numbers on the generator of the root and
the vectors on the coordinates.  The functions `h` cut out the part of the target where the twist
has a frame. -/
theorem finite_homology_of_isGerbeChart (hc : FDComod.IsComatrix (k := k) c)
    {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ)
    -- the chart of framed bundles
    {m : ℤ} {a : ℕ} {Q : FrameScheme C.toTwoChartCurve c m a} {P : Restriction C p.point}
    {v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c}
    {y : Fin (Nat.card Q.ι) → p.point.algebra} {δ : p.root} (hp : IsGerbeChart Q P v y δ)
    {θ : FrameLie k (Fin a) (Fin (Nat.card Q.ι)) →ₗ⁅k⁆ Atiyah P.family}
    (hθv : ∀ x, (θ x).mapPair ∘ v =
      P.family.twistFrame c (x.1.1.transpose.map (algebraMap k p.point.algebra)) v)
    (hθδ : ∀ x, (rootForm P hp.span_eq_top).1 (θ x) = algebraMap k p.point.algebra x.1.2)
    (hθy : ∀ x l, (θ x).base (y l) = algebraMap k p.point.algebra (x.2 l))
    -- the target
    {B : Restriction C b.point} [Algebra.Smooth k b.point.algebra] {N₀ : ℕ}
    (cB : CoordinateSystem k b.point.algebra (Fin N₀)) {𝔟 : Type u} [LieRing 𝔟] [LieAlgebra k 𝔟]
    [Module.Finite k 𝔟] {η : 𝔟 →ₗ⁅k⁆ Atiyah B.family} (hη : IsConstantAlgebra η) {a₁ : ℕ} {m₁ : ℤ}
    {v₁ : Fin a₁ → B.family.P₀.rows c × B.family.P₁.rows c}
    (hB : Function.Surjective (B.family.cech c m₁)) (hv₁ : B.family.IsFrame c m₁ v₁) {δ₁ : b.root}
    (hδ₁ : Submodule.span ((bunStack X _).p.obj b.point) {δ₁} = ⊤)
    -- the coproduct
    (D : Restriction C d.point)
    (hd : ∀ {z : SquareRootPoint L} (f₁ : p ⟶ z) (f₂ : b ⟶ z),
      ∃! s : d ⟶ z, i ≫ s = f₁ ∧ j ≫ s = f₂)
    [Algebra p.point.algebra d.point.algebra] [IsScalarTower k p.point.algebra d.point.algebra]
    [Algebra b.point.algebra d.point.algebra] [IsScalarTower k b.point.algebra d.point.algebra]
    (hi : IsScalarTower.toAlgHom k p.point.algebra d.point.algebra = i.point.map.hom)
    (hj : IsScalarTower.toAlgHom k b.point.algebra d.point.algebra = j.point.map.hom)
    [Module.Flat b.point.algebra d.point.algebra]
    {φ : FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟 →ₗ⁅k⁆ Atiyah D.family}
    (hφi : ∀ x, ofTarget (P.hom D i.point) (φ x) = ofSource (P.hom D i.point) (θ x.1))
    (hφj : ∀ x, ofTarget (B.hom D j.point) (φ x) = ofSource (B.hom D j.point) (η x.2))
    -- the open locus of the target
    {κ : Type} [Finite κ] {h : κ → b.point.algebra}
    (hh : ∀ l {S : Type u} [CommRing S] [Algebra k S] {f : b.point.algebra →ₐ[k] S}
      {T : TwoChartTorsor H C.toTwoChartCurve S}, TwoChartTorsor.Hom f B.family T →
        IsUnit (f (h l)) → Function.Surjective (T.cech c (m - 1)) ∧
          ∃ v₀ : Fin a → T.P₀.rows c × T.P₁.rows c, T.IsFrame c m v₀)
    (hspan : Ideal.span (Set.range fun l => algebraMap b.point.algebra d.point.algebra (h l)) = ⊤)
    -- the bundles
    (I : Ideal C.toTwoChartCurve.A₀) [Module.Finite k (C.toTwoChartCurve.A₀ ⧸ I)] (e : ℤ) (l q : ℕ)
    (hcontr : ∀ t : b.point.algebra →ₐ[k] k, (∀ i, t (h i) = 0) → ∃ ξ : Atiyah B.family,
      IsContracting (RingHom.ker t) (GoodBundle hv₁ (rootForm B hδ₁) I e l q) ξ)
    -- the actions on the source
    [LieRingModule (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) k]
    [LieRinehartRing k (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟)]
    [LieRingModule (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) p.point.algebra]
    [IsFlatConnection k (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟) p.point.algebra]
    [Module k (GoodBundle hp.isFrame (rootForm P hp.span_eq_top) I e l q)]
    [IsScalarTower k p.point.algebra
      (GoodBundle hp.isFrame (rootForm P hp.span_eq_top) I e l q)]
    [LieRingModule (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟)
      (GoodBundle hp.isFrame (rootForm P hp.span_eq_top) I e l q)]
    [IsEquivariantModule p.point.algebra (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟)
      (GoodBundle hp.isFrame (rootForm P hp.span_eq_top) I e l q)]
    [IsFlatConnection k (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟)
      (GoodBundle hp.isFrame (rootForm P hp.span_eq_top) I e l q)]
    (hE : ∀ (x : FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟)
      (s : GoodBundle hp.isFrame (rootForm P hp.span_eq_top) I e l q), ⁅x, s⁆ = ⁅θ x.1, s⁆)
    (ρ : ConstantAction k p.point.algebra (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟)
      (differentialOperators k d.point.algebra))
    (hρ : ρ.coeff = (mulOperator (k := k)).toRingHom.comp
      (algebraMap p.point.algebra d.point.algebra))
    (hfield : ∀ x r, (ρ.field x).1 r = ⁅φ x, r⁆) (N : ℕ) :
    Module.Finite (differentialOperators k b.point.algebra)ᵐᵒᵖ
      ((formsComplex k (differentialOperators k b.point.algebra)ᵐᵒᵖ
        (FrameLie k (Fin a) (Fin (Nat.card Q.ι)) × 𝔟)
        (GoodBundle hp.isFrame (rootForm P hp.span_eq_top) I e l q ⊗[p.point.algebra]
          ρ.Representation (transferOperators k b.point.algebra d.point.algebra))).homology N) := by
  have h₁ := Q.existsUnique_point hp.surjective_cech hp.isFrame
  obtain ⟨x, hx, -⟩ := h₁
  have h₂ := GoodBundle.exists_equiv_of_points D hc hσ i j hi hj
    (TwoChartTorsor.surjective_cech_mono hp.surjective_cech (by omega)) hp.isFrame hB hv₁
    hp.span_eq_top hδ₁ I e l q
  obtain ⟨Ψ, hΨ⟩ := h₂
  have := hη.finite_projective.1
  have := hη.finite_projective.2
  have := (GoodBundle.finite_projective hc hv₁ (rootForm B hδ₁) I e l q).1
  have := (GoodBundle.finite_projective hc hv₁ (rootForm B hδ₁) I e l q).2
  -- the localisations
  let R (l : κ) := Localization.Away (h l)
  let B' (l : κ) := Localization.Away (j.point.map.hom (h l))
  let g (l : κ) : b.point.algebra →+* B' l :=
    (algebraMap d.point.algebra (B' l)).comp j.point.map.hom.toRingHom
  have hg (l : κ) : IsUnit (g l (h l)) :=
    IsLocalization.Away.algebraMap_isUnit (j.point.map.hom (h l))
  let _ (l : κ) : Algebra (R l) (B' l) := (IsLocalization.Away.lift (h l) (hg l)).toAlgebra
  have hRB (l : κ) (s : b.point.algebra) : algebraMap (R l) (B' l) (algebraMap _ (R l) s) =
      algebraMap d.point.algebra (B' l) (j.point.map.hom s) :=
    IsLocalization.Away.lift_eq (h l) (hg l) s
  have hS (s : b.point.algebra) :
      algebraMap b.point.algebra d.point.algebra s = j.point.map.hom s := DFunLike.congr_fun hj s
  have (l : κ) : IsScalarTower b.point.algebra (R l) (B' l) := .of_algebraMap_eq fun s =>
    (IsScalarTower.algebraMap_apply b.point.algebra d.point.algebra (B' l) s).trans
      ((congrArg _ (hS s)).trans (hRB l s).symm)
  have (l : κ) : IsScalarTower k (R l) (B' l) := .of_algebraMap_eq fun t => by
    rw [IsScalarTower.algebraMap_apply k b.point.algebra (R l),
      ← IsScalarTower.algebraMap_apply b.point.algebra (R l) (B' l),
      ← IsScalarTower.algebraMap_apply k b.point.algebra (B' l)]
  have (l : κ) : IsLocalization.Away (algebraMap b.point.algebra d.point.algebra (h l)) (B' l) :=
    (hS (h l)).symm ▸ inferInstance
  have h₃ (l : κ) := hp.exists_section hδ₁ hd (hh l) (R l)
  have h₄ (l : κ) := hp.exists_frameEntries (D₁ := D) hc hδ₁ hd (hh l) hx (R l) (B' l) (hRB l)
  choose π hπ using h₃
  choose M r hf hf₁ hB' hder using h₄
  choose f' hf' hsum using hf₁
  let π' (l : κ) : d.point.algebra →ₐ[b.point.algebra] R l :=
    { π l with commutes' := fun s => (congrArg (π l) (hS s)).trans (hπ l s) }
  have hu : IsUnit (i.point.map.hom (∑ l, x (partFunctions Q l) * y l)) :=
    (hp.isUnit hx).map i.point.map.hom
  have hv (l : κ) : algebraMap d.point.algebra (B' l) (hu.unit : d.point.algebra) =
      ∑ l', algebraMap d.point.algebra (B' l) (i.point.map.hom (x (partFunctions Q l'))) *
        algebraMap d.point.algebra (B' l) (i.point.map.hom (y l')) := by
    rw [IsUnit.unit_spec, map_sum, map_sum]
    exact Finset.sum_congr rfl fun l' _ => by rw [map_mul, map_mul]
  refine finite_homology_of_lieHom (y := fun l => i.point.map.hom (y l)) (v := hu.unit) cB
    hη.isBaseChange (fun z s => ?_) (fun z l => ?_) hspan π' (fun l z => ?_) hf hf' hsum hv
    (fun l z => ?_) hcontr ρ hρ hfield Ψ (fun z E hz r s => ?_) N
  · exact (congrArg (φ z).base (hS s)).trans
      ((LinearMap.congr_fun (congrArg FamilyDerivation.base (hφj z)) s).trans (hS _).symm)
  · exact (LinearMap.congr_fun (congrArg FamilyDerivation.base (hφi z)) (y l)).trans
      ((congrArg i.point.map.hom (hθy z.1 l)).trans (i.point.map.hom.commutes _))
  · exact hder l (hθv z) (hθδ z) (hφi (z, 0)).symm
      ((hφj (z, 0)).trans ((congrArg _ η.map_zero).trans (map_zero _)))
  · exact (hv l).symm ▸ hB' l z
  · exact (hΨ (θ z.1) (η z.2) (φ z) (hφi z).symm (hφj z).symm E hz r s).trans
      (congrArg (fun t => Ψ (⁅φ z, r⁆ ⊗ₜ s + r ⊗ₜ t)) (hE z s).symm)

end SatakeTheory.CoarseFunctor.Joint
