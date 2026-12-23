import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ModifyingLoops
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.SpecialLoops
import Canon.Lemmas.MainEquivalence.Hecke.SchubertLoops
import Canon.Lemmas.MainEquivalence.Uniformisation.FrameChanges
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopSpreading

/-!
# Loops over larger fields that modify bundles with covectors

Let a translation be the only loop in the closure of its orbit that changes a bundle over the ground
field with a covector into one with a covector of a half-twisted crystal. Then it is the only one
over larger fields, too.

## Main results

* `SatakeTheory.MainEquivalence.mul_mem_modifyingLoops`: loops followed by arcs.
* `SatakeTheory.MainEquivalence.exists_mem_modifyingLoopsFor`: larger fields.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement LaurentSeries Opposite LanglandsTheory
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}

include hG in
/-- Loops that modify a bundle with a covector do so when they are followed by arcs. -/
theorem mul_mem_modifyingLoops {A : Type u} [CommRing A] [Algebra k A]
    {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)} {E : BunPoint X (hopfGroup k H)}
    {r : DiscFrame ht E} {ξ : Covector (X := bunStack X (hopfGroup k H)) E}
    {g c : LoopGroup k H E.algebra} (hg : g ∈ modifyingLoops α r ξ)
    (hc : c ∈ (ArcGroup.toLoopGroup k H E.algebra).range) : g * c ∈ modifyingLoops α r ξ := by
  obtain ⟨F, ξ₁, h₁, hN⟩ := hg
  obtain ⟨c, rfl⟩ := hc
  obtain ⟨F'⟩ := Glueing.nonempty (r.offPoint.move
    (loopSection k H E.algebra (g * ArcGroup.toLoopGroup k H E.algebra c)))
  obtain ⟨ξ', u, hu, hu', h'⟩ := h₁.exists_isMoved_mul hG c F'
  have : IsIso (𝟙 E.algebra) := inferInstance
  obtain ⟨v, -, hv⟩ := exists_isMap_inv (E := F.toBun) (E' := F'.toBun) hu hu'
  exact ⟨F', ξ', h', hN.of_isMap hv⟩

variable {K : Type u} [Field K] [Algebra k K] {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}
  (hα : ∀ (E : BunPoint X (hopfGroup k H)) (_ : IsField E.algebra)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E),
    IsCovectorOf α ξ → ∀ D, ξ.toFun (𝟙 E) D = 0)
  {ι Λ : Type u} [Finite ι] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base} {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x)
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  (r : DiscFrame ht ⟨.of k k, T⟩)
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}

include hG hα hD hev in
/-- **Larger fields**: if a translation is the only loop in the closure of its orbit that modifies a
bundle with a covector, then it stays so over an algebraically closed field with a point of the
spectrum. -/
theorem exists_mem_modifyingLoopsFor {l : Λ →+ ℤ} (h : D.tpow (ofAdd l) ∈ modifyingLoops α r ξ)
    (h' : ∀ g ∈ modifyingLoops α r ξ, g ∈ D.schubertUnion b l →
      (D.tpow (ofAdd l))⁻¹ * g ∈ (ArcGroup.toLoopGroup k H k).range) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (χ : K →ₐ[k] Ω)
      (T' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k Ω))))
      (r' : DiscFrame ht ⟨.of k Ω, T'⟩)
      (u : (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H)) ⟶ ⟨.of k Ω, T'⟩)
      (ξ' : Covector (X := bunStack X (hopfGroup k H))
        (⟨.of k Ω, T'⟩ : BunPoint X (hopfGroup k H))),
      ξ.IsMap u ξ' ∧ D.power l ∈ modifyingLoopsFor α χ r' ξ' ∧
        ∀ g ∈ modifyingLoopsFor α χ r' ξ', g ∈ D.boundedLoops b l →
          (D.power l)⁻¹ * g ∈ (ArcGroup.toLoopGroup k H Ω).range := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨F, ξ₁, hξ₁, hN⟩ := h
  obtain ⟨Ω, _, _, _, f, χ, hf⟩ := hN.exists_isCovectorFor hG
  let φ : CommAlgCat.of k k ⟶ .of k Ω := CommAlgCat.ofHom f
  obtain ⟨G⟩ := Glueing.nonempty (r.offPoint.push φ)
  let r' := discFrame G
  let u : (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H)) ⟶ G.toBun := r.toPush φ G
  have hu : r'.hom ≫ u.torsor.hom = (pointCover ht).disc.map u.map.op ≫ r.hom :=
    (Glueing.ofFrame (C := pointCover ht) ⟨.of k k, T⟩ r.hom r.hom_proj).frame_hom G
      (r.offPoint.toPush φ)
  obtain ⟨ξ', hξ', -⟩ := existsUnique_isMap_bunStack hμ ξ u
  have hpow (K : Type u) [Field K] [Algebra k K] (m : Λ →+ ℤ) :
      D.power m = loopTranslation P m K := power_eq_loopTranslation_of_cell hD hev K m
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, χ, G.torsor, r', u, ξ', hξ', ?_, ?_⟩
  · obtain ⟨F'⟩ := Glueing.nonempty (r'.offPoint.move (loopSection k H (.of k Ω) (D.power l)))
    have hg : pointsMap k H (mapCoeffAlgHom u.map.hom) (D.tpow (ofAdd l)) =
        D.power (K := Ω) l :=
      (congrArg _ (hpow k l)).trans ((_root_.MainEquivalence.map_loopTranslation l f).trans
        (hpow Ω l).symm)
    obtain ⟨ξ₁', h₁, h₂⟩ := hf (T := F'.torsor) (F.hom F' (moveOff hu hg)) rfl
    exact ⟨F', ξ₁', hξ₁.of_isMap hu hg hG D hξ' h₁, h₂⟩
  · rintro _ hg ⟨m, a, a', hm, hml, rfl⟩
    obtain ⟨R, a₁, hR, hc⟩ := exists_arc_of_fg P m a
    have := R.fg_iff_finiteType.1 hR
    let g := ArcGroup.toLoopGroup k H R a₁ * loopTranslation P m R
    -- the loop over the algebra of finite type modifies the bundle over the larger field
    obtain ⟨F₁, ζ', hζ', hN'⟩ : LoopGroup.map k H R.val g ∈ modifyingLoops α r' ξ' := by
      have h₁ := mul_mem_modifyingLoops hG (modifyingLoopsFor_subset hg)
        (mul_mem (inv_mem ⟨a', rfl⟩) hc)
      have e : ArcGroup.toLoopGroup k H Ω a * D.power m * ArcGroup.toLoopGroup k H Ω a' *
          ((ArcGroup.toLoopGroup k H Ω a')⁻¹ * ((ArcGroup.toLoopGroup k H Ω a *
            loopTranslation P m Ω)⁻¹ * LoopGroup.map k H R.val g)) = LoopGroup.map k H R.val g := by
        rw [hpow]
        group
      exact e ▸ h₁
    -- so its values at the points over the ground field modify the bundle
    have h₁ (v : R →ₐ[k] k) : (D.tpow (ofAdd l))⁻¹ * LoopGroup.map k H v g ∈
        (ArcGroup.toLoopGroup k H k).range := by
      obtain ⟨F₂⟩ := Glueing.nonempty (r.offPoint.move
        (loopSection k H (.of k k) (LoopGroup.map k H v g)))
      obtain ⟨ζ, hζ, hN₂⟩ := exists_isMoved_isCovectorOf hG hα D hu hξ' (Field.toIsField k)
        (Field.toIsField Ω) (R := .of k R) (f := CommAlgCat.ofHom (Algebra.ofId k R))
        (j := CommAlgCat.ofHom R.val) Subtype.val_injective
        (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] Ω) _ _)) (v := CommAlgCat.ofHom v)
        (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _)) g (F' := F₁) hζ' hN' F₂
      refine h' _ ⟨F₂, ζ, hζ, hN₂⟩ ⟨m, hm, hml, _, ⟨ArcGroup.map k H v a₁, rfl⟩, 1, one_mem _, ?_⟩
      rw [mul_one, _root_.MainEquivalence.toLoopGroup_arcMap]
      refine (map_mul (LoopGroup.map k H v) _ _).trans (congrArg (_ * ·) ?_)
      exact (_root_.MainEquivalence.map_loopTranslation m v).trans (hpow k m).symm
    obtain ⟨c, hc'⟩ := mem_range_toLoopGroup_of_forall (g := (loopTranslation P l R)⁻¹ * g)
      fun v => by
        rw [map_mul, map_inv, _root_.MainEquivalence.map_loopTranslation, ← hpow k l]
        exact h₁ v
    have e : (D.power l)⁻¹ * (ArcGroup.toLoopGroup k H Ω a * D.power m *
        ArcGroup.toLoopGroup k H Ω a') = LoopGroup.map k H R.val ((loopTranslation P l R)⁻¹ * g) *
          (((ArcGroup.toLoopGroup k H Ω a * loopTranslation P m Ω)⁻¹ *
            LoopGroup.map k H R.val g)⁻¹ * ArcGroup.toLoopGroup k H Ω a') := by
      rw [map_mul, map_inv, _root_.MainEquivalence.map_loopTranslation, hpow, hpow]
      group
    rw [e]
    exact mul_mem ⟨ArcGroup.map k H R.val c, (_root_.MainEquivalence.toLoopGroup_arcMap _ c).trans
      (congrArg _ hc')⟩ (mul_mem (inv_mem hc) ⟨a', rfl⟩)

end SatakeTheory.MainEquivalence

end
