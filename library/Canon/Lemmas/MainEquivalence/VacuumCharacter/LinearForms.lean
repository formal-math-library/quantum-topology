import Canon.Lemmas.LanglandsStatement.Whittaker.AffinePoints
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterExtension
import Canon.Lemmas.MainEquivalence.VacuumCharacter.RootCoordinate
import Canon.Lemmas.MainEquivalence.VacuumCharacter.Transition

/-!
# The character of `Bun_N` in terms of transitions

Let the torus bundle `F` have sections on two affine charts that meet in a third. A point of `Bun_N`
with fixed torus bundle `F` has a transition, a point of the radical on the overlap, and every point
of the radical is a transition. The character of `Bun_N` given by extension classes is the sum, over
the simple roots, of a linear form of the coordinate of the root at the transition. The form of a
root vanishes exactly on the differences of functions on the two charts, so it is a basis of the
dual of the first cohomology of the line of the root.

## Main results

* `LanglandsStatement.exists_bunUnipotentPoint`: the point with a given transition.
* `LanglandsStatement.IsRootCharacter.exists_linearForm`: the character and the linear forms.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
open BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra
open scoped MonObj TensorProduct

namespace LanglandsStatement

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]

section Exists

variable {P : BorelTorus k H X} (hH : IsReductive k H) {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel}
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts X C F R₀ R₁ R a₀ a₁)

include hH hr in
/-- **Every point of the radical on the overlap is the transition of a point of `Bun_N`.** -/
theorem exists_bunUnipotentPoint (A : CommAlgCat.{u} k)
    (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)) :
    ∃ (E : SchemeTorsor P.borelGroup (C ⊗ affineBase A)) (h : E.tot ⟶ F.tot)
      (_ : InducesTorusTorsor (fst C _) E F h)
      (G : SchemeTorsor P.ambientGroup (C ⊗ affineBase A)) (w : E.tot ⟶ G.tot)
      (_ : InducesGroupTorsor (𝟙 _) E G w) (e₀ : (c.frame A).piece₀ ⟶ E.tot)
      (e₁ : (c.frame A).piece₁ ⟶ E.tot),
      (c.frame A).IsTransition (borelProjection r) P.torusInclusion P.radicalInclusion E h e₀ e₁
        (radicalPoint _ g) := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  obtain ⟨E, h, e₀, e₁, ht⟩ := SchemeTorsor.TwoPieceFrame.exists_isTransition
    (torusInclusion_borelProjection hr) (radicalInclusion_borelProjection hr) (c.frame A)
    (radicalPoint _ g)
  have hh := (inducesTorusTorsor_iff hinj hr).2 ⟨ht.proj, ht.equivariant⟩
  obtain ⟨G, w, hw⟩ := BunUnipotentPoint.exists_inducedGroupTorsor hA hinj hr c ⟨A, E⟩ hh
  exact ⟨E, h, hh, G, w, hw, e₀, e₁, ht⟩

end Exists

variable {P : Pinning k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.toBorelTorus.torusGroup C}
  {χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R}
  {a₁ : R₁ ⟶ R} (c : TwoCharts X C F R₀ R₁ R a₀ a₁)

section Root

variable {α : X} {ξ a : H ⧸ P.borel} (h : IsSimpleRootCoordinate P α ξ a) {W : C.left.Modules}
  {i : F.associatedBundle (FDComod.character k α) ⟶ W}
  {π : W ⟶ Scheme.Modules.structureModule C.left} {hi : i ≫ π = 0}
  (hs : (ShortComplex.mk i π hi).ShortExact)

include h hs in
/-- The multiple of the extension of one simple root as a linear form of its coordinate. -/
theorem IsSimpleRootCoordinate.exists_linearForm
    (hW : IsEmpty {s : Scheme.Modules.structureModule C.left ⟶ W // s ≫ π = 𝟙 _})
    {ρ : ∀ A : BunUnipotentPoint P.toBorelTorus C F, A.borel.algebra}
    (hρ : ∀ A, IsExtensionMultiple A ξ a i π (ρ A))
    (hH : IsReductive k H) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) :
    ∃ l : R →ₗ[k] k, l ≠ 0 ∧
      (∀ z, l z = 0 ↔ ∃ o₀ o₁, z = a₀ o₀ - c.point (Multiplicative.ofAdd α) * a₁ o₁) ∧
      ∀ (A : BunUnipotentPoint P.toBorelTorus C F)
        (e₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot)
        (e₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot)
        (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A.borel.algebra)),
        (c.frame A.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
          P.radicalInclusion A.borel.torsor A.toFixed e₀ e₁ (radicalPoint _ g) →
        ρ A = TensorProduct.lid k A.borel.algebra
          (l.rTensor A.borel.algebra (pointHom g (P.radicalRestriction a))) := by
  obtain ⟨γ, hγ, hγ'⟩ := exists_transition_coordinate c hs (ξ := ξ) (a := a)
  let τ : R := c.point (Multiplicative.ofAdd α)
  let D : Submodule k R := LinearMap.range
    (LinearMap.coprod a₀.hom.toLinearMap (-(LinearMap.mulLeft k τ ∘ₗ a₁.hom.toLinearMap)))
  have hD (z : R) : z ∈ D ↔ ∃ o₀ o₁, z = a₀ o₀ - τ * a₁ o₁ := by
    constructor
    · rintro ⟨⟨o₀, o₁⟩, rfl⟩
      exact ⟨o₀, o₁, by simp [sub_eq_add_neg]⟩
    · rintro ⟨o₀, o₁, rfl⟩
      exact ⟨(o₀, o₁), by simp [sub_eq_add_neg]⟩
  have hγD : γ ∉ D := fun h' ↦ by
    obtain ⟨o₀, o₁, ho⟩ := (hD γ).1 h'
    obtain ⟨s, hs⟩ := hγ o₀ o₁ ho
    exact hW.false ⟨s, hs⟩
  have key (A : BunUnipotentPoint P.toBorelTorus C F)
      (e₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot)
      (e₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot)
      (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A.borel.algebra))
      (ht : (c.frame A.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
        P.radicalInclusion A.borel.torsor A.toFixed e₀ e₁ (radicalPoint _ g)) :
      ∃ q₀ q₁, γ ⊗ₜ ρ A + pointHom g (P.radicalRestriction a) =
        (chartMap a₀).app A.borel.algebra q₀ - (τ ⊗ₜ 1) * (chartMap a₁).app A.borel.algebra q₁ := by
    obtain ⟨b, hb, hξ, ha⟩ := h.exists_radicalPoint_mul_charPoint hH g
      ((chartLeft R A.borel.algebra).hom.toRingHom.toMonoidHom.comp c.point)
    have hp : (c.frame A.borel.algebra).point ≫ P.torusInclusion =
        charPoint ((chartLeft R A.borel.algebra).hom.toRingHom.toMonoidHom.comp c.point) ≫
          P.torusInclusion :=
      congrArg (· ≫ P.torusInclusion) (affineMap_charPoint _ _)
    have ht' := ht.transition
    rw [hp, hb] at ht'
    obtain ⟨q₀, q₁, hq⟩ := hγ' A (ρ A) (hρ A) e₀ e₁ b ht.lift₀_map ht.lift₀_proj ht.lift₁_proj ht'
    rw [ha, hξ] at hq
    exact ⟨q₀, q₁, hq⟩
  have hsurj (z : R) : ∃ s : k, s • γ + z ∈ D := by
    obtain ⟨g, hg⟩ := h.exists_pointHom_eq hH (R := (chartFunctor R).obj (CommAlgCat.of k k))
      (z ⊗ₜ 1)
    obtain ⟨E, v, hv, G, w, hw, e₀, e₁, ht⟩ :=
      exists_bunUnipotentPoint hH hr c (CommAlgCat.of k k) g
    obtain ⟨q₀, q₁, hq⟩ := key ⟨⟨CommAlgCat.of k k, E⟩, v, hv, G, w, hw⟩ e₀ e₁ g ht
    have hrid {B : CommAlgCat.{u} k} (b : B ⟶ R) (q : B ⊗[k] k) : Algebra.TensorProduct.rid k k R
        (Algebra.TensorProduct.map b.hom (AlgHom.id k k) q) =
          b (Algebra.TensorProduct.rid k k B q) := by
      induction q using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
      | tmul x y => simp
    refine ⟨ρ ⟨⟨CommAlgCat.of k k, E⟩, v, hv, G, w, hw⟩, (hD _).2
      ⟨Algebra.TensorProduct.rid k k R₀ q₀, Algebra.TensorProduct.rid k k R₁ q₁, ?_⟩⟩
    rw [hg] at hq
    have := congrArg (Algebra.TensorProduct.rid k k R) hq
    rw [map_add, map_sub, map_mul, Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul,
      Algebra.TensorProduct.rid_tmul, one_smul, one_smul] at this
    exact this.trans (congrArg₂ (· - τ * ·) (hrid a₀ q₀) (hrid a₁ q₁))
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hγD inferInstance
  let l : R →ₗ[k] k := -(f γ)⁻¹ • f
  have hlγ : l γ = -1 := by simp [l, hf]
  have hlD : ∀ z ∈ D, l z = 0 := fun z hz ↦ by
    have : f z = 0 := by
      rw [← Submodule.mem_bot k, ← hf']
      exact Submodule.mem_map_of_mem hz
    simp [l, this]
  refine ⟨l, fun h ↦ by simp [h] at hlγ, fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ hlD z ((hD z).2 hz)⟩,
    fun A e₀ e₁ g ht ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hsurj z
    have := hlD _ hs
    rw [map_add, map_smul, hlγ, hz, add_zero, smul_eq_mul, mul_neg_one, neg_eq_zero] at this
    rw [this, zero_smul, zero_add] at hs
    exact (hD z).1 hs
  · obtain ⟨q₀, q₁, hq⟩ := key A e₀ e₁ g ht
    let L : R ⊗[k] A.borel.algebra →ₗ[k] A.borel.algebra :=
      (TensorProduct.lid k A.borel.algebra).toLinearMap ∘ₗ l.rTensor A.borel.algebra
    have h₀ (q : R₀ ⊗[k] A.borel.algebra) :
        L (Algebra.TensorProduct.map a₀.hom (AlgHom.id k _) q) = 0 := by
      induction q using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | tmul x y =>
        have : l (a₀ x) = 0 := hlD _ ((hD _).2 ⟨x, 0, by simp⟩)
        exact (congrArg (· • y) this).trans (zero_smul k y)
    have h₁ (q : R₁ ⊗[k] A.borel.algebra) :
        L ((τ ⊗ₜ 1) * Algebra.TensorProduct.map a₁.hom (AlgHom.id k _) q) = 0 := by
      induction q using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy, add_zero]
      | tmul x y =>
        have : l (τ * a₁ x) = 0 := neg_eq_zero.1 ((map_neg l _).symm.trans
          (hlD _ ((hD _).2 ⟨0, x, by simp⟩)))
        rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        exact (congrArg (· • y) this).trans (zero_smul k y)
    have := congrArg L hq
    rw [map_add, map_sub] at this
    have e : L (γ ⊗ₜ ρ A) = - ρ A := by simp [L, hlγ]
    rw [e] at this
    exact (neg_add_eq_zero.1 (this.trans ((congrArg₂ (· - ·) (h₀ q₀) (h₁ q₁)).trans (sub_zero 0))))

end Root

/-- **The character of `Bun_N` on two charts**: it is the sum over the simple roots of a linear form
of the coordinate of the transition, and the forms vanish exactly on the Čech differences. -/
theorem IsRootCharacter.exists_linearForm [IsSmoothProjectiveCurve C.hom]
    (hχ : IsRootCharacter P F χ) (hH : IsReductive k H)
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) :
    ∃ (ξ a : P.simpleRoots → H ⧸ P.borel) (l : P.simpleRoots → R →ₗ[k] k),
      (∀ α, IsSimpleRootCoordinate P α.1 (ξ α) (a α) ∧ l α ≠ 0 ∧
        ∀ z, l α z = 0 ↔ ∃ o₀ o₁, z = a₀ o₀ - c.point (Multiplicative.ofAdd α.1) * a₁ o₁) ∧
      ∀ (A : BunUnipotentPoint P.toBorelTorus C F)
        (e₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot)
        (e₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot)
        (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A.borel.algebra)),
        (c.frame A.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
          P.radicalInclusion A.borel.torsor A.toFixed e₀ e₁ (radicalPoint _ g) →
        lineValue χ A = ∑ᶠ α : P.simpleRoots, TensorProduct.lid k A.borel.algebra
          ((l α).rTensor A.borel.algebra (pointHom g (P.radicalRestriction (a α)))) := by
  obtain ⟨ρ, hρ, hsum⟩ := hχ.exists_isExtensionMultiple hH
  choose ξ a W i π hi ha hs hW hc using hρ
  choose l hl₀ hl hl' using fun α ↦ (ha α).exists_linearForm c (hs α) (hW α) (hc α) hH hr
  refine ⟨ξ, a, l, fun α ↦ ⟨ha α, hl₀ α, hl α⟩, fun A e₀ e₁ g ht ↦ ?_⟩
  exact (hsum A).trans (finsum_congr fun α ↦ hl' α A e₀ e₁ g ht)

end LanglandsStatement
