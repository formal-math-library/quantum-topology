import Canon.ClassicalLanglands.BunSemistable
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.ParabolicIso
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PointsHom
import Canon.Lemmas.ClassicalLanglands.Torsor.FieldExtension
import Canon.Lemmas.StatementNotions.InducedBundle.GroupHomomorphism

/-!
# Isomorphisms of structure groups over a larger field

Let `φ` be an isomorphism of affine groups over `k` and let `K` be a field over `k`. If a torsor
over `K` is the inverse image of a torsor `Q` over `k`, then the torsor induced from it along `φ_K`
is the inverse image of the torsor induced from `Q` along `φ`, and it is semistable exactly if the
first one is.

## Main results

* `AlgebraicGeometry.SchemeTorsor.IsSemistable.of_bialgEquiv`
* `StatementNotions.exists_isInverseImage_isSemistable_imp`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open TensorProduct ClassicalLanglands LanglandsTheory.BunPicard

/-- **A torsor is semistable if one that it maps to along an isomorphism of groups is.** -/
theorem AlgebraicGeometry.SchemeTorsor.IsSemistable.of_bialgEquiv {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
    [HopfAlgebra k H'] {Y : Over (Spec (CommRingCat.of k))} {K : Type u} [Field K]
    {g : Y.left ⟶ Spec (CommRingCat.of K)} [IsSmoothProjectiveCurve g]
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
    {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y}
    (h : P.IsSemistable g) (π : H ≃ₐc[k] H') (t : P'.tot ⟶ P.tot) (ht : t ≫ P.proj = P'.proj)
    (ha : P'.act ≫ t = lift (fst _ _ ≫ t)
      (snd _ _ ≫ algHomEquivSpec ((π : H →ₐc[k] H') : H →ₐ[k] H')) ≫ P.act) :
    P'.IsSemistable g := by
  refine ⟨LanglandsSatake.isReductive_of_bialgEquiv π h.1, fun H'' _ _ _ ρ R q hρ hq hR =>
    h.2 H'' _ R (q ≫ t) (hρ.comp_bialgEquiv π) (by rw [Category.assoc, ht, hq]) ?_⟩
  have hs : (snd R.tot _ ≫ algHomEquivSpec (ρ : H' →ₐ[k] H'')) ≫
      algHomEquivSpec ((π : H →ₐc[k] H') : H →ₐ[k] H') =
        snd R.tot _ ≫ algHomEquivSpec (ρ.comp (π : H →ₐc[k] H') : H →ₐ[k] H'') :=
    (Category.assoc _ _ _).trans (congrArg _ (algHomEquivSpec_comp (ρ : H' →ₐ[k] H'') _).symm)
  rw [reassoc_of% hR, ha, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, hs, Category.assoc]

namespace StatementNotions

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {K : Type u} [Field K] [Algebra k K]

/-- An isomorphism of Hopf algebras extends to a larger field. -/
theorem exists_bialgEquiv_extension (π : H ≃ₐc[k] H') :
    ∃ σ : K ⊗[k] H ≃ₐc[K] K ⊗[k] H', ∀ c a, σ (c ⊗ₜ a) = c ⊗ₜ π a := by
  refine ⟨BialgEquiv.ofBialgHom (Bialgebra.TensorProduct.map (BialgHom.id K K) (π : H →ₐc[k] H'))
    (Bialgebra.TensorProduct.map (BialgHom.id K K) (π.symm : H' →ₐc[k] H))
    (BialgHom.ext fun x => ?_) (BialgHom.ext fun x => ?_), fun c a => rfl⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => exact congrArg (a ⊗ₜ[k] ·) (π.apply_symm_apply b)
  · induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => exact congrArg (a ⊗ₜ[k] ·) (π.symm_apply_apply b)

variable {Y' : Over (Spec (CommRingCat.of K))} {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of (K ⊗[k] H'))).asOver (Spec (.of K))) Y'}
  {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
  {R : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {f : Y'.left ⟶ Y.left}

/-- **Isomorphic structure groups over a larger field.** Let `Q ⟶ R` be a map of torsors along an
isomorphism of groups over `k`, and let `P` be the inverse image of `Q` over a field `K`. Then `R`
has an inverse image over `K` whose semistability implies that of `P`. -/
theorem exists_isInverseImage_isSemistable_imp [IsAlgClosed K] [CharZero K]
    (φ : (Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)) ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) [IsMonHom φ] [IsIso φ]
    (h : P.IsInverseImage Q f) (t : Q.tot ⟶ R.tot) (ht : t ≫ R.proj = Q.proj)
    (ha : Q.act ≫ t = lift (fst _ _ ≫ t) (snd _ _ ≫ φ) ≫ R.act) :
    ∃ P₁ : SchemeTorsor ((Spec (.of (K ⊗[k] H))).asOver (Spec (.of K))) Y',
      P₁.IsInverseImage R f ∧ ∀ (g : Y'.left ⟶ Spec (CommRingCat.of K))
        [IsSmoothProjectiveCurve g], P₁.IsSemistable g → P.IsSemistable g := by
  obtain ⟨q, hq, hP⟩ := h
  obtain ⟨π, rfl⟩ := exists_bialgEquiv φ
  obtain ⟨σ, hσ⟩ := exists_bialgEquiv_extension (K := K) π
  let e := algHomEquivSpec ((σ.symm : K ⊗[k] H' →ₐc[K] K ⊗[k] H) : K ⊗[k] H' →ₐ[K] K ⊗[k] H)
  let e' := algHomEquivSpec ((σ : K ⊗[k] H →ₐc[K] K ⊗[k] H') : K ⊗[k] H →ₐ[K] K ⊗[k] H')
  have he : e ≫ e' = 𝟙 _ := (algHomEquivSpec_comp _ _).symm.trans
    ((congrArg algHomEquivSpec (AlgHom.ext σ.symm_apply_apply)).trans algHomEquivSpec_id)
  have he' : e' ≫ e = 𝟙 _ := (algHomEquivSpec_comp _ _).symm.trans
    ((congrArg algHomEquivSpec (AlgHom.ext σ.apply_symm_apply)).trans algHomEquivSpec_id)
  have : IsMonHom e := BorelTorus.isMonHom_algHomEquivSpec _
  have : IsIso e := ⟨e', he, he'⟩
  have hp : (Over.map (Spec (.of K) ↘ Spec (.of k))).map e ≫ SchemeTorsor.extensionProj k H' K ≫
      algHomEquivSpec ((π : H →ₐc[k] H') : H →ₐ[k] H') = SchemeTorsor.extensionProj k H K := by
    refine Over.OverMorphism.ext ?_
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
    exact (congrArg σ.symm (hσ 1 a).symm).trans (σ.symm_apply_apply _)
  have h₁ : (q ≫ t).left ≫ R.proj.left = P.proj.left ≫ f := by
    rw [← Over.comp_left, Category.assoc, ht, Over.comp_left, hq]
  have h₂ : (Over.map (Spec (.of K) ↘ Spec (.of k))).map
      (lift (fst P.tot _) (snd P.tot _ ≫ e) ≫ P.act) ≫ q ≫ t =
        lift ((Over.map _).map (fst P.tot _) ≫ q ≫ t)
          ((Over.map _).map (snd P.tot _) ≫ SchemeTorsor.extensionProj k H K) ≫ R.act := by
    rw [Functor.map_comp, Category.assoc, reassoc_of% hP, ha]
    simp only [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, ← Functor.map_comp_assoc, lift_fst,
      lift_snd, Category.assoc]
    rw [← hp, Functor.map_comp, Category.assoc]
  have h₃ : P.act ≫ 𝟙 P.tot = lift (fst P.tot _ ≫ 𝟙 P.tot) (snd P.tot _ ≫ e') ≫
      lift (fst P.tot _) (snd P.tot _ ≫ e) ≫ P.act := by
    rw [comp_lift_assoc, lift_fst, lift_snd_assoc, Category.assoc, he']
    simp
  exact ⟨ofGroupIso P e, ⟨q ≫ t, h₁, h₂⟩,
    fun g _ h => h.of_bialgEquiv σ (𝟙 P.tot) (Category.id_comp _) h₃⟩

end StatementNotions
