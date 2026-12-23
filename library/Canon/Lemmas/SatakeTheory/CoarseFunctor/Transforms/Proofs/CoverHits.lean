import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.EtaleHits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCrystals

/-!
# Covectors of direct images of inverse images

Let a scheme `S` map to two schemes, to the first one isomorphically over an open set and to the
second one properly and étale there.  Then a covector of a crystal over this set of the first scheme
is one of the direct image on the second scheme of its inverse image on `S`.

## Main results

* `SatakeTheory.Transforms.IsPushed.exists_isHit`: the statement.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped AlgebraicGeometry
open AlgebraicGeometry (Spec IsProper IsOpenImmersion IsSeparated LocallyOfFiniteType QuasiCompact
  Etale Smooth morphismRestrict_ι morphismRestrict_base_coe)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Γ S T : Over (Spec (.of k))} [IsSeparated Γ.hom] [Smooth T.hom] [IsSeparated T.hom]
  [QuasiCompact T.hom] {E E' E'' Z : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints Γ).toBasedCategory} (hE : IsProduct s t)
  {s' : E'.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t' : E'.toBasedCategory ⥤ᵇ (schemePoints T).toBasedCategory} (hE' : IsProduct s' t')
  {s'' : E''.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t'' : E''.toBasedCategory ⥤ᵇ (schemePoints S).toBasedCategory} (hE'' : IsProduct s'' t'')
  (g : S ⟶ Γ) (p : S ⟶ T) [IsProper p.left] {O : Γ.left.Opens} [IsIso (g.left ∣_ O)]
  (hO : Etale ((g.left ⁻¹ᵁ O).ι ≫ p.left)) {f : E''.toBasedCategory ⥤ᵇ E'.toBasedCategory}
  (hf : f.comp s' = s'') (hf' : f.comp t' = t''.comp (schemeMap p))
  {f' : E''.toBasedCategory ⥤ᵇ E.toBasedCategory} (hg : f'.comp s = s'')
  (hg' : f'.comp t = t''.comp (schemeMap g))

include hE hE' hE'' hO hf hf' hg hg'

/-- **Covectors over an open set** are covectors of the direct image of the inverse image. -/
theorem IsPushed.exists_isHit (hZ : Z.HasFibreProducts) {A : Type u} [CommRing A] [Algebra k A]
    [IsNoetherianRing A] {P : Crystals E} {π : A →ₐ[k] End P} {V : Crystals E'}
    {β : A →ₐ[k] End V} (h : IsPushed f (mapAction (Crystals.pull f') π) β) {z : Z.obj}
    (hz : Crystals.HasChartAt z) {χ : A →ₐ[k] Z.p.obj z} {ξ : Covector z} {e : E.obj}
    (he : support (t.obj e) ⊆ O) (h' : IsHit s π χ ξ e) : ∃ e', IsHit s' β χ ξ e' := by
  let j := openPartι (g.left ⁻¹ᵁ O)
  let s₀ := fiberProductFst Z.toFinal (schemePoints (openPart (g.left ⁻¹ᵁ O))).toFinal
  let t₀ := fiberProductSnd Z.toFinal (schemePoints (openPart (g.left ⁻¹ᵁ O))).toFinal
  have hE₀ : IsProduct s₀ t₀ := isProduct_prod Z _
  obtain ⟨b, hb, hb'⟩ := hE''.exists_lift s₀ (t₀.comp (schemeMap j))
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (g.left ⁻¹ᵁ O).ι)
  have : IsOpenImmersion (j ≫ g).left := by
    rw [Over.comp_left]
    exact morphismRestrict_ι g.left O ▸ inferInstance
  have : Smooth (openPart (g.left ⁻¹ᵁ O)).hom := by
    have : Smooth (j ≫ p).left := inferInstanceAs (Smooth ((g.left ⁻¹ᵁ O).ι ≫ p.left))
    rw [← Over.w (j ≫ p)]
    infer_instance
  have : IsSeparated (openPart (g.left ⁻¹ᵁ O)).hom := by
    rw [← Over.w (j ≫ g)]
    infer_instance
  obtain ⟨e', m, hk, _, ξ', hξ, h₁⟩ := h'.exists_of_isOpenImmersion hE hE₀ hZ (f := b.comp f')
    ((congrArg b.comp hg).trans hb) hz (j ≫ g) (fun u hu => by
      obtain ⟨v, hv⟩ := (g.left ∣_ O).surjective ⟨u, he hu⟩
      exact ⟨v, (morphismRestrict_base_coe g.left O v).symm.trans (congrArg Subtype.val hv)⟩) (by
        rw [← schemeMap_comp]
        exact (congrArg b.comp hg').trans (congrArg (·.comp (schemeMap g)) hb'))
  exact ⟨_, h.isHit_of_etale hE' hE'' hZ hf hE₀ p j hO hf' hb hb' ⟨m, hk, ‹_›, ξ', hξ,
    (actionIso_of_iso π (eqToIso (Crystals.pull_comp b f'))).isCharacteristic_iff.1 h₁⟩⟩

end SatakeTheory.Transforms
