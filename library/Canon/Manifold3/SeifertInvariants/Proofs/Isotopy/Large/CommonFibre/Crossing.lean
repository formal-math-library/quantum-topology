/-
A circle common to two vertical tori becomes a common fibre.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CircleLevels
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CommonFibre.Transport

/-!
# A common circle of two vertical tori

An essential circle of a vertical torus that does not wind along the first circles is carried by
an isotopy to one of its fibres. So two vertical tori that are not commensurable, have one fibre
class and have an essential circle in common give isotopic fibrations with a common regular fibre.

## Main results

* `Manifold3.SeifertIsotopy.IsVerticalTorus.exists_fibre_of_degree_fst_eq_zero`
* `Manifold3.SeifertIsotopy.exists_hasCommonRegularFibre_of_circle`
-/

open Set Function Topology FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [T2Space M]

omit [T2Space M] in
/-- One set that is a fibre of two fibrations, regular in both, is a common regular fibre. -/
theorem hasCommonRegularFibre_of_mem_classes {R R' : SeifertFibration M} {L : Set M}
    (hL : L ∈ R.fibres.classes) (hL' : L ∈ R'.fibres.classes)
    (hreg : ∀ x ∈ L, R.fibreMk x ∈ R.regularPart)
    (hreg' : ∀ x ∈ L, R'.fibreMk x ∈ R'.regularPart) : HasCommonRegularFibre R R' := by
  obtain ⟨a, rfl⟩ := hL
  obtain ⟨b, hb⟩ := hL'
  have hab : R'.fibres a b := (Set.ext_iff.1 hb a).1 (R.fibres.refl a)
  refine ⟨a, hreg a (R.fibres.refl a), hreg' a (R.fibres.refl a), fun y => ?_⟩
  exact ⟨fun h => R'.fibres.trans hab (R'.fibres.symm ((Set.ext_iff.1 hb y).1 (R.fibres.symm h))),
    fun h => R.fibres.symm ((Set.ext_iff.1 hb y).2
      (R'.fibres.trans (R'.fibres.symm h) hab))⟩

/-- An essential circle on a vertical torus without winding along the first circles is carried to
a fibre by an isotopy. -/
theorem IsVerticalTorus.exists_fibre_of_degree_fst_eq_zero {S : SeifertFibration M}
    {τ : C(Circle × Circle, M)} (hτ : IsVerticalTorus S τ) (a : C(Circle, Circle × Circle))
    (ha : Injective a) (hn : ¬ a.Nullhomotopic)
    (hd : Circle.degree (ContinuousMap.fst.comp a) = 0) :
    ∃ R : SeifertFibration M, R.IsotopicTo S ∧ τ '' range a ∈ R.fibres.classes ∧
      ∀ x ∈ τ '' range a, R.fibreMk x ∈ R.regularPart := by
  obtain ⟨c, hc, hcτ⟩ := hτ.exists_collar
  let w : Circle × Circle ≃ₜ Circle × Circle := Homeomorph.prodComm _ _
  let J : C(Circle, Circle × Circle) := (w : C(_, _)).comp a
  have hJn : ¬ J.Nullhomotopic := fun h => hn (by
    have := h.comp_right (w.symm : C(Circle × Circle, Circle × Circle))
    convert this using 1
    exact ContinuousMap.ext fun u => (w.symm_apply_apply (a u)).symm)
  have hJs : (ContinuousMap.snd.comp J).Nullhomotopic := Circle.degree_eq_zero_iff_nullhomotopic.1
    (by rwa [show ContinuousMap.snd.comp J = ContinuousMap.fst.comp a from rfl])
  obtain ⟨T, hT, -, l, hl⟩ := exists_collar_torus_levels (Finset.univ : Finset Unit) (fun _ => J)
    (fun _ _ => w.injective.comp ha) (fun _ _ => hJn) (fun _ _ => hJs)
    (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij)
    (e := fun q => c (w.symm q.1, q.2))
    (hc.comp (w.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id))
  have himg : T '' (τ '' range a) = range fun v => τ (l (), v) := by
    have h := hl () (Finset.mem_univ _)
    simp only [prod_singleton, image_image] at h
    have e1 : τ '' range a = (fun z => c (w.symm z, 0)) '' range J := by
      rw [← range_comp, ← range_comp]
      exact congrArg range (funext fun u => by simp [J, hcτ])
    rw [e1, image_image, h, image_univ]
    exact congrArg range (funext fun v => hcτ _)
  refine ⟨S.map T.symm, isotopicTo_map hT.symm, ?_, fun x hx => ?_⟩
  · have h := image_mem_classes_map T.symm (hτ.fibre (l ()))
    rwa [← himg, ← image_comp T.symm, T.symm_comp_self, image_id] at h
  · obtain ⟨v, hv⟩ := himg.le (mem_image_of_mem T hx)
    rw [← T.symm_apply_apply x, ← hv]
    exact fibreMk_mem_regularPart_of_iff _ (fibres_map_iff S T.symm) (hτ.regular _)

/-- **A common circle.** Two vertical tori that are not commensurable, with one class of the
second circles up to sign, and with a common circle that is not null-homotopic in the manifold,
give isotopic fibrations with a common regular fibre. -/
theorem exists_hasCommonRegularFibre_of_circle {S S' : SeifertFibration M}
    {τ σ : C(Circle × Circle, M)} (hτ : IsVerticalTorus S τ) (hσ : IsVerticalTorus S' σ)
    (hn : ¬ AreCommensurable τ σ)
    (hd : ∀ p q (h : σ q = τ p),
      mapOfEq σ h (torusClass q 0 1) = FundamentalGroup.map τ p (torusClass p 0 1) ∨
      mapOfEq σ h (torusClass q 0 1) = (FundamentalGroup.map τ p (torusClass p 0 1))⁻¹)
    (γ : C(Circle, M)) (hγ : Injective γ) (hγτ : range γ ⊆ range τ) (hγσ : range γ ⊆ range σ)
    (hγn : ¬ γ.Nullhomotopic) :
    ∃ R R' : SeifertFibration M,
      R.IsotopicTo S ∧ R'.IsotopicTo S' ∧ HasCommonRegularFibre R R' := by
  have pull : ∀ (θ : C(Circle × Circle, M)), Injective θ → range γ ⊆ range θ →
      ∃ a : C(Circle, Circle × Circle), θ.comp a = γ := fun θ hθ h => by
    let e := (θ.continuous.isClosedEmbedding hθ).isEmbedding.toHomeomorph
    refine ⟨⟨fun u => e.symm ⟨γ u, h (mem_range_self u)⟩,
      e.symm.continuous.comp (γ.continuous.subtype_mk _)⟩, ContinuousMap.ext fun u => ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨γ u, h (mem_range_self u)⟩)
  obtain ⟨a, rfl⟩ := pull τ hτ.injective hγτ
  obtain ⟨b, hb⟩ := pull σ hσ.injective hγσ
  have hbi : Injective b := fun u v h => hγ (by
    rw [← hb]; exact congrArg σ h)
  obtain ⟨ha0, hb0⟩ := degree_fst_eq_zero_of_not_areCommensurable hτ.injective_map
    hσ.injective_map hn a b hb.symm fun h => hd _ _ h
  obtain ⟨R, hR, hRL, hRreg⟩ := hτ.exists_fibre_of_degree_fst_eq_zero a (fun u v h => hγ
    (congrArg τ h)) (fun h => hγn (h.comp_right τ)) ha0
  obtain ⟨R', hR', hRL', hRreg'⟩ := hσ.exists_fibre_of_degree_fst_eq_zero b hbi
    (fun h => hγn (hb ▸ h.comp_right σ)) hb0
  have e : σ '' range b = τ '' range a := by
    rw [← range_comp, ← range_comp, ← ContinuousMap.coe_comp, ← ContinuousMap.coe_comp, hb]
  rw [e] at hRL' hRreg'
  exact ⟨R, R', hR, hR', hasCommonRegularFibre_of_mem_classes hRL hRL' hRreg hRreg'⟩

end Manifold3.SeifertIsotopy

end
