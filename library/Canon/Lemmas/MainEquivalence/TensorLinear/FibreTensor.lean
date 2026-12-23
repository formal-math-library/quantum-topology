import Canon.Lemmas.LanglandsTheory.Family.BoxData
import Canon.Lemmas.SatakeTheory.Existence.TupleTensor
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries
import Canon.Lemmas.SatakeTheory.PowerFamily.Sections

/-!
# Tensoring with a kernel, on the fibre over a tuple

In a correspondence family whose target has tensor products, objects over one tuple have tensor
products, and tensoring with a section of the family acts on this fibre as the tensor product with
the value of the section.  When the tuple has one position, this is the tensor product of sections
along the points there.

See more: Lurie, *Higher algebra*, Remark 3.2.4.4 (tensor products of sections).

## Main results

* `SatakeTheory.MainEquivalence.equivalent_valueAt_of_isPointwiseTensorOf`: at a position, the tensor
  product of families over a tuple is the tensor product of their values.
* `SatakeTheory.MainEquivalence.carries_section`: sections with coCartesian edges carry their values
  to each other.
* `SatakeTheory.MainEquivalence.equivalent_fibreMap_tensorSection`: tensoring with a kernel, on the
  fibre over a tuple with one position.
-/

universe w

open CategoryTheory Limits SSet Simplicial CartesianMonoidalCategory MonoidalCategory InfinityCat
  Opposite LanglandsSpectral LanglandsTheory LanglandsTheory.FamilyTransform
open LanglandsTheory.Sections (positionPoints)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W L : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0}

/-- Maps to a fibre lie over its vertex. -/
theorem comp_fibre_ι_eq_const {A S : SSet.{w}} {q : A ⟶ S} {o : S _⦋0⦌}
    (x : L ⟶ (fibre q o : SSet.{w})) : (x ≫ (fibre q o).ι) ≫ q = SSet.const o := by
  rw [Category.assoc, fibre_ι_comp, SSet.comp_const]

/-- **A section whose edges are coCartesian** carries its values to each other. -/
theorem carries_section {C : Type w} [Category.{0} C] {A : SSet.{w}} {q : A ⟶ nerve C}
    {K : nerve C ⟶ A} (hK : K ≫ q = 𝟙 _) (hKc : ∀ e, IsCoCartesianEdge q (K.app (op ⦋1⦌) e))
    {x y : C} (f : x ⟶ y) {a : Δ[0] ⟶ (fibre q (nerveEquiv.symm x) : SSet.{w})}
    {b : Δ[0] ⟶ (fibre q (nerveEquiv.symm y) : SSet.{w})}
    (ha : a ≫ (fibre _ _).ι = SSet.const (K.app _ (nerveEquiv.symm x)))
    (hb : b ≫ (fibre _ _).ι = SSet.const (K.app _ (nerveEquiv.symm y))) : Carries q f a b := by
  refine ⟨snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ≫ K, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hK, Category.comp_id]
  · rw [lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hKc _
  · rw [ha, ← Category.assoc, ι₀_snd, SSet.const_comp, NatTrans.comp_app_apply]
    exact congrArg (fun v => SSet.const (K.app _ v)) (ComposableArrows.ext₀ rfl)
  · rw [hb, ← Category.assoc, ι₁_snd, SSet.const_comp, NatTrans.comp_app_apply]
    exact congrArg (fun v => SSet.const (K.app _ v)) (ComposableArrows.ext₀ rfl)

/-- Families of sections over a tuple are equivalent when their values at the positions are. -/
theorem equivalent_of_valueAt {F G : L ⟶ vertexSections ω β p σ₀}
    (h : ∀ r, AreNaturallyEquivalent (F ≫ valueAt ω β p σ₀ r) (G ≫ valueAt ω β p σ₀ r)) :
    AreNaturallyEquivalent F G := by
  have := isIso_lift_valueAt ω β p σ₀
  have e : ∀ F : L ⟶ vertexSections ω β p σ₀, F ≫ Pi.lift (valueAt ω β p σ₀) =
      Pi.lift fun r => F ≫ valueAt ω β p σ₀ r := fun F =>
    Pi.hom_ext _ _ fun r => by rw [Category.assoc, Pi.lift_π, Pi.lift_π]
  have h := (AreNaturallyEquivalent.pi_lift h).comp_right (inv (Pi.lift (valueAt ω β p σ₀)))
  rwa [← e, ← e, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
    Category.comp_id] at h

variable {r : Fin (π.obj (σ₀.obj 0)).card}

/-- Sections at a position are sections along the points there. -/
theorem exists_comp_positionSections
    (G : L ⟶ (MarkedPair.sectionsOver p (Sections.positionBase ω β σ₀ r) : SSet.{w})) :
    ∃ u : L ⟶ (underlying (coCartesianSectionsProj p
        ((pullback.snd _ _ ≫ β : positionPoints ω σ₀ r ⟶ B) ▷ NFin.{w})) : SSet.{w}),
      u ≫ positionSections p (𝟙 _) (Category.id_comp _) = G := by
  have hG := MarkedPair.whiskerLeft_sectionFamily_spec G
  have e : MarkedPair.baseAt (fst _ Δ[0] ≫ Sections.positionBase ω β σ₀ r)
      (stdSimplex.obj₀Equiv.symm 0) = MarkedPair.baseAt
        ((pullback.snd _ _ ≫ β : positionPoints ω σ₀ r ⟶ B) ▷ NFin.{w}) (NFin.pt 1) := by
    rw [MarkedPair.baseAt_fst, MarkedPair.baseAt, lift_whiskerRight, Category.id_comp,
      ← comp_lift_eq_positionBase (𝟙 _) (Category.id_comp _), Category.id_comp]
  obtain ⟨u, hu⟩ := MarkedPair.exists_hom_sectionsAt (q := p)
    (positionPoints ω σ₀ r ◁ G ≫ MarkedPair.sectionFamily p _ _)
    (hG.1.trans (congrArg (fst _ _ ≫ ·) e)) hG.2
  refine ⟨u, MarkedPair.sectionsAt_hom_ext ?_⟩
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, positionSections_family,
    MonoidalCategory.id_whiskerRight, Category.id_comp, hu]

variable {K : SSet.{w}} {a : K ⟶ B} {j : positionPoints ω σ₀ r ⟶ K}
  (hj : j ≫ a = pullback.snd _ _ ≫ β)

/-- Restriction to a position goes through the sections along the points there. -/
theorem fibreMap_positionSections :
    InfinityCat.fibreMap (sectionsPullback p j hj) (sectionsPullback_proj p j hj) (NFin.pt 1) ≫
      positionSections p (𝟙 _) (Category.id_comp _) = positionSections p j hj := by
  refine MarkedPair.sectionsAt_hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, positionSections_family,
    MonoidalCategory.id_whiskerRight, Category.id_comp, positionSections_family, sectionFamily_eq,
    sectionFamily_eq, ← MonoidalCategory.whiskerLeft_comp_assoc, Straightening.fibreMap_ι,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_sectionsPullback_familiesMap,
    whisker_exchange_assoc]

variable [Quasicategory B]

/-- **The tensor product on the fibre** over a tuple. -/
theorem exists_fibreTensor (τ : PointwiseTensor p) (hp : IsCoCartesianFibration p)
    (o : (nerve O) _⦋0⦌) :
    ∃ g : (fibre (correspondenceFamily.proj ω β p) o : SSet.{w}) ⊗
        (fibre (correspondenceFamily.proj ω β p) o : SSet.{w}) ⟶
        (fibre (correspondenceFamily.proj ω β p) o : SSet.{w}),
      ∀ {L : SSet.{w}} {x y : L ⟶ (fibre (correspondenceFamily.proj ω β p) o : SSet.{w})}
        {x' y' : L ⟶ correspondenceFamily ω β p} (_ : x ≫ (fibre _ _).ι = x')
        (_ : y ≫ (fibre _ _).ι = y')
        (h : x' ≫ correspondenceFamily.proj ω β p = y' ≫ correspondenceFamily.proj ω β p),
        (lift x y ≫ g) ≫ (fibre _ _).ι = pullback.lift x' y' h ≫ tensor ω β τ hp := by
  refine ⟨Subcomplex.lift (pullback.lift _ _ ((comp_fibre_ι_eq_const (fst _ _)).trans
    (comp_fibre_ι_eq_const (snd _ _)).symm) ≫ tensor ω β τ hp) (range_le_fibre _ _ _ ?_), ?_⟩
  · rw [Category.assoc, tensor_proj, pullback.lift_fst_assoc, comp_fibre_ι_eq_const]
  · rintro L x y _ _ rfl rfl h
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc]
    refine congrArg (· ≫ tensor ω β τ hp) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, lift_fst_assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, lift_snd_assoc]

/-- Tensoring with a kernel, on the fibre over a tuple. -/
theorem comp_fibreMap_tensorSection {τ : PointwiseTensor p} {hp : IsCoCartesianFibration p}
    {o : (nerve O) _⦋0⦌} {g : (fibre (correspondenceFamily.proj ω β p) o : SSet.{w}) ⊗
      (fibre (correspondenceFamily.proj ω β p) o : SSet.{w}) ⟶
        (fibre (correspondenceFamily.proj ω β p) o : SSet.{w})}
    {x κ : L ⟶ (fibre (correspondenceFamily.proj ω β p) o : SSet.{w})}
    (hg : ∀ {x' y' : L ⟶ correspondenceFamily ω β p} (_ : x ≫ (fibre _ _).ι = x')
      (_ : κ ≫ (fibre _ _).ι = y')
      (h : x' ≫ correspondenceFamily.proj ω β p = y' ≫ correspondenceFamily.proj ω β p),
        (lift x κ ≫ g) ≫ (fibre _ _).ι = pullback.lift x' y' h ≫ tensor ω β τ hp)
    {K₀ : nerve O ⟶ correspondenceFamily ω β p}
    (hK : K₀ ≫ correspondenceFamily.proj ω β p = 𝟙 _)
    (hκ : κ ≫ (fibre _ _).ι = SSet.const (K₀.app _ o)) :
    x ≫ InfinityCat.fibreMap (tensorSection ω β τ hp K₀ hK) (tensorSection_proj ω β τ hp K₀ hK) o =
      lift x κ ≫ g := by
  have hκ' : κ ≫ (fibre _ _).ι = (x ≫ (fibre _ _).ι) ≫ correspondenceFamily.proj ω β p ≫ K₀ := by
    rw [hκ, ← Category.assoc, comp_fibre_ι_eq_const, SSet.const_comp]
  rw [← cancel_mono (fibre (correspondenceFamily.proj ω β p) o).ι, hg rfl hκ' (by
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hK, Category.comp_id]),
    Category.assoc, Straightening.fibreMap_ι, tensorSection, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ tensor ω β τ hp) (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]

variable (hp : IsCoCartesianFamily p) (τ : PointwiseTensor p)
  {s t u : L ⟶ vertexSections ω β p σ₀}
  (hu : familyPair s t ≫ τ.map = partPoints ω (constantChain σ₀ 0) ◁ u ≫ vertexFamily ω β p σ₀)
  {S T N : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})}
  (hs : s ≫ valueAt ω β p σ₀ r = S ≫ positionSections p j hj)
  (ht : t ≫ valueAt ω β p σ₀ r = T ≫ positionSections p j hj)

include hp hu hs ht in
/-- **The tensor product of families over a tuple, at a position**, is the tensor product of the
sections of which the values are restrictions. -/
theorem equivalent_valueAt_of_isPointwiseTensorOf {x pr v}
    (h : IsPointwiseTensorOf (coCartesianSectionsProj p (a ▷ NFin.{w})) ![S, T] x pr N v) :
    AreNaturallyEquivalent (u ≫ valueAt ω β p σ₀ r) (N ≫ positionSections p j hj) := by
  have e := fibreMap_positionSections (p := p) hj
  obtain ⟨u', hu'⟩ := exists_comp_positionSections (u ≫ valueAt ω β p σ₀ r)
  let J := InfinityCat.fibreMap (sectionsPullback p j hj) (sectionsPullback_proj p j hj) (NFin.pt 1)
  obtain ⟨x', pr', v', h'⟩ := exists_isPointwiseTensorOf_position τ hp.1 hu (𝟙 _)
    (Category.id_comp _) (s' := S ≫ J) (t' := T ≫ J) (u' := u')
    (by rw [Category.assoc, e, hs]) (by rw [Category.assoc, e, ht]) hu'.symm
  have hJ : ∀ V : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}),
      (V ≫ J) ≫ (underlying _).ι = V ≫ (underlying _).ι ≫ sectionsPullback p j hj := fun V =>
    (Category.assoc _ _ _).trans (congrArg (V ≫ ·) (Straightening.fibreMap_ι _ _ _))
  have h₀ := h.map (isSymMonFunctor_sectionsPullback hp j hj) (a' := ![S ≫ J, T ≫ J])
    (b' := N ≫ J) (Fin.forall_fin_two.2 ⟨hJ S, hJ T⟩) (hJ N)
  have := hp.isSymmetricMonoidal_sections (pullback.snd _ _ ≫ β : positionPoints ω σ₀ r ⟶ B)
  rw [← hu', ← e, ← Category.assoc]
  exact (h'.areNaturallyEquivalent h₀ fun i => areNaturallyEquivalent_refl _).comp_right _

include hu in
/-- **Tensoring with a kernel, on the fibre over a tuple**, is the tensor product of sections with
the value of the kernel. -/
theorem equivalent_toFibre_tensorSection (hF : InnerFibration (correspondenceFamily.proj ω β p))
    {K₀ : nerve O ⟶ correspondenceFamily ω β p} (hK : K₀ ≫ correspondenceFamily.proj ω β p = 𝟙 _)
    {κ : L ⟶ (fibre (correspondenceFamily.proj ω β p) σ₀ : SSet.{w})}
    (hκ : κ ≫ (fibre _ _).ι = SSet.const (K₀.app _ σ₀))
    (hb : AreNaturallyEquivalent κ (t ≫ toFibre ω β p σ₀)) :
    AreNaturallyEquivalent ((s ≫ toFibre ω β p σ₀) ≫ InfinityCat.fibreMap
      (tensorSection ω β τ hp.1 K₀ hK) (tensorSection_proj ω β τ hp.1 K₀ hK) σ₀)
        (u ≫ toFibre ω β p σ₀) := by
  have := quasicategory_fibre (correspondenceFamily.proj ω β p) (σ₀ : (nerve O) _⦋0⦌)
  obtain ⟨g, hg⟩ := exists_fibreTensor (ω := ω) (β := β) τ hp.1 σ₀
  have hι : ∀ x : L ⟶ vertexSections ω β p σ₀,
      (x ≫ toFibre ω β p σ₀) ≫ (fibre _ _).ι = x ≫ toFamily ω β p σ₀ :=
    fun x => (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (Subcomplex.lift_ι _ _))
  have e : lift (s ≫ toFibre ω β p σ₀) (t ≫ toFibre ω β p σ₀) ≫ g = u ≫ toFibre ω β p σ₀ := by
    refine (cancel_mono (fibre (correspondenceFamily.proj ω β p) σ₀).ι).1 ((hg (hι s) (hι t)
      ?_).trans ((lift_toFamily_tensor τ hp.1 hu _).trans (hι u).symm))
    rw [← hι, ← hι]
    exact (comp_fibre_ι_eq_const _).trans (comp_fibre_ι_eq_const _).symm
  have h := ((areNaturallyEquivalent_refl (s ≫ toFibre ω β p σ₀)).prod_lift hb).comp_right g
  exact comp_fibreMap_tensorSection (x := s ≫ toFibre ω β p σ₀) (fun h h' => hg h h') hK hκ ▸
    (e ▸ h)

/-- **Tensoring with a kernel, on the fibre over a tuple with one position**, is the tensor product
with the value of the kernel. -/
theorem equivalent_fibreMap_tensorSection (hF : InnerFibration (correspondenceFamily.proj ω β p))
    {K₀ : nerve O ⟶ correspondenceFamily ω β p} (hK : K₀ ≫ correspondenceFamily.proj ω β p = 𝟙 _)
    (hr : ∀ i, i = r) {R : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
      vertexSections ω β p σ₀} (hR : R ≫ valueAt ω β p σ₀ r = positionSections p j hj)
    {F κ : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
      (fibre (correspondenceFamily.proj ω β p) σ₀ : SSet.{w})} (hRF : R ≫ toFibre ω β p σ₀ = F)
    (hκ : κ ≫ (fibre _ _).ι = SSet.const (K₀.app _ σ₀))
    {b N : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
      (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})}
    (hb : AreNaturallyEquivalent κ (b ≫ F)) {x pr v}
    (h : IsPointwiseTensorOf (coCartesianSectionsProj p (a ▷ NFin.{w})) ![𝟙 _, b] x pr N v) :
    AreNaturallyEquivalent (F ≫ InfinityCat.fibreMap (tensorSection ω β τ hp.1 K₀ hK)
      (tensorSection_proj ω β τ hp.1 K₀ hK) σ₀) (N ≫ F) := by
  have := quasicategory_fibre (correspondenceFamily.proj ω β p) (σ₀ : (nerve O) _⦋0⦌)
  obtain ⟨u, hu⟩ := exists_familyPair_map τ hp.1 R (b ≫ R)
  have hu' : AreNaturallyEquivalent u (N ≫ R) := equivalent_of_valueAt fun i => by
    obtain rfl := hr i
    rw [Category.assoc, hR]
    exact equivalent_valueAt_of_isPointwiseTensorOf _ hp τ hu (hR.trans (Category.id_comp _).symm)
      (by rw [Category.assoc, hR]) h
  subst hRF
  have h₂ := hu'.comp_right (toFibre ω β p σ₀)
  rw [Category.assoc] at h₂
  rw [← Category.assoc] at hb
  exact (equivalent_toFibre_tensorSection hp τ hu hF hK hκ hb).trans h₂

end SatakeTheory.MainEquivalence
