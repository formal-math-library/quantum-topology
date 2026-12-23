import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.TransportPair
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Colimits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure

/-!
# Colimits in families embedded by an orbit

Two families over the operators are mapped to the sections of colours by the orbits of objects, and
a map of the families is compatible with these.  It preserves small colimits on a fibre if the
second map to the sections is conservative there, if transport along maps of labels preserves
colimits in both families, and if the universal colours do so after a jointly conservative family of
functors.

## Main definitions and results

* `SatakeTheory.ColourEmbedding.LabelColimits`: transport along maps of labels preserves colimits.
* `SatakeTheory.ColourEmbedding.fibreMap_map_fibreValue`: the values of the map to the sections.
* `SatakeTheory.ColourEmbedding.preservesSmallColimits_fibreMap`: colimits and maps of families.
-/

universe u v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

/-- Colimits are preserved if they are after an isomorphism. -/
theorem preservesSmallColimits_of_comp_iso {A B C : SSet.{w}} [Quasicategory A] [Quasicategory C]
    (e : B ≅ C) {f : A ⟶ B} (h : SSet.PreservesSmallColimits.{v} (f ≫ e.hom)) :
    SSet.PreservesSmallColimits.{v} f := by
  have := quasicategory_of_iso e.symm
  have h := PresentableObj.preservesSmallColimits_comp h
    (isEquivalence_of_isIso e.inv).preservesSmallColimits
  rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h

/-- A transport of objects at a fixed index consists of their transports along the component. -/
theorem IsTransportOf.carries {O D : Type w} [Category.{0} O] [Category.{0} D] {K Y : SSet.{w}}
    {q : Y ⟶ nerve O} {F G : D ⥤ O} {α : F ⟶ G} {X : D}
    {a : K ⟶ (fibre q (nerveEquiv.symm (F.obj X)) : SSet.{w})}
    {b : K ⟶ (fibre q (nerveEquiv.symm (G.obj X)) : SSet.{w})}
    (h : IsTransportOf q α (SSet.const (nerveEquiv.symm X)) (a ≫ (fibre q _).ι)
      (b ≫ (fibre q _).ι)) : Carries q (α.app X) a b := by
  obtain ⟨H, hH, h₀, h₁, hHe⟩ := h
  exact ⟨H, ⟨hH.trans (const_whiskerRight_nerveHomotopy α X _), hHe⟩, h₀, h₁⟩

theorem IsTransportOf.of_eq {O D : Type w} [Category.{0} O] [Category.{0} D] {K Y : SSet.{w}}
    {q : Y ⟶ nerve O} {F G : D ⥤ O} {α : F ⟶ G} {t t' : K ⟶ nerve D} {s s' e e' : K ⟶ Y}
    (h : IsTransportOf q α t s e) (ht : t = t') (hs : s = s') (he : e = e') :
    IsTransportOf q α t' s' e' := by
  subst ht hs he
  exact h

/-- Maps over a functor that keep coCartesian edges keep what is carried. -/
theorem Carries.comp_nerveMap {C D : Type w} [Category.{0} C] [Category.{0} D] {A B K : SSet.{w}}
    {p : A ⟶ nerve C} {q : B ⟶ nerve D} {F : C ⥤ D} {S : A ⟶ B} (hS : S ≫ q = p ≫ nerveMap F)
    (hc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (S.app _ e)) {x y : C} {f : x ⟶ y}
    {a : K ⟶ (fibre p (nerveEquiv.symm x) : SSet.{w})}
    {b : K ⟶ (fibre p (nerveEquiv.symm y) : SSet.{w})} (h : Carries p f a b)
    {θ : (fibre p (nerveEquiv.symm x) : SSet.{w}) ⟶ fibre q (nerveEquiv.symm (F.obj x))}
    (hθ : θ ≫ (fibre q _).ι = (fibre p _).ι ≫ S)
    {η : (fibre p (nerveEquiv.symm y) : SSet.{w}) ⟶ fibre q (nerveEquiv.symm (F.obj y))}
    (hη : η ≫ (fibre q _).ι = (fibre p _).ι ≫ S) : Carries q (F.map f) (a ≫ θ) (b ≫ η) := by
  obtain ⟨h, ⟨hp, hk⟩, h₀, h₁⟩ := h
  refine ⟨h ≫ S, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hS, ← Category.assoc, hp, Category.assoc, yonedaEquiv_symm_comp]
    exact congrArg (snd _ _ ≫ SSet.yonedaEquiv.symm ·)
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hc _ (hk k)
  · rw [← Category.assoc, h₀, Category.assoc, Category.assoc, hθ]
  · rw [← Category.assoc, h₁, Category.assoc, Category.assoc, hη]

namespace ColourEmbedding

/-- Transports of modules along the maps to new labels preserve small colimits, over one tuple. -/
def LabelColimits {E : SSet.{w}} (q : E ⟶ nerve PlainOperator.{w})
    (s : (nerve PlainOperator.{w}) _⦋0⦌) : Prop :=
  ∀ T : LabelledOperator.{w}, nerveEquiv.symm (LabelledOperator.proj.obj T) = s →
    ∀ (K : SSet.{w}) [Quasicategory K] (a b),
      Carries (K := K) q (LabelledOperator.toRelabel.app T) a b →
        SSet.PreservesSmallColimits.{v} a → SSet.PreservesSmallColimits.{v} b

/-- **Transports in the part without scalars** preserve small colimits over the module alone, if
those along maps of labels do in the whole family. -/
theorem labelColimits_pullback {A : SSet.{w}} {Q : A ⟶ nerve HeckeActionOperad.{w}}
    (hQ : IsCoCartesianFibration Q) {n : ℕ}
    (h : ∀ {m : ℕ} (f : HeckeActionOperad.moduleObject.{w} n ⟶ HeckeActionOperad.moduleObject m)
      (K : SSet.{w}) [Quasicategory K] (a b), Carries (K := K) Q f a b →
        SSet.PreservesSmallColimits.{v} a → SSet.PreservesSmallColimits.{v} b) :
    LabelColimits.{v} (pullback.snd Q (nerveMap PlainOperator.toHecke))
      (nerveEquiv.symm (PlainOperator.moduleObject n)) := by
  rintro ⟨P, m, φ⟩ hT K _ a b hab ha
  obtain rfl : P = PlainOperator.moduleObject n := nerveEquiv.symm.injective hT
  have sq := IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke)
  have := hQ.1
  have he (X : PlainOperator.{w}) : ∃ e : (fibre (pullback.snd Q (nerveMap PlainOperator.toHecke))
      (nerveEquiv.symm X) : SSet.{w}) ≅ fibre Q (nerveEquiv.symm (PlainOperator.toHecke.obj X)),
      e.hom ≫ (fibre Q _).ι = (fibre _ _).ι ≫ pullback.fst _ _ :=
    exists_fibre_iso_of_isPullback sq (ComposableArrows.ext₀ rfl)
  obtain ⟨e, he₁⟩ := he (PlainOperator.moduleObject n)
  obtain ⟨e', he₂⟩ := he (PlainOperator.moduleObject (m + 1))
  have := quasicategory_fibre Q
    (nerveEquiv.symm (PlainOperator.toHecke.obj (PlainOperator.moduleObject.{w} n)))
  have := quasicategory_fibre Q
    (nerveEquiv.symm (PlainOperator.toHecke.obj (PlainOperator.moduleObject.{w} (m + 1))))
  have h₁ := hab.comp_nerveMap sq.w (fun _ => hQ.isCoCartesianEdge_app_of_isPullback sq) he₁ he₂
  have := quasicategory_of_iso e.symm
  exact preservesSmallColimits_of_comp_iso e' (h _ _ _ _ h₁
    (PresentableObj.preservesSmallColimits_comp ha
      (isEquivalence_of_isIso e.hom).preservesSmallColimits))

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R}
  (Y : ColourEmbedding q r col) {s : (nerve PlainOperator.{w}) _⦋0⦌}
  (d : (fibre (nerveMap LabelledOperator.proj) s : SSet.{w}) _⦋0⦌)

/-- The pullback of modules to new labels preserves small colimits. -/
theorem preservesSmallColimits_restrict [InnerFibration q] (h : LabelColimits.{v} q s) :
    SSet.PreservesSmallColimits.{v} (SectionFamily.pairValue d Y.restrict Y.restrict_comp) := by
  obtain ⟨t, ht⟩ := d
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective t
  obtain rfl : nerveEquiv.symm (LabelledOperator.proj.obj T) = s :=
    (ComposableArrows.ext₀ rfl).trans (app_fibre_vertex ⟨_, ht⟩)
  have := quasicategory_fibre q (nerveEquiv.symm (LabelledOperator.proj.obj T))
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback q (nerveMap LabelledOperator.relabel))
    (show (nerveMap LabelledOperator.relabel).app (op ⦋0⦌) (nerveEquiv.symm T) =
      nerveEquiv.symm (LabelledOperator.relabel.obj T) from ComposableArrows.ext₀ rfl)
  have hc : Carries q (LabelledOperator.toRelabel.app T) (𝟙 _)
      (SectionFamily.pairValue ⟨_, ht⟩ Y.restrict Y.restrict_comp ≫ e.hom) := by
    refine ((Y.isTransportOf_restrict.comp_left (SectionFamily.fibrePairs ⟨_, ht⟩ q)).of_eq
      (SectionFamily.fibrePairs_snd _) (SectionFamily.fibrePairs_fst _) ?_).carries
    have h : CommSq (SectionFamily.pairValue ⟨_, ht⟩ Y.restrict Y.restrict_comp) _ _ _ :=
      ⟨SectionFamily.pairValue_ι _ _ _⟩
    exact (h.horiz_comp ⟨he⟩).w.symm
  have hid : SSet.PreservesSmallColimits.{v}
      (𝟙 (fibre q (nerveEquiv.symm (LabelledOperator.proj.obj T)) : SSet.{w})) :=
    (isEquivalence_of_isIso (𝟙 _)).preservesSmallColimits
  have hb := h T rfl _ _ _ hc hid
  have := quasicategory_fibre q (nerveEquiv.symm (LabelledOperator.relabel.obj T))
  exact preservesSmallColimits_of_comp_iso e hb

/-- The value above an object of the map to the sections. -/
theorem fibreMap_map_fibreValue : fibreMap Y.map Y.map_proj s ≫ SectionFamily.fibreValue d =
    SectionFamily.pairValue d Y.restrict Y.restrict_comp ≫ fibreMap Y.adjoint Y.isOver.2.1 _ := by
  refine (SectionFamily.fibreMap_lift_fibreValue d _ _).trans ((cancel_mono (fibre _ _).ι).1 ?_)
  rw [SectionFamily.pairValue_ι, Category.assoc, Straightening.fibreMap_ι, ← Category.assoc,
    ← Category.assoc, SectionFamily.pairValue_ι]

/-- The values above an object preserve small colimits if the universal colours do. -/
theorem preservesSmallColimits_map_fibreValue [InnerFibration q] (h : LabelColimits.{v} q s)
    {Z : SSet.{w}} {W : (fibre (pullback.snd r (nerveMap LabelledOperator.colours))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{w}) ⟶ Z}
    (hW : SSet.PreservesSmallColimits.{v} (fibreMap Y.adjoint Y.isOver.2.1 _ ≫ W)) :
    SSet.PreservesSmallColimits.{v}
      (fibreMap Y.map Y.map_proj s ≫ SectionFamily.fibreValue d ≫ W) := by
  have hd := Y.preservesSmallColimits_restrict d h
  rw [← Category.assoc, fibreMap_map_fibreValue, Category.assoc]
  exact PresentableObj.preservesSmallColimits_comp hd hW

variable {E₁ E₂ : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
  {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {col₁ : E₁ ⟶ R} {col₂ : E₂ ⟶ R}

/-- **Maps between families embedded by orbits preserve small colimits** on a fibre, if functors to
which the universal colours are sent compatibly with colimits are jointly conservative. -/
theorem preservesSmallColimits_fibreMap (Y₁ : ColourEmbedding q₁ r col₁)
    (Y₂ : ColourEmbedding q₂ r col₂) [InnerFibration q₁] [InnerFibration q₂]
    (hr : IsCoCartesianFibration r) {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)
    (e : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ Y₂.map) Y₁.map)
    {s : (nerve PlainOperator.{w}) _⦋0⦌} (hs : SSet.IsCocomplete.{v} (fibre q₂ s : SSet.{w}))
    (hY : ∀ {x y : (fibre q₂ s : SSet.{w}) _⦋0⦌} (f : Edge x y),
      IsInvertibleEdge (f.map (fibreMap Y₂.map Y₂.map_proj s)) → IsInvertibleEdge f)
    (h₁ : LabelColimits.{v} q₁ s) (h₂ : LabelColimits.{v} q₂ s)
    {ι : (fibre (nerveMap LabelledOperator.proj) s : SSet.{w}) _⦋0⦌ → Type u}
    {Z : ∀ d, ι d → SSet.{w}}
    [∀ d i, Quasicategory (Z d i)]
    (W : ∀ d i, (fibre (pullback.snd r (nerveMap LabelledOperator.colours))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{w}) ⟶ Z d i)
    (hW : ∀ d {x y : (fibre (pullback.snd r (nerveMap LabelledOperator.colours))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{w}) _⦋0⦌}
      (f : Edge x y), (∀ i, IsInvertibleEdge (f.map (W d i))) → IsInvertibleEdge f)
    (hW₁ : ∀ d i, SSet.PreservesSmallColimits.{v} (fibreMap Y₁.adjoint Y₁.isOver.2.1 _ ≫ W d i))
    (hW₂ : ∀ d i, SSet.PreservesSmallColimits.{v} (fibreMap Y₂.adjoint Y₂.isOver.2.1 _ ≫ W d i)) :
    SSet.PreservesSmallColimits.{v} (fibreMap Φ hΦ s) :=
  preservesSmallColimits_fibreMap_of_values (.of_isPullback (IsPullback.of_hasPullback _ _) hr) hΦ
    Y₂.map_proj Y₁.map_proj e hs hY W hW
    (fun d i => Y₂.preservesSmallColimits_map_fibreValue d h₂ (hW₂ d i))
    fun d i => Y₁.preservesSmallColimits_map_fibreValue d h₁ (hW₁ d i)

end ColourEmbedding

end SatakeTheory

end
