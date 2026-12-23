import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SimpleCovers
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SimpleProducts
import Canon.Lemmas.SatakeCategory.IntermediateExtensionIso
import Canon.Lemmas.SatakeCategory.SmoothPullbackIntermediate

/-!
# Modules that are external products on charts

Let `p : Z ⟶ L` and let `A` be the intermediate extension of an irreducible subvariety of `L`.
A module on `Z` that over the members of an open cover of `L` is the external product of `A` and an
intermediate extension, or zero, is simple and determined by these products.

## Main definitions and results

* `SatakeTheory.chartExternalProduct`: the external product on a chart.
* `SatakeTheory.nonempty_iso_of_productCharts`: such modules are simple and determined.
-/

noncomputable section

universe t u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsSatake Opposite

open scoped TensorProduct

namespace SatakeTheory

attribute [local instance] smooth_prod sectionsScalars sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k]

/-- An intermediate extension restricts to open subschemes. -/
theorem isIntermediateExtensionOfStructure_restrictDModules {U L : Over (Spec (CommRingCat.of k))}
    [Smooth L.hom] [CompactSpace L.left] (u : U ⟶ L) [IsOpenImmersion u.left] {O : Set L.left}
    {A : SheafOfModules.{u} (differentialOperatorSheaf L)}
    (hA : IsIntermediateExtensionOfStructure L O A) :
    IsIntermediateExtensionOfStructure U (u.left ⁻¹' O) ((restrictDModules u).obj A) := by
  have := LocallyOfFiniteType.isLocallyNoetherian L.hom
  have : IsNoetherian L.left := { }
  have : Smooth U.hom := by
    rw [← Over.w u]
    infer_instance
  exact (hA.transferPullback u).of_iso ((sheafTensorTransferIso u).app A)

/-- An external product with a module with sections vanishes over an open only if the first factor
does. -/
theorem isZeroOn_of_isZeroOn_externalProduct {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : isQuasicoherentDModule X M)
    (hN : isQuasicoherentDModule Y N) {U : X.left.Opens} {V : Y.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hNV : Nontrivial (sectionsModule Y N V))
    (h : IsZeroOn (((externalProduct X Y).obj M).obj N) ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U)) :
    Subsingleton (sectionsModule X M U) := by
  obtain ⟨e, -⟩ := exists_addEquiv_externalPairing X Y hM hN hU hV
  have := h _ (inf_le_left : _ ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V ≤ _)
  have hs : Subsingleton (DSections M U ⊗[k] DSections N V) := e.toEquiv.subsingleton
  by_contra hM
  have : Nontrivial (DSections M U) := not_subsingleton_iff_nontrivial.1 hM
  have : Nontrivial (DSections N V) := hNV
  exact not_subsingleton (DSections M U ⊗[k] DSections N V) hs

/-- The external product on a chart: of a module restricted along an open immersion and another. -/
def chartExternalProduct {k : Type u} [Field k] {U F L : Over (Spec (CommRingCat.of k))}
    (A : SheafOfModules.{u} (differentialOperatorSheaf L)) (u : U ⟶ L) [IsOpenImmersion u.left]
    (B : SheafOfModules.{u} (differentialOperatorSheaf F)) :
    SheafOfModules.{u} (differentialOperatorSheaf (U ⨯ F)) :=
  ((externalProduct U F).obj ((restrictDModules u).obj A)).obj B

variable [IsAlgClosed k] {L Z : Over (Spec (CommRingCat.of k))} [Smooth L.hom] [Smooth Z.hom]
  [CompactSpace L.left] (p : Z ⟶ L) {O : Set L.left} (hO : IsLocallyClosed O)
  (hirr : IsIrreducible O) {A : SheafOfModules.{u} (differentialOperatorSheaf L)}
  (hA : IsIntermediateExtensionOfStructure L O A) {ι : Type t}
  {U F : ι → Over (Spec (CommRingCat.of k))} [∀ i, Smooth (F i).hom] (u : ∀ i, U i ⟶ L)
  [∀ i, IsOpenImmersion (u i).left] (j : ∀ i, U i ⨯ F i ⟶ Z) [∀ i, IsOpenImmersion (j i).left]
  (hj : ∀ i, (j i).left.opensRange = p.left ⁻¹ᵁ (u i).left.opensRange)
  (hju : ∀ i, j i ≫ p = prod.fst ≫ u i) {S : ∀ i, Set (F i).left}
  (hS : ∀ i, IsLocallyClosed (S i)) (hirrS : ∀ i, IsIrreducible (S i))
  {B : ∀ i, SheafOfModules.{u} (differentialOperatorSheaf (F i))}
  (hB : ∀ i, IsIntermediateExtensionOfStructure (F i) (S i) (B i)) {W : L.left.Opens}
  (hW : W ⊔ ⨆ i, (u i).left.opensRange = ⊤) (hWO : Disjoint O W)
  {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)}

include hO hirr hA hj hju hS hirrS hB hW hWO

/-- **A module that is an external product on charts is simple and determined by the products.** -/
theorem nonempty_iso_of_productCharts (hM : isQuasicoherentDModule Z M)
    (hN : isQuasicoherentDModule Z N) (hM₀ : IsZeroOn M (p.left ⁻¹ᵁ W))
    (hN₀ : IsZeroOn N (p.left ⁻¹ᵁ W))
    (e : ∀ i, Nonempty ((restrictDModules (j i)).obj M ≅ chartExternalProduct A (u i) (B i)))
    (e' : ∀ i, Nonempty ((restrictDModules (j i)).obj N ≅ chartExternalProduct A (u i) (B i))) :
    IsSimpleDModule M ∧ Nonempty (M ≅ N) := by
  have hU (i) : Smooth (U i).hom := by
    rw [← Over.w (u i)]
    infer_instance
  have hAi (i) := isIntermediateExtensionOfStructure_restrictDModules (u i) hA
  let j₀ : Over.mk ((p.left ⁻¹ᵁ W).ι ≫ Z.hom) ⟶ Z := Over.homMk (p.left ⁻¹ᵁ W).ι rfl
  have : IsOpenImmersion j₀.left := inferInstanceAs (IsOpenImmersion (p.left ⁻¹ᵁ W).ι)
  have hj₀ : j₀.left.opensRange = p.left ⁻¹ᵁ W := (p.left ⁻¹ᵁ W).opensRange_ι
  have hz {K} (hK : IsZeroOn K (p.left ⁻¹ᵁ W)) : IsZero ((restrictDModules j₀).obj K) :=
    (isZero_restrictDModules_iff j₀ K).2 fun V hV s => by
      have := hK V (hV.trans hj₀.le)
      exact Subsingleton.elim (α := dSections K V) _ _
  -- a point of `O` in a chart on which the module is not zero
  have hO' (i) (h : ¬ IsZero ((restrictDModules (j i)).obj M)) :
      (O ∩ Set.range (u i).left).Nonempty := by
    by_contra hne
    refine h (IsZero.of_iso (((externalProduct (U i) (F i)).flip.obj (B i)).map_isZero
      ((isZero_restrictDModules_iff (u i) A).2 fun V hV s => ?_)) (e i).some)
    have := isZeroOn_of_isIntermediateExtension hA V fun y hy hyO => by
      obtain ⟨z, hz, hzO⟩ := mem_closure_iff.1 hyO (u i).left.opensRange
        (u i).left.opensRange.isOpen (hV hy)
      exact hne ⟨z, hzO, hz⟩
    exact Subsingleton.elim (α := dSections A V) _ _
  have hzero {i} {V : L.left.Opens} (hV : V ≤ (u i).left.opensRange) {x} (hx : x ∈ O)
      (hxV : x ∈ V) : ¬ IsZeroOn M (p.left ⁻¹ᵁ V) := fun h => by
    obtain ⟨z, rfl⟩ := hV hxV
    obtain ⟨s, hs⟩ := (hirrS i).nonempty
    obtain ⟨C, hCV, hC, -, hCA⟩ := exists_nontrivial_le
      (hO.preimage (u i).left.continuous)
      ⟨⟨z, hx⟩, hirr.isPreirreducible.preimage (u i).left.isOpenEmbedding⟩ (hAi i)
      (U := (u i).left ⁻¹ᵁ V) hx hxV
    obtain ⟨D, -, hD, -, hDB⟩ := exists_nontrivial_le (hS i) (hirrS i) (hB i) (U := ⊤) hs trivial
    have h' := isZeroOn_of_iso_restrictDModules (e i).some h
    have hq {X : Over (Spec (CommRingCat.of k))} {Y} {M : SheafOfModules.{u} _}
        (h : IsIntermediateExtensionOfStructure X Y M) : isQuasicoherentDModule X M :=
      isQuasicoherent_of_isHolonomic (isHolonomic_of_isIntermediateExtension h)
    refine not_subsingleton _ (isZeroOn_of_isZeroOn_externalProduct (hq (hAi i)) (hq (hB i)) hC hD
      hDB fun T hT => h' T (hT.trans fun y hy => ?_))
    change p.left ((j i).left y) ∈ V
    have hy' : p.left ((j i).left y) = (u i).left ((prod.fst : U i ⨯ F i ⟶ U i).left y) :=
      congr(($(hju i)).left y)
    exact hy' ▸ hCV hy
  let V' : Option ι → Over (Spec (CommRingCat.of k))
    | none => Over.mk ((p.left ⁻¹ᵁ W).ι ≫ Z.hom)
    | some i => U i ⨯ F i
  let j' : ∀ o, V' o ⟶ Z
    | none => j₀
    | some i => j i
  have hj' : ∀ o, IsOpenImmersion (j' o).left
    | none => ‹IsOpenImmersion j₀.left›
    | some i => ‹∀ i, IsOpenImmersion (j i).left› i
  have hWi (x : L.left) (hx : x ∉ W) : ∃ i, x ∈ (u i).left.opensRange := by
    obtain h | h := hW.ge (Set.mem_univ x)
    exacts [(hx h).elim, Opens.mem_iSup.1 h]
  refine nonempty_iso_of_restrictDModules_cover j' ?_ hM hN ?_ ?_ ?_ ?_
  · refine eq_top_iff.2 fun z _ => Opens.mem_iSup.2 ?_
    by_cases h : p.left z ∈ W
    · exact ⟨none, hj₀.ge h⟩
    · obtain ⟨i, hi⟩ := hWi _ h
      exact ⟨some i, (hj i).ge hi⟩
  · rintro (_ | i) h
    · exact (h (hz hM₀)).elim
    · obtain ⟨_, hx, z, rfl⟩ := hO' i h
      exact isSimpleDModule_of_iso (e i).some.symm (isSimpleDModule_externalProduct
        (hO.preimage (u i).left.continuous)
        ⟨⟨z, hx⟩, hirr.isPreirreducible.preimage (u i).left.isOpenEmbedding⟩ (hS i) (hirrS i)
        (hAi i) (hB i))
  · rintro (_ | i) (_ | i') h h' h₀
    · exact h (hz hM₀)
    · exact h (hz hM₀)
    · exact h' (hz hM₀)
    · obtain ⟨x, hx, hxi, hxi'⟩ := hirr.isPreirreducible _ _ (u i).left.opensRange.isOpen
        (u i').left.opensRange.isOpen (hO' i h) (hO' i' h')
      refine hzero (V := (u i).left.opensRange ⊓ (u i').left.opensRange) inf_le_left hx
        ⟨hxi, hxi'⟩ fun T hT => h₀ T (hT.trans ?_)
      exact inf_le_inf (hj i).ge (hj i').ge
  · obtain ⟨x, hx⟩ := hirr.nonempty
    obtain ⟨i, hi⟩ := hWi x fun h => hWO.le_bot ⟨hx, h⟩
    refine ⟨some i, fun h => hzero le_rfl hx hi fun T hT => subsingleton_of_forall_eq 0 fun s => ?_⟩
    exact (isZero_restrictDModules_iff (j i) M).1 h T (hT.trans (hj i).ge) s
  · rintro (_ | i)
    · exact ⟨(hz hM₀).iso (hz hN₀)⟩
    · exact ⟨(e i).some ≪≫ (e' i).some.symm⟩

end SatakeTheory

end
