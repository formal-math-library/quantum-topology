import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.TriangleReadings

/-!
# CoCartesian edges from counits

An edge of sheaves is coCartesian if families of points that reach all points over the outputs read
it as universal merges.  So it is coCartesian if tuples of counits relate it to a coCartesian edge.

## Main results

* `SatakeTheory.isCoCartesianEdge_of_isUniversalArrow`: edges read as universal merges.
* `SatakeTheory.isUniversalArrow_of_triangles`: the merge related to that of a coCartesian edge by
  counits is universal.
-/

universe w u v

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral InfinityCat.Operators
open LanglandsTheory (startPart pushHom)
open LanglandsTheory.Sections

noncomputable section

namespace SatakeTheory

/-- Universality does not see identifications of the ends. -/
theorem isUniversalArrow_of_arrow_eq {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
    {X Y X' Y' : E} {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : IsUniversalArrow P f)
    (h : Arrow.mk f = Arrow.mk f') : IsUniversalArrow P f' := by
  obtain rfl : X = X' := congrArg Comma.left h
  obtain rfl : Y = Y' := congrArg Comma.right h
  exact Arrow.mk_injective _ _ h ▸ hf

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {ρ : Operation π}
  (P : UnderFamily ω β a ρ) [Quasicategory B] (hq : IsCoCartesianFamily p)

section Universal

variable {σ : ComposableArrows O 1} {s : partPoints ω σ ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s) {r : Fin (π.obj (σ.obj 1)).card}
  (u : ρ ⟶ (SubOperation.toOperation σ).obj (startPart r))

include hq in
/-- The arrow to the output is universal if the step to it is. -/
theorem isUniversalArrow_pushHom_iff :
    IsUniversalArrow (sectionsIndex p a) (P.valueHom hs u (pushHom r)) ↔
      IsUniversalArrow (sectionsIndex p a) (P.valueHom hs u (advanceHom σ r)) := by
  let v : outputPart σ r ⟶ LanglandsTheory.endPart r :=
    ⟨Fin.zero_le _, le_rfl, le_rfl, positionMap_map_self r⟩
  have : IsIso (P.valueStep hs u (advanceHom σ r) (pushHom r) v) :=
    P.isIso_valueStep hs u hq _ _ v rfl (isIso_toFinPtd_map v fun b hb => by
      rw [SubOperation.mem_leaves] at hb ⊢
      exact hb)
  have e := P.valueHom_comp_valueStep hs u (advanceHom σ r) (pushHom r) v
  refine ⟨fun h => ?_, fun h => e ▸ h.comp (isUniversalArrow_of_isIso _)⟩
  rw [(IsIso.eq_comp_inv _).2 e]
  exact h.comp (isUniversalArrow_of_isIso _)

end Universal

variable {Y Z : O} {f : Y ⟶ Z}

include hq in
/-- **An edge is coCartesian if it is read as universal merges** at all points. -/
theorem isCoCartesianEdge_of_isUniversalArrow (hW : leftFibrations (lift ω β))
    (hO : LiftsAlongOutputs ω β) {s : partPoints ω (.mk₁ f) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (.mk₁ f) s)
    (h : ∀ r, ∃ (K : SSet.{w}) (a : K ⟶ B)
      (P : UnderFamily ω β a ((SubOperation.toOperation (.mk₁ f)).obj (startPart r))),
      IsUniversalArrow (sectionsIndex p a) (P.valueHom hs (𝟙 _) (pushHom (σ := .mk₁ f) r)) ∧
        ∀ v : (partSpace ω (startPart (σ := .mk₁ f) r)) _⦋0⦌, ∃ x, (P.pointsAt (𝟙 _)).app _ x =
          (pullback.snd _ ω).app _ v) :
    IsCoCartesianEdge (correspondenceFamily.proj ω β p) ⟨.mk₁ f, s, hs⟩ := by
  have := quasicategory_tensor_NFin B
  have hpart := hasPartitionExtensions_of_isCoCartesianFamily hq
  refine isCoCartesianEdge_of_extends hq.1 (extendsFromSpines_of_leftFibration hW hq.1 hpart)
    (extendsFromEdge_of_coCartesian hW hO hq.1 hpart fun x =>
      isCoCartesianEdge_values_of_advancePoints (e := ⟨.mk₁ f, s, hs⟩) hq.1 (fun r v => ?_) x)
  obtain ⟨K, a, P, hP, hv⟩ := h r
  obtain ⟨x, hx⟩ := hv v
  exact P.isCoCartesianEdge_advancePoints_of_isUniversalArrow hq hs r (𝟙 _)
    ((isUniversalArrow_pushHom_iff P hq hs (𝟙 _)).1 hP) v x hx

section Triangles

variable {W' K' : SSet.{w}} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} {a' : K' ⟶ B}
  {g : W ⟶ W'} {k : K ⟶ K'} (hgω : g ≫ ω' = ω) (hgβ : g ≫ β' = β) (P' : UnderFamily ω' β' a' ρ)
  (hk : k ≫ a' = a) (hP : P.path ≫ g = k ▷ _ ≫ P'.path) {r : Fin (π.obj Z).card} {m : ℕ}
  {i₀ : Fin m → Fin (π.obj Y).card}

include hP in
/-- **The second side of a triangle over a coCartesian edge** is read as a universal merge if the
steps of the other sides are a tuple of counits and a counit. -/
theorem isUniversalArrow_of_triangles (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β)
    (hi₀ : StrictMono i₀) (hr : ∀ i, positionMap π f i = some r ↔ i ∈ Set.range i₀)
    {sε : partPoints ω' (.mk₁ f) ⟶ E} {hsε : IsCorrespondenceSection ω' β' p (.mk₁ f) sε}
    {sδ : partPoints ω (.mk₁ f) ⟶ E} {hsδ : IsCorrespondenceSection ω β p (.mk₁ f) sδ}
    {sd : partPoints ω (.mk₁ f) ⟶ E} {hsd : IsCorrespondenceSection ω β p (.mk₁ f) sd}
    {s₀ : partPoints ω (constantChain (.mk₀ Y) 1) ⟶ E}
    {hs₀ : IsCorrespondenceSection ω β p (constantChain (.mk₀ Y) 1) s₀}
    {s₁ : partPoints ω (constantChain (.mk₀ Z) 1) ⟶ E}
    {hs₁ : IsCorrespondenceSection ω β p (constantChain (.mk₀ Z) 1) s₁}
    {tA : partPoints ω (.mk₂ f (𝟙 Z)) ⟶ E}
    {htA : IsCorrespondenceSection ω β p (.mk₂ f (𝟙 Z)) tA}
    {tB : partPoints ω (.mk₂ (𝟙 Y) f) ⟶ E}
    {htB : IsCorrespondenceSection ω β p (.mk₂ (𝟙 Y) f) tB}
    {t₀ : partPoints ω' (constantChain (.mk₀ Y) 0) ⟶ E}
    {ht₀ : IsCorrespondenceSection ω' β' p (constantChain (.mk₀ Y) 0) t₀}
    {t₁ : partPoints ω' (constantChain (.mk₀ Z) 0) ⟶ E}
    {ht₁ : IsCorrespondenceSection ω' β' p (constantChain (.mk₀ Z) 0) t₁}
    (hA₂ : (correspondenceFamily ω β p).δ 2 ⟨.mk₂ f (𝟙 Z), tA, htA⟩ =
      ⟨.mk₁ f, _, hsε.comp_map p g hgω hgβ⟩)
    (hA₀ : (correspondenceFamily ω β p).δ 0 ⟨.mk₂ f (𝟙 Z), tA, htA⟩ =
      ⟨constantChain (.mk₀ Z) 1, s₁, hs₁⟩)
    (hA₁ : (correspondenceFamily ω β p).δ 1 ⟨.mk₂ f (𝟙 Z), tA, htA⟩ = ⟨.mk₁ f, sd, hsd⟩)
    (hB₂ : (correspondenceFamily ω β p).δ 2 ⟨.mk₂ (𝟙 Y) f, tB, htB⟩ =
      ⟨constantChain (.mk₀ Y) 1, s₀, hs₀⟩)
    (hB₀ : (correspondenceFamily ω β p).δ 0 ⟨.mk₂ (𝟙 Y) f, tB, htB⟩ = ⟨.mk₁ f, sδ, hsδ⟩)
    (hB₁ : (correspondenceFamily ω β p).δ 1 ⟨.mk₂ (𝟙 Y) f, tB, htB⟩ = ⟨.mk₁ f, sd, hsd⟩)
    (hε₁ : (correspondenceFamily ω' β' p).δ 1 ⟨.mk₁ f, sε, hsε⟩ =
      ⟨constantChain (.mk₀ Y) 0, t₀, ht₀⟩)
    (hε₀ : (correspondenceFamily ω' β' p).δ 0 ⟨.mk₁ f, sε, hsε⟩ =
      ⟨constantChain (.mk₀ Z) 0, t₁, ht₁⟩)
    (hδ : IsCoCartesianEdge (correspondenceFamily.proj ω β p) ⟨.mk₁ f, sδ, hsδ⟩)
    (u : ρ ⟶ (SubOperation.toOperation (.mk₁ f)).obj (startPart r))
    (u₁ : ρ ⟶ positionOperation (.mk₀ Z) r) (hpre₁ : u.pre ≫ f = u₁.pre) (hpost₁ : u.post = u₁.post)
    (u₀ : ∀ i, ρ ⟶ positionOperation (.mk₀ Y) (i₀ i)) (hpre₀ : ∀ i, u.pre = (u₀ i).pre)
    (hpost₀ : ∀ i, f ≫ u.post = (u₀ i).post)
    {z : Fin m → Colour (sectionsIndex p a')} {N : Colour (sectionsIndex p a')}
    (hz : ∀ i, (z i).1 = (readingFunctor (P'.pointsAt (u₀ i)) (P'.pointsAt_toOperation (u₀ i))
      (P'.pointsAt_base (u₀ i))).obj ((LanglandsSpectral.valueFunctor ht₀).obj (mkTriple 0 0 0)))
    (hN : N.1 = (readingFunctor (P'.pointsAt u₁) (P'.pointsAt_toOperation u₁)
      (P'.pointsAt_base u₁)).obj ((LanglandsSpectral.valueFunctor ht₁).obj (mkTriple 0 0 0)))
    {z' : Fin m → Colour (sectionsIndex p a)} {N' : Colour (sectionsIndex p a)}
    {c : ∀ i, (sectionsOperatorMap hq k hk).colour (z i) ⟶ z' i}
    (hc : have := quasicategory_tensor_NFin B; have := hq.1.1;
      ∀ i, Arrow.mk (c i).1 = Arrow.mk ((readingFunctor (P.pointsAt (u₀ i))
        (P.pointsAt_toOperation (u₀ i)) (P.pointsAt_base (u₀ i))).map (stepClass hs₀)))
    {c' : (sectionsOperatorMap hq k hk).colour N ⟶ N'}
    (hc' : have := quasicategory_tensor_NFin B; have := hq.1.1;
      Arrow.mk c'.1 = Arrow.mk ((readingFunctor (P.pointsAt u₁) (P.pointsAt_toOperation u₁)
        (P.pointsAt_base u₁)).map (stepClass hs₁)))
    (h : AreCounits (sectionsOperatorMap hq k hk) (isOperatorCategory_sectionsIndex hq a')
      (isOperatorCategory_sectionsIndex hq a) c)
    (h' : IsCounit (colourFunctor (isOperatorCategory_sectionsIndex hq a')
      (isOperatorCategory_sectionsIndex hq a) (sectionsOperatorMap hq k hk)) (a := N) (y := N')
        c') :
    IsUniversalArrow (sectionsIndex p a') (P'.valueHom hsε u (pushHom (σ := .mk₁ f) r)) := by
  have := quasicategory_tensor_NFin B
  have := hq.1.1
  have hpart := hasPartitionExtensions_of_isCoCartesianFamily hq
  have hz' : ∀ i, (P'.values hsε u).obj (Under.mk (toInput ((hr _).2 ⟨i, rfl⟩))) = (z i).1 :=
    fun i => (obj_eq_reading_of_vertex P' hsε ht₀ hε₁ u (r := i₀ i) rfl _ (u₀ i)
      (heq_of_eq ((Category.comp_id u.pre).trans (hpre₀ i))) (heq_of_eq (hpost₀ i))).trans
        (hz i).symm
  have hN' : (P'.values hsε u).obj (Under.mk (pushHom (σ := .mk₁ f) r)) = N.1 :=
    (obj_eq_reading_of_vertex P' hsε ht₁ hε₀ u (r := r) rfl _ u₁ (heq_of_eq hpre₁)
      (heq_of_eq ((Category.id_comp u.post).trans hpost₁))).trans hN.symm
  obtain ⟨M, hM, hM'⟩ :=
    exists_merge_of_section P' hq hi₀ hr hsε u (fun i => (hz' i).symm) hN'.symm
  obtain ⟨L, hL, hc⟩ := exists_isComparedWith_of_triangles P hgω hgβ P' hk hP hq hi₀ hr hA₂ hA₀ hA₁
    hB₂ hB₀ hB₁ u u₁ hpre₁ hpost₁ u₀ hpre₀ hpost₀ hM hM' hc hc'
  refine isUniversalArrow_of_arrow_eq (h.isUniversalArrow (isUniversalArrow_of_arrow_eq
    ((isUniversalArrow_pushHom_iff P hq hsδ u).2 ?_) hL.symm) hc h') hM'
  exact P.isUniversalArrow_valueHom_of_isCoCartesianEdge hq hW hO hpart hδ r u

end Triangles

end SatakeTheory

end
