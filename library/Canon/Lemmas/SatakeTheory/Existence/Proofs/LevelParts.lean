import Canon.Lemmas.InfinityCat.AdjunctionRestriction
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.Replacement.Proofs.UniversalArrow

/-!
# Restriction of sections is an equivalence between parts if it is so on levels

Let diagrams `P₀ ⟶ P` lie over `r₀ : K₀ ⟶ K`, with coCartesian sections descending to `K₀` and
`K` along the replacements.  If restriction to `P₀ j` is an equivalence between classes of
sections over `P j` and over `P₀ j`, for every index `j`, and the classes are stable under
restriction, then restriction along `r₀` is an equivalence between the sections over `K` and over
`K₀` whose restrictions to the levels lie in these classes.

## Main results

* `SatakeTheory.isEquivalenceBetween_of_square`: equivalences between parts move along squares.
* `SatakeTheory.isEquivalenceBetween_restriction_of_levels`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (sectionsOver restriction familyOver Descends)
open InfinityCat.replacement InfinityCat.Monadicity

noncomputable section

namespace SatakeTheory

section Parts

variable {X Y X' Y' : SSet.{u}}

/-- A map that restricts to an equivalence between two parts carries one into the other. -/
theorem app_mem_of_isEquivalenceBetween {F : X ⟶ Y} {S : Set (X _⦋0⦌)} {T : Set (Y _⦋0⦌)}
    (h : IsEquivalenceBetween F S T) {x : X _⦋0⦌} (hx : x ∈ S) : F.app _ x ∈ T := by
  obtain ⟨G, hG, -⟩ := h
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app hG _)
    (⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩ : (InfinityCat.fullSubcomplex X S : SSet.{u}) _⦋0⦌)
  exact Set.mem_of_eq_of_mem e.symm ((vertex_mem_fullSubcomplex_iff _).1 (G.app _ _).2)

/-- Equivalences between parts move along squares of such equivalences. -/
theorem isEquivalenceBetween_of_square [Quasicategory X] [Quasicategory Y] [Quasicategory X']
    [Quasicategory Y'] {R : X ⟶ Y} {U : X' ⟶ Y'} {Φ : X ⟶ X'} {Ψ : Y ⟶ Y'} (w : Φ ≫ U = R ≫ Ψ)
    {S : Set (X _⦋0⦌)} {T : Set (Y _⦋0⦌)} {S' : Set (X' _⦋0⦌)} {T' : Set (Y' _⦋0⦌)}
    (hΦ : IsEquivalenceBetween Φ S S') (hΨ : IsEquivalenceBetween Ψ T T')
    (hU : IsEquivalenceBetween U S' T') (hR : ∀ x ∈ S, R.app _ x ∈ T) :
    IsEquivalenceBetween R S T := by
  obtain ⟨GΦ, hGΦ, eΦ⟩ := hΦ
  obtain ⟨GΨ, hGΨ, eΨ⟩ := hΨ
  obtain ⟨GU, hGU, eU⟩ := hU
  let G : (InfinityCat.fullSubcomplex X S : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex Y T : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex X S).ι ≫ R) (range_le_fullSubcomplex _ fun x =>
      hR _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  have hG : G ≫ (InfinityCat.fullSubcomplex Y T).ι = (InfinityCat.fullSubcomplex X S).ι ≫ R :=
    Subcomplex.lift_ι _ _
  refine ⟨G, hG, eΨ.of_comp_right ?_⟩
  rw [show G ≫ GΨ = GΦ ≫ GU from (cancel_mono (InfinityCat.fullSubcomplex Y' T').ι).1 (by
    rw [Category.assoc, hGΨ, reassoc_of% hG, Category.assoc, hGU, reassoc_of% hGΦ, w])]
  exact eΦ.comp eU

/-- An equivalence restricts to an equivalence with every part that is closed under
equivalence. -/
theorem isEquivalenceBetween_preimage [Quasicategory X] [Quasicategory Y] {F : X ⟶ Y}
    (hF : IsEquivalence F) {S : Set (X _⦋0⦌)} {T : Set (Y _⦋0⦌)} (h : ∀ x, x ∈ S ↔ F.app _ x ∈ T)
    (hT : ∀ {y y' : Y _⦋0⦌} (e : Edge y y'), IsInvertibleEdge e → y' ∈ T → y ∈ T) :
    IsEquivalenceBetween F S T := by
  obtain ⟨G, η, ε, η₀, η₁, ε₀, ε₁, hη, hε, -⟩ := hF.exists_adjointInverse
  exact exists_isEquivalence_restrict_fullSubcomplex η ε η₀ η₁ ε₀ ε₁ (fun x hx => (h x).1 hx)
    (fun y hy => (h _).2 (hT (MapEdge.component ε ε₀ ε₁ y)
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hε y)) hy)) (fun x _ => hη x)
    fun y _ => hε y

/-- An isomorphism restricts to an equivalence with every part. -/
theorem isEquivalenceBetween_preimage_of_isIso [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y)
    [IsIso F] {S : Set (X _⦋0⦌)} {T : Set (Y _⦋0⦌)} (h : ∀ x, x ∈ S ↔ F.app _ x ∈ T) :
    IsEquivalenceBetween F S T := by
  let G : (InfinityCat.fullSubcomplex X S : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex Y T : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex X S).ι ≫ F) (range_le_fullSubcomplex _ fun x =>
      (h _).1 ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  let G' : (InfinityCat.fullSubcomplex Y T : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex X S : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex Y T).ι ≫ inv F) (range_le_fullSubcomplex _ fun y =>
      (h _).2 (Set.mem_of_eq_of_mem
        (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id F) _) y.1)
        ((vertex_mem_fullSubcomplex_iff _).1 y.2)))
  have hG : G ≫ (InfinityCat.fullSubcomplex Y T).ι = (InfinityCat.fullSubcomplex X S).ι ≫ F :=
    Subcomplex.lift_ι _ _
  have hG' : G' ≫ (InfinityCat.fullSubcomplex X S).ι = (InfinityCat.fullSubcomplex Y T).ι ≫ inv F :=
    Subcomplex.lift_ι _ _
  have : IsIso G := ⟨G', (cancel_mono (InfinityCat.fullSubcomplex X S).ι).1 (by
      rw [Category.assoc, hG', reassoc_of% hG, IsIso.hom_inv_id, Category.comp_id,
        Category.id_comp]),
    (cancel_mono (InfinityCat.fullSubcomplex Y T).ι).1 (by
      rw [Category.assoc, hG, reassoc_of% hG', IsIso.inv_hom_id, Category.comp_id,
        Category.id_comp])⟩
  exact ⟨G, hG, isEquivalence_of_isIso_map G⟩

/-- Classes stable under coCartesian edges are stable under equivalence. -/
theorem mem_of_isInvertibleEdge {B : SSet.{u}} {p : X ⟶ B} [Quasicategory X] [Quasicategory B]
    [InnerFibration p] {P : Set (X _⦋0⦌)} (hP : IsPushforwardClosed p P) {x y : X _⦋0⦌}
    (e : Edge x y) (he : IsInvertibleEdge e) (hy : y ∈ P) : x ∈ P := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact Set.mem_of_eq_of_mem I.inv.tgt_eq.symm (hP I.inv.edge (isCoCartesianEdge_of_invStruct p
    (SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := I.inv) rfl
      ⟨⟨e, I.invHomId, I.homInvId⟩⟩)) (Set.mem_of_eq_of_mem I.inv.src_eq hy))

end Parts

section Levels

open Export (RelativeNerveSimplex relativeNerve)

variable {J : Type u} [SmallCategory J] {F G : J ⥤ SSet.{u}}

/-- The vertices of a relative nerve with values in given classes. -/
def levelVertices (Q : ∀ j, Set ((F.obj j) _⦋0⦌)) : Set ((relativeNerve F) _⦋0⦌) :=
  {z | lastValue (show RelativeNerveSimplex F ⦋0⦌ from z) rfl ∈ Q _}

theorem valueIncl_mem_levelVertices {Q : ∀ j, Set ((F.obj j) _⦋0⦌)} {j : J} {x : (F.obj j) _⦋0⦌} :
    (valueIncl F j).app _ x ∈ levelVertices Q ↔ x ∈ Q j := by
  change lastValue (show RelativeNerveSimplex F ⦋0⦌ from (valueIncl F j).app _ x) (rfl : _ = j) ∈
    Q j ↔ _
  rw [lastValue_valueIncl]

/-- Classes stable under equivalence and under the diagram are stable under coCartesian edges. -/
theorem isPushforwardClosed_levelVertices (hF : ∀ j, Quasicategory (F.obj j))
    {Q : ∀ j, Set ((F.obj j) _⦋0⦌)}
    (hrep : ∀ j {x y : (F.obj j) _⦋0⦌} (e : Edge x y), IsInvertibleEdge e → x ∈ Q j → y ∈ Q j)
    (hmap : ∀ {i j : J} (f : i ⟶ j), ∀ x ∈ Q i, (F.map f).app _ x ∈ Q j) :
    IsPushforwardClosed (Export.relativeNerve.proj F) (levelVertices Q) := by
  intro e he h₁
  let s : RelativeNerveSimplex F ⦋1⦌ := e
  have := hF (s.chain.obj (Fin.last 1))
  have hinv := isInvertibleEdge_lastValue hF he (Y := s.chain.obj (Fin.last 1)) rfl
  have e₁ := map_lastValue s (SimplexCategory.δ 1) (i := s.chain.obj (Fin.last 1))
    (j := s.chain.obj 0) rfl rfl
  have e₀ := map_lastValue s (SimplexCategory.δ 0) (i := s.chain.obj (Fin.last 1))
    (j := s.chain.obj (Fin.last 1)) rfl rfl
  have hx := hrep _ (Edge.mk' (lastValue s rfl)) ((isInvertibleEdge_iff_edge _).2 hinv)
    (Set.mem_of_eq_of_mem e₁
      (hmap (eqToHom rfl ≫ s.chain.map (homOfLE (Fin.le_last _)) ≫ eqToHom rfl) _ h₁))
  change lastValue (show RelativeNerveSimplex F ⦋0⦌ from
    (relativeNerve F).map (SimplexCategory.δ (0 : Fin 2)).op e)
      (rfl : _ = s.chain.obj (Fin.last 1)) ∈ Q (s.chain.obj (Fin.last 1))
  refine Set.mem_of_eq_of_mem (Eq.trans ?_ e₀.symm) hx
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((F.map_id _).symm.trans
    (congrArg F.map (((Category.id_comp _).trans (Category.comp_id _)).trans
      (s.chain.map_id _)).symm)) (op ⦋0⦌)) _

/-- A transformation that is an equivalence between parts of the values is one between the parts of
the fibres of relative nerves. -/
theorem isEquivalenceBetween_fibreMap_nerveMapNat (hF : ∀ j, Quasicategory (F.obj j))
    (hG : ∀ j, Quasicategory (G.obj j)) (μ : F ⟶ G) {Q : ∀ j, Set ((F.obj j) _⦋0⦌)}
    {Q₀ : ∀ j, Set ((G.obj j) _⦋0⦌)} (h : ∀ j, IsEquivalenceBetween (μ.app j) (Q j) (Q₀ j))
    (s : (nerve J) _⦋0⦌) :
    IsEquivalenceBetween (InfinityCat.fibreMap (nerveMapNat μ) (nerveMapNat_proj μ) s)
      {x | x.1 ∈ levelVertices Q} {y | y.1 ∈ levelVertices Q₀} := by
  obtain ⟨j, rfl⟩ : ∃ j, s = objVertex j :=
    ⟨(show ComposableArrows J 0 from s).obj 0, ComposableArrows.ext₀ rfl⟩
  have := hF j
  have := hG j
  have := innerFibration_proj F hF
  have := innerFibration_proj G hG
  obtain ⟨Φ, hΦ⟩ := RelativeNerve.exists_fibreIso F j
  obtain ⟨Ψ, hΨ⟩ := RelativeNerve.exists_fibreIso G j
  have hsq : Φ.inv ≫ μ.app j =
      InfinityCat.fibreMap (nerveMapNat μ) (nerveMapNat_proj μ) (objVertex j) ≫ Ψ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (fibre _ _).ι,
      Category.assoc, Category.assoc, InfinityCat.fibreMap, Subcomplex.lift_ι, reassoc_of% hΦ,
      valueIncl_nerveMapNat, hΨ]
  have hv : ∀ {H : J ⥤ SSet.{u}} {R : ∀ j, Set ((H.obj j) _⦋0⦌)}
      (Θ : H.obj j ≅ (fibre (Export.relativeNerve.proj H) (objVertex j) : SSet.{u}))
      (_ : Θ.hom ≫ (fibre (Export.relativeNerve.proj H) (objVertex j)).ι = valueIncl H j)
      (x : (fibre (Export.relativeNerve.proj H) (objVertex j) : SSet.{u}) _⦋0⦌),
      x.1 ∈ levelVertices R ↔ Θ.inv.app _ x ∈ R j := by
    intro H R Θ hΘ x
    have hx : x.1 = (valueIncl H j).app _ (Θ.inv.app _ x) := by
      rw [← hΘ]
      exact (congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app Θ.inv_hom_id _) x)).symm
    rw [hx]
    exact valueIncl_mem_levelVertices
  refine isEquivalenceBetween_of_square hsq
    (isEquivalenceBetween_preimage_of_isIso Φ.inv fun x => hv Φ hΦ x)
    (isEquivalenceBetween_preimage_of_isIso Ψ.inv fun y => hv Ψ hΨ y) (h j) fun x hx => ?_
  refine (hv Ψ hΨ _).2 (Set.mem_of_eq_of_mem ?_
    (app_mem_of_isEquivalenceBetween (h j) ((hv Φ hΦ x).1 hx)))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hsq _) x).symm

end Levels

section Sections

variable {X Y B K T : SSet.{u}}

/-- Over a map of coCartesian fibrations that is an equivalence between parts of the fibres, the
map of sections is an equivalence between the sections with values in these parts. -/
theorem isEquivalenceBetween_sectionsMap [Quasicategory B] [Quasicategory T] {p : X ⟶ B}
    {q : Y ⟶ B} {F : X ⟶ Y} (h : F ≫ q = p) {g : K ⊗ T ⟶ B} (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration p) (hF : MapsCoCartesianEdges p q F) {P : Set (X _⦋0⦌)}
    {Q : Set (Y _⦋0⦌)} (hP : IsPushforwardClosed p P) (hQ : IsPushforwardClosed q Q)
    (hfib : ∀ s, IsEquivalenceBetween (InfinityCat.fibreMap F h s) {x | x.1 ∈ P} {y | y.1 ∈ Q}) :
    IsEquivalenceBetween (sectionsMap (g := g) h hF) (sectionsWithValues p g P)
      (sectionsWithValues q g Q) := by
  subst h
  refine isEquivalenceBetween_coCartesianSections_map hq hp (fun e he _ => hF e he) hP hQ hfib ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine MonoidalClosed.uncurry_injective ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, whiskerLeft_sectionsMap,
      Category.assoc, whiskerRight_fst, ← Category.assoc, MonoidalClosed.uncurry_natural_right]
  · rw [Category.assoc, Category.assoc, whiskerRight_snd]
    exact sectionsMap_base _ _

end Sections

section Replacement

open Export (RelativeNerveSimplex relativeNerve)

variable {J : Type u} [SmallCategory J] {P P₀ : Jᵒᵖ ⥤ SSet.{u}} {K K₀ X S : SSet.{u}}
  {q : X ⟶ S} {v : K ⟶ S} {v₀ : K₀ ⟶ S} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K}
  {ε₀ : P₀ ⟶ (Functor.const Jᵒᵖ).obj K₀} [Quasicategory S]

/-- The values of a section over the base lie in given classes exactly when its restrictions to
the levels do. -/
theorem baseSectionsMap_mem_sectionsWithValues (hq : IsCoCartesianFibration q)
    {Q : ∀ j, Set ((sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌)}
    (s : (sectionsOver q v : SSet.{u}) _⦋0⦌) :
    ((baseSectionsMap v ε hq).app _ s).1 ∈
        sectionsWithValues _ _ (levelVertices (F := sectionsDiagram q v ε) Q) ↔
      ∀ j, (restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ s ∈ Q j := by
  let σ := nerve J ◁ baseSectionsMap v ε hq ≫ familyOver _ (𝟙 (nerve J))
  have hσ : σ ≫ Export.relativeNerve.proj (sectionsDiagram q v ε) = fst _ _ :=
    restriction_sectionsIso_proj hq
  have he : ∀ k : (nerve J) _⦋0⦌, (coCartesianSectionsEval _ _ k).app _
      ((baseSectionsMap v ε hq).app _ s).1 = σ.app (op ⦋0⦌) (k, s) := fun k => by
    rw [coCartesianSectionsEval_app, const_app_zero]
    rfl
  have hlast : ∀ j, ∃ hc : (simplexAt σ (k := ⦋0⦌) (objVertex j, s)).chain.obj (Fin.last 0) = j,
      lastValue (simplexAt σ (k := ⦋0⦌) (objVertex j, s)) hc =
        (restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ s := fun j =>
    ⟨congrArg (fun c : ComposableArrows J 0 => c.obj (Fin.last 0))
      (simplexAt_chain σ hσ (k := ⦋0⦌) (objVertex j, s)), lastValue_restriction hq _ _ _⟩
  have hmem : ∀ j, σ.app (op ⦋0⦌) (objVertex j, s) ∈
      levelVertices (F := sectionsDiagram q v ε) Q ↔
        (restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ s ∈ Q j := by
    intro j
    obtain ⟨hc, hv⟩ := hlast j
    have h : σ.app (op ⦋0⦌) (objVertex j, s) = (valueIncl (sectionsDiagram q v ε) j).app _ _ :=
      (eq_valueIncl hc).trans (congrArg _ hv)
    exact (iff_of_eq (congrArg (· ∈ levelVertices (F := sectionsDiagram q v ε) Q) h)).trans
      valueIncl_mem_levelVertices
  refine ⟨fun h j => (hmem j).1 (Set.mem_of_eq_of_mem (he _).symm (h (objVertex j))), fun h k => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = objVertex j :=
    ⟨(show ComposableArrows J 0 from k).obj 0, ComposableArrows.ext₀ rfl⟩
  exact Set.mem_of_eq_of_mem (he _) ((hmem j).2 (h j))

/-- Under descent, sections over the base with restrictions in given classes are sections of the
relative nerve with values in them. -/
theorem isEquivalenceBetween_baseSectionsMap (hq : IsCoCartesianFibration q)
    (hd : Descends q v (desc ε))
    {Q : ∀ j, Set ((sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌)}
    (hrep : ∀ j {x y : (sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌} (e : Edge x y),
      IsInvertibleEdge e → x ∈ Q j → y ∈ Q j)
    (hmap : ∀ {i j : J} (f : i ⟶ j), ∀ x ∈ Q i,
      (restriction q (P.map f.op) (map_op_levelBase f)).app _ x ∈ Q j) :
    IsEquivalenceBetween (baseSectionsMap v ε hq)
      {s | ∀ j, (restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ s ∈ Q j}
      {s | s.1 ∈ sectionsWithValues _ _ (levelVertices (F := sectionsDiagram q v ε) Q)} := by
  have hF : ∀ j, Quasicategory ((sectionsDiagram q v ε).obj j) := fun j =>
    MarkedPair.quasicategory_sectionsOver hq.1 _
  have := MarkedPair.quasicategory_sectionsOver hq.1 v
  have := innerFibration_proj _ hF
  have : Quasicategory (relativeNerve (sectionsDiagram q v ε)) :=
    quasicategory_of_innerFibration (Export.relativeNerve.proj _)
  have : Quasicategory (sectionsOver (Export.relativeNerve.proj (sectionsDiagram q v ε))
      (𝟙 (nerve J)) : SSet.{u}) := MarkedPair.quasicategory_sectionsOver inferInstance _
  refine isEquivalenceBetween_preimage (isEquivalence_baseSectionsMap hq hd)
    (fun s => (baseSectionsMap_mem_sectionsWithValues hq s).symm) fun e he hy k => ?_
  exact mem_of_isInvertibleEdge (isPushforwardClosed_levelVertices hF hrep hmap)
    (e.map ((fibre _ _).ι ≫ coCartesianSectionsEval (Export.relativeNerve.proj _) _ k))
    (he.map _) (hy k)

/-- **Restriction is an equivalence between parts if it is so on the levels.** -/
theorem isEquivalenceBetween_restriction_of_levels (hq : IsCoCartesianFibration q) (α : P₀ ⟶ P)
    (r₀ : K₀ ⟶ K) (h : r₀ ≫ v = v₀) (hαε : ∀ i, α.app i ≫ ε.app i = ε₀.app i ≫ r₀)
    (hα : ∀ j, α.app (op j) ≫ levelBase ε v j = levelBase ε₀ v₀ j)
    (hd : Descends q v (desc ε)) (hd₀ : Descends q v₀ (desc ε₀))
    {Q : ∀ j, Set ((sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌)}
    {Q₀ : ∀ j, Set ((sectionsOver q (levelBase ε₀ v₀ j) : SSet.{u}) _⦋0⦌)}
    (hrep : ∀ j {x y : (sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌} (e : Edge x y),
      IsInvertibleEdge e → x ∈ Q j → y ∈ Q j)
    (hrep₀ : ∀ j {x y : (sectionsOver q (levelBase ε₀ v₀ j) : SSet.{u}) _⦋0⦌} (e : Edge x y),
      IsInvertibleEdge e → x ∈ Q₀ j → y ∈ Q₀ j)
    (hmap : ∀ {i j : J} (f : i ⟶ j), ∀ x ∈ Q i,
      (restriction q (P.map f.op) (map_op_levelBase f)).app _ x ∈ Q j)
    (hmap₀ : ∀ {i j : J} (f : i ⟶ j), ∀ x ∈ Q₀ i,
      (restriction q (P₀.map f.op) (map_op_levelBase f)).app _ x ∈ Q₀ j)
    (hlevel : ∀ j, IsEquivalenceBetween (restriction q (α.app (op j)) (hα j)) (Q j) (Q₀ j)) :
    IsEquivalenceBetween (restriction q r₀ h)
      {s | ∀ j, (restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ s ∈ Q j}
      {s | ∀ j, (restriction q (ε₀.app (op j)) (rfl : _ ≫ v₀ = levelBase ε₀ v₀ j)).app _ s ∈
        Q₀ j} := by
  have hF : ∀ j, Quasicategory ((sectionsDiagram q v ε).obj j) := fun j =>
    MarkedPair.quasicategory_sectionsOver hq.1 _
  have hG : ∀ j, Quasicategory ((sectionsDiagram q v₀ ε₀).obj j) := fun j =>
    MarkedPair.quasicategory_sectionsOver hq.1 _
  have := MarkedPair.quasicategory_sectionsOver hq.1 v
  have := MarkedPair.quasicategory_sectionsOver hq.1 v₀
  have hp : ∀ (H : J ⥤ SSet.{u}), (∀ j, Quasicategory (H.obj j)) →
      Quasicategory (sectionsOver (Export.relativeNerve.proj H) (𝟙 (nerve J)) : SSet.{u}) :=
    fun H hH => MarkedPair.quasicategory_sectionsOver (innerFibration_proj H hH) _
  have := hp _ hF
  have := hp _ hG
  have hco : ∀ H : J ⥤ SSet.{u}, (∀ i, Quasicategory (H.obj i)) →
      IsCoCartesianFibration (Export.relativeNerve.proj H) := fun H hH => by
    simpa only [Category.comp_id] using isCoCartesianFibration_proj_comp hH (𝟙 (nerve J))
  have := HomInitial.quasicategory_point.{u}
  have hsec : ∀ (H : J ⥤ SSet.{u}), (∀ j, Quasicategory (H.obj j)) →
      Quasicategory (coCartesianSections (Export.relativeNerve.proj H)
        (fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _) : SSet.{u}) := fun H hH =>
    have := innerFibration_proj H hH
    quasicategory_coCartesianSections_of_innerFibration _ _
  have := hsec _ hF
  have := hsec _ hG
  let μ := sectionsDiagramMap (q := q) α hα
  have hμ := mapsCoCartesianEdges_nerveMapNat hF hG μ
  have hs := isEquivalenceBetween_sectionsMap (g := fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _)
    (nerveMapNat_proj μ) (hco _ hG) (hco _ hF) hμ (isPushforwardClosed_levelVertices hF hrep hmap)
    (isPushforwardClosed_levelVertices hG hrep₀ hmap₀)
    (isEquivalenceBetween_fibreMap_nerveMapNat hF hG μ hlevel)
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let U := InfinityCat.fibreMap (sectionsMap (g := fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _)
    (nerveMapNat_proj μ) hμ) (sectionsMap_base _ _) t
  have hU : IsEquivalenceBetween U
      {s | s.1 ∈ sectionsWithValues _ _ (levelVertices (F := sectionsDiagram q v ε) Q)}
      {s | s.1 ∈ sectionsWithValues _ _ (levelVertices (F := sectionsDiagram q v₀ ε₀) Q₀)} := by
    have hι : ∀ H : J ⥤ SSet.{u}, IsIso (fibre (coCartesianSectionsProj
        (Export.relativeNerve.proj H) (fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _)) t).ι :=
      fun H => isIso_fibre_ι_point _ t
    have := hι (sectionsDiagram q v ε)
    have := hι (sectionsDiagram q v₀ ε₀)
    refine isEquivalenceBetween_of_square (Subcomplex.lift_ι _ _).symm
      (isEquivalenceBetween_preimage_of_isIso _ fun _ => Iff.rfl)
      (isEquivalenceBetween_preimage_of_isIso _ fun _ => Iff.rfl) hs fun s hs' =>
        app_mem_of_isEquivalenceBetween hs hs'
  refine isEquivalenceBetween_of_square
    (baseSectionsMap_sectionsMap hq α r₀ h hαε hα hμ)
    (isEquivalenceBetween_baseSectionsMap hq hd hrep hmap)
    (isEquivalenceBetween_baseSectionsMap hq hd₀ hrep₀ hmap₀) hU fun s hs j => ?_
  refine Set.mem_of_eq_of_mem ?_ (app_mem_of_isEquivalenceBetween (hlevel j) (hs j))
  refine ConcreteCategory.congr_hom (NatTrans.congr_app (?_ :
    restriction q r₀ h ≫ restriction q (ε₀.app (op j)) rfl =
      restriction q (ε.app (op j)) rfl ≫ restriction q (α.app (op j)) (hα j)) _) s
  rw [MarkedPair.restriction_comp, MarkedPair.restriction_comp]
  congr 1
  exact (hαε _).symm

end Replacement

end SatakeTheory
