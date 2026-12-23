import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowEquivalence
import Canon.Lemmas.MainEquivalence.Truncation.Reflections
import Canon.Lemmas.SatakeTheory.Existence.Proofs.LevelParts

/-!
# Reflections of sections from those on levels

Let coCartesian sections over `K` descend to a diagram of bases over `K`, and let a triangulated
class of sections over each member of the diagram be kept by the maps of the diagram.  If the
restrictions of a section to the members have reflections into these classes that the maps of the
diagram keep, the section has a reflection into the sections with restrictions in the classes.

## Main results

* `SatakeTheory.MainEquivalence.exists_distTriang_of_descends`
-/

universe w u

open CategoryTheory Pretriangulated SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat
open InfinityCat.MarkedPair (sectionsOver restriction familyOver Descends)
open InfinityCat.replacement InfinityCat.Monadicity
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Diagram

variable {J : Type u} [SmallCategory J] {G : J ⥤ SSet.{u}} {Q : ∀ j, Set ((G.obj j) _⦋0⦌)}
  (hQ : ∀ {i j : J} (f : i ⟶ j), ∀ x ∈ Q i, (G.map f).app _ x ∈ Q j)

/-- The full subdiagram on classes of objects that the maps keep. -/
def fullSubdiagram : J ⥤ SSet.{u} where
  obj j := InfinityCat.fullSubcomplex (G.obj j) (Q j)
  map {i j} f := Subcomplex.lift ((InfinityCat.fullSubcomplex (G.obj i) (Q i)).ι ≫ G.map f)
    (range_le_fullSubcomplex _ fun x => hQ f _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  map_id j := (cancel_mono (InfinityCat.fullSubcomplex (G.obj j) (Q j)).ι).1 (by
    rw [Subcomplex.lift_ι, G.map_id, Category.comp_id, Category.id_comp])
  map_comp {i j l} f g := (cancel_mono (InfinityCat.fullSubcomplex (G.obj l) (Q l)).ι).1 (by
    rw [Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
      Category.assoc, G.map_comp])

/-- The inclusion of the full subdiagram. -/
def fullSubdiagramInclusion : fullSubdiagram hQ ⟶ G where
  app j := (InfinityCat.fullSubcomplex (G.obj j) (Q j)).ι
  naturality i _ f := Subcomplex.lift_ι ((InfinityCat.fullSubcomplex (G.obj i) (Q i)).ι ≫ G.map f)
    (range_le_fullSubcomplex _ fun x => hQ f _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))

end Diagram

section Levels

open Export (RelativeNerveSimplex relativeNerve)

/-- The full subcategory on all objects is the whole category. -/
theorem isEquivalence_fullSubcomplex_ι {X : SSet.{u}} [Quasicategory X] {S : Set (X _⦋0⦌)}
    (hS : ∀ x, x ∈ S) : IsEquivalence (InfinityCat.fullSubcomplex X S).ι := by
  have := InfinityCat.quasicategory_fullSubcomplex S
  have : IsIso (InfinityCat.fullSubcomplex X S).ι :=
    ⟨Subcomplex.lift (𝟙 X) (range_le_fullSubcomplex _ hS), by
      rw [← cancel_mono (InfinityCat.fullSubcomplex X S).ι, Category.assoc, Subcomplex.lift_ι,
        Category.comp_id, Category.id_comp], Subcomplex.lift_ι _ _⟩
  exact isEquivalence_of_isIso_map _

/-- A universal arrow to a functor that is an equivalence onto a full subcategory reflects into
it. -/
theorem isReflectionEdge_of_isEquivalenceBetween {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] {U : X ⟶ Y} {S : Set (X _⦋0⦌)} {T : Set (Y _⦋0⦌)}
    (hU : IsEquivalenceBetween U S T) (hS : ∀ x, x ∈ S) {y : Y _⦋0⦌} {x : X _⦋0⦌}
    {e : Edge y (U.app _ x)} (he : IsUniversalArrow U e) : IsReflectionEdge T e := by
  have := InfinityCat.quasicategory_fullSubcomplex T
  have := InfinityCat.quasicategory_fullSubcomplex S
  let j : X ⟶ (InfinityCat.fullSubcomplex Y T : SSet.{u}) := Subcomplex.lift U
    (range_le_fullSubcomplex _ fun x => app_mem_of_isEquivalenceBetween hU (hS x))
  have hj : j ≫ (InfinityCat.fullSubcomplex Y T).ι = U := Subcomplex.lift_ι _ _
  obtain ⟨G, hG, hGe⟩ := hU
  have hje : IsEquivalence j := (isEquivalence_fullSubcomplex_ι hS).of_comp_left (by
    rwa [show (InfinityCat.fullSubcomplex X S).ι ≫ j = G from
      (cancel_mono (InfinityCat.fullSubcomplex Y T).ι).1 (by rw [Category.assoc, hj, hG])])
  have key : ∀ {H : X ⟶ Y} (_ : j ≫ (InfinityCat.fullSubcomplex Y T).ι = H)
      {e : Edge y (H.app _ x)}, IsUniversalArrow H e → IsReflectionEdge T e := by
    rintro H rfl e he
    exact (he.of_isEquivalence_comp hje).isReflectionEdge
  exact key hj he

variable {J : Type u} [SmallCategory J] {P : Jᵒᵖ ⥤ SSet.{u}} {K X S : SSet.{u}} {q : X ⟶ S}
  {v : K ⟶ S} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K} [Quasicategory S]

variable (q v ε) in
/-- The sections of the relative nerve with values in given classes. -/
abbrev sectionsWithLevels (Q : ∀ j, Set ((sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌)) :
    Set ((sectionsOver (Export.relativeNerve.proj (sectionsDiagram q v ε)) (𝟙 (nerve J)) :
      SSet.{u}) _⦋0⦌) :=
  {s | s.1 ∈ sectionsWithValues _ _ (levelVertices (F := sectionsDiagram q v ε) Q)}

/-- **Universal arrows of sections from those on the levels**: a section over the base has a
universal arrow to the sections of a diagram over the levels if its restrictions have universal
arrows to the members which stay universal along the maps of the diagram. -/
theorem exists_isUniversalArrow_of_levels (hq : IsCoCartesianFibration q) {F : J ⥤ SSet.{u}}
    (hF : ∀ j, Quasicategory (F.obj j)) (hG : ∀ j, Quasicategory ((sectionsDiagram q v ε).obj j))
    (μ : F ⟶ sectionsDiagram q v ε) (M : (sectionsOver q v : SSet.{u}) _⦋0⦌)
    (hfree : ∀ j, ∃ (z : (F.obj j) _⦋0⦌)
      (a : Edge ((restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ M)
        ((μ.app j).app _ z)), IsUniversalArrow (μ.app j) a)
    (hstable : ∀ {i j : J} (f : i ⟶ j) (z : (F.obj i) _⦋0⦌)
      (a : Edge ((restriction q (ε.app (op i)) (rfl : _ ≫ v = levelBase ε v i)).app _ M)
        ((μ.app i).app _ z))
      (a' : Edge ((restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ M)
        ((μ.app j).app _ ((F.map f).app _ z))),
      a'.edge = ((sectionsDiagram q v ε).map f).app _ a.edge → IsUniversalArrow (μ.app i) a →
        IsUniversalArrow (μ.app j) a') :
    let U := InfinityCat.fibreMap (sectionsMap (g := fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _)
      (nerveMapNat_proj μ) (mapsCoCartesianEdges_nerveMapNat hF hG μ)) (sectionsMap_base _ _)
      (stdSimplex.obj₀Equiv.symm 0)
    ∃ A, ∃ e : Edge ((baseSectionsMap v ε hq).app _ M) (U.app _ A), IsUniversalArrow U e := by
  let σ := nerve J ◁ baseSectionsMap v ε hq ≫ familyOver _ (𝟙 (nerve J))
  let m : ∀ j, (sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌ := fun j =>
    (restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ M
  let y : nerve J ⟶ relativeNerve (sectionsDiagram q v ε) := lift (𝟙 _) (SSet.const M) ≫ σ
  have hm : ∀ {i j : J} (f : i ⟶ j), ((sectionsDiagram q v ε).map f).app _ (m i) = m j := by
    intro i j f
    refine ConcreteCategory.congr_hom (NatTrans.congr_app (?_ :
      restriction q (ε.app (op i)) (rfl : _ ≫ v = levelBase ε v i) ≫
          restriction q (P.map f.op) (map_op_levelBase f) =
        restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)) _) M
    rw [MarkedPair.restriction_comp]
    congr 1
    exact (ε.naturality f.op).trans (Category.comp_id _)
  have hyp : y ≫ Export.relativeNerve.proj _ = 𝟙 _ := by
    rw [Category.assoc, restriction_sectionsIso_proj, lift_fst]
  have hys : ∀ (k : SimplexCategory) (c : (nerve J).obj (op k)), y.app (op k) c =
      σ.app (op k) (c, (SSet.const M : nerve J ⟶ _).app (op k) c) := fun _ _ => rfl
  have hσ : σ ≫ Export.relativeNerve.proj (sectionsDiagram q v ε) = fst _ _ :=
    restriction_sectionsIso_proj hq
  have hy₀ : ∀ j, y.app _ (Monadicity.objVertex j) =
      (Monadicity.valueIncl (sectionsDiagram q v ε) j).app _ (m j) := by
    intro j
    let w := (SSet.const M : nerve J ⟶ _).app (op ⦋0⦌) (Monadicity.objVertex j)
    have hc : (Monadicity.simplexAt σ (k := ⦋0⦌) (Monadicity.objVertex j, w)).chain.obj
        (Fin.last 0) = j :=
      congrArg (fun c : ComposableArrows J 0 => c.obj (Fin.last 0))
        (Monadicity.simplexAt_chain σ hσ (k := ⦋0⦌) (Monadicity.objVertex j, w))
    refine (hys _ _).trans ((Monadicity.eq_valueIncl hc).trans
      (congrArg ((Monadicity.valueIncl (sectionsDiagram q v ε) j).app _) ?_))
    refine (lastValue_restriction hq (k := ⦋0⦌) (Monadicity.objVertex j) w hc).trans ?_
    exact congrArg _ (MapSpace.const_app_vertex M _)
  have hy₁ : ∀ {i j : J} (f : i ⟶ j) (hc : (show RelativeNerveSimplex _ ⦋1⦌ from
      y.app _ (Monadicity.homEdge f)).chain.obj (Fin.last 1) = j),
      Monadicity.lastValue (show RelativeNerveSimplex _ ⦋1⦌ from
        y.app _ (Monadicity.homEdge f)) hc =
          ((sectionsDiagram q v ε).obj j).σ 0 (m j) := by
    intro i j f hc
    let w := (SSet.const M : nerve J ⟶ _).app (op ⦋1⦌) (Monadicity.homEdge f)
    have hc' : (Monadicity.simplexAt σ (k := ⦋1⦌) (Monadicity.homEdge f, w)).chain.obj
        (Fin.last 1) = j :=
      congrArg (fun c : ComposableArrows J 1 => c.obj (Fin.last 1))
        (Monadicity.simplexAt_chain σ hσ (k := ⦋1⦌) (Monadicity.homEdge f, w))
    refine (Monadicity.lastValue_congr (hys ⦋1⦌ (Monadicity.homEdge f)) hc hc').trans ?_
    refine (lastValue_restriction hq (k := ⦋1⦌) (Monadicity.homEdge f) w hc').trans ?_
    refine (congrArg _ (const_app_one M (Monadicity.homEdge f))).trans ?_
    exact σ_naturality_apply _ 0 M
  have hY : fibreSections.family (SSet.const ((baseSectionsMap v ε hq).app _ M) : Δ[0] ⟶ _) =
      fst (nerve J) Δ[0] ≫ y := by
    rw [fibreSections.family, Category.assoc, MonoidalClosed.uncurry_natural_left,
      ← const_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← Category.assoc (fst (nerve J) Δ[0]),
      show fst (nerve J) (Δ[0] : SSet.{u}) ≫ lift (𝟙 _) (SSet.const M) = nerve J ◁ SSet.const M from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])]
  exact RelativeNerve.exists_isUniversalArrow_nerveMapNat hF hG μ m hm hyp hy₀ hy₁ _ hY hfree
    hstable

/-- **Reflections of sections from those on the levels.** -/
theorem exists_isReflectionEdge_of_levels (hq : IsCoCartesianFibration q)
    {Q : ∀ j, Set ((sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌)}
    (hrep : ∀ j {x y : (sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌} (e : Edge x y),
      IsInvertibleEdge e → x ∈ Q j → y ∈ Q j)
    (hmap : ∀ {i j : J} (f : i ⟶ j), ∀ x ∈ Q i,
      (restriction q (P.map f.op) (map_op_levelBase f)).app _ x ∈ Q j)
    (M : (sectionsOver q v : SSet.{u}) _⦋0⦌)
    (hfree : ∀ j, ∃ (z : (InfinityCat.fullSubcomplex _ (Q j) : SSet.{u}) _⦋0⦌)
      (a : Edge ((restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ M)
        ((InfinityCat.fullSubcomplex _ (Q j)).ι.app _ z)),
      IsUniversalArrow (InfinityCat.fullSubcomplex _ (Q j)).ι a)
    (hstable : ∀ {i j : J} (f : i ⟶ j)
      (z : (InfinityCat.fullSubcomplex _ (Q i) : SSet.{u}) _⦋0⦌)
      (a : Edge ((restriction q (ε.app (op i)) (rfl : _ ≫ v = levelBase ε v i)).app _ M)
        ((InfinityCat.fullSubcomplex _ (Q i)).ι.app _ z))
      (z' : (InfinityCat.fullSubcomplex _ (Q j) : SSet.{u}) _⦋0⦌)
      (a' : Edge ((restriction q (ε.app (op j)) (rfl : _ ≫ v = levelBase ε v j)).app _ M)
        ((InfinityCat.fullSubcomplex _ (Q j)).ι.app _ z')),
      a'.edge = (restriction q (P.map f.op) (map_op_levelBase f)).app _ a.edge →
        IsUniversalArrow (InfinityCat.fullSubcomplex _ (Q i)).ι a →
          IsUniversalArrow (InfinityCat.fullSubcomplex _ (Q j)).ι a') :
    ∃ (A : (sectionsOver (Export.relativeNerve.proj (sectionsDiagram q v ε)) (𝟙 (nerve J)) :
        SSet.{u}) _⦋0⦌) (e : Edge ((baseSectionsMap v ε hq).app _ M) A),
      A ∈ sectionsWithLevels q v ε Q ∧ IsReflectionEdge (sectionsWithLevels q v ε Q) e := by
  have hG : ∀ j, Quasicategory ((sectionsDiagram q v ε).obj j) := fun j =>
    MarkedPair.quasicategory_sectionsOver hq.1 _
  let F := fullSubdiagram (G := sectionsDiagram q v ε) (Q := Q) hmap
  have hF : ∀ j, Quasicategory (F.obj j) := fun j =>
    InfinityCat.quasicategory_fullSubcomplex (X := (sectionsDiagram q v ε).obj j) (Q j)
  let μ : F ⟶ sectionsDiagram q v ε := fullSubdiagramInclusion hmap
  obtain ⟨A, e, he⟩ := exists_isUniversalArrow_of_levels hq hF hG μ M hfree
    fun f z a a' h₁ h₂ => hstable f z a _ a' h₁ h₂
  have hco : ∀ H : J ⥤ SSet.{u}, (∀ i, Quasicategory (H.obj i)) →
      IsCoCartesianFibration (Export.relativeNerve.proj H) := fun H hH => by
    simpa only [Category.comp_id] using isCoCartesianFibration_proj_comp hH (𝟙 (nerve J))
  have := HomInitial.quasicategory_point.{u}
  have hμ := mapsCoCartesianEdges_nerveMapNat hF hG μ
  have hs := isEquivalenceBetween_sectionsMap (g := fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _)
    (nerveMapNat_proj μ) (hco _ hG) (hco _ hF) hμ
    (isPushforwardClosed_levelVertices hF (Q := fun _ => Set.univ) (fun _ _ _ _ _ _ => trivial)
      fun _ _ _ => trivial)
    (isPushforwardClosed_levelVertices hG hrep hmap)
    (isEquivalenceBetween_fibreMap_nerveMapNat hF hG μ fun j =>
      ⟨(InfinityCat.fullSubcomplex (F.obj j) Set.univ).ι, rfl,
        isEquivalence_fullSubcomplex_ι fun _ => trivial⟩)
  have hsec : ∀ (H : J ⥤ SSet.{u}), (∀ j, Quasicategory (H.obj j)) →
      Quasicategory (coCartesianSections (Export.relativeNerve.proj H)
        (fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _) : SSet.{u}) := fun H hH =>
    have := innerFibration_proj H hH
    quasicategory_coCartesianSections_of_innerFibration _ _
  have := hsec _ hF
  have := hsec _ hG
  have hp : ∀ (H : J ⥤ SSet.{u}), (∀ j, Quasicategory (H.obj j)) →
      Quasicategory (sectionsOver (Export.relativeNerve.proj H) (𝟙 (nerve J)) : SSet.{u}) :=
    fun H hH => MarkedPair.quasicategory_sectionsOver (innerFibration_proj H hH) _
  have := hp _ hF
  have := hp _ hG
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hι : ∀ H : J ⥤ SSet.{u}, IsIso (fibre (coCartesianSectionsProj
      (Export.relativeNerve.proj H) (fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _)) t).ι :=
    fun H => isIso_fibre_ι_point _ t
  have := hι F
  have := hι (sectionsDiagram q v ε)
  have hU : IsEquivalenceBetween (InfinityCat.fibreMap
      (sectionsMap (g := fst (nerve J) (Δ[0] : SSet.{u}) ≫ 𝟙 _) (nerveMapNat_proj μ) hμ)
        (sectionsMap_base _ _) t)
      {s | s.1 ∈ sectionsWithValues _ _ (levelVertices (F := F) fun _ => Set.univ)}
      (sectionsWithLevels q v ε Q) :=
    isEquivalenceBetween_of_square (Subcomplex.lift_ι _ _).symm
      (isEquivalenceBetween_preimage_of_isIso _ fun _ => Iff.rfl)
      (isEquivalenceBetween_preimage_of_isIso _ fun _ => Iff.rfl) hs fun s hs' =>
        app_mem_of_isEquivalenceBetween hs hs'
  have hall : ∀ s : (sectionsOver (Export.relativeNerve.proj F) (𝟙 (nerve J)) : SSet.{u}) _⦋0⦌,
      s.1 ∈ sectionsWithValues _ _ (levelVertices (F := F) fun _ => Set.univ) :=
    fun _ _ => trivial
  exact ⟨_, e, app_mem_of_isEquivalenceBetween hU (hall A),
    isReflectionEdge_of_isEquivalenceBetween hU hall he⟩

end Levels

section Stable

variable {J : Type u} [SmallCategory J] {P : Jᵒᵖ ⥤ SSet.{u}} {K X S : SSet.{u}} {q : X ⟶ S}
  {v : K ⟶ S} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K} [Quasicategory S]

/-- **Reflections descend.** -/
theorem exists_distTriang_of_descends [UnivLE.{w, u}] (hq : IsCoCartesianFibration q)
    (hd : Descends q v (desc ε)) {C : SSet.{u}} (hC : IsStableCategory C) {c : C ⟶ sectionsOver q v}
    (hc : IsEquivalence c) (hS : ∀ j, IsStableCategory ((sectionsDiagram q v ε).obj j))
    {r : ∀ j, C ⟶ (sectionsDiagram q v ε).obj j}
    (hr : ∀ j, r j = c ≫ restriction q (ε.app (op j)) (rfl : _ = levelBase ε v j))
    (hrc : ∀ j, SSet.PreservesSmallColimits.{w} (r j))
    (hD : ∀ {i j : J} (f : i ⟶ j), SSet.PreservesSmallColimits.{w} ((sectionsDiagram q v ε).map f))
    (B : ∀ j, ObjectProperty (StableHomotopy (hS j))) [∀ j, (B j).IsTriangulated]
    [∀ j, (B j).IsClosedUnderIsomorphisms]
    (hB : ∀ {i j : J} (f : i ⟶ j) (N), B i N →
      B j ((StableHomotopy.map (hS i) (hS j) ((sectionsDiagram q v ε).map f)).obj N))
    (M : StableHomotopy hC)
    (h : ∀ j, ∃ (A Z : StableHomotopy (hS j)) (u : A ⟶ (StableHomotopy.map hC (hS j) (r j)).obj M)
      (w : (StableHomotopy.map hC (hS j) (r j)).obj M ⟶ Z) (δ : Z ⟶ A⟦(1 : ℤ)⟧),
        Triangle.mk u w δ ∈ distTriang _ ∧ B j Z ∧ ∀ {l : J} (f : j ⟶ l), (B l).leftOrthogonal
          ((StableHomotopy.map (hS j) (hS l) ((sectionsDiagram q v ε).map f)).obj A)) :
    let Q : ObjectProperty (StableHomotopy hC) := fun N =>
      ∀ j, B j ((StableHomotopy.map hC (hS j) (r j)).obj N)
    ∃ (A Z : StableHomotopy hC) (u : A ⟶ M) (w : M ⟶ Z) (δ : Z ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk u w δ ∈ distTriang _ ∧ Q.leftOrthogonal A ∧ Q Z := by
  intro Q
  obtain rfl : r = fun j => c ≫ restriction q (ε.app (op j)) (rfl : _ = levelBase ε v j) :=
    funext hr
  obtain ⟨M₀, rfl⟩ := HomotopyCategory.mk_surjective M
  have hG := fun j => (hS j).quasicategory
  have := hC.quasicategory
  have := MarkedPair.quasicategory_sectionsOver hq.1 v
  have := MarkedPair.quasicategory_sectionsOver (innerFibration_proj (sectionsDiagram q v ε) hG)
    (𝟙 (nerve J))
  let L (j : J) : Set ((sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌) :=
    {x | B j (hoObj x)}
  have hrep (j : J) {x y : (sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌} (e : Edge x y)
      (he : IsInvertibleEdge e) (hx : x ∈ L j) : y ∈ L j := by
    have := hG j
    let i : (hoObj x : StableHomotopy (hS j)) ≅ hoObj y :=
      @asIso _ _ _ _ (HomotopyCategory.homMk e.toTruncated)
        ((isInvertibleEdge_iff_isIso_class e).1 he)
    exact (B j).prop_of_iso i hx
  have hmap {i j : J} (f : i ⟶ j) (x) (hx : x ∈ L i) :
      (restriction q (P.map f.op) (map_op_levelBase f)).app _ x ∈ L j := hB f _ hx
  -- reflections on the levels, kept by the maps between them
  have hlevel (j : J) : ∃ (z : (sectionsOver q (levelBase ε v j) : SSet.{u}) _⦋0⦌)
      (a : Edge ((restriction q (ε.app (op j)) (rfl : _ = levelBase ε v j)).app _ (c.app _ M₀)) z),
      z ∈ L j ∧ ∀ {l : J} (f : j ⟶ l),
        have := hG l
        IsReflectionEdge (C := (sectionsDiagram q v ε).obj l) (L l)
          (a.map ((sectionsDiagram q v ε).map f)) := by
    obtain ⟨A, Z, u, w, δ, hT, hZ, hA⟩ := h j
    obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective Z
    obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq w
    refine ⟨z, a, hZ, fun {l} f z' hz' => ?_⟩
    obtain ⟨δ', hT'⟩ := StableHomotopy.isExactFunctor_map (hC := hS j) (hD := hS l) (hD f) _ hT
    have hb := bijective_comp_of_distTriang (B l) hT' (hA f) (Z' := hoObj z') hz'
    have e : (StableHomotopy.map (hS j) (hS l) ((sectionsDiagram q v ε).map f)).map
        (HomotopyCategory.homMk a.toTruncated) = HomotopyCategory.homMk
          (a.map ((sectionsDiagram q v ε).map f)).toTruncated :=
      Truncated.mapHomotopyCategory_homMk _ _
    exact e ▸ hb
  choose z a hz ha using hlevel
  have ha₀ (j : J) : have := hG j
      IsReflectionEdge (C := (sectionsDiagram q v ε).obj j) (L j) (a j) :=
    have := hG j
    isReflectionEdge_of_edge_eq (ha j (𝟙 j)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((sectionsDiagram q v ε).map_id j) _) (a j).edge).symm
  obtain ⟨A, e, hA, he⟩ := exists_isReflectionEdge_of_levels hq hrep hmap (c.app _ M₀)
    (fun j => have := hG j
      ⟨⟨z j, (vertex_mem_fullSubcomplex_iff _).2 (hz j)⟩, a j,
        isUniversalArrow_of_isReflectionEdge (B j) (fun _ => Iff.rfl) (ha₀ j)⟩)
    (fun {i j} f y b y' b' hb hu => by
      have := hG i
      have := hG j
      refine isUniversalArrow_of_isReflectionEdge (B j) (fun _ => Iff.rfl) ?_
      obtain ⟨g, hg, ⟨s⟩⟩ := (ha₀ i).exists_comparison hu.isReflectionEdge (hz i)
        ((vertex_mem_fullSubcomplex_iff _).1 y.2)
      exact isReflectionEdge_of_edge_eq (isReflectionEdge_of_compStruct (ha i f)
        ((isInvertibleEdge_iff_edge _).1 (((isInvertibleEdge_iff_edge g).2 hg).map
          ((sectionsDiagram q v ε).map f))) (s.map ((sectionsDiagram q v ε).map f))) hb)
  -- the reflection of the section is one of the object
  let Φ : StableHomotopy hC ⥤ hoFunctor.obj (sectionsOver
      (Export.relativeNerve.proj (sectionsDiagram q v ε)) (𝟙 (nerve J)) : SSet.{u}) :=
    (hoFunctor.map (c ≫ baseSectionsMap v ε hq)).toFunctor
  have : Φ.IsEquivalence := isEquivalence_hoFunctor_map
    (hc.comp (isEquivalence_baseSectionsMap hq hd))
  let T : ObjectProperty (hoFunctor.obj (sectionsOver
      (Export.relativeNerve.proj (sectionsDiagram q v ε)) (𝟙 (nerve J)) : SSet.{u})) := fun x =>
    x.as.as ∈ sectionsWithLevels q v ε L
  obtain ⟨N, w, ⟨i⟩, hw⟩ := exists_bijective_comp_of_isEquivalence Φ (M := hoObj M₀) (W := hoObj A)
    (HomotopyCategory.homMk e.toTruncated) T fun Z hZ => he Z.as.as hZ
  have hQ (N : StableHomotopy hC) : T (Φ.obj N) ↔ Q N :=
    baseSectionsMap_mem_sectionsWithValues hq (Q := L) (c.app _ N.as.as)
  have : Q.IsStableUnderShift ℤ := ⟨fun n => ⟨fun N hN j => by
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hS j) (hrc j)
    exact (B j).prop_of_iso (((StableHomotopy.map hC (hS j) _).commShiftIso n).app N).symm
      ((B j).le_shift n _ (hN j))⟩⟩
  obtain ⟨A', u, δ, hT, hA'⟩ := exists_distTriang_of_bijective_comp Q fun Z hZ =>
    hw Z ((hQ Z).2 hZ)
  refine ⟨A', N, u, w, δ, hT, hA', (hQ N).1 ?_⟩
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (E := sectionsOver
    (Export.relativeNerve.proj (sectionsDiagram q v ε)) (𝟙 (nerve J))) i.hom
  have hgi : IsInvertibleEdge g := (isInvertibleEdge_iff_isIso_class g).2 (hg ▸ i.isIso_hom)
  have := innerFibration_proj _ hG
  have : Quasicategory (Export.relativeNerve (sectionsDiagram q v ε)) :=
    quasicategory_of_innerFibration (Export.relativeNerve.proj _)
  exact fun k => mem_of_isInvertibleEdge (isPushforwardClosed_levelVertices hG hrep hmap)
    (g.map ((fibre _ _).ι ≫ coCartesianSectionsEval (Export.relativeNerve.proj _) _ k))
    (hgi.map _) (hA k)

end Stable

end SatakeTheory.MainEquivalence

end
