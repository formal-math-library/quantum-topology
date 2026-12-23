import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoiceFibres
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoiceGluing
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.PieceValuesInverts
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.VerticalData
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.VerticalExtension

/-!
# Extending choices at the identity of the finite pointed set

Compatible choices over the proper faces of a family of bordisms and the values on its boxes give
a section over boxes and the bottom at the identity of the finite pointed set which sends the
arrows from boxes to the bottom to equivalences.

## Main results

* `Canon.Bordism.BoundaryChoice.exists_unitSection`
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace SSet

/-- Being an equivalence only depends on the edge, across equal simplicial sets. -/
theorem isEquivalenceEdge_of_heq {X Y : SSet.{u}} (h : X = Y) {x : X _⦋1⦌} {y : Y _⦋1⦌}
    (hxy : HEq x y) (hx : IsEquivalenceEdge_o (Edge.mk' x)) : IsEquivalenceEdge_o (Edge.mk' y) := by
  subst h
  cases hxy
  exact hx

end SSet

namespace Canon.Bordism

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} {V : PieceValues n S} {m : SegalGamma}
  {k : MultiSimplex n} {a a' : SimplexCategory}
  {b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a}

/-- A chain of boxes is among boxes and faces. -/
theorem mem_boxesAndFaces_of_left {d : SimplexCategoryᵒᵖ}
    {σ : (nerve (ChoiceShape m k b.family.intervals)).obj d}
    (h : ∀ i, ((σ : ComposableArrows _ d.unop.len).obj i).1 ∈
      Set.range (FunctorCollage.inclLeft (FamilyBoxes.toOver k b.family.intervals)).obj) :
    σ ∈ (boxesAndFaces b).obj d :=
  Or.inl (NerveSection.exists_chain_eq (boxesIncl m k b.family.intervals) σ fun i ↦ by
    obtain ⟨c, hc⟩ := h i
    exact ⟨(c, _), Prod.ext hc rfl⟩)

/-- A chain avoiding a vertex is among boxes and faces. -/
theorem mem_boxesAndFaces_of_avoiding {d : SimplexCategoryᵒᵖ}
    {σ : (nerve (ChoiceShape m k b.family.intervals)).obj d} (j : Fin (a.len + 1))
    (h : ∀ i, j ∉ faceSupport ((σ : ComposableArrows _ d.unop.len).obj i).1) :
    σ ∈ (boxesAndFaces b).obj d :=
  Or.inr ((Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2
    ⟨j, (NerveSection.mem_range_nerveMap_ι (avoiding b j) σ).2 h⟩))

/-- A chain among boxes and faces consists of boxes or avoids a vertex. -/
theorem forall_left_or_exists_avoiding {d : SimplexCategoryᵒᵖ}
    {σ : (nerve (ChoiceShape m k b.family.intervals)).obj d} (h : σ ∈ (boxesAndFaces b).obj d) :
    (∀ i, ((σ : ComposableArrows _ d.unop.len).obj i).1 ∈
      Set.range (FunctorCollage.inclLeft (FamilyBoxes.toOver k b.family.intervals)).obj) ∨
    ∃ j, ∀ i, j ∉ faceSupport ((σ : ComposableArrows _ d.unop.len).obj i).1 := by
  rcases h with ⟨y, rfl⟩ | h
  · exact Or.inl fun i ↦ ⟨_, rfl⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le h)
    exact Or.inr ⟨j, (NerveSection.mem_range_nerveMap_ι (avoiding b j) σ).1 hj⟩

/-- The arrows of boxes over identities. -/
def overIdentities (I : IntervalGrid (fun i ↦ (k i).len) a.len) :
    MorphismProperty (FamilyBoxes k I) :=
  fun c c' f ↦ ∃ h : (FamilyBoxes.toOver k I).obj c = (FamilyBoxes.toOver k I).obj c',
    (FamilyBoxes.toOver k I).map f = eqToHom h

/-- The arrows of boxes over identities and those from boxes to their places at the bottom. -/
abbrev unitVertical (I : IntervalGrid (fun i ↦ (k i).len) a.len) :
    MorphismProperty (FunctorCollage (FamilyBoxes.toOver k I)) :=
  FunctorCollage.vertical (FamilyBoxes.toOver k I) (overIdentities I)

theorem isIso_index_of_overIdentities {I : IntervalGrid (fun i ↦ (k i).len) a.len}
    {c c' : FamilyBoxes k I} {f : c ⟶ c'} (hf : overIdentities I f) : IsIso f.index := by
  obtain ⟨h, hf⟩ := hf
  have h₁ : IsIso ((FamilyBoxes.toOver k I).map f) := by
    rw [hf]
    infer_instance
  have h₂ : IsIso f.index.op :=
    Functor.map_isIso (CategoryTheory.Prod.fst _ _ ⋙ (Over.forget k).op)
      ((FamilyBoxes.toOver k I).map f)
  exact isIso_of_op f.index

variable (m k) in
/-- Boxes and the bottom at the identity of `⟨m⟩`. -/
abbrev atUnit (I : IntervalGrid (fun i ↦ (k i).len) a.len) :
    FunctorCollage (FamilyBoxes.toOver k I) ⥤ ChoiceShape m k I :=
  atObjectFunctor _ (Under.mk (𝟙 m))

theorem atUnit_unit {I : IntervalGrid (fun i ↦ (k i).len) a.len} (c : FamilyBoxes k I) :
    (nerveMap (atUnit m k I)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((FunctorCollage.unit (FamilyBoxes.toOver k I)).app c)) =
      unitEdge c (Under.mk (𝟙 m)) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The objects of the collage avoiding a vertex. -/
abbrev avoidingCollage (I : IntervalGrid (fun i ↦ (k i).len) a.len) (j : Fin (a.len + 1)) :
    ObjectProperty (FunctorCollage (FamilyBoxes.toOver k I)) :=
  fun z ↦ j ∉ faceSupport z

/-- Over a part of the vertices the vertical arrows are vertical data. -/
theorem isVerticalData_avoiding (I : IntervalGrid (fun i ↦ (k i).len) a.len)
    (A : Finset (Fin (a.len + 1)))
    (P : ObjectProperty (FunctorCollage (FamilyBoxes.toOver k I)))
    (hP : ∀ z, P z ↔ ∀ j ∈ A, avoidingCollage I j z) :
    NerveSection.IsVerticalData (restrictProperty (FunctorCollage.inclLeft _) P)
      ((unitVertical I).inverseImage P.ι) := by
  have e : FunctorCollage.sides (FamilyBoxes.toOver k I) (fun c ↦ P (.left c))
      (fun z ↦ P (.right z)) = P :=
    funext fun z ↦ by cases z <;> rfl
  suffices h : NerveSection.IsVerticalData (restrictProperty (FunctorCollage.inclLeft _)
      (FunctorCollage.sides (FamilyBoxes.toOver k I) (fun c ↦ P (.left c))
        (fun z ↦ P (.right z))))
      ((unitVertical I).inverseImage (FunctorCollage.sides (FamilyBoxes.toOver k I)
        (fun c ↦ P (.left c)) (fun z ↦ P (.right z))).ι) by
    rwa [e] at h
  have hW : ∀ ⦃c c' : FamilyBoxes k I⦄ (f : c ⟶ c')
      (h : (FamilyBoxes.toOver k I).obj c = (FamilyBoxes.toOver k I).obj c'),
      (FamilyBoxes.toOver k I).map f = eqToHom h → overIdentities I f := fun _ _ _ h e ↦ ⟨h, e⟩
  by_cases hS : ({x | x ∉ A} : Set (Fin (a.len + 1))).Nonempty
  · obtain ⟨a₁, u, _, hu⟩ := SimplexCategory.exists_mono_range hS
    have h : IsFaceGrid u I (I.reindex (fun i ↦ ((𝟙 k : k ⟶ k) i).toOrderHom) u) := rfl
    have hiff : ∀ z, P z ↔ z ∈ Set.range (collageFace h).obj := fun z ↦ by
      rw [mem_range_collageFace_iff h, hP, hu]
      exact ⟨fun hz x hx hA ↦ hz x hA hx, fun hz j hj hjz ↦ hz hjz hj⟩
    have := FamilyBoxes.full_transport_face h
    have := FamilyBoxes.faithful_transport u h
    have := faceBottom_full (k := k) (δ := u)
    refine NerveSection.isVerticalData_collage_square
      (f := FamilyBoxes.transport (𝟙 k) u h) injective_faceBottom
      (FamilyBoxes.transport_toOver (𝟙 k) u h) (fun c ↦ ?_) (fun z hz ↦ ?_) hW
      (FamilyBoxes.isWeakEquivalence_fibreArrows _)
      (FamilyBoxes.isWeakEquivalence_fibreArrows_under _)
    · refine (hiff _).trans ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨.left x, congrArg _ hx⟩⟩
      rcases x with x | x
      exacts [⟨x, FunctorCollage.left.inj hx⟩, (nomatch hx)]
    · obtain ⟨x | x, hx⟩ := (hiff _).1 hz
      exacts [(nomatch hx), ⟨x, FunctorCollage.right.inj hx⟩]
  · exact NerveSection.isVerticalData_collage_part hW
      (fun z hz ↦ absurd ⟨z.2, fun hA ↦ (hP _).1 hz z.2 hA rfl⟩ hS)
      (fun z hz ↦ absurd ⟨z.2, fun hA ↦ (hP _).1 hz z.2 hA rfl⟩ hS)

variable (c : BoundaryChoice V b)

/-- A section over boxes and faces which is the values on boxes and the choices over faces. -/
structure BoundaryChoice.IsBoundarySection
    (s : NerveSection ((boxesAndFaces b).ι ≫ nerveMap (choiceIndex m k b.family.intervals))
      S.diagram) : Prop where
  app_boxes : ∀ {d : SimplexCategoryᵒᵖ}
    (σ : (nerve (FamilyBoxes k b.family.intervals × Under m)).obj d)
    (hσ : (nerveMap (boxesIncl m k b.family.intervals)).app d σ ∈ (boxesAndFaces b).obj d),
    HEq (s.app ⟨_, hσ⟩) ((V.value b).app σ)
  app_face : ∀ {a' : SimplexCategory} (u : a' ⟶ a) [Mono u]
    (hu : ¬ Function.Surjective u.toOrderHom) {d : SimplexCategoryᵒᵖ}
    (σ : (nerve (ChoiceShape m k (faceFamily b u).family.intervals)).obj d)
    (hσ : (nerveMap (faceMap b u)).app d σ ∈ (boxesAndFaces b).obj d),
    HEq (s.app ⟨_, hσ⟩) ((c.preChoice u hu).toSection.app σ)

variable {c}
  {s : NerveSection ((boxesAndFaces b).ι ≫ nerveMap (choiceIndex m k b.family.intervals))
    S.diagram}

/-- A section made of the values on boxes and the choices over faces sends the vertical arrows at
the identity of `⟨m⟩` to equivalences. -/
theorem BoundaryChoice.IsBoundarySection.isEquivalenceEdge_app_unitVertical
    (hs : c.IsBoundarySection s) (hV : V.InvertsOverIdentities)
    {X Y : FunctorCollage (FamilyBoxes.toOver k b.family.intervals)} (f : X ⟶ Y)
    (hf : unitVertical b.family.intervals f)
    (hmem : (nerveMap (atUnit m k b.family.intervals)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
      (boxesAndFaces b).obj _) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) ⟨_, hmem⟩)) := by
  match X, Y, f, hf, hmem with
  | .left c₀, .left c₁, f, hf, hmem =>
    let σ : ComposableArrows (FamilyBoxes k b.family.intervals × Under m) 1 :=
      ComposableArrows.mk₁ (X₀ := (c₀, Under.mk (𝟙 m))) (X₁ := (c₁, Under.mk (𝟙 m))) (f, 𝟙 _)
    have e : (nerveMap (atUnit m k b.family.intervals)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (nerveMap (boxesIncl m k b.family.intervals)).app (op ⦋1⦌) σ :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact SSet.isEquivalenceEdge_of_heq rfl
      ((NerveSection.app_congr_heq s (Subtype.ext e)).trans
        (hs.app_boxes (d := op ⦋1⦌) σ (e ▸ hmem))).symm
      (hV b f (isIso_index_of_overIdentities hf))
  | .right _, _, _, hf, _ => exact absurd hf id
  | .left c₀, .right z, f, hf, hmem =>
    obtain ⟨hz, hf⟩ := hf
    subst hz
    subst hf
    rcases forall_left_or_exists_avoiding hmem with h | ⟨j, hj⟩
    · obtain ⟨x, hx⟩ := h 1
      exact nomatch hx
    have hj₀ : j ∉ faceSupport (FunctorCollage.left c₀ :
        FunctorCollage (FamilyBoxes.toOver k b.family.intervals)) := hj 0
    obtain ⟨x, hx⟩ := faceSupport_nonempty (FunctorCollage.left c₀ :
      FunctorCollage (FamilyBoxes.toOver k b.family.intervals))
    obtain ⟨a₁, u, _, hu⟩ := SimplexCategory.exists_mono_range
      (S := {j}ᶜ) ⟨x, fun e ↦ hj₀ (e ▸ hx)⟩
    have hu' : ¬ Function.Surjective u.toOrderHom := fun hs ↦ hu.le (hs j) rfl
    obtain ⟨x₁, hx₁⟩ := (mem_range_collageFace_iff (δ := u) rfl (.left c₀)).2
      fun y hy ↦ hu.ge fun e ↦ hj₀ (e ▸ hy)
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, (FamilyBoxes.transport (𝟙 k) u rfl).obj c₁ = c₀ := by
      rcases x₁ with c₁ | z
      exacts [⟨c₁, FunctorCollage.left.inj hx₁⟩, (nomatch hx₁)]
    subst hc₁
    let σ : ComposableArrows (ChoiceShape m k (faceFamily b u).family.intervals) 1 :=
      unitEdge c₁ (Under.mk (𝟙 m))
    have e : (nerveMap (atUnit m k b.family.intervals)).app (op ⦋1⦌) (ComposableArrows.mk₁
          ((FunctorCollage.unit (FamilyBoxes.toOver k b.family.intervals)).app
            ((FamilyBoxes.transport (𝟙 k) u rfl).obj c₁))) =
        (nerveMap (faceMap b u)).app (op ⦋1⦌) σ := by
      refine (atUnit_unit _).trans (Eq.trans ?_
        (unitEdge_shapeMap (𝟙 m) (𝟙 k) u rfl c₁ (Under.mk (𝟙 m))).symm)
      rw [Under.mapId_eq]
      rfl
    exact SSet.isEquivalenceEdge_of_heq
      (congrArg S.diagram.obj (Functor.congr_obj
        (shapeMap_choiceIndex (m := m) (𝟙 m) (𝟙 k) u rfl) (σ.obj (Fin.last 1))).symm)
      ((NerveSection.app_congr_heq s (Subtype.ext e)).trans
        (hs.app_face (d := op ⦋1⦌) u hu' σ (e ▸ hmem))).symm
      ((c.preChoice u hu').isEquivalenceEdge_unit c₁ (Under.mk (𝟙 m)))

/-- Compatible choices over the proper faces and the values on boxes extend to a section over
boxes and the bottom at the identity of `⟨m⟩` sending the unit arrows to equivalences. -/
theorem BoundaryChoice.exists_unitSection (hV : V.InvertsOverIdentities)
    (hs : c.IsBoundarySection s) :
    ∃ t : NerveSection (nerveMap (atUnit m k b.family.intervals ⋙
        choiceIndex m k b.family.intervals)) S.diagram,
      (∀ {d : SimplexCategoryᵒᵖ}
        (σ : (nerve (FunctorCollage (FamilyBoxes.toOver k b.family.intervals))).obj d)
        (hσ : (nerveMap (atUnit m k b.family.intervals)).app d σ ∈ (boxesAndFaces b).obj d),
        HEq (t.app σ) (s.app ⟨_, hσ⟩)) ∧
      ∀ c₀, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) (ComposableArrows.mk₁
        ((FunctorCollage.unit (FamilyBoxes.toOver k b.family.intervals)).app c₀)))) := by
  let q := FamilyBoxes.toOver k b.family.intervals
  let G := atUnit m k b.family.intervals ⋙ choiceIndex m k b.family.intervals
  let U : (nerve (FunctorCollage q)).Subcomplex :=
    SSet.Subcomplex.range (nerveMap (FunctorCollage.inclLeft q)) ⊔
      ⨆ j, SSet.Subcomplex.range (nerveMap (avoidingCollage b.family.intervals j).ι)
  have hU : ∀ {d : SimplexCategoryᵒᵖ} (σ : (nerve (FunctorCollage q)).obj d),
      σ ∈ U.obj d ↔ (nerveMap (atUnit m k b.family.intervals)).app d σ ∈
        (boxesAndFaces b).obj d := fun {d} σ ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨y, rfl⟩ | h
      · exact mem_boxesAndFaces_of_left fun i ↦ ⟨_, rfl⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le h)
        exact mem_boxesAndFaces_of_avoiding j fun i ↦
          (NerveSection.mem_range_nerveMap_ι (avoidingCollage b.family.intervals j) σ).1 hj i
    · rcases forall_left_or_exists_avoiding h with h | ⟨j, hj⟩
      · exact Or.inl (NerveSection.exists_chain_eq (FunctorCollage.inclLeft q) σ h)
      · exact Or.inr ((Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2 ⟨j,
          (NerveSection.mem_range_nerveMap_ι (avoidingCollage b.family.intervals j) σ).2 hj⟩))
  let ι₁ : (U : SSet) ⟶ (boxesAndFaces b : SSet) := SSet.Subcomplex.lift
    (U.ι ≫ nerveMap (atUnit m k b.family.intervals)) fun _ _ ⟨x, hx⟩ ↦ hx ▸ (hU x.1).1 x.2
  let s₁ : NerveSection (U.ι ≫ nerveMap G) S.diagram := s.pullback ι₁
  have hs₁ : NerveSection.InvertsArrows (unitVertical b.family.intervals) U.ι s₁ := by
    intro e he
    have h : e.1 = ComposableArrows.mk₁ (show ComposableArrows (FunctorCollage q) 1 from e.1).hom :=
      (ComposableArrows.mk₁_hom _).symm
    refine SSet.isEquivalenceEdge_of_heq
      (congrArg (fun x : ComposableArrows (FunctorCollage q) 1 ↦ S.diagram.obj (G.obj x.right))
        h.symm)
      ?_ (hs.isEquivalenceEdge_app_unitVertical hV _ he
        (h ▸ (hU e.1).1 e.2))
    exact NerveSection.app_congr_heq s
      (Subtype.ext (congrArg ((nerveMap (atUnit m k b.family.intervals)).app _) h.symm))
  obtain ⟨t, ht, hts⟩ := NerveSection.exists_extension_of_isVerticalData
    (j := FunctorCollage.inclLeft q) (W := unitVertical b.family.intervals)
    (fun i ↦ S.isQuasicategory i) FunctorCollage.injective_inclLeft_obj
    (NerveSection.isVerticalData_collage (fun _ _ _ h e ↦ ⟨h, e⟩)
      (FamilyBoxes.isWeakEquivalence_fibreArrows _)
      (FamilyBoxes.isWeakEquivalence_fibreArrows_under _))
    (avoidingCollage b.family.intervals)
    (fun A _ P hP ↦ isVerticalData_avoiding _ A P hP) s₁ hs₁
  refine ⟨t, fun {d} σ hσ ↦ ?_, fun c₀ ↦ ?_⟩
  · exact heq_of_eq (congrArg (fun r : NerveSection (U.ι ≫ nerveMap G) S.diagram ↦
      r.app ⟨σ, (hU σ).2 hσ⟩) hts)
  · exact ht (ComposableArrows.mk₁ ((FunctorCollage.unit q).app c₀)) ⟨rfl, rfl⟩

end Canon.Bordism
