import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoiceUnitSection
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# Extending choices from the faces of a simplex

Compatible choices over the proper faces of a family of bordisms extend to the family when the
values on boxes invert maps over identities and mergings. So choices form a space with a trivial
fibration to framed bordisms as soon as every choice is a family of composite algebras.

## Main results

* `Canon.Bordism.BoundaryChoice.exists_extension`
* `Canon.Bordism.choices.rlp_forget_app`
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace Canon.Bordism

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} {V : PieceValues n S} {m : SegalGamma}
  {k : MultiSimplex n} {a a' : SimplexCategory}
  {b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a}

instance {I : IntervalGrid (fun i ↦ (k i).len) a.len} : (bottomIncl m k I).Full :=
  ⟨fun f ↦ ⟨(f.1, f.2), rfl⟩⟩

instance {I : IntervalGrid (fun i ↦ (k i).len) a.len} : (bottomIncl m k I).Faithful :=
  ⟨fun e ↦ Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext_iff.1 e).2⟩

theorem injective_bottomIncl_obj {I : IntervalGrid (fun i ↦ (k i).len) a.len} :
    Function.Injective (bottomIncl m k I).obj := fun _ _ e ↦
  Prod.ext (FunctorCollage.right.inj (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2

theorem bottomMap_face (u : a' ⟶ a) :
    bottomMap (𝟙 m) (𝟙 k) u =
      ((Over.map (𝟙 k)).op.prod u.toOrderHom.monotone.functor).prod (𝟭 (Under m)) := by
  rw [bottomMap, Under.mapId_eq]

/-- The family sends the arrows of the bottom over identities to equivalences. -/
theorem isEquivalenceEdge_bottomSection_merge
    (x : NerveSection (moritaProjection ((MultiSimplex.snocZero n).obj k) a)
      ((S.gridDiagram n).obj m))
    (e : Bottom k a) {h h' : Under m} (g : h ⟶ h') :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((bottomSection x).app (m := op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := (e, h)) (X₁ := (e, h')) (𝟙 e, g)))) := by
  let σ₀ : (nerve (Bottom k a)).obj (op ⦋0⦌) := ComposableArrows.mk₀ e
  let σ : ComposableArrows (Bottom k a × Under m) 1 :=
    ComposableArrows.mk₁ (X₀ := (e, h)) (X₁ := (e, h')) (𝟙 e, g)
  have hσ : (nerveMap (CategoryTheory.Prod.fst (Bottom k a) (Under m)) ≫ toMoritaDomain k a).app
      (op ⦋1⦌) σ = (moritaDomain ((MultiSimplex.snocZero n).obj k) a).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ((toMoritaDomain k a).app _ σ₀) := by
    refine Eq.trans ?_ (NatTrans.naturality_apply (toMoritaDomain k a) _ σ₀)
    refine congrArg ((toMoritaDomain k a).app (op ⦋1⦌)) ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine SSet.isEquivalenceEdge_mk'_app ?_ _
  have hd := NerveSection.isEquivalenceEdge_app_degenerate x ((toMoritaDomain k a).app _ σ₀)
  exact SSet.isEquivalenceEdge_of_heq
    (congrArg (fun z ↦ ((S.gridDiagram n).obj m).obj
      (NerveSection.chain (moritaProjection _ a) z).right) hσ.symm)
    (NerveSection.app_heq x hσ).symm hd

variable {c : BoundaryChoice V b}
  {s : NerveSection ((boxesAndFaces b).ι ≫ nerveMap (choiceIndex m k b.family.intervals))
    S.diagram}
  {x : NerveSection (moritaProjection ((MultiSimplex.snocZero n).obj k) a)
    ((S.gridDiagram n).obj m)}

/-- A family agreeing with the section at the identity of `⟨m⟩` restricts to the families of the
choices over faces. -/
theorem BoundaryChoice.IsBoundarySection.toFamily_preChoice (hs : c.IsBoundarySection s)
    (hx : ∀ {d : SimplexCategoryᵒᵖ} (σ : (nerve (Bottom k a)).obj d)
      (hσ : (nerveMap (bottomIncl m k b.family.intervals)).app d
        ((nerveMap (bottomUnit m k a)).app d σ) ∈ (boxesAndFaces b).obj d),
      HEq ((bottomSection x).app ((nerveMap (bottomUnit m k a)).app d σ)) (s.app ⟨_, hσ⟩))
    (u : a' ⟶ a) [Mono u] (hu : ¬ Function.Surjective u.toOrderHom) :
    (c.preChoice u hu).toFamily = x.transport ((S.gridDiagram n).map (𝟙 m))
      ((MultiSimplex.snocZero n).map (𝟙 k)) u := by
  refine bottomSection_injective fun {d} σ ↦ eq_of_heq ?_
  let σ' := (nerveMap (bottomUnit m k a')).app d σ
  let F := (Over.map (𝟙 k)).op.prod u.toOrderHom.monotone.functor
  have e' : (nerveMap (bottomMap (𝟙 m) (𝟙 k) u)).app d σ' =
      (nerveMap (bottomUnit m k a)).app d ((nerveMap F).app d σ) := by
    rw [bottomMap_face]
    rfl
  have e : (nerveMap (faceMap b u)).app d
      ((nerveMap (bottomIncl m k (faceFamily b u).family.intervals)).app d σ') =
      (nerveMap (bottomIncl m k b.family.intervals)).app d
        ((nerveMap (bottomUnit m k a)).app d ((nerveMap F).app d σ)) :=
    congrArg ((nerveMap (bottomIncl m k b.family.intervals)).app d) e'
  obtain ⟨j, hj⟩ := not_forall.1 hu
  have hmem : (nerveMap (faceMap b u)).app d
      ((nerveMap (bottomIncl m k (faceFamily b u).family.intervals)).app d σ') ∈
      (boxesAndFaces b).obj d :=
    mem_boxesAndFaces_of_avoiding j fun i h ↦ by
      obtain ⟨y, hy⟩ := (mem_range_shapeMap_face_iff (δ := u) rfl _).1 ⟨_, rfl⟩ h
      exact hj ⟨y, hy⟩
  refine ((c.preChoice u hu).app_bottom σ').symm.trans ?_
  refine (hs.app_face u hu _ hmem).symm.trans ?_
  refine HEq.trans ?_ (bottomSection_transport x (𝟙 m) (𝟙 k) u σ').symm
  refine (NerveSection.app_congr_heq s (y := ⟨_, e ▸ hmem⟩) (Subtype.ext e)).trans ?_
  exact (hx _ (e ▸ hmem)).symm.trans (NerveSection.app_congr_heq _ e'.symm)

/-- The pieces of a section over the whole shape: boxes and faces, the bottom, and the identity
of `⟨m⟩`. -/
theorem BoundaryChoice.IsBoundarySection.exists_cover (hs : c.IsBoundarySection s)
    (t : NerveSection (nerveMap (atUnit m k b.family.intervals ⋙
      choiceIndex m k b.family.intervals)) S.diagram)
    (hts : ∀ {d : SimplexCategoryᵒᵖ}
      (σ : (nerve (FunctorCollage (FamilyBoxes.toOver k b.family.intervals))).obj d)
      (hσ : (nerveMap (atUnit m k b.family.intervals)).app d σ ∈ (boxesAndFaces b).obj d),
      HEq (t.app σ) (s.app ⟨_, hσ⟩))
    (hxt : ∀ {d : SimplexCategoryᵒᵖ} (σ : (nerve (Bottom k a)).obj d),
      HEq ((bottomSection x).app ((nerveMap (bottomUnit m k a)).app d σ))
        (t.app ((nerveMap (FunctorCollage.inclRight
          (FamilyBoxes.toOver k b.family.intervals))).app d σ))) :
    ∃ r : NerveSection ((boxesAndFaces b ⊔
        SSet.Subcomplex.range (nerveMap (bottomIncl m k b.family.intervals)) ⊔
        SSet.Subcomplex.range (nerveMap (atUnit m k b.family.intervals))).ι ≫
          nerveMap (choiceIndex m k b.family.intervals)) S.diagram,
      (∀ {d : SimplexCategoryᵒᵖ} (σ : (nerve (ChoiceShape m k b.family.intervals)).obj d)
        (hσ : σ ∈ (boxesAndFaces b).obj d),
        HEq (r.app ⟨σ, Or.inl (Or.inl hσ)⟩) (s.app ⟨σ, hσ⟩)) ∧
      (∀ {d : SimplexCategoryᵒᵖ} (y : (nerve (Bottom k a × Under m)).obj d),
        HEq (r.app ⟨_, Or.inl (Or.inr ⟨y, rfl⟩)⟩) ((bottomSection x).app y)) ∧
      ∀ {d : SimplexCategoryᵒᵖ}
        (y : (nerve (FunctorCollage (FamilyBoxes.toOver k b.family.intervals))).obj d),
        HEq (r.app ⟨_, Or.inr ⟨y, rfl⟩⟩) (t.app y) := by
  let I := b.family.intervals
  let G := choiceIndex m k I
  let Y : Option Bool → SSet.{0} := fun o ↦ match o with
    | none => (boxesAndFaces b : SSet)
    | some true => nerve (Bottom k a × Under m)
    | some false => nerve (FunctorCollage (FamilyBoxes.toOver k I))
  let φ : ∀ o, Y o ⟶ nerve (ChoiceShape m k I) := fun o ↦ match o with
    | none => (boxesAndFaces b).ι
    | some true => nerveMap (bottomIncl m k I)
    | some false => nerveMap (atUnit m k I)
  let v : ∀ o, NerveSection (φ o ≫ nerveMap G) S.diagram := fun o ↦ match o with
    | none => s
    | some true => bottomSection x
    | some false => t
  have hxs : ∀ {d : SimplexCategoryᵒᵖ} (σ : (nerve (Bottom k a)).obj d)
      (hσ : (nerveMap (bottomIncl m k I)).app d
        ((nerveMap (bottomUnit m k a)).app d σ) ∈ (boxesAndFaces b).obj d),
      HEq ((bottomSection x).app ((nerveMap (bottomUnit m k a)).app d σ)) (s.app ⟨_, hσ⟩) :=
    fun σ hσ ↦ (hxt σ).trans
      (hts ((nerveMap (FunctorCollage.inclRight (FamilyBoxes.toOver k I))).app _ σ) hσ)
  have h₁ : ∀ {d} (z : (Y none).obj d) (y : (Y (some true)).obj d),
      (φ none).app d z = (φ (some true)).app d y →
        HEq ((v none).app z) ((v (some true)).app y) := by
    rintro d ⟨σ, hσ⟩ y (rfl : σ = (nerveMap (bottomIncl m k I)).app d y)
    let w : ComposableArrows (ChoiceShape m k I) d.unop.len :=
      (nerveMap (bottomIncl m k I)).app d y
    obtain h | ⟨j, hj⟩ := forall_left_or_exists_avoiding hσ
    · obtain ⟨q, hq⟩ := h 0
      exact nomatch hq
    obtain ⟨i₀, hi₀⟩ := faceSupport_nonempty (w.obj 0).1
    obtain ⟨a₁, u, _, hu⟩ := SimplexCategory.exists_mono_range
      (S := {j}ᶜ) ⟨i₀, fun e ↦ hj 0 (e ▸ hi₀)⟩
    have hu' : ¬ Function.Surjective u.toOrderHom := fun h ↦ hu.le (h j) rfl
    have : (faceMap b u).Full := full_shapeMap_face rfl
    have : (faceMap b u).Faithful := faithful_shapeMap_face rfl
    obtain ⟨z, hz⟩ := NerveSection.exists_chain_eq (faceMap b u) w fun i ↦
      (mem_range_shapeMap_face_iff (δ := u) rfl _).2 fun i' hi' ↦ hu.ge fun e ↦
        hj i (e ▸ hi')
    obtain ⟨y', hy'⟩ := NerveSection.exists_chain_eq
      (bottomIncl m k (faceFamily b u).family.intervals) z fun i ↦ by
        have hi := Functor.congr_obj hz i
        rcases hp : z.obj i with ⟨q | q, h'⟩
        · rw [show (z ⋙ faceMap b u).obj i = (faceMap b u).obj (z.obj i) from rfl, hp] at hi
          exact nomatch (show FunctorCollage.left _ = FunctorCollage.right _ from
            (Prod.ext_iff.1 hi).1)
        · exact ⟨(q, h'), rfl⟩
    subst hy'
    have hz' : (nerveMap (faceMap b u)).app d
        ((nerveMap (bottomIncl m k (faceFamily b u).family.intervals)).app d y') =
        (nerveMap (bottomIncl m k I)).app d y := hz
    refine (NerveSection.app_congr_heq s (y := ⟨_, hz'.symm ▸ hσ⟩) (Subtype.ext hz'.symm)).trans ?_
    refine (hs.app_face u hu' _ (hz'.symm ▸ hσ)).trans ?_
    refine ((c.preChoice u hu').app_bottom y').trans ?_
    rw [hs.toFamily_preChoice (x := x) hxs u hu']
    refine (bottomSection_transport x (𝟙 m) (𝟙 k) u y').trans ?_
    exact NerveSection.app_congr_heq _ (eq_of_comp_eq_of_injective (bottomIncl m k I)
      injective_bottomIncl_obj hz)
  have h₂ : ∀ {d} (z : (Y none).obj d) (y : (Y (some false)).obj d),
      (φ none).app d z = (φ (some false)).app d y →
        HEq ((v none).app z) ((v (some false)).app y) := by
    rintro d ⟨σ, hσ⟩ y (rfl : σ = (nerveMap (atUnit m k I)).app d y)
    exact (hts y hσ).symm
  have h₃ : ∀ {d} (z : (Y (some true)).obj d) (y : (Y (some false)).obj d),
      (φ (some true)).app d z = (φ (some false)).app d y →
        HEq ((v (some true)).app z) ((v (some false)).app y) := by
    intro d z y e
    obtain ⟨σ, rfl⟩ := NerveSection.exists_chain_eq
      (FunctorCollage.inclRight (FamilyBoxes.toOver k I))
      (show ComposableArrows _ d.unop.len from y) fun i ↦
        ⟨_, congrArg Prod.fst (Functor.congr_obj e i)⟩
    have : z = (nerveMap (bottomUnit m k a)).app d σ :=
      eq_of_comp_eq_of_injective (bottomIncl m k I) injective_bottomIncl_obj e
    subst this
    exact hxt σ
  have hagree : ∀ (o o' : Option Bool) {d : SimplexCategoryᵒᵖ} (y : (Y o).obj d)
      (y' : (Y o').obj d), (φ o).app d y = (φ o').app d y' → HEq ((v o).app y) ((v o').app y') :=
    fun o o' ↦ match o, o' with
      | none, none => fun y y' e ↦ NerveSection.app_congr_heq s (Subtype.ext e)
      | none, some true => h₁
      | none, some false => h₂
      | some true, none => fun y y' e ↦ (h₁ y' y e.symm).symm
      | some false, none => fun y y' e ↦ (h₂ y' y e.symm).symm
      | some true, some false => h₃
      | some false, some true => fun y y' e ↦ (h₃ y' y e.symm).symm
      | some true, some true => fun y y' e ↦ NerveSection.app_congr_heq _
          (eq_of_comp_eq_of_injective (bottomIncl m k I) injective_bottomIncl_obj e)
      | some false, some false => fun y y' e ↦ NerveSection.app_congr_heq _
          (eq_of_comp_eq_of_injective (atUnit m k I) injective_atObjectFunctor_obj e)
  obtain ⟨r, hr⟩ := NerveSection.exists_of_cover (p := nerveMap G) φ
    (Q := boxesAndFaces b ⊔ SSet.Subcomplex.range (nerveMap (bottomIncl m k I)) ⊔
      SSet.Subcomplex.range (nerveMap (atUnit m k I)))
    (fun o {d} y ↦ match o, y with
      | none, y => Or.inl (Or.inl y.2)
      | some true, y => Or.inl (Or.inr ⟨y, rfl⟩)
      | some false, y => Or.inr ⟨y, rfl⟩)
    (fun {d} σ hσ ↦ by
      rcases hσ with (h | ⟨y, hy⟩) | ⟨y, hy⟩
      exacts [⟨none, ⟨σ, h⟩, rfl⟩, ⟨some true, y, hy⟩, ⟨some false, y, hy⟩])
    v hagree
  exact ⟨r, fun σ hσ ↦ heq_of_eq (hr none ⟨σ, hσ⟩), fun y ↦ heq_of_eq (hr (some true) y),
    fun y ↦ heq_of_eq (hr (some false) y)⟩

/-- The subcategories on which a choice is given: boxes, the bottom, and those avoiding a vertex. -/
def givenPart (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a)
    (o : Option (Option (Fin (a.len + 1)))) : ObjectProperty (ChoiceShape m k b.family.intervals) :=
  match o with
  | none => fun z ↦ z.1 ∈ Set.range
      (FunctorCollage.inclLeft (FamilyBoxes.toOver k b.family.intervals)).obj
  | some none => fun z ↦ z.1 ∈ Set.range
      (FunctorCollage.inclRight (FamilyBoxes.toOver k b.family.intervals)).obj
  | some (some j) => avoiding b j

theorem givenPart_of_fst_eq {o : Option (Option (Fin (a.len + 1)))}
    {y z : ChoiceShape m k b.family.intervals} (e : y.1 = z.1) (h : givenPart b o z) :
    givenPart b o y := by
  rcases o with _ | _ | j
  · exact (congrArg (· ∈ Set.range (FunctorCollage.inclLeft _).obj) e).mpr h
  · exact (congrArg (· ∈ Set.range (FunctorCollage.inclRight _).obj) e).mpr h
  · exact fun h' ↦ h ((congrArg (fun w ↦ j ∈ faceSupport w) e).mp h')

/-- The simplices on which a choice is given are those at the identity of `⟨m⟩` and those in one
of the given parts. -/
theorem mem_given_iff {d : SimplexCategoryᵒᵖ}
    (σ : (nerve (ChoiceShape m k b.family.intervals)).obj d) :
    σ ∈ (SSet.Subcomplex.range (nerveMap (atUnit m k b.family.intervals)) ⊔
        ⨆ o, SSet.Subcomplex.range (nerveMap (givenPart b o).ι)).obj d ↔
      σ ∈ (boxesAndFaces b ⊔
        SSet.Subcomplex.range (nerveMap (bottomIncl m k b.family.intervals)) ⊔
        SSet.Subcomplex.range (nerveMap (atUnit m k b.family.intervals))).obj d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h
    · exact Or.inr h
    obtain ⟨o, ho⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le h)
    have ho := (NerveSection.mem_range_nerveMap_ι (givenPart b o) σ).1 ho
    rcases o with _ | _ | j
    · exact Or.inl (Or.inl (mem_boxesAndFaces_of_left ho))
    · refine Or.inl (Or.inr (NerveSection.exists_chain_eq (bottomIncl m k b.family.intervals)
        σ fun i ↦ ?_))
      obtain ⟨e, he⟩ := ho i
      exact ⟨(e, _), Prod.ext he rfl⟩
    · exact Or.inl (Or.inl (mem_boxesAndFaces_of_avoiding j ho))
  · have mk : ∀ o, (∀ i, givenPart b o ((σ : ComposableArrows _ d.unop.len).obj i)) →
        σ ∈ (SSet.Subcomplex.range (nerveMap (atUnit m k b.family.intervals)) ⊔
          ⨆ o, SSet.Subcomplex.range (nerveMap (givenPart b o).ι)).obj d := fun o ho ↦
      Or.inr ((Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2
        ⟨o, (NerveSection.mem_range_nerveMap_ι (givenPart b o) σ).2 ho⟩))
    rcases h with (h | ⟨y, rfl⟩) | h
    · rcases forall_left_or_exists_avoiding h with h | ⟨j, hj⟩
      exacts [mk none h, mk (some (some j)) hj]
    · exact mk (some none) fun i ↦ ⟨_, rfl⟩
    · exact Or.inl h

/-- The arrows from the identity of `⟨m⟩` over identities of boxes and bottom. -/
abbrev mergeArrows (m : SegalGamma) (I : IntervalGrid (fun i ↦ (k i).len) a.len) :
    MorphismProperty (ChoiceShape m k I) :=
  initialVertical (Under.mk (𝟙 m)) ⊥

theorem mergeArrows_eq {I : IntervalGrid (fun i ↦ (k i).len) a.len}
    {e : ComposableArrows (ChoiceShape m k I) 1} (he : mergeArrows m I e.hom) :
    ∃ (z : FunctorCollage (FamilyBoxes.toOver k I)) (h : Under m),
      e = ComposableArrows.mk₁ (X₀ := (z, Under.mk (𝟙 m))) (X₁ := (z, h))
        (𝟙 z, Under.mkIdInitial.to h) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨z, h₀⟩ := X
  obtain ⟨z', h⟩ := Y
  obtain ⟨h₀', ⟨_, hf⟩ | ⟨hz, hf⟩⟩ := he
  · exact hf.elim
  obtain rfl : h₀ = Under.mk (𝟙 m) := h₀'
  obtain rfl : z = z' := hz
  exact ⟨z, h, congrArg ComposableArrows.mk₁ (Prod.ext hf (Under.mkIdInitial.hom_ext _ _))⟩

/-- A section made of the boundary section and a family sends the merging arrows to
equivalences. -/
theorem BoundaryChoice.IsBoundarySection.isEquivalenceEdge_app_merge (hs : c.IsBoundarySection s)
    (hV : V.InvertsMerging)
    {r : NerveSection ((boxesAndFaces b ⊔
        SSet.Subcomplex.range (nerveMap (bottomIncl m k b.family.intervals)) ⊔
        SSet.Subcomplex.range (nerveMap (atUnit m k b.family.intervals))).ι ≫
          nerveMap (choiceIndex m k b.family.intervals)) S.diagram}
    (hrs : ∀ {d : SimplexCategoryᵒᵖ} (σ : (nerve (ChoiceShape m k b.family.intervals)).obj d)
      (hσ : σ ∈ (boxesAndFaces b).obj d),
      HEq (r.app ⟨σ, Or.inl (Or.inl hσ)⟩) (s.app ⟨σ, hσ⟩))
    (hrx : ∀ {d : SimplexCategoryᵒᵖ} (y : (nerve (Bottom k a × Under m)).obj d),
      HEq (r.app ⟨_, Or.inl (Or.inr ⟨y, rfl⟩)⟩) ((bottomSection x).app y)) :
    ∀ (z : FunctorCollage (FamilyBoxes.toOver k b.family.intervals)) (h : Under m) (hmem : _),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (r.app (m := op ⦋1⦌) ⟨ComposableArrows.mk₁
        (X₀ := ((z, Under.mk (𝟙 m)) : ChoiceShape m k b.family.intervals)) (X₁ := (z, h))
        (𝟙 z, Under.mkIdInitial.to h), hmem⟩)) := by
  let I := b.family.intervals
  rintro (c₀ | e) h hmem
  · let σ : (nerve (FamilyBoxes k I × Under m)).obj (op ⦋1⦌) :=
      ComposableArrows.mk₁ (X₀ := (c₀, Under.mk (𝟙 m))) (X₁ := (c₀, h))
        (𝟙 c₀, Under.mkIdInitial.to h)
    have e : ComposableArrows.mk₁ (X₀ := ((FunctorCollage.left c₀, Under.mk (𝟙 m)) :
          ChoiceShape m k I)) (X₁ := (FunctorCollage.left c₀, h))
          (𝟙 _, Under.mkIdInitial.to h) = (nerveMap (boxesIncl m k I)).app (op ⦋1⦌) σ :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    have hσ : (nerveMap (boxesIncl m k I)).app (op ⦋1⦌) σ ∈ (boxesAndFaces b).obj _ :=
      Or.inl ⟨σ, rfl⟩
    exact SSet.isEquivalenceEdge_of_heq rfl ((NerveSection.app_congr_heq r
      (y := ⟨_, Or.inl (Or.inl hσ)⟩) (Subtype.ext e)).trans
      ((hrs _ hσ).trans (hs.app_boxes (d := op ⦋1⦌) σ hσ))).symm (hV b c₀ h)
  · let σ : (nerve (Bottom k a × Under m)).obj (op ⦋1⦌) :=
      ComposableArrows.mk₁ (X₀ := (e, Under.mk (𝟙 m))) (X₁ := (e, h))
        (𝟙 e, Under.mkIdInitial.to h)
    have e' : ComposableArrows.mk₁ (X₀ := ((FunctorCollage.right e, Under.mk (𝟙 m)) :
          ChoiceShape m k I)) (X₁ := (FunctorCollage.right e, h))
          (𝟙 _, Under.mkIdInitial.to h) = (nerveMap (bottomIncl m k I)).app (op ⦋1⦌) σ :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact SSet.isEquivalenceEdge_of_heq rfl ((NerveSection.app_congr_heq r
      (y := ⟨_, Or.inl (Or.inr ⟨σ, rfl⟩)⟩) (Subtype.ext e')).trans
      (hrx (d := op ⦋1⦌) σ)).symm (isEquivalenceEdge_bottomSection_merge x e _)

/-- A section which sends the merging arrows and the unit arrows at the identity of `⟨m⟩` to
equivalences sends all unit arrows to equivalences. -/
theorem isEquivalenceEdge_unitEdge_of_merge {I : IntervalGrid (fun i ↦ (k i).len) a.len}
    (E : NerveSection (nerveMap (choiceIndex m k I)) S.diagram)
    (hE : ∀ (z : FunctorCollage (FamilyBoxes.toOver k I)) (h : Under m),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (E.app (m := op ⦋1⦌) (ComposableArrows.mk₁
        (X₀ := ((z, Under.mk (𝟙 m)) : ChoiceShape m k I)) (X₁ := (z, h))
        (𝟙 z, Under.mkIdInitial.to h)))))
    (h₀ : ∀ c₀ : FamilyBoxes k I, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (E.app (m := op ⦋1⦌) (unitEdge c₀ (Under.mk (𝟙 m))))))
    (c₀ : FamilyBoxes k I) (h : Under m) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (E.app (m := op ⦋1⦌) (unitEdge c₀ h))) := by
  let q := FamilyBoxes.toOver k I
  let G := choiceIndex m k I
  let t₀ : Under m := Under.mk (𝟙 m)
  let A : ChoiceShape m k I := (.left c₀, t₀)
  let B : ChoiceShape m k I := (.left c₀, h)
  let B' : ChoiceShape m k I := (.right (q.obj c₀), t₀)
  let C : ChoiceShape m k I := (.right (q.obj c₀), h)
  let g : t₀ ⟶ h := Under.mkIdInitial.to h
  let AB : A ⟶ B := (𝟙 _, g)
  let BC : B ⟶ C := ((FunctorCollage.unit q).app c₀, 𝟙 h)
  let AB' : A ⟶ B' := ((FunctorCollage.unit q).app c₀, 𝟙 t₀)
  let B'C : B' ⟶ C := (𝟙 _, g)
  have hcomp : AB' ≫ B'C = AB ≫ BC :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  let T : (nerve (ChoiceShape m k I)) _⦋2⦌ := ComposableArrows.mk₂ AB BC
  let T' : (nerve (ChoiceShape m k I)) _⦋2⦌ := ComposableArrows.mk₂ AB' B'C
  have := S.isQuasicategory (NerveSection.chain (nerveMap G) T).right
  have := S.isQuasicategory (NerveSection.chain (nerveMap G) T').right
  have e₁ : (nerve (ChoiceShape m k I)).δ 1 T' = (nerve (ChoiceShape m k I)).δ 1 T := by
    rw [nerve.δ₁_mk₂_eq, nerve.δ₁_mk₂_eq, hcomp]
  have edge : ∀ {x y : (nerve (ChoiceShape m k I)) _⦋1⦌}, x = y →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (E.app y)) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (E.app x)) := by
    rintro x _ rfl h
    exact h
  have hm : ∀ z, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (E.app (m := op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := ((z, t₀) : ChoiceShape m k I)) (X₁ := (z, h)) (𝟙 z, g)))) :=
    fun z ↦ hE z h
  have hAC : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (E.app
      ((nerve (ChoiceShape m k I)).δ 1 T'))) :=
    (NerveSection.isEquivalenceEdge_face_iff E T' 1).1
      ((Canon.isEquivalenceEdge_triangle_left _
        (NerveSection.isEquivalenceEdge_face_two E T'
          (edge (nerve.δ₂_mk₂_eq AB' B'C) (h₀ c₀)))).1
        ((NerveSection.isEquivalenceEdge_face_iff E T' 0).2
          (edge (nerve.δ₀_mk₂_eq AB' B'C) (hm _))))
  exact edge (nerve.δ₀_mk₂_eq AB BC).symm
    ((NerveSection.isEquivalenceEdge_face_iff E T 0).1
      ((Canon.isEquivalenceEdge_triangle_left _
        (NerveSection.isEquivalenceEdge_face_two E T (edge (nerve.δ₂_mk₂_eq AB BC) (hm _)))).2
        ((NerveSection.isEquivalenceEdge_face_iff E T 1).2 (edge e₁.symm hAC))))

/-- Compatible choices over the proper faces extend to the family. -/
theorem BoundaryChoice.exists_extension (c : BoundaryChoice V b)
    (hI : V.InvertsOverIdentities) (hM : V.InvertsMerging) :
    ∃ P : PreChoice V b, ∀ {a' : SimplexCategory} (u : a' ⟶ a)
      (hu : ¬ Function.Surjective u.toOrderHom),
      P.reindex (𝟙 m) (𝟙 k) u (faceFamily b u) rfl = c.preChoice u hu := by
  let I := b.family.intervals
  let q := FamilyBoxes.toOver k I
  let G := choiceIndex m k I
  obtain ⟨s, hs₁, hs₂⟩ := c.exists_boxesAndFaces
  have hs : c.IsBoundarySection s := ⟨hs₁, hs₂⟩
  obtain ⟨t, hts, htu⟩ := BoundaryChoice.exists_unitSection hI hs
  obtain ⟨x, hx⟩ := exists_bottomSection (m := m) (k := k) (a := a) (S := S)
    (t.pullback (nerveMap (FunctorCollage.inclRight q)))
  obtain ⟨r, hrs, hrx, hrt⟩ := hs.exists_cover (x := x) t hts fun σ ↦ heq_of_eq (hx σ)
  let U := SSet.Subcomplex.range (nerveMap (atUnit m k I)) ⊔
    ⨆ o, SSet.Subcomplex.range (nerveMap (givenPart b o).ι)
  let r' : NerveSection (U.ι ≫ nerveMap G) S.diagram :=
    r.pullback (SSet.Subcomplex.homOfLE fun _ σ hσ ↦ (mem_given_iff σ).1 hσ)
  have hr' : NerveSection.InvertsArrows (mergeArrows m I) U.ι r' := by
    rintro ⟨e, hmem⟩ he
    obtain ⟨z, h, rfl⟩ := mergeArrows_eq he
    exact hs.isEquivalenceEdge_app_merge hM hrs hrx z h ((mem_given_iff _).1 hmem)
  have := full_atObjectFunctor (K := FunctorCollage q) (Under.mkIdInitial (X := m))
  have hV : NerveSection.IsVerticalData (atUnit m k I) (mergeArrows m I) :=
    NerveSection.isVerticalData_initialVertical Under.mkIdInitial ⊥
  obtain ⟨E, hE, hEr⟩ := NerveSection.exists_extension_of_isVerticalData
    (j := atUnit m k I) (W := mergeArrows m I)
    (fun i ↦ S.isQuasicategory i) injective_atObjectFunctor_obj hV
    (givenPart b) (fun A _ P hP ↦ hV.restrict fun y z f hf hz ↦ (hP y).2 fun o ho ↦ by
      obtain ⟨_, ⟨_, hf⟩ | ⟨e, _⟩⟩ := hf
      exacts [hf.elim, givenPart_of_fst_eq e ((hP z).1 hz o ho)]) r' hr'
  have hEr' : ∀ {d : SimplexCategoryᵒᵖ} (σ : (nerve (ChoiceShape m k I)).obj d)
      (hσ : σ ∈ (boxesAndFaces b ⊔ SSet.Subcomplex.range (nerveMap (bottomIncl m k I)) ⊔
        SSet.Subcomplex.range (nerveMap (atUnit m k I))).obj d),
      HEq (E.app σ) (r.app ⟨σ, hσ⟩) := fun σ hσ ↦
    heq_of_eq (congrArg (fun v : NerveSection (U.ι ≫ nerveMap G) S.diagram ↦
      v.app ⟨σ, (mem_given_iff σ).2 hσ⟩) hEr)
  have hunit₀ : ∀ c₀ : FamilyBoxes k I, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (E.app (m := op ⦋1⦌) (unitEdge c₀ (Under.mk (𝟙 m))))) := by
    intro c₀
    have e := atUnit_unit (m := m) c₀
    refine SSet.isEquivalenceEdge_of_heq
      (congrArg (fun x ↦ S.diagram.obj (NerveSection.chain (nerveMap G) x).right) e)
      ?_ (htu c₀)
    exact ((hEr' _ (Or.inr ⟨_, e⟩)).trans ((NerveSection.app_congr_heq r
      (y := ⟨_, Or.inr ⟨_, rfl⟩⟩) (Subtype.ext e.symm)).trans
      (hrt (d := op ⦋1⦌) (ComposableArrows.mk₁ ((FunctorCollage.unit q).app c₀))))).symm
  have hunit := isEquivalenceEdge_unitEdge_of_merge E
    (fun z h ↦ hE _ ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩) hunit₀
  let P : PreChoice V b :=
    { toFamily := x
      toSection := E
      app_boxes := fun {d} σ ↦ (hEr' _ (Or.inl (Or.inl (Or.inl ⟨σ, rfl⟩)))).trans
        ((hrs _ (Or.inl ⟨σ, rfl⟩)).trans (hs.app_boxes σ _))
      app_bottom := fun {d} σ ↦ (hEr' _ (Or.inl (Or.inr ⟨σ, rfl⟩))).trans (hrx σ)
      isEquivalenceEdge_unit := hunit }
  refine ⟨P, ?_⟩
  have hmono : ∀ {a' : SimplexCategory} (u : a' ⟶ a) [Mono u]
      (hu : ¬ Function.Surjective u.toOrderHom),
      P.reindex (𝟙 m) (𝟙 k) u (faceFamily b u) rfl = c.preChoice u hu := by
    intro a' u _ hu
    refine PreChoice.ext_of_app ?_ fun {d} σ ↦ ?_
    · refine (hs.toFamily_preChoice (x := x) (fun σ hσ ↦ (heq_of_eq (hx σ)).trans
        (hts _ hσ)) u hu).symm
    · obtain ⟨j, hj⟩ := not_forall.1 hu
      have hmem : (nerveMap (faceMap b u)).app d σ ∈ (boxesAndFaces b).obj d :=
        mem_boxesAndFaces_of_avoiding j fun i h ↦ by
          obtain ⟨y, hy⟩ := (mem_range_shapeMap_face_iff (δ := u) rfl _).1 ⟨_, rfl⟩ h
          exact hj ⟨y, hy⟩
      exact (P.toSection.restrictAlong_app (faceMap b u) _ σ).trans
        ((hEr' _ (Or.inl (Or.inl hmem))).trans ((hrs _ hmem).trans (hs.app_face u hu σ hmem)))
  intro a' u hu
  obtain ⟨a₁, w, _, hw⟩ := SimplexCategory.exists_mono_range
    (S := Set.range u.toOrderHom) (Set.range_nonempty _)
  obtain ⟨p, rfl⟩ := SimplexCategory.exists_comp_eq_of_range_subset u w hw.ge
  have hw' : ¬ Function.Surjective w.toOrderHom := fun h ↦ hu fun y ↦ hw.le (h y)
  rw [← c.preChoice_reindex w p hw' hu, ← hmono w hw']
  exact (P.reindex_reindex (𝟙 m) (𝟙 k) w (faceFamily b w) rfl (𝟙 m) (𝟙 k) p
    (faceFamily b (p ≫ w)) (BoundaryChoice.faceFamily_comp w p) rfl).symm

theorem Choice.mk_cast_eq
    {b' : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a}
    (D : Choice V m k a) (e : D.1 = b') {P : PreChoice V b'} (h : P = PreChoice.cast e D.2.1)
    (hP : IsMoritaFamily (S.gridDiagram n) P.toFamily) :
    (⟨b', P, hP⟩ : Choice V m k a) = D := by
  subst e
  subst h
  rfl

variable (V) in
/-- Choices over framed bordisms form a space with a trivial fibration to them when the values on
boxes invert maps over identities and mergings and every choice is a family of composite
algebras. -/
theorem choices.rlp_forget_app (hI : V.InvertsOverIdentities) (hV : V.InvertsMerging)
    (hM : ∀ {m : SegalGamma} {k : MultiSimplex n} {a : SimplexCategory}
      (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a) (P : PreChoice V b),
      IsMoritaFamily (S.gridDiagram n) P.toFamily)
    (A : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((choices.forget V).app A) :=
  choices.rlp_forget_app_of_exists (fun {_ _} _ b c ↦ by
    obtain ⟨P, hP⟩ := c.exists_extension hI hV
    exact ⟨⟨b, P, hM b P⟩, rfl, fun u hu ↦
      Choice.mk_cast_eq (c.choice u hu) (c.fst_eq u hu) (hP u hu) _⟩) A

end Canon.Bordism
