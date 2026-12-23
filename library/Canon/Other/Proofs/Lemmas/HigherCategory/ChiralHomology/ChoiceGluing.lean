import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoiceBoundary
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoiceFaces
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Attach
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtension

/-!
# Gluing choices over proper faces with the values on boxes

Compatible choices over the proper faces of a family of bordisms and the values on its boxes give
one section over the objects of the shape which are boxes or avoid a vertex of the simplex.
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace Canon

/-- Chains are equal if their images under a faithful functor injective on objects are. -/
theorem eq_of_comp_eq_of_injective {A D₀ D : Type*} [Category A] [Category D₀] [Category D]
    (j : D₀ ⥤ D) [j.Faithful] (hj : Function.Injective j.obj) {z z' : A ⥤ D₀}
    (h : z ⋙ j = z' ⋙ j) : z = z' := by
  have ho : ∀ i, z.obj i = z'.obj i := fun i ↦ hj (Functor.congr_obj h i)
  refine CategoryTheory.Functor.ext ho fun i i' f ↦ j.map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

/-- A nonempty set of vertices is the range of a face. -/
theorem SimplexCategory.exists_mono_range {a : SimplexCategory} {S : Set (Fin (a.len + 1))}
    (hS : S.Nonempty) :
    ∃ (a' : SimplexCategory) (w : a' ⟶ a), Mono w ∧ Set.range w.toOrderHom = S := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, S.toFinset.card = r + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 (Set.toFinset_nonempty.2 hS))
  refine ⟨⦋r⦌, SimplexCategory.Hom.mk (S.toFinset.orderEmbOfFin hr).toOrderHom, ?_, ?_⟩
  · exact SimplexCategory.mono_iff_injective.2 (S.toFinset.orderEmbOfFin hr).injective
  · exact (Finset.range_orderEmbOfFin _ hr).trans (Set.coe_toFinset S)

/-- A map of simplices factors through a face holding its vertices. -/
theorem SimplexCategory.exists_comp_eq_of_range_subset {a a' a'' : SimplexCategory} (v : a'' ⟶ a)
    (u : a' ⟶ a) [Mono u] (h : Set.range v.toOrderHom ⊆ Set.range u.toOrderHom) :
    ∃ r : a'' ⟶ a', r ≫ u = v := by
  choose p hp using fun t ↦ h ⟨t, rfl⟩
  have hu := u.toOrderHom.monotone.strictMono_of_injective
    (SimplexCategory.mono_iff_injective.1 ‹Mono u›)
  exact ⟨SimplexCategory.Hom.mk ⟨p, fun x y hxy ↦ hu.le_iff_le.1
    ((hp x).trans_le ((v.toOrderHom.monotone hxy).trans (hp y).ge))⟩,
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hp))⟩

namespace Bordism

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} {V : PieceValues n S} {m : SegalGamma}
  {k : MultiSimplex n} {a a' a'' : SimplexCategory}
  {b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a}

/-- The family of bordisms over a face. -/
abbrev faceFamily (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a)
    (u : a' ⟶ a) : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a' :=
  b.reindex (𝟙 m : m ⟶ m).toFun (fun i ↦ ((𝟙 k : k ⟶ k) i).toOrderHom) u

/-- The shape over a face, in the shape. -/
abbrev faceMap (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a)
    (u : a' ⟶ a) :
    ChoiceShape m k (faceFamily b u).family.intervals ⥤ ChoiceShape m k b.family.intervals :=
  shapeMap (𝟙 m) (𝟙 k) u rfl

/-- A choice over a family, over an equal one. -/
abbrev PreChoice.cast {b₁ b₂ : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a}
    (e : b₁ = b₂) (P : PreChoice V b₁) : PreChoice V b₂ :=
  e ▸ P

theorem preChoice_reindex_eq (C : Choice V m k a) (v : a' ⟶ a) (D : Choice V m k a')
    (h : C.reindex (𝟙 m) (𝟙 k) v = D)
    {b' : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a'}
    (hb : b' = C.1.reindex (𝟙 m : m ⟶ m).toFun (fun i ↦ ((𝟙 k : k ⟶ k) i).toOrderHom) v)
    (hD : D.1 = b') : C.2.1.reindex (𝟙 m) (𝟙 k) v b' hb = PreChoice.cast hD D.2.1 := by
  subst h
  subst hD
  rfl

theorem PreChoice.reindex_cast
    {b₁ b₂ : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a} (e : b₁ = b₂)
    (P : PreChoice V b₁) (v : a' ⟶ a)
    {b' : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a'}
    (h : b' = b₂.reindex (𝟙 m : m ⟶ m).toFun (fun i ↦ ((𝟙 k : k ⟶ k) i).toOrderHom) v) :
    (PreChoice.cast e P).reindex (𝟙 m) (𝟙 k) v b' h =
      P.reindex (𝟙 m) (𝟙 k) v b' (e ▸ h) := by
  subst e
  rfl

namespace BoundaryChoice

variable (c : BoundaryChoice V b)

/-- The choice over a face, over the family of bordisms there. -/
def preChoice (u : a' ⟶ a) (hu : ¬ Function.Surjective u.toOrderHom) :
    PreChoice V (faceFamily b u) :=
  PreChoice.cast (c.fst_eq u hu) (c.choice u hu).2.1

theorem faceFamily_comp (u : a' ⟶ a) (v : a'' ⟶ a') :
    faceFamily b (v ≫ u) = faceFamily (faceFamily b u) v :=
  (b.reindex_reindex (𝟙 m : m ⟶ m).toFun (fun i ↦ ((𝟙 k : k ⟶ k) i).toOrderHom) u
    (𝟙 m : m ⟶ m).toFun (fun i ↦ ((𝟙 k : k ⟶ k) i).toOrderHom) v).symm

theorem preChoice_reindex (u : a' ⟶ a) (v : a'' ⟶ a') (hu : ¬ Function.Surjective u.toOrderHom)
    (hv : ¬ Function.Surjective (v ≫ u).toOrderHom) :
    (c.preChoice u hu).reindex (𝟙 m) (𝟙 k) v (faceFamily b (v ≫ u)) (faceFamily_comp u v) =
      c.preChoice (v ≫ u) hv := by
  rw [preChoice, PreChoice.reindex_cast (b₂ := faceFamily b u) (c.fst_eq u hu)]
  exact preChoice_reindex_eq _ v _ (c.reindex_choice u v hu hv) _ _

end BoundaryChoice

/-- The objects of the shape avoiding a vertex of the simplex. -/
def avoiding (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a)
    (j : Fin (a.len + 1)) : ObjectProperty (ChoiceShape m k b.family.intervals) :=
  fun z ↦ j ∉ faceSupport z.1

/-- The chains of boxes, and those avoiding a vertex. -/
def boxesAndFaces (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a) :
    (nerve (ChoiceShape m k b.family.intervals)).Subcomplex :=
  SSet.Subcomplex.range (nerveMap (boxesIncl m k b.family.intervals)) ⊔
    ⨆ j, SSet.Subcomplex.range (nerveMap (avoiding b j).ι)

theorem injective_boxesIncl_obj {I : IntervalGrid (fun i ↦ (k i).len) a.len} :
    Function.Injective (boxesIncl m k I).obj := fun _ _ e ↦
  Prod.ext (FunctorCollage.left.inj (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2

instance {I : IntervalGrid (fun i ↦ (k i).len) a.len} : (boxesIncl m k I).Full :=
  ⟨fun f ↦ ⟨(f.1, f.2), rfl⟩⟩

instance {I : IntervalGrid (fun i ↦ (k i).len) a.len} : (boxesIncl m k I).Faithful :=
  ⟨fun e ↦ Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext_iff.1 e).2⟩

theorem faceSupport_nonempty {I : IntervalGrid (fun i ↦ (k i).len) a.len}
    (z : FunctorCollage (FamilyBoxes.toOver k I)) : (faceSupport z).Nonempty := by
  rcases z with c | e
  exacts [Set.range_nonempty _, ⟨e.2, rfl⟩]

/-- The choices over two faces agree at a chain over a face of both. -/
theorem BoundaryChoice.preChoice_app_eq (c : BoundaryChoice V b) {a₀ a₁ : SimplexCategory}
    (u : a₁ ⟶ a) [Mono u] (hu : ¬ Function.Surjective u.toOrderHom) (r : a₀ ⟶ a₁) {u₀ : a₀ ⟶ a}
    (hr : r ≫ u = u₀) (h₀ : ¬ Function.Surjective u₀.toOrderHom) {d : SimplexCategoryᵒᵖ}
    (y : (nerve (ChoiceShape m k (faceFamily b u).family.intervals)).obj d)
    (z : (nerve (ChoiceShape m k (faceFamily b u₀).family.intervals)).obj d)
    (hy : (nerveMap (faceMap b u)).app d y = (nerveMap (faceMap b u₀)).app d z) :
    HEq ((c.preChoice u hu).toSection.app y) ((c.preChoice u₀ h₀).toSection.app z) := by
  subst hr
  rw [← c.preChoice_reindex u r hu h₀]
  refine HEq.trans ?_ (NerveSection.restrictAlong_app _
    (PreChoice.mapOfEq (𝟙 m) (𝟙 k) r (BoundaryChoice.faceFamily_comp u r)) _ z).symm
  refine NerveSection.app_congr_heq _ ?_
  have : (faceMap b u).Faithful := faithful_shapeMap_face rfl
  refine eq_of_comp_eq_of_injective (faceMap b u) (injective_shapeMap_face rfl) (hy.trans ?_)
  exact (congrArg (fun F ↦ (nerveMap F).app d z)
    (shapeMap_shapeMap (𝟙 m) (𝟙 k) u rfl (𝟙 m) (𝟙 k) r _ rfl)).symm

/-- Sections over the pieces glue. -/
theorem BoundaryChoice.exists_boxesAndFaces (c : BoundaryChoice V b) :
    ∃ s : NerveSection ((boxesAndFaces b).ι ≫ nerveMap (choiceIndex m k b.family.intervals))
        S.diagram,
      (∀ {d : SimplexCategoryᵒᵖ} (σ : (nerve (FamilyBoxes k b.family.intervals × Under m)).obj d)
        (hσ : (nerveMap (boxesIncl m k b.family.intervals)).app d σ ∈ (boxesAndFaces b).obj d),
        HEq (s.app ⟨_, hσ⟩) ((V.value b).app σ)) ∧
      ∀ {a' : SimplexCategory} (u : a' ⟶ a) [Mono u] (hu : ¬ Function.Surjective u.toOrderHom)
        {d : SimplexCategoryᵒᵖ}
        (σ : (nerve (ChoiceShape m k (faceFamily b u).family.intervals)).obj d)
        (hσ : (nerveMap (faceMap b u)).app d σ ∈ (boxesAndFaces b).obj d),
        HEq (s.app ⟨_, hσ⟩) ((c.preChoice u hu).toSection.app σ) := by
  classical
  let G := choiceIndex m k b.family.intervals
  let Face := {p : Σ a' : SimplexCategory, a' ⟶ a //
    Mono p.2 ∧ ¬ Function.Surjective p.2.toOrderHom}
  let Y : Option Face → SSet.{0} := fun o ↦ match o with
    | none => nerve (FamilyBoxes k b.family.intervals × Under m)
    | some f => nerve (ChoiceShape m k (faceFamily b f.1.2).family.intervals)
  let φ : ∀ o, Y o ⟶ nerve (ChoiceShape m k b.family.intervals) := fun o ↦ match o with
    | none => nerveMap (boxesIncl m k b.family.intervals)
    | some f => nerveMap (faceMap b f.1.2)
  let t : ∀ o, NerveSection (φ o ≫ nerveMap G) S.diagram := fun o ↦ match o with
    | none => (V.value b).restrictAlong (𝟭 _) (G' := boxesIncl m k b.family.intervals ⋙ G) rfl
    | some f => (c.preChoice f.1.2 f.2.2).toSection.restrictAlong (𝟭 _)
        (G' := faceMap b f.1.2 ⋙ G) (shapeMap_choiceIndex (𝟙 m) (𝟙 k) f.1.2 rfl).symm
  have ht₀ : ∀ {d} (y : (Y none).obj d), HEq ((t none).app y) ((V.value b).app y) := fun y ↦
    NerveSection.restrictAlong_app _ _ _ y
  have ht : ∀ (f : Face) {d} (y : (Y (some f)).obj d),
      HEq ((t (some f)).app y) ((c.preChoice f.1.2 f.2.2).toSection.app y) := fun f {d} y ↦
    NerveSection.restrictAlong_app _ _ _ y
  have hQ : ∀ o {d : SimplexCategoryᵒᵖ} (y : (Y o).obj d),
      (φ o).app d y ∈ (boxesAndFaces b).obj d := by
    rintro (_ | ⟨⟨a', u⟩, hm, hu⟩) d y
    · exact Or.inl ⟨y, rfl⟩
    · obtain ⟨j, hj⟩ := not_forall.1 hu
      obtain ⟨z, hz⟩ := NerveSection.exists_chain_eq (avoiding b j).ι
        (show ComposableArrows _ d.unop.len from (nerveMap (faceMap b u)).app d y) fun i ↦
          ⟨⟨_, fun h ↦ by
            obtain ⟨x, hx⟩ := (mem_range_shapeMap_face_iff (δ := u) rfl _).1 ⟨_, rfl⟩ h
            exact hj ⟨x, hx⟩⟩, rfl⟩
      exact Or.inr ((Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2 ⟨j, z, hz⟩))
  have hcover : ∀ {d : SimplexCategoryᵒᵖ}, ∀ x ∈ (boxesAndFaces b).obj d,
      ∃ o y, (φ o).app d y = x := by
    rintro d x (⟨y, rfl⟩ | hx)
    · exact ⟨none, y, rfl⟩
    obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le hx)
    let w : ComposableArrows (ChoiceShape m k b.family.intervals) d.unop.len :=
      (nerveMap (avoiding b j).ι).app d z
    have hne : ({j}ᶜ : Set (Fin (a.len + 1))).Nonempty := by
      obtain ⟨x, hx⟩ := faceSupport_nonempty (w.obj 0).1
      refine ⟨x, fun e ↦ ?_⟩
      exact ((show ComposableArrows _ d.unop.len from z).obj 0).property (e ▸ hx)
    obtain ⟨a', u, hm, hu⟩ := SimplexCategory.exists_mono_range hne
    have : (faceMap b u).Full := full_shapeMap_face rfl
    have : (faceMap b u).Faithful := faithful_shapeMap_face rfl
    obtain ⟨y, hy⟩ := NerveSection.exists_chain_eq (faceMap b u) w fun i ↦
      (mem_range_shapeMap_face_iff (δ := u) rfl _).2 fun x hx ↦ hu.ge fun e ↦
        ((show ComposableArrows _ d.unop.len from z).obj i).property (e ▸ hx)
    exact ⟨some ⟨⟨a', u⟩, hm, fun hs ↦ (hu.le (hs j)) rfl⟩, y, hy⟩
  have hmixed : ∀ (f : Face) {d} (y : (Y none).obj d) (y' : (Y (some f)).obj d),
      (φ none).app d y = (φ (some f)).app d y' → HEq ((t none).app y) ((t (some f)).app y') := by
    rintro ⟨⟨a', u⟩, hm, hu⟩ d y y' e
    let y₁ : ComposableArrows (FamilyBoxes k b.family.intervals × Under m) d.unop.len := y
    let y₂ : ComposableArrows (ChoiceShape m k (faceFamily b u).family.intervals) d.unop.len := y'
    obtain ⟨z, hz⟩ := NerveSection.exists_chain_eq
      (boxesIncl m k (faceFamily b u).family.intervals) y₂ fun i ↦ by
        have he :
            (boxesIncl m k b.family.intervals).obj (y₁.obj i) = (faceMap b u).obj (y₂.obj i) :=
          Functor.congr_obj e i
        rcases hp : y₂.obj i with ⟨c' | e', h'⟩
        · exact ⟨(c', h'), rfl⟩
        · rw [hp] at he
          exact nomatch
            (show FunctorCollage.left _ = FunctorCollage.right _ from (Prod.ext_iff.1 he).1)
    refine (ht₀ _).trans (HEq.trans ?_ (ht _ _).symm)
    subst hz
    refine HEq.trans ?_ ((c.preChoice u hu).app_boxes z).symm
    refine HEq.trans ?_ (V.value_reindex b (𝟙 m) (𝟙 k) u (faceFamily b u) rfl z).symm
    exact NerveSection.app_congr_heq _ (eq_of_comp_eq_of_injective
      (boxesIncl m k b.family.intervals) injective_boxesIncl_obj e)
  have hfaces : ∀ (f f' : Face) {d} (y : (Y (some f)).obj d) (y' : (Y (some f')).obj d),
      (φ (some f)).app d y = (φ (some f')).app d y' →
        HEq ((t (some f)).app y) ((t (some f')).app y') := by
    rintro ⟨⟨a₁, u₁⟩, hm₁, hu₁⟩ ⟨⟨a₂, u₂⟩, hm₂, hu₂⟩ d y y' e
    let w : ComposableArrows (ChoiceShape m k b.family.intervals) d.unop.len :=
      (nerveMap (faceMap b u₁)).app d y
    have hw₁ : ∀ i, faceSupport (w.obj i).1 ⊆ Set.range u₁.toOrderHom := fun i ↦
      (mem_range_shapeMap_face_iff (δ := u₁) rfl _).1 ⟨_, rfl⟩
    have hw₂ : ∀ i, faceSupport (w.obj i).1 ⊆ Set.range u₂.toOrderHom := fun i ↦
      (mem_range_shapeMap_face_iff (δ := u₂) rfl _).1 ⟨_, (Functor.congr_obj e i).symm⟩
    obtain ⟨a₀, u₀, hm₀, hu₀⟩ := SimplexCategory.exists_mono_range
      (S := Set.range u₁.toOrderHom ∩ Set.range u₂.toOrderHom)
      ((faceSupport_nonempty (w.obj 0).1).mono (Set.subset_inter (hw₁ 0) (hw₂ 0)))
    obtain ⟨r₁, hr₁⟩ := SimplexCategory.exists_comp_eq_of_range_subset u₀ u₁
      (hu₀.le.trans Set.inter_subset_left)
    obtain ⟨r₂, hr₂⟩ := SimplexCategory.exists_comp_eq_of_range_subset u₀ u₂
      (hu₀.le.trans Set.inter_subset_right)
    have : (faceMap b u₀).Full := full_shapeMap_face rfl
    have : (faceMap b u₀).Faithful := faithful_shapeMap_face rfl
    obtain ⟨z, hz⟩ := NerveSection.exists_chain_eq (faceMap b u₀) w fun i ↦
      (mem_range_shapeMap_face_iff (δ := u₀) rfl _).2
        (Set.subset_inter (hw₁ i) (hw₂ i) |>.trans hu₀.ge)
    have h₀ : ¬ Function.Surjective u₀.toOrderHom := fun hs ↦ hu₁ fun x ↦ by
      exact (hu₀.le (hs x)).1
    exact (ht ⟨⟨a₁, u₁⟩, hm₁, hu₁⟩ y).trans
      (((c.preChoice_app_eq u₁ hu₁ r₁ hr₁ h₀ y z hz.symm).trans
        (c.preChoice_app_eq u₂ hu₂ r₂ hr₂ h₀ y' z (e.symm.trans hz.symm)).symm).trans
        (ht ⟨⟨a₂, u₂⟩, hm₂, hu₂⟩ y').symm)
  have hboxes : ∀ {d} (y y' : (Y none).obj d), (φ none).app d y = (φ none).app d y' →
      HEq ((t none).app y) ((t none).app y') := fun y y' e ↦
    NerveSection.app_congr_heq _ (eq_of_comp_eq_of_injective
      (boxesIncl m k b.family.intervals) injective_boxesIncl_obj e)
  have hagree : ∀ (o o' : Option Face) {d : SimplexCategoryᵒᵖ} (y : (Y o).obj d)
      (y' : (Y o').obj d), (φ o).app d y = (φ o').app d y' → HEq ((t o).app y) ((t o').app y') :=
    fun o o' ↦ match o, o' with
      | none, none => hboxes
      | none, some f' => hmixed f'
      | some f, none => fun y y' e ↦ (hmixed f y' y e.symm).symm
      | some f, some f' => hfaces f f'
  clear_value t
  obtain ⟨s, hs⟩ := NerveSection.exists_of_cover (p := nerveMap G) φ hQ hcover t hagree
  refine ⟨s, fun {d} σ hσ ↦ (heq_of_eq (hs none σ)).trans (ht₀ σ),
    fun {a'} u hm hu {d} σ hσ ↦ ?_⟩
  let f : Face := ⟨⟨a', u⟩, hm, hu⟩
  exact HEq.trans (b := (t (some f)).app σ) (heq_of_eq (hs (some f) σ)) (ht f σ)

end Bordism

end Canon
