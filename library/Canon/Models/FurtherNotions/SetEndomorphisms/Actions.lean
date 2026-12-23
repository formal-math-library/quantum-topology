/-
Actions in sets over categories with a first object.
-/
import Canon.Lemmas.ChainFactorization.ModuleEnvelopeEdges
import Canon.Models.FurtherNotions.SetEndomorphisms.Totals

/-!
# Actions in sets over categories with a first object

The total sets of an action, as a map of two variables to the families of types, are an action in
sets.

## Main definitions and results

* `FurtherNotions.SetEndomorphisms.IsPointed σ I k₀`: the conditions on the second variable.
* `FurtherNotions.SetEndomorphisms.isAction_totals`.
-/

open CategoryTheory CategoryTheory.Prod SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

/-- The indices of the members of small families. -/
abbrev smallIndex : SmallFamily.{1} ⥤ FinPtd.{1} :=
  isSmall.ι ⋙ splitInclusion ⋙ ModuleFamily.indexFunctor

/-- The map of the indices at an edge of small families. -/
theorem indexMap_smallEnvelope {s t : SmallFamily.{1}} (g : s ⟶ t) :
    indexMap smallEnvelope (nerve.edgeMk g) = smallIndex.map g :=
  nerve.homEquiv_edgeMk_map_nerveMap g smallIndex

/-- The index of the image of a point. -/
theorem smallIndex_map {s t : SmallFamily.{1}} (g : s ⟶ t) (i : Fin (SmallFamily.points s).1) :
    smallIndex.map g (s.obj.obj.index i) =
      ((SmallFamily.onPoints g).map i).map t.obj.obj.index :=
  g.hom.hom.2 i

/-- The projections of the pair keep complementary members. -/
theorem keeps_pair (a : Fin 2) : smallIndex.map SmallFamily.toAlgebra a ≠ none ↔
    ¬smallIndex.map SmallFamily.projection a ≠ none := by
  rw [show smallIndex.map SmallFamily.toAlgebra a = _ from smallIndex_map SmallFamily.toAlgebra a,
    show smallIndex.map SmallFamily.projection a = _ from smallIndex_map SmallFamily.projection a]
  revert a
  exact Fin.forall_fin_two.2 ⟨iff_of_true (Option.some_ne_none _) fun h => h rfl,
    iff_of_false (fun h => h rfl) fun h => h (Option.some_ne_none _)⟩

/-- Each member of a small family is kept by an inert morphism to a colour. -/
theorem exists_keepSmall (s : SmallFamily.{1}) (a : Fin (smallIndex.obj s).card) :
    ∃ (t : SmallFamily.{1}) (g : s ⟶ t), (smallIndex.obj t).card = 1 ∧
      (∀ a', smallIndex.map g a' ≠ none ↔ a' = a) ∧
        IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ g.hom.hom) := by
  obtain ⟨i, rfl⟩ := s.obj.property.2 a
  have key : ∀ {t : SmallFamily.{1}} (g : s ⟶ t), (∀ j, (SmallFamily.onPoints g).map j ≠ none ↔
      j = i) → ∀ a', smallIndex.map g a' ≠ none ↔ a' = s.obj.obj.index i := fun g hg a' => by
    obtain ⟨j, rfl⟩ := s.obj.property.2 a'
    rw [smallIndex_map]
    exact (not_congr Option.map_eq_none_iff).trans ((hg j).trans s.obj.property.1.eq_iff.symm)
  by_cases hi : i ∈ (SmallFamily.points s).2
  · refine ⟨smallModule, ObjectProperty.homMk (toModule s.obj hi), rfl, key _ fun j => ?_,
      isCoCartesianEdge_toModule s.obj hi⟩
    change (if j = i then some (0 : Fin 1) else none) ≠ none ↔ j = i
    simp
  · let g : s ⟶ SmallFamily.algebra := SmallFamily.homOfPoints (Y := SmallFamily.algebra)
      ⟨((fun j => if j = i then some (0 : Fin 1) else none), fun _ => [i]),
        fun _ => List.nodup_singleton _, fun j (t : Fin 1) => by
          refine List.mem_singleton.trans ?_
          change j = i ↔ (if j = i then some (0 : Fin 1) else none) = some t
          rw [Subsingleton.elim t 0]
          split <;> simp_all, fun j hj (t : Fin 1) h => by
          have : j = i := by
            by_contra hji
            exact Option.some_ne_none _ (h.symm.trans (if_neg hji))
          exact absurd (this ▸ hj) hi, fun _ h => h.elim⟩
    refine ⟨SmallFamily.algebra, g, rfl, key _ fun j => ?_,
      ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ (fun _ => i) fun _ => rfl⟩
    change (if j = i then some (0 : Fin 1) else none) ≠ none ↔ j = i
    simp

variable {K : Type 1} [Category.{0} K] {σ : K ⥤ FinPtd.{1}} {I : Set ((nerve K) _⦋1⦌)} {k₀ : K}
  {Φ : nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd}

variable (σ I k₀) in
/-- The category `K` has an object `k₀` with one member that is isomorphic to all objects with one
member to which `k₀` maps it, and each member of an object is kept by a morphism in `I` to an object
with one member. -/
structure IsPointed : Prop where
  /-- The first object has one member. -/
  card : (σ.obj k₀).card = 1
  /-- Morphisms that keep one member. -/
  exists_keep (k : K) (b : Fin (σ.obj k).card) : ∃ (l : K) (f : k ⟶ l),
    ComposableArrows.mk₁ f ∈ I ∧ (σ.obj l).card = 1 ∧ ∀ b', σ.map f b' ≠ none ↔ b' = b
  /-- The objects with one member, coming from that of the first object. -/
  isIso {k : K} (f : k₀ ⟶ k) : (σ.obj k).card = 1 → (∃ b, σ.map f b ≠ none) → IsIso f
  /-- The identities are in `I`. -/
  id_mem (k : K) : ComposableArrows.mk₁ (𝟙 k) ∈ I

/-- The objects to which the first object does not map its member. -/
def IsNull (σ : K ⥤ FinPtd.{1}) (k₀ k : K) : Prop :=
  ∀ (f : k₀ ⟶ k) b, σ.map f b = none

/-- The values at inert morphisms are coCartesian. -/
theorem isCoCartesianEdge_pair (h : IsPointedAction TypeProd.proj I Set.univ Φ)
    {s t : SmallFamily.{1}} {g : s ⟶ t}
    (hg : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ g.hom.hom)) {k l : K} {f : k ⟶ l}
    (hf : ComposableArrows.mk₁ f ∈ I) :
    IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge (nerve.edgeMk g) f).edge) := by
  refine h.1 (ComposableArrows.mk₁ g) _ hf ?_
  have e : (smallInclusion ≫ nerveMap splitInclusion).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
      ComposableArrows.mk₁ g.hom.hom :=
    nerveMap_app_mk₁ (F := isSmall.ι ⋙ splitInclusion) g
  rwa [e]

/-- The values at algebra colours are carried along by all morphisms. -/
theorem isCoCartesianEdge_line (h : IsPointedAction TypeProd.proj I Set.univ Φ)
    {s : SmallFamily.{1}} (hs : IsAlgebraFamily s.obj) {k l : K} (f : k ⟶ l) :
    IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge (nerve.edgeMk (𝟙 s)) f).edge) :=
  (congrArg (fun e => IsCoCartesianEdge TypeProd.proj (Φ.app (op ⦋1⦌) (e, ComposableArrows.mk₁ f)))
    (nerve.σ₀_mk₀_eq s)).mp (h.2 s hs (ComposableArrows.mk₁ f) trivial)

/-- **The total sets of an action are an action in sets.** -/
theorem isAction_totals (hK : IsPointed σ I k₀)
    (hΦ : Φ ≫ TypeProd.proj = smashProj smallEnvelope (nerveMap σ))
    (h : IsPointedAction TypeProd.proj I Set.univ Φ) (hk₀ : Limits.IsInitial k₀) :
    IsAction k₀ (IsNull σ k₀) (totals Φ) := by
  obtain ⟨P, hP⟩ := exists_pairIndex hΦ
  have hP' {s t : SmallFamily.{1}} (g : s ⟶ t) {k l : K} (f : k ⟶ l) (i) :
      (pairMap Φ (nerve.edgeMk g) f).index i ≠ none ↔
        smallIndex.map g (P (nerveEquiv.symm s) k i).1 ≠ none ∧
          σ.map f (P (nerveEquiv.symm s) k i).2 ≠ none :=
    (hP (nerve.edgeMk g) f i).trans (and_congr_left' (congrArg
      (fun φ : Fin _ → Option (Fin _) => φ _ ≠ none) (indexMap_smallEnvelope g)).to_iff)
  have hid (k : K) (b) : σ.map (𝟙 k) b ≠ none := by
    rw [σ.map_id]
    exact Option.some_ne_none b
  have hid' (s : SmallFamily.{1}) (b) : smallIndex.map (𝟙 s) b ≠ none := by
    rw [smallIndex.map_id]
    exact Option.some_ne_none b
  have halg : IsAlgebraFamily SmallFamily.algebra.{1}.obj := fun _ => id
  have hnull {k : K} (hk : ¬IsNull σ k₀ k) (f : k₀ ⟶ k) (b) : σ.map f b ≠ none := fun hb =>
    hk fun f' b' => by
      have := Fin.subsingleton_iff_le_one.2 hK.card.le
      rwa [hk₀.hom_ext f' f, Subsingleton.elim b' b]
  have hone (k : K) : Nonempty ((totals Φ).obj (SmallFamily.empty, k)) :=
    ⟨fun i => (P (nerveEquiv.symm SmallFamily.empty) k i).1.elim0⟩
  have hsurj {k : K} (f : k₀ ⟶ k) :
      Function.Surjective (onArrow (totals Φ) SmallFamily.algebra f) :=
    surjective_total (fun j => (bijective_pairMap (isCoCartesianEdge_line h halg f) j).2)
      ((hone k₀).map fun x => onFamily (totals Φ) k₀ SmallFamily.unit x)
  refine ⟨⟨fun k => ?_, hone, fun k => ?_⟩, hsurj, fun f hk => ?_, fun {k} hk => ?_,
    fun {k x y} H => ?_⟩
  · refine bijective_total_pair (pairMap Φ (nerve.edgeMk SmallFamily.toAlgebra) (𝟙 k))
      (pairMap Φ (nerve.edgeMk SmallFamily.projection) (𝟙 k)) (bijective_pairMap
        (isCoCartesianEdge_pair h (ModuleFamily.isCoCartesianEdge_of_fibre_singleton _
          (fun _ => (0 : Fin 2)) fun _ => rfl) (hK.id_mem k)))
      (bijective_pairMap (isCoCartesianEdge_pair h (isCoCartesianEdge_toModule
        SmallFamily.pair.obj (i := (1 : Fin 2)) (Set.mem_singleton _)) (hK.id_mem k))) fun i => ?_
    refine (not_iff_not.1 ((hP' SmallFamily.toAlgebra (𝟙 k) i).trans ?_)).trans
      (hP' SmallFamily.projection (𝟙 k) i).symm
    rw [and_iff_left (hid k _), and_iff_left (hid k _)]
    exact keeps_pair _
  · exact ⟨fun x y => funext fun i => (P (nerveEquiv.symm SmallFamily.empty) k i).1.elim0⟩
  · exact injective_total (fun j => (bijective_pairMap (isCoCartesianEdge_line h halg f) j).1)
      fun i => (hP' _ f i).2 ⟨hid' _ _, hnull hk f _⟩
  · refine ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := hsurj (hk₀.to k) x
    obtain ⟨y, rfl⟩ := hsurj (hk₀.to k) y
    refine total_map_eq_of_null (fun i => ?_) x y
    by_contra hi
    exact ((hP' _ _ i).1 hi).2 (hk _ _)
  · refine funext fun i => ?_
    obtain ⟨l, f, hf, hl, hb⟩ := hK.exists_keep k (P (nerveEquiv.symm smallModule) k i).2
    have hxy := H f (or_iff_not_imp_left.2 fun hN => ⟨hk₀.to l, hK.isIso _ hl
      ⟨⟨0, by rw [hK.card]; exact one_pos⟩, hnull hN _ _⟩⟩)
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 ((hP' (𝟙 smallModule) f i).2
      ⟨hid' _ _, (hb _).2 rfl⟩)
    have hxy' : (pairMap Φ (nerve.edgeMk (𝟙 smallModule)) f).map j (fun i _ => x i) =
      (pairMap Φ (nerve.edgeMk (𝟙 smallModule)) f).map j fun i _ => y i := congrFun hxy j
    exact congrFun (congrFun ((bijective_pairMap (isCoCartesianEdge_pair h (g := 𝟙 smallModule)
      (ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ (fun j => j) fun _ => rfl) hf) j).1
        hxy') i) hj

end FurtherNotions.SetEndomorphisms

end
