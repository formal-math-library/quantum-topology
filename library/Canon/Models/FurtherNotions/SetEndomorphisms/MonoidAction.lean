/-
A commutative monoid acts on itself.
-/
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.ChainFactorization.ModuleInclusion
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCoCartesian
import Canon.Models.FurtherNotions.SetEndomorphisms.Homotopies
import Canon.Models.FurtherNotions.SetEndomorphisms.MonoidAlgebra

/-!
# The action of a commutative monoid on itself

## Main definitions and results

* `FurtherNotions.SetEndomorphisms.selfAction M`: the functor of two variables of the action.
* `FurtherNotions.SetEndomorphisms.isPointedAction_selfAction`
-/

open CategoryTheory CategoryTheory.Prod SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat ChainFactorization FieldTheoryResults.DefectTriple FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

variable (M : Type) [AddCommMonoid M] {K : Type 1} [Category.{0} K]

/-- The pairs of a member of a small family and an index. -/
abbrev pairIndex (σ : K ⥤ FinPtd.{1}) : SmallFamily.{1} × K ⥤ FinPtd.{1} :=
  smallIndex.prod σ ⋙ FinPtd.smash

/-- A pair is *occupied* when its member is the module colour or its index is in `T`. -/
def IsOccupied {σ : K ⥤ FinPtd.{1}} (T : ∀ k, Set (Fin (σ.obj k).card)) (x : SmallFamily.{1} × K)
    (i : Fin ((pairIndex σ).obj x).card) : Prop :=
  (∃ j ∈ (SmallFamily.points x.1).2, x.1.obj.obj.index j = (finProdFinEquiv.symm i).1) ∨
    (finProdFinEquiv.symm i).2 ∈ T x.2

variable {σ : K ⥤ FinPtd.{1}}

/-- A pair goes to a pair exactly when both components do. -/
theorem bind_map_eq_some_iff {m m' n n' : ℕ} (α : Fin m → Option (Fin m'))
    (β : Fin n → Option (Fin n')) (i : Fin (m * n)) (i' : Fin (m' * n')) :
    ((α (finProdFinEquiv.symm i).1).bind fun a =>
      (β (finProdFinEquiv.symm i).2).map fun b => finProdFinEquiv (a, b)) = some i' ↔
        α (finProdFinEquiv.symm i).1 = some (finProdFinEquiv.symm i').1 ∧
          β (finProdFinEquiv.symm i).2 = some (finProdFinEquiv.symm i').2 := by
  rw [Option.bind_eq_some_iff]
  refine ⟨fun ⟨a, ha, h⟩ => ?_, fun ⟨h, h'⟩ => ⟨_, h, ?_⟩⟩
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Equiv.symm_apply_apply]
    exact ⟨ha, hb⟩
  · rw [h', Option.map_some, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The map of pairs is that of members and of indices. -/
theorem pairIndex_map_eq_some_iff {x y : SmallFamily.{1} × K} (f : x ⟶ y)
    (i : Fin ((pairIndex σ).obj x).card) (i' : Fin ((pairIndex σ).obj y).card) :
    (pairIndex σ).map f i = some i' ↔
      smallIndex.map f.1 (finProdFinEquiv.symm i).1 = some (finProdFinEquiv.symm i').1 ∧
        σ.map f.2 (finProdFinEquiv.symm i).2 = some (finProdFinEquiv.symm i').2 :=
  bind_map_eq_some_iff (smallIndex.map f.1) (σ.map f.2) i i'

variable {T : ∀ k, Set (Fin (σ.obj k).card)}

/-- A pair is occupied when its member is the module colour or its index is in `T`. -/
theorem isOccupied_iff {s : SmallFamily.{1}} {k : K} (c : Fin (smallIndex.obj s).card)
    (b : Fin (σ.obj k).card) : IsOccupied T (s, k) (finProdFinEquiv (c, b)) ↔
      (∃ j ∈ (SmallFamily.points s).2, s.obj.obj.index j = c) ∨ b ∈ T k :=
  (congrArg (fun z : Fin (smallIndex.obj s).card × Fin (σ.obj k).card =>
    (∃ j ∈ (SmallFamily.points s).2, s.obj.obj.index j = z.1) ∨ z.2 ∈ T k)
      (finProdFinEquiv.symm_apply_apply (c, b))).to_iff

/-- Occupied pairs go to occupied ones. -/
theorem IsOccupied.map (hT : ∀ {k l : K} (f : k ⟶ l) b b', σ.map f b = some b' → b ∈ T k → b' ∈ T l)
    {x y : SmallFamily.{1} × K} (f : x ⟶ y) {i i'} (h : (pairIndex σ).map f i = some i')
    (hi : IsOccupied T x i) : IsOccupied T y i' := by
  obtain ⟨h₁, h₂⟩ := (pairIndex_map_eq_some_iff f i i').1 h
  refine hi.imp (fun ⟨j, hj, hji⟩ => ?_) (hT f.2 _ _ h₂)
  obtain ⟨j', hj', h'⟩ := Option.map_eq_some_iff.1
    ((smallIndex_map f.1 j).symm.trans ((congrArg (smallIndex.map f.1) hji).trans h₁))
  exact ⟨j', (SmallFamily.onPoints f.1).mem_of_map_eq hj hj', h'⟩

open Classical in
/-- All of `M` at the occupied pairs and the trivial submonoid at the others. -/
def part (T : ∀ k, Set (Fin (σ.obj k).card)) (x : SmallFamily.{1} × K)
    (i : Fin ((pairIndex σ).obj x).card) : AddSubmonoid M :=
  if IsOccupied T x i then ⊤ else ⊥

/-- The submonoids at the pairs grow along all maps. -/
theorem part_le (hT : ∀ {k l : K} (f : k ⟶ l) b b', σ.map f b = some b' → b ∈ T k → b' ∈ T l)
    {x y : SmallFamily.{1} × K} (f : x ⟶ y) (i i') (h : (pairIndex σ).map f i = some i') :
    part M T x i ≤ part M T y i' := by
  by_cases hi : IsOccupied T x i
  · rw [part, part, if_pos hi, if_pos (hi.map hT f h)]
  · rw [part, if_neg hi]
    exact bot_le

/-- The action of `M` on its copies at the indices, by addition at the indices in `T`. -/
def selfAction (hT : ∀ {k l : K} (f : k ⟶ l) b b', σ.map f b = some b' → b ∈ T k → b' ∈ T l) :
    SmallFamily.{1} × K ⥤ TypeProd :=
  sums (pairIndex σ) (part M T) (part_le M hT)

variable {M} in
/-- The submonoid at an occupied pair is everything. -/
theorem part_of_isOccupied {x : SmallFamily.{1} × K} {i} (h : IsOccupied T x i) :
    part M T x i = ⊤ :=
  if_pos h

variable {M} in
/-- The submonoid at a free pair is trivial. -/
theorem part_of_not_isOccupied {x : SmallFamily.{1} × K} {i} (h : ¬IsOccupied T x i) :
    part M T x i = ⊥ :=
  if_neg h

/-- A functor of two variables as a map. -/
def ofFunctor (Φ : SmallFamily.{1} × K ⥤ TypeProd) :
    nerve SmallFamily.{1} ⊗ nerve K ⟶ nerve TypeProd where
  app _ := ↾fun x => Functor.prod' x.1 x.2 ⋙ Φ
  naturality _ _ _ := rfl

/-- The edge at a pair of morphisms. -/
theorem ofFunctor_app_mk₁ (Φ : SmallFamily.{1} × K ⥤ TypeProd) {s t : SmallFamily.{1}} (g : s ⟶ t)
    {k l : K} (f : k ⟶ l) :
    (ofFunctor Φ).app (op ⦋1⦌) (ComposableArrows.mk₁ g, ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (Φ.map (g ×ₘ f)) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The action lies over the smash product. -/
theorem ofFunctor_selfAction_comp_proj
    (hT : ∀ {k l : K} (f : k ⟶ l) b b', σ.map f b = some b' → b ∈ T k → b' ∈ T l) :
    ofFunctor (selfAction M hT) ≫ TypeProd.proj = smashProj smallEnvelope (nerveMap σ) :=
  rfl

/-- An inert morphism of small families hits each member exactly once, and the module colour comes
from the module colour. -/
theorem exists_of_inert {s t : SmallFamily.{1}} {g : s ⟶ t}
    (hg : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ g.hom.hom))
    (c' : Fin (smallIndex.obj t).card) : ∃ c : Fin (smallIndex.obj s).card,
      smallIndex.map g c = some c' ∧ (∀ c₁, smallIndex.map g c₁ = some c' → c₁ = c) ∧
        ((∃ j ∈ (SmallFamily.points t).2, t.obj.obj.index j = c') →
          ∃ j ∈ (SmallFamily.points s).2, s.obj.obj.index j = c) := by
  obtain ⟨ι, hι⟩ := exists_fibre_singleton g.hom.hom hg
  obtain ⟨j', rfl⟩ := t.obj.property.2 c'
  have hj : (SmallFamily.onPoints g).map (ι j') = some j' :=
    ((SmallFamily.onPoints g).mem_fibre _ _).1 ((hι j').symm ▸ List.mem_singleton_self _)
  refine ⟨s.obj.obj.index (ι j'), (smallIndex_map g _).trans (congrArg (Option.map _) hj),
    fun c₁ hc₁ => ?_, fun ⟨j₁, hj₁, hj₁'⟩ => ⟨ι j', ?_, rfl⟩⟩
  · obtain ⟨j, rfl⟩ := s.obj.property.2 c₁
    obtain ⟨j₁, hj₁, hj₁'⟩ := Option.map_eq_some_iff.1 ((smallIndex_map g j).symm.trans hc₁)
    obtain rfl := t.obj.property.1 hj₁'
    exact congrArg _ (List.mem_singleton.1 (hι j₁ ▸ ((SmallFamily.onPoints g).mem_fibre _ _).2 hj₁))
  · obtain rfl := t.obj.property.1 hj₁'
    obtain ⟨l, i, hl, hi, -⟩ := (SmallFamily.onPoints g).exists_fibre_eq hj₁
    have : i ∈ (SmallFamily.onPoints g).fibre j₁ := hl ▸ List.mem_append_right l List.mem_cons_self
    obtain rfl := List.mem_singleton.1 (hι j₁ ▸ this)
    exact hi

/-- **The action of a commutative monoid on its copies is an action.** -/
theorem isPointedAction_selfAction
    (hT : ∀ {k l : K} (f : k ⟶ l) b b', σ.map f b = some b' → b ∈ T k → b' ∈ T l)
    (hT' : ∀ {k l : K} (f : k ⟶ l), ∀ b' ∈ T l, ∃ b ∈ T k, σ.map f b = some b')
    (hT₁ : ∀ k, (T k).Subsingleton) {I : Set ((nerve K) _⦋1⦌)}
    (hI : ∀ {k l : K} (f : k ⟶ l), ComposableArrows.mk₁ f ∈ I → FinPtd.IsInert (σ.map f)) :
    IsPointedAction TypeProd.proj I Set.univ (ofFunctor (selfAction M hT)) := by
  refine ⟨fun e l hl he => ?_, fun s hs l _ => ?_⟩
  · obtain ⟨s, t, g, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨k, k', f, rfl⟩ := ComposableArrows.mk₁_surjective l
    have e : (smallInclusion ≫ nerveMap splitInclusion).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
        ComposableArrows.mk₁ g.hom.hom :=
      nerveMap_app_mk₁ (F := isSmall.ι ⋙ splitInclusion) g
    rw [e] at he
    rw [ofFunctor_app_mk₁]
    refine isCoCartesianEdge_sumMap _ fun i' => Or.inr ?_
    obtain ⟨c, hc, hcu, hcm⟩ := exists_of_inert he (finProdFinEquiv.symm i').1
    obtain ⟨b, hb, hbu⟩ := hI f hl (finProdFinEquiv.symm i').2
    have hi : (pairIndex σ).map (g ×ₘ f) (finProdFinEquiv (c, b)) = some i' :=
      (pairIndex_map_eq_some_iff (g ×ₘ f) _ i').2 (by
        rw [Equiv.symm_apply_apply]
        exact ⟨hc, hb⟩)
    refine ⟨finProdFinEquiv (c, b), hi, ?_, fun a' ha' hne => absurd ?_ hne⟩
    · by_cases h : IsOccupied T (t, k') i'
      · have h' : IsOccupied T (s, k) (finProdFinEquiv (c, b)) := by
          refine (isOccupied_iff c b).2 (h.imp hcm fun hb' => ?_)
          obtain ⟨b₀, hb₀, hb₀'⟩ := hT' f _ hb'
          exact hbu b₀ hb₀' ▸ hb₀
        exact (part_of_isOccupied h').trans (part_of_isOccupied h).symm
      · exact (part_of_not_isOccupied fun h' => h (h'.map hT (g ×ₘ f) hi)).trans
          (part_of_not_isOccupied h).symm
    · obtain ⟨h₁, h₂⟩ := (pairIndex_map_eq_some_iff (g ×ₘ f) a' i').1 ha'
      exact (finProdFinEquiv.symm_apply_eq).1 (Prod.ext (hcu _ h₁) (hbu _ h₂))
  · obtain ⟨k, k', f, rfl⟩ := ComposableArrows.mk₁_surjective l
    have e : (nerve SmallFamily.{1}).σ 0 (nerveEquiv.symm s) = ComposableArrows.mk₁ (𝟙 s) :=
      nerve.σ₀_mk₀_eq s
    rw [e, ofFunctor_app_mk₁]
    refine isCoCartesianEdge_sumMap _ fun i' => ?_
    have hid (c) : smallIndex.map (𝟙 s) c = some c := congrFun (smallIndex.map_id s) c
    by_cases hb' : (finProdFinEquiv.symm i').2 ∈ T k'
    · obtain ⟨b, hb, hbb⟩ := hT' f _ hb'
      refine Or.inr ⟨finProdFinEquiv ((finProdFinEquiv.symm i').1, b),
        (pairIndex_map_eq_some_iff (𝟙 s ×ₘ f) _ i').2 (by
          rw [Equiv.symm_apply_apply]
          exact ⟨hid _, hbb⟩), (part_of_isOccupied ((isOccupied_iff _ b).2 (Or.inr hb))).trans
            (part_of_isOccupied (x := (s, k')) (Or.inr hb')).symm, fun a' ha' hne =>
              part_of_not_isOccupied fun h => hne ?_⟩
      obtain ⟨h₁, -⟩ := (pairIndex_map_eq_some_iff (𝟙 s ×ₘ f) a' i').1 ha'
      obtain ⟨j, hj, -⟩ | h := h
      · exact absurd hj (hs j)
      · exact (finProdFinEquiv.symm_apply_eq).1 (Prod.ext
          (Option.some.inj ((hid _).symm.trans h₁)) (hT₁ k h hb))
    · refine Or.inl (part_of_not_isOccupied fun h => ?_)
      obtain ⟨j, hj, -⟩ | h := h
      exacts [hs j hj, hb' h]

/-- At the module colour the pairs are the indices. -/
theorem sectR_pairIndex (σ : K ⥤ FinPtd.{1}) :
    Prod.sectR smallModule K ⋙ pairIndex σ = σ :=
  NerveCone.nerveMap_injective (Eq.trans rfl (moduleInclusion_comp_smashProj (nerveMap σ)))

/-- At the module colour the action has the copies as values. -/
theorem atModule_selfAction
    (hT : ∀ {k l : K} (f : k ⟶ l) b b', σ.map f b = some b' → b ∈ T k → b' ∈ T l) :
    atModule K ≫ ofFunctor (selfAction M hT) = nerveMap (copies M σ) := by
  have h (k : K) (i) : part M T (smallModule, k) i = ⊤ := by
    refine part_of_isOccupied (Or.inl ⟨(0 : Fin 1), Set.mem_univ _, ?_⟩)
    exact Subsingleton.elim (α := Fin 1) _ _
  have key : ∀ (σ' : K ⥤ FinPtd.{1}) (N N' : ∀ k, Fin (σ'.obj k).card → AddSubmonoid M)
      (_ : ∀ k i, N k i = N' k i) (hN hN'), sums σ' N hN = sums σ' N' hN' := by
    intro σ' N N' h hN hN'
    obtain rfl : N = N' := funext fun k => funext (h k)
    rfl
  refine Eq.trans (b := nerveMap (copies M (Prod.sectR smallModule K ⋙ pairIndex σ))) ?_
    (by rw [sectR_pairIndex])
  exact congrArg nerveMap (key (Prod.sectR smallModule K ⋙ pairIndex σ)
    (fun k => part M T (smallModule, k)) (fun _ _ => ⊤) h
      (fun f => part_le M hT (𝟙 smallModule ×ₘ f)) fun _ _ _ _ => le_rfl)

end FurtherNotions.SetEndomorphisms

end
