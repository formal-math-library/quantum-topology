import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CollageStage
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.JoinChains

/-!
# Values on the inert arrows into a cell

Over a simplex of discs, the values a stage prescribes on the boundary of its joins with inert
arrows are a section on the chains missing an object of the simplex, which extends to all chains
since the inert arrows keeping a point have weakly contractible nerve.

## Main results

* `Canon.PartialGrid.exists_cellSection`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open scoped CategoryTheory.Join

universe u

namespace Canon

theorem RelativeNerve.lastValue_sectionEquiv {I : Type} [SmallCategory I] {F : I ⥤ SSet.{u}}
    {X : SSet.{0}} {p : X ⟶ nerve I} (t : NerveSection p F) {m : SimplexCategoryᵒᵖ} (x : X.obj m)
    (h : (((RelativeNerve.sectionEquiv t).1.app m ⟨x⟩).base.obj (Fin.last m.unop.len)) =
      (NerveSection.chain p x).right) :
    RelativeNerve.lastValue ((RelativeNerve.sectionEquiv t).1.app m ⟨x⟩) h = t.app x :=
  congrArg (fun s : NerveSection p F ↦ s.app x) (RelativeNerve.sectionEquiv.symm_apply_apply t)

namespace InertLimit

open RelativeExtension (missingRight)

variable {E : Type} [SmallCategory E] {k : ℕ}

theorem exists_left_of_unreverseJoin {x : Fin (k + 1) ⋆ E} {i : Fin (k + 1)}
    (h : (unreverseJoin E k).obj (op x) = .right i) : x = .left i.rev := by
  rcases x with j | U
  · obtain rfl : j.rev = i := Join.right.inj h
    rw [Fin.rev_rev]
  · exact nomatch h

theorem opChain_unreverseJoin_mem {m : SimplexCategoryᵒᵖ}
    (x : (missingChains k E : SSet.{0}).obj m) :
    (opChain (x.1 : ComposableArrows (Fin (k + 1) ⋆ E) m.unop.len) ⋙ unreverseJoin E k :
      ComposableArrows _ m.unop.len) ∈ (missingRight k Eᵒᵖ).obj m :=
  x.2.elim fun i hi ↦ ⟨i.rev, fun j e ↦ hi j.rev
    ((exists_left_of_unreverseJoin e).trans (by rw [Fin.rev_rev]))⟩

theorem reverseChain_reverseJoin_mem {m : SimplexCategoryᵒᵖ}
    (d : (missingRight k Eᵒᵖ : SSet.{0}).obj m) :
    (reverseChain ((d.1 : ComposableArrows (Eᵒᵖ ⋆ Fin (k + 1)) m.unop.len) ⋙ reverseJoin E k) :
      ComposableArrows _ m.unop.len) ∈ (missingChains k E).obj m :=
  d.2.elim fun i hi ↦ ⟨i.rev, fun j e ↦ hi j.rev (by
    have h : ∀ {x : Eᵒᵖ ⋆ Fin (k + 1)}, ((reverseJoin E k).obj x).unop = .left i.rev →
        x = .right i := fun {x} h ↦ by
      rcases x with U | l
      · exact nomatch h
      · exact congrArg Join.right (Fin.rev_inj.1 (Join.left.inj h))
    exact h e)⟩

variable {W : SSet.{u}}

/-- A map on the chains missing an object on the right, read backwards. -/
def unrevChains (M : SSet.uliftFunctor.{u, 0}.obj (missingRight k Eᵒᵖ : SSet.{0}) ⟶ W.op) :
    SSet.uliftFunctor.{u, 0}.obj (missingChains k E : SSet.{0}) ⟶ W where
  app m := ↾fun x ↦ SSet.opObjEquiv (M.app m ⟨⟨_, opChain_unreverseJoin_mem x.down⟩⟩)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    let g' : m ⟶ m' := (SimplexCategory.rev.map g.unop).op
    have hg : SimplexCategory.rev.map g'.unop = g.unop := SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ (Fin.rev_rev _).trans
        (congrArg g.unop.toOrderHom (Fin.rev_rev i))))
    have h := congrArg SSet.opObjEquiv
      (NatTrans.naturality_apply M g' ⟨⟨_, opChain_unreverseJoin_mem x.down⟩⟩)
    rw [SSet.op_map, Equiv.apply_symm_apply, hg] at h
    refine Eq.trans ?_ h
    show SSet.opObjEquiv (M.app m' ⟨⟨_, _⟩⟩) = _
    refine congrArg (fun y ↦ SSet.opObjEquiv (M.app m' y)) (congrArg ULift.up (Subtype.ext ?_))
    exact congrArg (fun c ↦ c ⋙ unreverseJoin E k) (opChain_map g x.down.1)

theorem unrevChains_reverseChain
    (M : SSet.uliftFunctor.{u, 0}.obj (missingRight k Eᵒᵖ : SSet.{0}) ⟶ W.op)
    {m : SimplexCategoryᵒᵖ} (d : (missingRight k Eᵒᵖ : SSet.{0}).obj m) :
    SSet.opObjEquiv.symm ((unrevChains M).app m ⟨⟨_, reverseChain_reverseJoin_mem d⟩⟩) =
      M.app m ⟨d⟩ := by
  refine (Equiv.symm_apply_apply _ _).trans ?_
  refine congrArg (fun y ↦ M.app m y) (congrArg ULift.up (Subtype.ext ?_))
  let c : ComposableArrows (Eᵒᵖ ⋆ Fin (k + 1)) m.unop.len := d.1
  show opChain (reverseChain (c ⋙ reverseJoin E k)) ⋙ unreverseJoin E k = c
  rw [opChain_reverseChain]
  exact congrArg (fun F ↦ c ⋙ F) (reverseJoin_unreverseJoin E k)

variable {ω : ComposableArrows SegalGamma k} {H : E ⥤ Under ω.right}

/-- The maps under legs are inert. -/
theorem isInert_map_leg (hH : ∀ U, SegalGamma.IsInert (H.obj U).hom)
    (e : ComposableArrows (Fin (k + 1) ⋆ E) 1) (he : IsLeg e) :
    SegalGamma.IsInert ((joinFunctor ω H).map e.hom) := by
  have key : ∀ {x y : Fin (k + 1) ⋆ E} (f : x ⟶ y) {U : E}, y = .right U →
      (x = .left (Fin.last k) ∨ ∃ V, x = .right V) →
        SegalGamma.IsInert ((joinFunctor ω H).map f) := by
    rintro x y f U rfl (rfl | ⟨V, rfl⟩)
    · show SegalGamma.IsInert (ω.map (homOfLE (Fin.le_last (Fin.last k))) ≫ (H.obj U).hom)
      rw [show homOfLE (Fin.le_last (Fin.last k)) = 𝟙 _ from rfl, ω.map_id, Category.id_comp]
      exact hH U
    · refine (hH V).of_comp ?_
      show SegalGamma.IsInert ((H.obj V).hom ≫ (H.map f.down).right)
      rw [Under.w]
      exact hH U
  obtain ⟨U, h₁, h₀⟩ := he
  exact key e.hom h₁ h₀

variable (H' : E ⥤ Under ω.right) (S : SymmetricMonoidalQuasicategory.{u})

/-- Values on the chains missing an object on the right, lying over the joined chain and sending
legs to coCartesian edges, extend to all chains, legs still going to coCartesian edges. -/
theorem exists_extension_missingRight (hH : ∀ U, SegalGamma.IsInert (H'.obj U).hom)
    (hE : ∀ t : Fin ω.right.card, IsWeakEquivalence (terminal.from
      (nerve (ObjectProperty.FullSubcategory fun U : E ↦ (H'.obj U).hom.toFun t ≠ none))))
    (M : SSet.uliftFunctor.{u, 0}.obj (missingRight k Eᵒᵖ : SSet.{0}) ⟶
      (relativeNerve S.diagram).op)
    (hbase : ∀ {m : SimplexCategoryᵒᵖ} (d : (missingRight k Eᵒᵖ : SSet.{0}).obj m),
      (RelativeNerve.reversedBase S.diagram).app m (M.app m ⟨d⟩) =
        ⟨(d.1 : ComposableArrows (Eᵒᵖ ⋆ Fin (k + 1)) m.unop.len) ⋙ reverseJoin E k ⋙
          (joinFunctor ω H').op⟩)
    (hlegs : ∀ e : (missingChains k E : SSet.{0}) _⦋1⦌, IsLeg e.1 →
      RelativeNerve.IsCocartesianEdge ((unrevChains M).app _ ⟨e⟩)) :
    ∃ N : SSet.uliftFunctor.{u, 0}.obj (nerve (Eᵒᵖ ⋆ Fin (k + 1))) ⟶
        (relativeNerve S.diagram).op,
      (∀ {m : SimplexCategoryᵒᵖ} (d : (missingRight k Eᵒᵖ : SSet.{0}).obj m),
        N.app m ⟨d.1⟩ = M.app m ⟨d⟩) ∧
      (∀ {m : SimplexCategoryᵒᵖ} (c : ComposableArrows (Eᵒᵖ ⋆ Fin (k + 1)) m.unop.len),
        (RelativeNerve.reversedBase S.diagram).app m (N.app m ⟨c⟩) =
          ⟨c ⋙ reverseJoin E k ⋙ (joinFunctor ω H').op⟩) ∧
      ∀ d : ComposableArrows (Eᵒᵖ ⋆ Fin (k + 1)) 1, (∃ U, d.obj 0 = .left (op U)) →
        d.obj 1 = .right 0 →
          RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (N.app (op ⦋1⦌) ⟨d⟩)) := by
  let G := joinFunctor ω H'
  let T := unrevChains M
  have hT : ∀ m (x : (SSet.uliftFunctor.{u, 0}.obj (missingChains k E : SSet.{0})).obj m),
      (T.app m x).base = NerveSection.chain ((missingChains k E).ι ≫ nerveMap G) x.down := by
    intro m ⟨x⟩
    let c : ComposableArrows (Fin (k + 1) ⋆ E) m.unop.len := x.1
    have h := congrArg (fun w ↦ reverseChain w.down) (hbase ⟨_, opChain_unreverseJoin_mem x⟩)
    refine ((reverseChain_opChain _).symm.trans h).trans ?_
    show reverseChain (opChain c ⋙ (unreverseJoin E k ⋙ reverseJoin E k) ⋙ G.op) = c ⋙ G
    rw [unreverseJoin_reverseJoin, Functor.id_comp]
    exact reverseChain_opChain (c ⋙ G)
  let s := RelativeNerve.sectionEquiv.symm ⟨T, hT⟩
  obtain ⟨t, ht, htl⟩ := exists_extension ω H' S hH hE s fun e he ↦
    (RelativeNerve.isEquivalenceEdge_lastValue_iff (T.app _ ⟨e⟩) _).2 (hlegs e he)
  let σ := (RelativeNerve.sectionEquiv t).1
  have hσ : ∀ {m : SimplexCategoryᵒᵖ} (x : (missingChains k E : SSet.{0}).obj m),
      σ.app m ⟨x.1⟩ = T.app m ⟨x⟩ := by
    intro m x
    have h := congrArg (fun w ↦ w.1.app m ⟨x⟩)
      (RelativeNerve.sectionEquiv.apply_symm_apply ⟨T, hT⟩)
    refine Eq.trans ?_ h
    refine RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    exact congrArg ((S.diagram.map _).app _)
      (ht ((missingChains k E : SSet.{0}).map (RelativeNerve.initialSegment j).op x))
  have hσbase : σ ≫ RelativeNerve.baseNerve S.diagram =
      SSet.uliftFunctor.{u, 0}.map (nerveMap G) :=
    by
    refine SSet.hom_ext fun m ↦ ?_
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact congrArg ULift.up ((RelativeNerve.sectionEquiv t).2 m x)
  refine ⟨SSet.uliftFunctor.{u, 0}.map (nerveMap (reverseJoin E k)) ≫ revMap σ, fun {m} d ↦ ?_,
    fun {m} c ↦ ?_, fun d hU hd₁ ↦ ?_⟩
  · exact (congrArg SSet.opObjEquiv.symm (hσ ⟨_, reverseChain_reverseJoin_mem d⟩)).trans
      (unrevChains_reverseChain M d)
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (RelativeNerve.revMap_reversedBase G σ hσbase) m) ⟨c ⋙ reverseJoin E k⟩
  · obtain ⟨U, hU⟩ := hU
    let x : ComposableArrows (Fin (k + 1) ⋆ E) 1 := reverseChain (d ⋙ reverseJoin E k)
    show RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (SSet.opObjEquiv.symm (σ.app _ ⟨x⟩)))
    rw [Equiv.apply_symm_apply]
    refine (RelativeNerve.isEquivalenceEdge_lastValue_iff _
      (Functor.congr_obj ((RelativeNerve.sectionEquiv t).2 (op ⦋1⦌) ⟨x⟩) _)).1 ?_
    rw [RelativeNerve.lastValue_sectionEquiv t (m := op ⦋1⦌) x]
    exact htl x ⟨U, congrArg (fun w ↦ ((reverseJoin E k).obj w).unop) hU, Or.inl
      ((congrArg (fun w ↦ ((reverseJoin E k).obj w).unop) hd₁).trans
        (congrArg Join.left (Fin.rev_zero k)))⟩

end InertLimit

/-- Boundary values pulled back along a map. -/
def RelativeJoin.Boundary.comap {K K' Y : SSet.{u}} {k : ℕ} (i : K' ⟶ K)
    (bd : RelativeJoin.Boundary K Y k) : RelativeJoin.Boundary K' Y k where
  val κ y hy := bd.val (i.app _ κ) y hy
  val_comp κ y hy g := bd.val_comp (i.app _ κ) y hy g
  val_map f κ y hy := (congrArg (fun w ↦ bd.val w y hy) (NatTrans.naturality_apply i f.op κ)).trans
    (bd.val_map f _ y hy)

namespace PartialGrid

open RelativeExtension RelativeJoin InertLimit

variable {n k : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- The edge from the vertex on the left to the first one on the right. -/
def legEdge (k : ℕ) : ⦋1⦌ ⟶ joinObj k ⦋0⦌ :=
  SimplexCategory.mkOfLe (RelativeJoin.left (0 : Fin 1)) (RelativeJoin.right 0)
    (RelativeJoin.left_le_right _ _)

variable {Ψ : SSet.uliftFunctor.{u, 0}.obj (nerve (PartialGrid n)ᵒᵖ) ⟶ valueSpace S}
  {Φ : Stage n S k} (hΦ : IsStage Ψ Φ)
  (hΨ : ∀ τ : (nerve (PartialGrid n)ᵒᵖ) _⦋1⦌,
    SegalGamma.IsInert ((occupied n).map (τ : ComposableArrows (PartialGrid n)ᵒᵖ 1).hom.unop) →
      RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (Ψ.app _ ⟨τ⟩)))

include hΦ hΨ in
/-- The value at an edge from a partial grid with an inert map is coCartesian. -/
theorem isCocartesianEdge_valAt (σ : (upCollage.{u} n) _⦋1⦌) (hs : Short (IsUpGrid.{u} n) k σ)
    (h₀ : IsUpGrid.{u} n ((upCollage.{u} n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op σ))
    (h₁ : k = 0 →
      IsUpGrid.{u} n ((upCollage.{u} n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op σ))
    (hinert : SegalGamma.IsInert
      ((collageBase n).app _ σ.down : ComposableArrows SegalGammaᵒᵖ 1).hom.unop) :
    RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (Φ.valAt σ hs)) := by
  obtain ⟨e⟩ := σ
  by_cases hg : IsUpGrid.{u} n ((upCollage.{u} n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ⟨e⟩)
  · obtain ⟨τ, rfl⟩ := exists_gridsIncl e fun l ↦ by
      obtain rfl | rfl : l = 0 ∨ l = 1 := Fin.exists_fin_two.1 ⟨l, rfl⟩
      exacts [h₀, hg]
    rw [hΦ.onGrids τ hs]
    refine hΨ τ ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (gridsIncl_collageBase n) _) τ
    change (collageBase n).app _ ((gridsIncl n).app _ τ) = _ at h
    rw [h] at hinert
    exact hinert
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun hk ↦ hg (h₁ hk)
    exact hΦ.legs e hs hk ⟨h₀, not_not.1 hg, hinert⟩

/-- The vertices of a face on the left are partial grids. -/
theorem isUpGrid_of_left {ρ : (upCollage.{u} n) _⦋k⦌} {a b : SimplexCategory}
    (κ : (overSimplex (IsUpGrid.{u} n) ρ : SSet.{u}).obj (op a)) (y : b ⟶ joinObj k a)
    {l : Fin (b.len + 1)} {j : Fin (a.len + 1)} (hl : y.toOrderHom l = RelativeJoin.left j) :
    IsUpGrid.{u} n ((upCollage.{u} n).map (SimplexCategory.const ⦋0⦌ b l).op
      ((upCollage.{u} n).map y.op κ.1)) := by
  refine (congrArg (IsUpGrid.{u} n) ((map_op_map_op (X := upCollage.{u} n)
    (SimplexCategory.const ⦋0⦌ b l) y κ.1).trans ?_)).mpr (κ.2.2 j)
  refine congrArg (fun φ : ⦋0⦌ ⟶ joinObj k a ↦ (upCollage.{u} n).map φ.op κ.1) ?_
  exact (SimplexCategory.const_comp _ _ _).trans (congrArg _ hl)

/-- An edge starting on the left is short. -/
theorem short_face_edge {ρ : (upCollage.{u} n) _⦋k⦌} {a : SimplexCategory}
    (κ : (overSimplex (IsUpGrid.{u} n) ρ : SSet.{u}).obj (op a)) (y : ⦋1⦌ ⟶ joinObj k a)
    {i : Fin (a.len + 1)} (h₀ : y.toOrderHom 0 = RelativeJoin.left i)
    (hzero : k = 0 → ∃ j, y.toOrderHom 1 = RelativeJoin.left j) :
    Short (IsUpGrid.{u} n) k ((upCollage.{u} n).map y.op κ.1) := fun l hl ↦ by
  obtain rfl | rfl : l = 0 ∨ l = 1 := Fin.exists_fin_two.1 ⟨l, rfl⟩
  · exact isUpGrid_of_left κ y h₀
  · obtain ⟨j, hj⟩ := hzero (by change 1 + k ≤ 1 at hl; omega)
    exact isUpGrid_of_left κ y hj

include hΦ hΨ in
/-- The value at an edge of a cell with an inert map and starting at a partial grid is
coCartesian. -/
theorem isCocartesianEdge_cellBoundary {ρ : (upCollage.{u} n) _⦋k⦌} {a : SimplexCategory}
    (κ : (overSimplex (IsUpGrid.{u} n) ρ : SSet.{u}).obj (op a)) (y : ⦋1⦌ ⟶ joinObj k a)
    (hy : MissesRight y) {i : Fin (a.len + 1)} (h₀ : y.toOrderHom 0 = RelativeJoin.left i)
    (h₁ : y.toOrderHom 1 = RelativeJoin.right 0 ∨ ∃ j, y.toOrderHom 1 = RelativeJoin.left j)
    (hinert : SegalGamma.IsInert ((collageBase n).app _
      ((upCollage.{u} n).map y.op κ.1).down : ComposableArrows SegalGammaᵒᵖ 1).hom.unop) :
    RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv ((cellBoundary Φ ρ).val κ y hy)) := by
  have hzero : k = 0 → ∃ j, y.toOrderHom 1 = RelativeJoin.left j := fun hk ↦
    h₁.resolve_left fun h ↦ hy.elim fun r hr ↦ hr 1 (by
      rw [h]
      exact congrArg RelativeJoin.right (Fin.ext (by omega)))
  have hs := short_face_edge κ y h₀ hzero
  let x := joinEl (toPoint.{u} n) (IsUpGrid.{u} n) ρ κ
  let x' := (over (toPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).map y.op x
  have e : under x' = (upCollage.{u} n).map y.op κ.1 := rfl
  have hs' : Short (IsUpGrid.{u} n) k (under x') := e ▸ hs
  have v₀ : (cellBoundary Φ ρ).val κ y hy =
      missValue Φ x (short_join κ) y (missed_of_missesRight hy) := rfl
  have v₁ : missValue Φ x (short_join κ) y (missed_of_missesRight hy) =
      Φ.val ⟨PUnit.unit⟩ x' hs' :=
    missValue_of_short (missed_of_missesRight hy) hs'
  have hval : (cellBoundary Φ ρ).val κ y hy = Φ.valAt ((upCollage.{u} n).map y.op κ.1) hs :=
    v₀.trans (v₁.trans ((Φ.val_eq_valAt _ hs').trans (Φ.valAt_congr e hs' hs)))
  rw [hval]
  exact isCocartesianEdge_valAt hΦ hΨ _ hs (isUpGrid_of_left κ y h₀)
    (fun hk ↦ (hzero hk).elim fun j hj ↦ isUpGrid_of_left κ y hj) hinert

include hΦ in
/-- Values of a stage on the chains missing an object of a cell lie over the joined chain. -/
theorem base_missingRight {C : Type} [SmallCategory C] (ρ : (upCollage.{u} n) _⦋k⦌)
    (i : SSet.uliftFunctor.{u, 0}.obj (nerve C) ⟶ (overSimplex (IsUpGrid.{u} n) ρ : SSet.{u}))
    (G : C ⋆ Fin (k + 1) ⥤ SegalGammaᵒᵖ)
    (hbase : ∀ {a : SimplexCategory} (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a)),
      (collageBase n).app _ (i.app (op a) κ).1.down =
        (((joinChain k _).app (op a) κ).down : ComposableArrows _ _) ⋙ G)
    (hρ : Join.inclRight C (Fin (k + 1)) ⋙ G =
      ((collageBase n).app (op ⦋k⦌) ρ.down : ComposableArrows SegalGammaᵒᵖ k))
    (M : SSet.uliftFunctor.{u, 0}.obj (missingRight k C : SSet.{0}) ⟶ valueSpace S)
    (hM : ∀ {a b : SimplexCategory} (κ : (SSet.uliftFunctor.{u, 0}.obj (nerve C)).obj (op a))
      (y : b ⟶ joinObj k a) (hy : MissesRight y) (hm : _),
        M.app (op b) ⟨⟨joinFace κ y, hm⟩⟩ = (cellBoundary Φ ρ).val (i.app _ κ) y hy)
    (hM' : ∀ {b : SimplexCategory} (s : b ⟶ ⦋k⦌) (hs : _) (hm : _),
        M.app (op b) ⟨⟨s.toOrderHom.monotone.functor ⋙ Join.inclRight C (Fin (k + 1)), hm⟩⟩ =
          topValue Φ ρ s hs)
    {m : SimplexCategoryᵒᵖ} (d : (missingRight k C : SSet.{0}).obj m) :
    (RelativeNerve.reversedBase S.diagram).app m (M.app m ⟨d⟩) =
      ⟨(d.1 : ComposableArrows _ m.unop.len) ⋙ G⟩ := by
  obtain ⟨b⟩ := m
  obtain ⟨d, hd⟩ := d
  obtain ⟨κ, y, hy, rfl⟩ | ⟨s, hs, rfl⟩ := exists_joinChain_or_right.{u} (b := b) d hd
  · rw [hM κ y hy hd]
    refine (hΦ.base_cellBoundary (i.app (op b) κ) y hy).trans (congrArg ULift.up ?_)
    refine (NatTrans.naturality_apply (collageBase n) y.op (i.app (op b) κ).1.down).trans ?_
    exact congrArg (fun c ↦ (nerve SegalGammaᵒᵖ).map y.op c) (hbase κ)
  · rw [hM' s hs hd]
    refine (hΦ.base_topValue ρ s hs).trans (congrArg ULift.up ?_)
    refine (NatTrans.naturality_apply (collageBase n) s.op ρ.down).trans ?_
    rw [← hρ]
    rfl

include hΦ hΨ in
/-- Legs of a cell have coCartesian values. -/
theorem isCocartesianEdge_leg (ρ : (upCollage.{u} n) _⦋k⦌)
    (i : SSet.uliftFunctor.{u, 0}.obj (nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ) ⟶
      (overSimplex (IsUpGrid.{u} n) ρ : SSet.{u}))
    (hbase : ∀ {a : SimplexCategory}
      (κ : (SSet.uliftFunctor.{u, 0}.obj
        (nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ)).obj (op a)),
      (collageBase n).app _ (i.app (op a) κ).1.down =
        (((joinChain k _).app (op a) κ).down : ComposableArrows _ _) ⋙ cellBase (chainBelow ρ))
    (M : SSet.uliftFunctor.{u, 0}.obj
      (missingRight k (InertArrows n (chainBelow ρ).right)ᵒᵖ : SSet.{0}) ⟶ valueSpace S)
    (hM : ∀ {a b : SimplexCategory}
      (κ : (SSet.uliftFunctor.{u, 0}.obj
        (nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ)).obj (op a))
      (y : b ⟶ joinObj k a) (hy : MissesRight y) (hm : _),
        M.app (op b) ⟨⟨joinFace κ y, hm⟩⟩ = (cellBoundary Φ ρ).val (i.app _ κ) y hy)
    (e : (missingChains k (InertArrows n (chainBelow ρ).right) : SSet.{0}) _⦋1⦌)
    (he : IsLeg e.1) :
    RelativeNerve.IsCocartesianEdge ((unrevChains M).app _ ⟨e⟩) := by
  let E := InertArrows n (chainBelow ρ).right
  let G := InertLimit.joinFunctor (chainBelow ρ) (inertUnderFunctor (n := n) (chainBelow ρ).right)
  let e₀ : ComposableArrows (Fin (k + 1) ⋆ E) 1 := e.1
  let d : ComposableArrows (Eᵒᵖ ⋆ Fin (k + 1)) 1 := opChain e₀ ⋙ unreverseJoin E k
  have hd : d ∈ (missingRight k Eᵒᵖ).obj (op ⦋1⦌) := opChain_unreverseJoin_mem e
  show RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (M.app _ ⟨⟨d, hd⟩⟩))
  obtain ⟨U, hU, hV⟩ := he
  have hd₀ : d.obj 0 = .left (op U) := congrArg (fun x ↦ (unreverseJoin E k).obj (op x)) hU
  have hd₁ : d.obj 1 = .right 0 ∨ ∃ V, d.obj 1 = .left (op V) := hV.imp
    (fun h ↦ by
      have e₁ : (unreverseJoin E k).obj (op (.left (Fin.last k))) = .right 0 :=
        congrArg Join.right (Fin.rev_last k)
      exact (congrArg (fun x ↦ (unreverseJoin E k).obj (op x)) h).trans e₁)
    (fun ⟨V, h⟩ ↦ ⟨V, congrArg (fun x ↦ (unreverseJoin E k).obj (op x)) h⟩)
  obtain ⟨κ, y, hy, hκ⟩ | ⟨s', hs', hκ⟩ := exists_joinChain_or_right.{u} (b := ⦋1⦌) d hd
  · have hl : ∀ (l : Fin 2), (∃ V, d.obj l = .left V) →
        ∃ j, y.toOrderHom l = RelativeJoin.left j := fun l ⟨V, hV⟩ ↦ by
      obtain hj | ⟨j, hj⟩ := exists_left_or_right (y.toOrderHom l)
      · exact hj
      · rw [← hκ, joinFace_obj_right κ y hj] at hV
        exact nomatch hV
    obtain ⟨i₀, hi₀⟩ := hl 0 ⟨_, hd₀⟩
    have hy₁ : y.toOrderHom 1 = RelativeJoin.right 0 ∨
        ∃ j, y.toOrderHom 1 = RelativeJoin.left j := hd₁.imp (fun h ↦ by
      obtain ⟨j, hj⟩ | ⟨j, hj⟩ := exists_left_or_right (y.toOrderHom 1)
      · rw [← hκ, joinFace_obj_left κ y hj] at h
        exact nomatch h
      · rw [← hκ, joinFace_obj_right κ y hj] at h
        rw [hj, Join.right.inj h]) fun ⟨V, h⟩ ↦ hl 1 ⟨_, h⟩
    have hval : M.app (op ⦋1⦌) ⟨⟨d, hd⟩⟩ = (cellBoundary Φ ρ).val (i.app _ κ) y hy := by
      refine Eq.trans ?_ (hM κ y hy (hκ ▸ hd))
      exact congrArg (fun x ↦ M.app _ x) (congrArg ULift.up (Subtype.ext hκ.symm))
    rw [hval]
    refine isCocartesianEdge_cellBoundary hΦ hΨ _ y hy hi₀ hy₁ ?_
    have hb : (collageBase n).app _ ((upCollage.{u} n).map y.op (i.app _ κ).1).down =
        opChain (e₀ ⋙ G) := by
      refine (NatTrans.naturality_apply (collageBase n) y.op (i.app _ κ).1.down).trans ?_
      refine (congrArg (fun c ↦ (nerve SegalGammaᵒᵖ).map y.op c) (hbase κ)).trans ?_
      show joinFace κ y ⋙ cellBase (chainBelow ρ) = _
      rw [hκ]
      show opChain e₀ ⋙ (unreverseJoin E k ⋙ reverseJoin E k) ⋙ G.op = _
      rw [unreverseJoin_reverseJoin]
      rfl
    rw [hb]
    exact isInert_map_leg (fun U ↦ U.2) e₀ ⟨U, hU, hV⟩
  · have h := congrArg (fun c : ComposableArrows (Eᵒᵖ ⋆ Fin (k + 1)) 1 ↦ c.obj 0) hκ
    exact nomatch hd₀.symm.trans h

include hΦ hΨ in
/-- **The values of a stage on the inert arrows into a cell.** -/
theorem exists_cellSection (ρ : (upCollage.{u} n) _⦋k⦌)
    (i : SSet.uliftFunctor.{u, 0}.obj (nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ) ⟶
      (overSimplex (IsUpGrid.{u} n) ρ : SSet.{u}))
    (hbase : ∀ {a : SimplexCategoryᵒᵖ}
      (κ : (SSet.uliftFunctor.{u, 0}.obj
        (nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ)).obj a),
      (collageBase n).app (op (joinObj k a.unop)) (i.app a κ).1.down =
        (((joinChain k _).app a κ).down : ComposableArrows _ (joinObj k a.unop).len) ⋙
          cellBase (chainBelow ρ)) :
    ∃ (h : SSet.uliftFunctor.{u, 0}.obj (nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ) ⟶
        joinShift k (valueSpace S)) (z : (valueSpace S) _⦋k⦌),
      (∀ {a b : SimplexCategory}
        (κ : (SSet.uliftFunctor.{u, 0}.obj
          (nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ)).obj (op a))
        (y : b ⟶ joinObj k a) (hy : MissesRight y),
        (valueSpace S).map y.op (h.app (op a) κ) =
          (cellBoundary Φ ρ).val (i.app (op a) κ) y hy) ∧
      (∀ {a : SimplexCategory}
        (κ : (SSet.uliftFunctor.{u, 0}.obj
          (nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ)).obj (op a)),
        (valueSpace S).map (rightIncl k a).op (h.app (op a) κ) = z) ∧
      (∀ {b : SimplexCategory} (s : b ⟶ ⦋k⦌) (hs : ∃ j, ∀ l, s.toOrderHom l ≠ j),
        (valueSpace S).map s.op z = topValue Φ ρ s hs) ∧
      (∀ {a : SimplexCategory}
        (κ : (SSet.uliftFunctor.{u, 0}.obj
          (nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ)).obj (op a)),
        (RelativeNerve.reversedBase S.diagram).app _ (h.app (op a) κ) =
          ⟨(collageBase n).app _ (i.app (op a) κ).1.down⟩) ∧
      (RelativeNerve.reversedBase S.diagram).app _ z = ⟨(collageBase n).app _ ρ.down⟩ ∧
      ∀ U : (SSet.uliftFunctor.{u, 0}.obj
          (nerve (InertArrows n (chainBelow ρ).right)ᵒᵖ)) _⦋0⦌,
        RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv
          ((valueSpace S).map (legEdge k).op (h.app (op ⦋0⦌) U))) := by
  let ω := chainBelow ρ
  let E := InertArrows n ω.right
  let K := SSet.uliftFunctor.{u, 0}.obj (nerve Eᵒᵖ)
  let bd : Boundary K (valueSpace S) k := (cellBoundary Φ ρ).comap i
  have hρ : Join.inclRight Eᵒᵖ (Fin (k + 1)) ⋙ cellBase ω =
      ((collageBase n).app (op ⦋k⦌) ρ.down : ComposableArrows SegalGammaᵒᵖ k) := by
    refine Eq.trans ?_ (opChain_reverseChain _)
    exact rfl
  obtain ⟨M, hM, hM'⟩ := exists_hom_missingRight bd (fun {b} s hs ↦ topValue Φ ρ s hs)
    (fun g s h h' ↦ topValue_comp Φ ρ g s h)
    (fun κ s hs hm ↦ cellBoundary_rightIncl Φ ρ (i.app _ κ) s hs hm)
  obtain ⟨N, hN, hNbase, hNlegs⟩ := InertLimit.exists_extension_missingRight
    (inertUnderFunctor (n := n) ω.right) S (fun U ↦ U.2)
    (fun t ↦ isWeakEquivalence_keptArrows n ω.right t) M
    (fun d ↦ base_missingRight hΦ ρ i (cellBase ω) (fun κ ↦ hbase (a := op _) κ) hρ M hM hM' d)
    (fun e he ↦ isCocartesianEdge_leg hΦ hΨ ρ i (fun κ ↦ hbase (a := op _) κ) M hM e he)
  let h : K ⟶ joinShift k (valueSpace S) := joinChain k _ ≫ Functor.whiskerLeft _ N
  let z : (valueSpace S) _⦋k⦌ := N.app _ ⟨Join.inclRight Eᵒᵖ (Fin (k + 1))⟩
  have hh : ∀ {a b : SimplexCategory} (κ : K.obj (op a)) (y : b ⟶ joinObj k a),
      (valueSpace S).map y.op (h.app (op a) κ) = N.app (op b) ⟨joinFace κ y⟩ := fun κ y ↦
    (NatTrans.naturality_apply N y.op _).symm
  refine ⟨h, z, fun {a b} κ y hy ↦ ?_, fun {a} κ ↦ ?_, fun {b} s hs ↦ ?_, fun {a} κ ↦ ?_, ?_,
    fun U ↦ ?_⟩
  · rw [hh κ y]
    exact (hN ⟨_, joinFace_mem_missingRight κ y hy⟩).trans
      (hM κ y hy (joinFace_mem_missingRight κ y hy))
  · rw [hh κ, joinFace_rightIncl]
  · refine (NatTrans.naturality_apply N s.op ⟨Join.inclRight Eᵒᵖ (Fin (k + 1))⟩).symm.trans ?_
    have hm : (s.toOrderHom.monotone.functor ⋙ Join.inclRight Eᵒᵖ (Fin (k + 1)) :
        ComposableArrows _ b.len) ∈ (missingRight k Eᵒᵖ).obj (op b) :=
      hs.imp fun j hj l e ↦ hj l (Join.right.inj e)
    exact (hN ⟨_, hm⟩).trans (hM' s hs hm)
  · refine (hNbase (m := op (joinObj k a)) _).trans (congrArg ULift.up ?_)
    exact (hbase (a := op a) κ).symm
  · exact (hNbase (m := op ⦋k⦌) _).trans (congrArg ULift.up hρ)
  · rw [hh U (legEdge k)]
    exact hNlegs (joinFace U (legEdge k))
      ⟨((chainOf U).obj 0).unop, joinFace_obj_left U (legEdge k) (i := 0) rfl⟩
      (joinFace_obj_right U (legEdge k) (l := 1) (j := 0) rfl)

end PartialGrid

end Canon
