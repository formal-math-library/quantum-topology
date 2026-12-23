import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.BaseChange
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.Supplements.MoritaObjects.Composites

/-!
# Lifts of composites in loopings

Let `p : X ⟶ Y` be a map of 3-uple simplicial spaces that is an equivalence at all levels with an
index zero. Suppose that 3-morphisms of `Y` whose composite comes from a 3-morphism of `X` come from
3-morphisms of `X` with this composite. Then this is so in the double loopings, too.

## Main results

* `Supplements.surjective_lift_homSpaceMapOfEq`: lifts pass to the spaces of arrows.
* `Supplements.surjective_lift_iteratedLooping`: lifts of composites pass to the double loopings.
* `Supplements.isWeakEquivalence_iteratedLooping_zero`: the double loopings have the same objects.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace AdditionalLemmas.Completion

noncomputable section

namespace Supplements

section Spaces

variable {X Y Z X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f₀ : X₀ ⟶ Z₀}
  {g₀ : Y₀ ⟶ Z₀} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂}
  {a₁ : X₁ ⟶ X₀} {b₁ : Y₁ ⟶ Y₀} {c₁ : Z₁ ⟶ Z₀} {a₂ : X₂ ⟶ X₀} {b₂ : Y₂ ⟶ Y₀} {c₂ : Z₂ ⟶ Z₀}
  {p₁ : X ⟶ X₁} {p₂ : X ⟶ X₂} {q₁ : Y ⟶ Y₁} {q₂ : Y ⟶ Y₂} {r₁ : Z ⟶ Z₁} {r₂ : Z ⟶ Z₂}

/-- Homotopy fibre products take squares whose comparison maps meet every path component to such a
square, if the square of the bases is a homotopy pullback. -/
theorem surjective_mapπ₀_lift_hoPullback_map
    [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X₀]
    [SSet.KanComplex Y₀] [SSet.KanComplex Z₀] [SSet.KanComplex X₁] [SSet.KanComplex Y₁]
    [SSet.KanComplex Z₁] [SSet.KanComplex X₂] [SSet.KanComplex Y₂] [SSet.KanComplex Z₂]
    (hp₁ : f ≫ r₁ = p₁ ≫ f₁) (hq₁ : g ≫ r₁ = q₁ ≫ g₁)
    (hp₂ : f ≫ r₂ = p₂ ≫ f₂) (hq₂ : g ≫ r₂ = q₂ ≫ g₂)
    (hf₁ : f₁ ≫ c₁ = a₁ ≫ f₀) (hg₁ : g₁ ≫ c₁ = b₁ ≫ g₀)
    (hf₂ : f₂ ≫ c₂ = a₂ ≫ f₀) (hg₂ : g₂ ≫ c₂ = b₂ ≫ g₀)
    {wX : p₁ ≫ a₁ = p₂ ≫ a₂} {wY : q₁ ≫ b₁ = q₂ ≫ b₂} {wZ : r₁ ≫ c₁ = r₂ ≫ c₂}
    (hX : Function.Surjective (SSet.mapπ₀ (hoPullback.lift wX)))
    (hY : Function.Surjective (SSet.mapπ₀ (hoPullback.lift wY)))
    (hZ : IsWeakEquivalence (hoPullback.lift wZ))
    (w : hoPullback.map p₁ q₁ r₁ hp₁ hq₁ ≫ hoPullback.map a₁ b₁ c₁ hf₁ hg₁ =
      hoPullback.map p₂ q₂ r₂ hp₂ hq₂ ≫ hoPullback.map a₂ b₂ c₂ hf₂ hg₂) :
    Function.Surjective (SSet.mapπ₀ (hoPullback.lift w)) := by
  have h₁ : f ≫ hoPullback.lift wZ =
      hoPullback.lift wX ≫ hoPullback.map f₁ f₂ f₀ hf₁.symm hf₂.symm := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ hp₁ hp₂
  have h₂ : g ≫ hoPullback.lift wZ =
      hoPullback.lift wY ≫ hoPullback.map g₁ g₂ g₀ hg₁.symm hg₂.symm := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ hq₁ hq₂
  have := kanComplex_hoPullback c₁ c₂
  have h := surjective_mapπ₀_hoPullback_map hX hY hZ h₁ h₂
  rw [← hoPullback.lift_interchange hf₁ hg₁ hf₂ hg₂ hf₁.symm hf₂.symm hg₁.symm hg₂.symm hp₁ hq₁
    hp₂ hq₂ wX wY wZ w h₁ h₂] at h
  have hi := (isWeakEquivalence_of_isIso (hoPullback.interchange hf₁ hg₁ hf₂ hg₂ hf₁.symm hf₂.symm
    hg₁.symm hg₂.symm)).bijective_mapπ₀.1
  intro c
  obtain ⟨d, hd⟩ := h (SSet.mapπ₀ (hoPullback.interchange hf₁ hg₁ hf₂ hg₂ hf₁.symm hf₂.symm
    hg₁.symm hg₂.symm) c)
  refine ⟨d, hi ?_⟩
  rw [← hd, SSet.mapπ₀_comp_apply]

end Spaces

/-- Levelwise homotopy fibre products of maps along which cells lift. -/
theorem surjective_lift_hoPullbackFunctor_map {J : Type*} [Category J]
    {F G H F' G' H' : J ⥤ SSet.{u}}
    [∀ j, SSet.KanComplex (F.obj j)] [∀ j, SSet.KanComplex (G.obj j)]
    [∀ j, SSet.KanComplex (H.obj j)] [∀ j, SSet.KanComplex (F'.obj j)]
    [∀ j, SSet.KanComplex (G'.obj j)] [∀ j, SSet.KanComplex (H'.obj j)] {f : F ⟶ H} {g : G ⟶ H}
    {f' : F' ⟶ H'} {g' : G' ⟶ H'} {a : F ⟶ F'} {b : G ⟶ G'} {c : H ⟶ H'} (h₁ : f ≫ c = a ≫ f')
    (h₂ : g ≫ c = b ≫ g') {j k : J} (φ : j ⟶ k)
    (ha : Function.Surjective (SSet.mapπ₀ (hoPullback.lift (a.naturality φ))))
    (hb : Function.Surjective (SSet.mapπ₀ (hoPullback.lift (b.naturality φ))))
    (hc : IsWeakEquivalence (hoPullback.lift (c.naturality φ))) :
    Function.Surjective (SSet.mapπ₀ (hoPullback.lift
      ((hoPullbackFunctor.map a b c h₁ h₂).naturality φ))) :=
  surjective_mapπ₀_lift_hoPullback_map (f.naturality φ).symm (g.naturality φ).symm
    (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j) (NatTrans.congr_app h₁ k)
    (NatTrans.congr_app h₂ k) (f'.naturality φ).symm (g'.naturality φ).symm ha hb hc _

/-- Whether cells lift along a map of diagrams does not change under isomorphisms of the index. -/
theorem surjective_lift_naturality_of_iso {J : Type*} [Category J] {F G : J ⥤ SSet.{u}}
    [∀ j, SSet.KanComplex (F.obj j)] [∀ j, SSet.KanComplex (G.obj j)] (p : F ⟶ G) {j k j' k' : J}
    {φ : j ⟶ k} {φ' : j' ⟶ k'} (e : j ≅ j') (e' : k ≅ k') (w : φ ≫ e'.hom = e.hom ≫ φ')
    (h : Function.Surjective (SSet.mapπ₀ (hoPullback.lift (p.naturality φ)))) :
    Function.Surjective (SSet.mapπ₀ (hoPullback.lift (p.naturality φ'))) := by
  let m := hoPullback.map (F.map e'.hom) (G.map e.hom) (G.map e'.hom) (p.naturality _).symm
    (by rw [← G.map_comp, w, G.map_comp])
  have hm := (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_of_isIso (F.map e'.hom)) (isWeakEquivalence_of_isIso (G.map e.hom))
    (isWeakEquivalence_of_isIso (G.map e'.hom)) (p.naturality _).symm
    (by rw [← G.map_comp, w, G.map_comp]) : IsWeakEquivalence m).bijective_mapπ₀.2
  have hi := (isWeakEquivalence_of_isIso (F.map e.inv)).bijective_mapπ₀.2
  have w' : hoPullback.lift (p.naturality φ') =
      F.map e.inv ≫ hoPullback.lift (p.naturality φ) ≫ m := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    refine hoPullback.lift_congr _ ?_ ?_
    · rw [← F.map_comp, ← F.map_comp, w, e.inv_hom_id_assoc]
    · rw [← p.naturality, ← F.map_comp_assoc, e.inv_hom_id, F.map_id, Category.id_comp]
  intro c
  obtain ⟨c, rfl⟩ := hm c
  obtain ⟨c, rfl⟩ := h c
  obtain ⟨c, rfl⟩ := hi c
  exact ⟨c, by rw [w', SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply]⟩

section Arrows

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} {p : X ⟶ Y}
  (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))

include kX kY

/-- A map of spaces of arrows is an equivalence at the levels at which those of objects and of
arrows are. -/
theorem isWeakEquivalence_homSpaceMapOfEq_app_of_levels {K : (Fin n → SimplexCategory)ᵒᵖ}
    (h₀ : IsWeakEquivalence (((curryMap p).app (op ⦋0⦌)).app K))
    (h₁ : IsWeakEquivalence (((curryMap p).app (op ⦋1⦌)).app K)) {x x' : X.Obj} {y y' : Y.Obj}
    (hx : objMap p x = y) (hx' : objMap p x' = y') :
    IsWeakEquivalence ((homSpaceMapOfEq p hx hx').app K) := by
  have := kanComplex_stdSimplex_zero.{u}
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((Y.curry _⦋1⦌).obj K) := kY _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((Y.curry _⦋0⦌).obj K) := kY _
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have := kanComplex_tensor ((Y.curry _⦋0⦌).obj K) ((Y.curry _⦋0⦌).obj K)
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence h₁ (isWeakEquivalence_id Δ[0])
    (isWeakEquivalence_tensorHom_of_kanComplex h₀ h₀) _ _

variable (h₀ : ∀ K, IsWeakEquivalence (((curryMap p).app (op ⦋0⦌)).app K))

include h₀

/-- If a map is an equivalence of objects and cells in the first direction lift, they lift to the
spaces of arrows. -/
theorem surjective_lift_homSpaceMapOfEq {K L : (Fin n → SimplexCategory)ᵒᵖ} (φ : K ⟶ L)
    (h : Function.Surjective
      (SSet.mapπ₀ (hoPullback.lift (((curryMap p).app (op ⦋1⦌)).naturality φ))))
    {x x' : X.Obj} {y y' : Y.Obj} (hx : objMap p x = y) (hx' : objMap p x' = y') :
    Function.Surjective
      (SSet.mapπ₀ (hoPullback.lift ((homSpaceMapOfEq p hx hx').naturality φ))) := by
  have := kanComplex_stdSimplex_zero.{u}
  have kc (K) : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
    (Δ[0] : SSet.{u})).obj K) := this
  have kX₁ (K) : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have kY₁ (K) : SSet.KanComplex ((Y.curry _⦋1⦌).obj K) := kY _
  have kX₀ (K) : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have kY₀ (K) : SSet.KanComplex ((Y.curry _⦋0⦌).obj K) := kY _
  have kX₂ (K) := kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have kY₂ (K) := kanComplex_tensor ((Y.curry _⦋0⦌).obj K) ((Y.curry _⦋0⦌).obj K)
  have kX₂' (K) : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) := kX₂ K
  have kY₂' (K) : SSet.KanComplex ((Y.curry _⦋0⦌ ⊗ Y.curry _⦋0⦌).obj K) := kY₂ K
  have h₂ (K) : IsWeakEquivalence
      (((curryMap p).app (op ⦋0⦌) ⊗ₘ (curryMap p).app (op ⦋0⦌)).app K) :=
    isWeakEquivalence_tensorHom_of_kanComplex (h₀ K) (h₀ K)
  exact surjective_lift_hoPullbackFunctor_map _ _ φ h
    (isHomotopyPullback_id_id (𝟙 (Δ[0] : SSet.{u}))).isWeakEquivalence_lift.bijective_mapπ₀.2
    ((isHomotopyPullback_flip_iff _ _ _ _).1 ((isHomotopyPullback_iff_of_isWeakEquivalence_right
      _ _ _ (h₂ L)).2 ⟨(((curryMap p).app (op ⦋0⦌) ⊗ₘ (curryMap p).app (op ⦋0⦌)).naturality φ).symm,
        h₂ K⟩)).isWeakEquivalence_lift

end Arrows

/-- The multi-indices with one interval in the first two directions, written in two ways. -/
def relabelOne (a : SimplexCategory) : appendEntry.obj (a, ![⦋1⦌, ⦋1⦌]) ≅
    (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, fun _ => a)) where
  hom i := match i with | 0 => 𝟙 _ | 1 => 𝟙 _ | 2 => 𝟙 _
  inv i := match i with | 0 => 𝟙 _ | 1 => 𝟙 _ | 2 => 𝟙 _
  hom_inv_id := funext fun i => match i with
    | 0 => Category.comp_id (𝟙 ⦋1⦌) | 1 => Category.comp_id (𝟙 ⦋1⦌) | 2 => Category.comp_id (𝟙 a)
  inv_hom_id := funext fun i => match i with
    | 0 => Category.comp_id (𝟙 ⦋1⦌) | 1 => Category.comp_id (𝟙 ⦋1⦌) | 2 => Category.comp_id (𝟙 a)

/-- The two ways to write composites agree. -/
theorem relabelOne_naturality : lastComposite ≫ (relabelOne ⦋1⦌).symm.op.hom =
    (relabelOne ⦋2⦌).symm.op.hom ≫ ((consFunctor 2).map (Prod.mkHom (𝟙 ⦋1⦌)
      ((consFunctor 1).map (Prod.mkHom (𝟙 ⦋1⦌) compositeSide.unop)))).op :=
  Quiver.Hom.unop_inj (funext fun i => match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => (Category.id_comp (SimplexCategory.δ (n := 1) 1)).trans
        (Category.comp_id (SimplexCategory.δ (n := 1) 1)).symm)

variable {X Y : NUpleSimplicialSpace.{u} 3} {p : X ⟶ Y}

/-- The map of the double loopings is that of the spaces of arrows of the spaces of arrows. -/
theorem iteratedLoopingMap_two {x : X.Obj} {y : Y.Obj} (hy : objMap p x = y)
    {P : ∀ {L L' : NUpleSimplicialSpace.{u} 1}, (L ⟶ L') → Prop}
    (h : P (homSpaceMapOfEq (n := 1) (homSpaceMapOfEq (n := 2) p hy hy)
      (objMap_homSpaceMapOfEq_idHom p hy) (objMap_homSpaceMapOfEq_idHom p hy))) :
    P (iteratedLoopingMap (n := 1) 2 p hy) :=
  h

variable (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
  (h₀ : ∀ K : Fin 3 → SimplexCategory, (∃ i, K i = ⦋0⦌) → IsWeakEquivalence (p.app (op K)))

include kX kY h₀

/-- **Lifts of composites pass to the double loopings** if the levels with a zero agree. -/
theorem surjective_lift_iteratedLooping
    (h : Function.Surjective (SSet.mapπ₀ (hoPullback.lift (p.naturality lastComposite))))
    {x : X.Obj} {y : Y.Obj} (hy : objMap p x = y) :
    Function.Surjective (SSet.mapπ₀ (hoPullback.lift
      ((iteratedLoopingMap (n := 1) 2 p hy).naturality compositeSide))) := by
  have h₁ : Function.Surjective (SSet.mapπ₀ (hoPullback.lift
      (((curryMap ((curryMap p).app (op ⦋1⦌))).app (op ⦋1⦌)).naturality compositeSide))) :=
    surjective_lift_naturality_of_iso p _ _ relabelOne_naturality h
  have h₂ := surjective_lift_homSpaceMapOfEq (n := 2) kX kY (fun K => h₀ _ ⟨0, rfl⟩)
    ((consFunctor 1).map (Prod.mkHom (𝟙 ⦋1⦌) compositeSide.unop)).op h₁ hy hy
  exact iteratedLoopingMap_two hy (P := fun q => Function.Surjective (SSet.mapπ₀ (hoPullback.lift
    (q.naturality compositeSide)))) (surjective_lift_homSpaceMapOfEq (n := 1)
      (p := homSpaceMapOfEq (n := 2) p hy hy) (kanComplex_homSpace_obj kX _ _)
      (kanComplex_homSpace_obj kY _ _) (fun K => isWeakEquivalence_homSpaceMapOfEq_app_of_levels
        (n := 2) kX kY (h₀ _ ⟨0, rfl⟩) (h₀ _ ⟨1, rfl⟩) hy hy) compositeSide h₂ _ _)

/-- The double loopings have the same objects if the levels with a zero agree. -/
theorem isWeakEquivalence_iteratedLooping_zero {x : X.Obj} {y : Y.Obj} (hy : objMap p x = y) :
    IsWeakEquivalence ((iteratedLoopingMap (n := 1) 2 p hy).app (op (zeroIndex 1))) := by
  have h (K) := isWeakEquivalence_homSpaceMapOfEq_app_of_levels (n := 2) (p := p) (K := K) kX kY
  exact iteratedLoopingMap_two hy (P := fun q => IsWeakEquivalence (q.app (op (zeroIndex 1))))
    (isWeakEquivalence_homSpaceMapOfEq_app_of_levels (n := 1)
      (p := homSpaceMapOfEq (n := 2) p hy hy) (kanComplex_homSpace_obj kX _ _)
      (kanComplex_homSpace_obj kY _ _) (h _ (h₀ _ ⟨0, rfl⟩) (h₀ _ ⟨1, rfl⟩) hy hy)
      (h _ (h₀ _ ⟨0, rfl⟩) (h₀ _ ⟨2, rfl⟩) hy hy) _ _)

end Supplements
