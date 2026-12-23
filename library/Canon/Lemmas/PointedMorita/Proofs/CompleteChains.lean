import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.HomotopyLan
import Canon.Lemmas.InfinityTwo.CompleteRows
import Canon.Lemmas.PointedMorita.CollapseMaps
import Canon.Lemmas.PointedMorita.PointedMaps
import Canon.Lemmas.PointedMorita.Proofs.FactorizationCategories

/-!
# Chains of maps of factorization algebras are complete

The spaces of chains of maps between constructible factorization algebras on `ℝⁿ` form a complete
Segal space in the length of the chains: it is the classifying diagram of the infinity-category of
these algebras.  So every diagram of multi-indices with these spaces of cells is complete in the
direction after those of the hyperplanes.

## Main results

* `CobordismProgram.AreWeaklyEquivalent.isCompleteSegalSpace_iff`: weakly equivalent simplicial
  spaces are complete at the same time.
* `FactorizationHomology.isCompleteSegalSpace_slice_last`
-/

universe u

open CategoryTheory HigherCat SSet Simplicial Opposite TopologicalSpace InfinityCat

noncomputable section

namespace CobordismProgram

open FurtherTheory.FusionLoops.HigherCat in
/-- Weakly equivalent simplicial spaces whose levels are Kan complexes are complete Segal spaces at
the same time. -/
theorem AreWeaklyEquivalent.isCompleteSegalSpace_iff {X Y : SimplicialObject SSet.{u}}
    (h : AreWeaklyEquivalent X Y) (hX : ∀ m, SSet.KanComplex (X _⦋m⦌))
    (hY : ∀ m, SSet.KanComplex (Y _⦋m⦌)) : IsCompleteSegalSpace X ↔ IsCompleteSegalSpace Y := by
  let R : SSet.{u} ⥤ SSet.{u} := SSet.toTop ⋙ TopCat.toSSet
  have hR : ∀ K, SSet.KanComplex (R.obj K) := fun K =>
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (SSet.toTop.obj K)))
  have hu : ∀ K, HigherCat.IsWeakEquivalence (sSetTopAdj.{u}.unit.app K) :=
    Realization.isWeakEquivalence_sSetTopAdj_unit
  have key : IsCompleteSegalSpace (X ⋙ R) ↔ IsCompleteSegalSpace (Y ⋙ R) := by
    clear hX hY
    induction h with
    | rel F G h =>
      obtain ⟨τ, hτ⟩ := h
      refine isCompleteSegalSpace_iff_of_levelwise (Functor.whiskerRight τ R) (fun _ => hR _)
        (fun _ => hR _) fun m => (hu _).of_comp_left ?_
      exact (sSetTopAdj.unit.naturality (τ.app (op ⦋m⦌))) ▸ (hτ _).comp (hu _)
    | refl F => rfl
    | symm F G _ ih => exact ih.symm
    | trans F G H _ _ ih ih' => exact ih.trans ih'
  have hXR := fun (X : SimplicialObject SSet.{u}) (hX : ∀ m, SSet.KanComplex (X _⦋m⦌)) =>
    isCompleteSegalSpace_iff_of_levelwise (Functor.whiskerLeft X sSetTopAdj.{u}.unit) hX
      (fun _ => hR _) fun _ => hu _
  exact (hXR X hX).trans (key.trans (hXR Y hY).symm)

end CobordismProgram

namespace FactorizationHomology

section

variable {C : Type*} [Category* C]

/-- A diagram on simplices in which parallel maps agree is constant. -/
def constIso (G : SimplexCategoryᵒᵖ ⥤ C) (hG : ∀ ⦃a b⦄ (f g : a ⟶ b), G.map f = G.map g) :
    G ≅ (Functor.const _).obj (G.obj (op ⦋0⦌)) :=
  NatIso.ofComponents (fun a =>
    { hom := G.map (SimplexCategory.const ⦋0⦌ a.unop 0).op
      inv := G.map (SimplexCategory.const a.unop ⦋0⦌ 0).op
      hom_inv_id := by rw [← G.map_comp, hG _ (𝟙 a), G.map_id]
      inv_hom_id := by rw [← G.map_comp, hG _ (𝟙 _), G.map_id]; rfl }) fun f => by
    rw [← G.map_comp]
    exact (hG _ _).trans (Category.comp_id _).symm

end

namespace Stratification

variable {n m : ℕ}

theorem mem_region_of_const {F : SimplexCategory ⥤ SimplexCategory} {c : SimplexCategory}
    (hF : F = (Functor.const _).obj c) {a b : SimplexCategory} (f : a ⟶ b) {x : ℝ}
    {j : Fin ((F.obj a).len + 1)}
    (h : ∀ i : Fin (F.obj a).len, (i.castSucc < j → ((i : ℕ) : ℝ) < x) ∧
      (j ≤ i.castSucc → x < (i : ℕ))) (i : Fin (F.obj b).len) :
    (i.castSucc < (F.map f).toOrderHom j → ((i : ℕ) : ℝ) < x) ∧
      ((F.map f).toOrderHom j ≤ i.castSucc → x < (i : ℕ)) := by
  subst hF
  exact h i

/-- Stratifications whose multi-indices differ in the entry `n` only. -/
def line (K : Fin (n + 1 + m) → SimplexCategory) : SimplexCategoryᵒᵖ ⥤ Stratification n m where
  obj a := ⟨(sliceFunctor (Fin.castAdd m (Fin.last n)) K).obj a.unop, fun _ j => (j : ℕ),
    fun _ _ _ h => Nat.cast_lt.2 h⟩
  map f := ⟨(sliceFunctor (Fin.castAdd m (Fin.last n)) K).map f.unop, fun _ => OrderHom.id,
    fun _ => Function.surjective_id, fun d x y j h hy => by
      obtain rfl : x = y := EReal.coe_injective h
      exact mem_region_of_const (if_neg fun h => d.castSucc_lt_last.ne
        (Fin.castAdd_injective _ _ h)) f.unop hy⟩
  map_id a := hom_ext rfl fun i _ =>
    congrFun ((sliceFunctor (Fin.castAdd m (Fin.last n)) K).map_id _) i
  map_comp f g := hom_ext rfl fun i _ =>
    congrFun ((sliceFunctor (Fin.castAdd m (Fin.last n)) K).map_comp _ _) i

end Stratification

open Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {𝒯 : Set (Set (Fin n))}
  {h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))}

/-- Push-forwards of factorization algebras depend on the collapse maps and on the last entries of
the map of multi-indices only. -/
theorem factorizationCategories_map_congr {x y : SegalGamma × Stratification n m} {f g : x ⟶ y}
    (h₁ : f.1 = g.1) (h₂ : f.2.collapse = g.2.collapse)
    (h₃ : (rowIndex n m).map f = (rowIndex n m).map g) :
    (factorizationCategories π 𝒯 h).map f = (factorizationCategories π 𝒯 h).map g := by
  have e : (opens.{u} n m).map f.op = (opens n m).map g.op := by
    refine nerveMap_mapOpens_congr
      (OrderHom.ext _ _ (funext fun U => Opens.ext (Set.ext fun p => ?_))) _ _
    change (∃ q ∈ U, _ ∧ ∀ d, f.2.collapse d _ = _) ↔ ∃ q ∈ U, _ ∧ ∀ d, g.2.collapse d _ = _
    rw [h₂]
    change (∃ q ∈ U, (FinPtd.ofGamma.{u}.map f.1 : _ → _) p.1 = _ ∧ _) ↔
      ∃ q ∈ U, (FinPtd.ofGamma.{u}.map g.1 : _ → _) p.1 = _ ∧ _
    rw [h₁]
  refine (cancel_mono (Subcomplex.ι _)).1 ?_
  change _ ≫ ihomMap ((opens n m).map f.op) (𝒱.map ((rowIndex n m).map f)) =
    _ ≫ ihomMap ((opens n m).map g.op) (𝒱.map ((rowIndex n m).map g))
  rw [e, h₃]

/-- The multi-indices of length one of a simplex. -/
def single : SimplexCategoryᵒᵖ ⥤ (Fin 1 → SimplexCategory)ᵒᵖ :=
  (Functor.pi' fun _ => 𝟭 _).op

/-- The spaces of chains of maps between constructible factorization algebras are the classifying
diagram of their infinity-category. -/
def chainsIso (r : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory) :
    Functor.prod' ((Functor.const _).obj r) (line K) ⋙ factorizationSpaces π 𝒯 h ≅
      classifyingDiagram ((factorizationCategories π 𝒯 h).obj (r, (line K).obj (op ⦋0⦌))) := by
  let D : SimplexCategoryᵒᵖ ⥤ SegalGamma × Stratification n m :=
    Functor.prod' ((Functor.const _).obj r) (line K)
  have key : ∀ {F : SimplexCategory ⥤ SimplexCategory} {c : SimplexCategory}
      (_ : F = (Functor.const _).obj c) {a b : SimplexCategory} (f g : a ⟶ b),
      F.map f = F.map g := by
    rintro _ c rfl a b f g
    rfl
  let e : D ⋙ factorizationCategories π 𝒯 h ≅ (Functor.const _).obj _ :=
    constIso _ fun a b f g => factorizationCategories_map_congr rfl rfl
      (congrArg Quiver.Hom.op (funext fun j => key (if_neg (by
        rw [Fin.ext_iff]
        simp
        omega)) f.unop g.unop))
  let e' : D ⋙ chainIndex n m ≅ single := eqToIso
    (congrArg (fun F : SimplexCategory ⥤ SimplexCategory => (Functor.pi' fun _ : Fin 1 => F).op)
      (if_pos rfl))
  exact Functor.isoWhiskerRight (NatIso.ofComponents (F := Functor.prod' _ _)
      (G := Functor.prod' _ _) (fun a => Iso.prod (e.app a) (e'.app a)) fun f =>
        Prod.ext (e.hom.naturality f) (e'.hom.naturality f))
      (Functor.uncurry.obj classifyingSegalSpace) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change (classifyingSegalSpace.map (𝟙 _)).app _ ≫ _ = _
      rw [CategoryTheory.Functor.map_id]
      exact Category.id_comp _

/-- **Completeness in the direction of the maps.** Let the spaces of cells of `Z` be, over
stratifications of `ℝⁿ`, the spaces of chains of maps between constructible factorization algebras.
Then `Z` is complete in the direction `n`, whatever its other entries are. -/
theorem isCompleteSegalSpace_slice_last (hπ : ∀ l, IsSymmetricMonoidal (π.app l))
    {Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hZ : CobordismProgram.AreWeaklyEquivalent
      ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Z) (factorizationSpaces π 𝒯 h))
    (hK : ∀ k K, SSet.KanComplex ((Z.obj k).obj K)) (k : SegalGamma)
    (K : Fin (n + 1 + m) → SimplexCategory) :
    IsCompleteSegalSpace ((Z.obj k).slice (Fin.castAdd m (Fin.last n)) K) := by
  let D : SimplexCategoryᵒᵖ ⥤ SegalGamma × Stratification n m :=
    Functor.prod' ((Functor.const _).obj k) (line K)
  have : SSet.Quasicategory
      ((factorizationCategories π 𝒯 h).obj (k, (line K).obj (op ⦋0⦌))) :=
    @quasicategory_mapsOver _ _ _ _ _ (hπ _).isCoCartesianFibration.1 _
  have hc : IsCompleteSegalSpace (D ⋙ factorizationSpaces π 𝒯 h) :=
    (AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram _).of_iso
      (chainsIso k K).symm
  have e : D ⋙ (𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Z ≅
      (Z.obj k).slice (Fin.castAdd m (Fin.last n)) K :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change (Z.map (𝟙 _)).app _ ≫ _ = _
      rw [CategoryTheory.Functor.map_id]
      exact Category.id_comp _
  exact (((hZ.whiskerLeft D).isCompleteSegalSpace_iff (fun _ => hK _ _) hc.1.1).2 hc).of_iso e

end FactorizationHomology
