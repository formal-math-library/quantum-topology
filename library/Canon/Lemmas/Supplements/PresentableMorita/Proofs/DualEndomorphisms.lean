import Canon.Lemmas.HigherCat.CoherentComponentInclusion
import Canon.Lemmas.Supplements.CobordismAction.EndomorphismComposition
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EndomorphismCategories
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.KeptEndomorphisms
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.DualCells

/-!
# The 2-endomorphisms of an object of the part with duals

In the part with duals the 2-endomorphisms of an object are those with all iterated adjoints.

## Main results

* `Supplements.isComponentInclusion_twoEndomorphismFamilies_postcomp`
* `Supplements.range_twoEndomorphismFamilies_dualPartIncl`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie CobordismLurie.DualizablePart
open Bridge (AdmitsAdjointCells)
open CartesianMonoidalCategory (toUnit)
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace Supplements

/-- A point of a homotopy fibre product lies in chosen path components when its two projections
do. -/
theorem mem_range_hoPullback_map {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} {iX : X' ⟶ X} {iY : Y' ⟶ Y} {iZ : Z' ⟶ Z} (hX : IsComponentInclusion iX)
    (hY : IsComponentInclusion iY) (hZ : IsComponentInclusion iZ) (ef : f' ≫ iZ = iX ≫ f)
    (eg : g' ≫ iZ = iY ≫ g) {s : (hoPullback f g) _⦋0⦌}
    (h₁ : (hoPullback.fst f g).app _ s ∈ Set.range (iX.app (op ⦋0⦌)))
    (h₂ : (hoPullback.snd f g).app _ s ∈ Set.range (iY.app (op ⦋0⦌))) :
    s ∈ Set.range ((hoPullback.map iX iY iZ ef eg).app (op ⦋0⦌)) := by
  have hs {W : SSet.{u}} (k : hoPullback f g ⟶ W) :
      SSet.yonedaEquiv.symm s ≫ k = SSet.const (k.app (op ⦋0⦌) s) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨ψ, hψ⟩ := hX.exists_lift_hoPullback hY hZ ef eg (SSet.yonedaEquiv.symm s)
    (fun t => by rwa [hs, const_app_vertex]) fun t => by rwa [hs, const_app_vertex]
  exact ⟨SSet.yonedaEquiv ψ, by rw [← SSet.yonedaEquiv_comp, hψ, Equiv.apply_symm_apply]⟩

section Lifts

variable {K : Type} [SmallCategory K] {E D E' D' : K ⥤ SSet.{u}} {p : E ⟶ D} {p' : E' ⟶ D'}
  {S A B : K ⥤ SSet.{u}} (i : S ⟶ A) (r : A ⟶ B) {e : E ⟶ E'} {d : D ⟶ D'} (h : p ≫ d = e ≫ p')
  {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B E') _⦋0⦌}
  (hz : (coherentNat.postcomp B e).app _ z = z') (he : ∀ k, IsComponentInclusion (e.app k))
  (hd : ∀ k, IsComponentInclusion (d.app k))
include he hd

/-- The data of lifts to path components are path components of the data. -/
theorem isComponentInclusion_liftData_postcomp :
    IsComponentInclusion (liftData.postcomp e d h i) :=
  have hd (F) := coherentNat.isComponentInclusion_postcomp (F := F) hd
  (coherentNat.isComponentInclusion_postcomp he).hoPullback_map (hd A) (hd S) _ _

/-- Lifts to path components are path components of the space of lifts. -/
theorem isComponentInclusion_liftSpace_postcomp :
    IsComponentInclusion (liftSpace.postcomp e d h i r hz) :=
  (coherentNat.isComponentInclusion_postcomp he).hoPullback_map (.of_isIso _)
    (isComponentInclusion_liftData_postcomp i h he hd) _ _

/-- They are those of the lifts with values in the given path components. -/
theorem mem_range_liftSpace_postcomp {y : (liftSpace p' i r z') _⦋0⦌}
    (hy : (liftSpace.forget p' i r z').app _ y ∈ Set.range ((coherentNat.postcomp A e).app _)) :
    y ∈ Set.range ((liftSpace.postcomp e d h i r hz).app (op ⦋0⦌)) :=
  mem_range_hoPullback_map (coherentNat.isComponentInclusion_postcomp he) (.of_isIso _)
    (isComponentInclusion_liftData_postcomp i h he hd) _ _ hy ⟨_, rfl⟩

end Lifts

section Comparison

variable {E E₀ W W₀ X X₀ : NUpleSimplicialSpace.{u} 3} {e : E₀ ⟶ E} {τ : X₀ ⟶ X} {w : W₀ ⟶ W}
  {s : X ⟶ W} {s₀ : X₀ ⟶ W₀} {t : E ⟶ W} {t₀ : E₀ ⟶ W₀} (h₁ : τ ≫ s = s₀ ≫ w)
  (h₂ : e ≫ t = t₀ ≫ w) (ht : ∀ K, IsWeakEquivalence (t.app K))
  (ht₀ : ∀ K, IsWeakEquivalence (t₀.app K))
include h₁ h₂ ht ht₀

/-- Where `X` is trivial, cells of `E` that agree with some of `X` in `W` come from `E₀`. -/
theorem mapπ₀_map_mem_range {K L : (Fin 3 → SimplexCategory)ᵒᵖ}
    (hX₀ : IsWeakEquivalence (toUnit (X₀.obj L))) (hX : IsWeakEquivalence (toUnit (X.obj L)))
    {c : SSet.π₀ (E.obj K)} {z : SSet.π₀ (X.obj K)}
    (hc : SSet.mapπ₀ (t.app K) c = SSet.mapπ₀ (s.app K) z) (θ : K ⟶ L) :
    SSet.mapπ₀ (E.map θ) c ∈ Set.range (SSet.mapπ₀ (e.app L)) := by
  obtain ⟨y, -⟩ := hX₀.bijective_mapπ₀.2 (SSet.π₀.mk PUnit.unit)
  obtain ⟨b, hb⟩ := (ht₀ L).bijective_mapπ₀.2 (SSet.mapπ₀ (s₀.app L) y)
  have hy : SSet.mapπ₀ (τ.app L) y = SSet.mapπ₀ (X.map θ) z := by
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
    exact π₀_mk_eq_of_isWeakEquivalence_toUnit hX _ _
  refine ⟨b, (ht L).bijective_mapπ₀.1 ?_⟩
  rw [← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, h₂, NatTrans.comp_app, SSet.mapπ₀_comp_apply,
    hb, ← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, ← h₁, NatTrans.comp_app,
    SSet.mapπ₀_comp_apply, hy, ← mapπ₀_map_mapπ₀_app, ← hc, mapπ₀_map_mapπ₀_app]

/-- The cells of `X₀` are the cells of `X` with adjointable 2-morphisms, when a cell of `E` comes
from `E₀` as soon as its 2-morphisms are adjointable and its 1-morphisms come from `E₀`. -/
theorem range_eq_adjointableCells (kE : ∀ K, SSet.KanComplex (E.obj K))
    (kW : ∀ K, SSet.KanComplex (W.obj K)) (hA : AdmitsAdjointCells (X₀.cells 2))
    (hX₀ : ∀ L : Fin 3 → SimplexCategory, L 1 = ⦋0⦌ → IsWeakEquivalence (toUnit (X₀.obj (op L))))
    (hX : ∀ L : Fin 3 → SimplexCategory, L 1 = ⦋0⦌ → IsWeakEquivalence (toUnit (X.obj (op L))))
    (H : ∀ K, ∀ c ∈ adjointableCells E K, (∀ (L : Fin 3 → SimplexCategory) (θ : K ⟶ op L),
      L 1 = ⦋0⦌ → SSet.mapπ₀ (E.map θ) c ∈ Set.range (SSet.mapπ₀ (e.app _))) →
        c ∈ Set.range (SSet.mapπ₀ (e.app K)))
    {K : (Fin 3 → SimplexCategory)ᵒᵖ} (hτ : ∀ z c, SSet.mapπ₀ (t.app K) (SSet.mapπ₀ (e.app K) c) =
      SSet.mapπ₀ (s.app K) z → z ∈ Set.range (SSet.mapπ₀ (τ.app K))) :
    Set.range (SSet.mapπ₀ (τ.app K)) = adjointableCells X K := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact mapπ₀_mem_adjointableCells τ fun θ => mem_adjointable_of_admitsAdjointCells hA _
  · intro hz
    obtain ⟨c, hc⟩ := (ht K).bijective_mapπ₀.2 (SSet.mapπ₀ (s.app K) z)
    obtain ⟨b, rfl⟩ := H K c ((mem_adjointableCells_iff_of_isWeakEquivalence t kE kW ht).1
      (hc ▸ mapπ₀_mem_adjointableCells s hz)) fun L θ hL =>
        mapπ₀_map_mem_range h₁ h₂ ht ht₀ (hX₀ L hL) (hX L hL) hc θ
    exact hτ z b hc

end Comparison

section Endomorphisms

variable {E D E₀ D₀ : NUpleSimplicialSpace.{u} 3} {p : E ⟶ D} {p₀ : E₀ ⟶ D₀}
  {e : E₀ ⟶ E} {d : D₀ ⟶ D} (h : p₀ ≫ d = e ≫ p) (he : ∀ K, IsComponentInclusion (e.app K))
  (hd : ∀ K, IsComponentInclusion (d.app K))
include he hd

/-- The 2-endomorphisms in a part are path components of all 2-endomorphisms. -/
theorem isComponentInclusion_twoEndomorphismFamilies_postcomp (x : E₀.core.Elements) (K) :
    IsComponentInclusion (((twoEndomorphismFamilies.postcomp e d h).app x).app K) :=
  isComponentInclusion_liftSpace_postcomp _ _ h (postcomp_familyCells e (x, K)) he hd

/-- The 2-endomorphisms with their underlying cells in the part lie in the part. -/
theorem mem_range_twoEndomorphismFamilies_postcomp {x : E₀.core.Elements}
    {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    {z : SSet.π₀ (((twoEndomorphismFamilies p).obj ((CategoryOfElements.map
      (e.app (op (zeroIndex 3)))).obj x)).obj K)} {c : SSet.π₀ (E₀.obj K)}
    (hc : SSet.mapπ₀ ((toCellFamilies x.1.unop E).app K) (SSet.mapπ₀ (e.app K) c) =
      SSet.mapπ₀ ((underlyingFamilies p _).app K) z) :
    z ∈ Set.range (SSet.mapπ₀ (((twoEndomorphismFamilies.postcomp e d h).app x).app K)) := by
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  have e₁ := congrArg (fun t => (t.app K).app (op ⦋0⦌) c) (comp_toCellFamilies e x.1.unop)
  obtain ⟨y, hy⟩ := mem_range_liftSpace_postcomp (loopedFamilyShape.ι.app _)
    (familyShape.param.app _) h (postcomp_familyCells e (x, K)) he hd (y := z)
    (((coherentNat.isComponentInclusion_postcomp he).mem_range_of_π₀_eq hc).1 ⟨_, e₁.symm⟩)
  exact ⟨SSet.π₀.mk y, congrArg SSet.π₀.mk hy⟩

/-- **The 2-endomorphisms in a part with adjoints are those with all iterated adjoints**, when the
part contains the cells whose 2-morphisms are adjointable and whose 1-morphisms lie in it. -/
theorem range_twoEndomorphismFamilies_postcomp (hE₀ : IsCompleteNFoldSegal E₀)
    (hD₀ : IsCompleteNFoldSegal D₀) (hA : AdmitsAdjoints 2 E₀)
    (kE : ∀ K, SSet.KanComplex (E.obj K)) (kD : ∀ K, SSet.KanComplex (D.obj K))
    (H : ∀ K, ∀ c ∈ adjointableCells E K, (∀ (L : Fin 3 → SimplexCategory) (θ : K ⟶ op L),
      L 1 = ⦋0⦌ → SSet.mapπ₀ (E.map θ) c ∈ Set.range (SSet.mapπ₀ (e.app _))) →
        c ∈ Set.range (SSet.mapπ₀ (e.app K)))
    (x : E₀.core.Elements) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    Set.range (SSet.mapπ₀ (((twoEndomorphismFamilies.postcomp e d h).app x).app K)) =
      adjointableCells ((twoEndomorphismFamilies p).obj
        ((CategoryOfElements.map (e.app (op (zeroIndex 3)))).obj x)) K :=
  have kE₀ (k) : SSet.KanComplex (E₀.obj k) := hE₀.2.1 k.unop
  have kD₀ (k) : SSet.KanComplex (D₀.obj k) := hD₀.2.1 k.unop
  range_eq_adjointableCells (postcomp_underlyingFamilies h x) (comp_toCellFamilies e x.1.unop)
    (isWeakEquivalence_toCellFamilies x.1.unop kE) (isWeakEquivalence_toCellFamilies x.1.unop kE₀)
    kE (fun _ => coherentNat.kanComplex_of_kanComplex kE)
    (admitsAdjointCells_twoEndomorphismFamilies p₀ hE₀ hD₀ hA x)
    (fun _ hL => isWeakEquivalence_toUnit_twoEndomorphismFamilies p₀ kE₀ kD₀ x (.inr hL))
    (fun _ hL => isWeakEquivalence_toUnit_twoEndomorphismFamilies p kE kD _ (.inr hL)) H
    fun _ _ hc => mem_range_twoEndomorphismFamilies_postcomp h he hd hc

end Endomorphisms

section DualPart

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}

/-- The components of the part with duals are those of the dual values. -/
theorem mk_mem_range_dualPartIncl_iff {m K} {c : ((C.obj m).obj K) _⦋0⦌} :
    SSet.π₀.mk c ∈ Set.range (SSet.mapπ₀ (((dualPartIncl C).app m).app K)) ↔
      IsDualValue C (m, K) c := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    exact ((mem_dualPart_zero_iff C (m, K) b.1).1 b.2).congr hb
  · intro h
    obtain ⟨b, rfl⟩ := mem_range_dualPartIncl_of_isDualValue C h
    exact ⟨SSet.π₀.mk b, rfl⟩

/-- **In the part with duals the 2-endomorphisms of an object are those with all iterated
adjoints.** -/
theorem range_twoEndomorphismFamilies_dualPartIncl
    (hC : IsSymmetricMonoidalComplete C) (hC' : IsSymmetricMonoidalComplete C') (F : C ⟶ C')
    (x : ((dualPartGamma C).obj (1 : ℕ)).core.Elements) (K) :
    Set.range (SSet.mapπ₀ (((twoEndomorphismFamilies.postcomp ((dualPartIncl C).app (1 : ℕ))
      ((dualPartIncl C').app (1 : ℕ)) (congrArg (fun t => t.app (1 : ℕ))
        (dualPartMap_comp_dualPartIncl F))).app x).app K)) =
      adjointableCells ((twoEndomorphismFamilies (F.app (1 : ℕ))).obj ((CategoryOfElements.map
        (((dualPartIncl C).app (1 : ℕ)).app (op (zeroIndex 3)))).obj x)) K := by
  obtain ⟨h, hd⟩ := isSymmetricMonoidalComplete_dualPartGamma (by decide) hC
  refine range_twoEndomorphismFamilies_postcomp _ (isComponentInclusion_dualPartIncl C _)
    (isComponentInclusion_dualPartIncl C' _) (h.2 _)
    ((isSymmetricMonoidalComplete_dualPartGamma (by decide) hC').1.2 _)
    (hd.2 2 (by decide) (by decide)) (fun K => (hC.2 _).2.1 K.unop) (fun K => (hC'.2 _).2.1 K.unop)
    (fun K c hc hL => ?_) x K
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  exact mk_mem_range_dualPartIncl_iff.2 (isDualValue_of_mem_adjointableCells hC hc fun L θ h =>
    mk_mem_range_dualPartIncl_iff.1 (hL L θ.op h))

end DualPart

end Supplements

end
