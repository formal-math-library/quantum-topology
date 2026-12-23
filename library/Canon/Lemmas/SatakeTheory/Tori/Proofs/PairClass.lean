import Canon.Lemmas.DerivedGeometry.StructureSheafLineBundle
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.KernelProductLine
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw

/-!
# Products of classes along pairs of maps

A class on a product `W₁ × D₁` and finitely many pairs of maps `W ⟶ W₁`, `D ⟶ D₁` give a class on
`W × D`: the product of the pullbacks. The kernel of a torus is such a product, with one pair for
each coordinate.

## Main definitions

* `SatakeTheory.Tori.pairClass`: the product.

## Main results

* `SatakeTheory.Tori.isLineBundle_of_pairClass`: products of line bundles are line bundles.
* `SatakeTheory.Tori.pullbackClass_prodMap_pairClass`: pullback along a pair of maps.
* `SatakeTheory.Tori.pullbackClass_lift_pairClass`: triviality over a point.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry DerivedGeometry.Prestack LanglandsTheory

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {W D W₁ D₁ : Prestack k} {r : ℕ}

/-- The product of the classes along finitely many pairs of maps. -/
def pairClass (w : Fin r → (W ⟶ W₁)) (d : Fin r → (D ⟶ D₁)) (c : SheafClasses (prod W₁ D₁)) :
    SheafClasses (prod W D) :=
  ∏ i, pullbackClass (prod.map (w i) (d i)) c

/-- The product over no pair. -/
theorem pairClass_zero (w : Fin 0 → (W ⟶ W₁)) (d : Fin 0 → (D ⟶ D₁))
    (c : SheafClasses (prod W₁ D₁)) : pairClass w d c = 1 :=
  Fin.prod_univ_zero fun i => pullbackClass (prod.map (w i) (d i)) c

/-- The first pair splits off. -/
theorem pairClass_succ (w : Fin (r + 1) → (W ⟶ W₁)) (d : Fin (r + 1) → (D ⟶ D₁))
    (c : SheafClasses (prod W₁ D₁)) :
    pairClass w d c = pullbackClass (prod.map (w 0) (d 0)) c *
      pairClass (fun i => w i.succ) (fun i => d i.succ) c :=
  Fin.prod_univ_succ _

/-- **A sheaf whose class is a product of line bundles is a line bundle.** -/
theorem isLineBundle_of_pairClass (w : Fin r → (W ⟶ W₁)) (d : Fin r → (D ⟶ D₁))
    {P : (QCoh (prod W₁ D₁) : SSet.{u + 1}) _⦋0⦌} (hP : IsLineBundle _ P)
    {K : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌} (hK : sheafClass K = pairClass w d (sheafClass P)) :
    IsLineBundle _ K := by
  induction r generalizing K with
  | zero =>
    have h : sheafClass K = sheafClass (structureSheaf _) :=
      (hK.trans (pairClass_zero w d _)).trans (sheafClass_structureSheaf _).symm
    obtain ⟨i⟩ := sheafClass_eq_iff.1 h
    exact (isLineBundle_structureSheaf _).of_iso i
  | succ r ih =>
    obtain ⟨K', hK'⟩ := exists_sheafClass_eq
      (pairClass (fun i => w i.succ) (fun i => d i.succ) (sheafClass P))
    have h : sheafClass K =
        sheafClass ((underlyingPullback (prod.map (w 0) (d 0))).app _ P) * sheafClass K' :=
      (hK.trans (pairClass_succ w d _)).trans
        (congrArg₂ (· * ·) (pullbackClass_sheafClass _ _) hK'.symm)
    obtain ⟨i⟩ := sheafClass_eq_mul_iff.1 h
    exact (hP.pullback _).of_iso_tensor _ (ih _ _ hK') i

/-- Pullback along a pair of maps. -/
theorem pullbackClass_prodMap_pairClass {W' D' : Prestack k} (a : W' ⟶ W) (b : D' ⟶ D)
    (w : Fin r → (W ⟶ W₁)) (d : Fin r → (D ⟶ D₁)) (c : SheafClasses (prod W₁ D₁)) :
    pullbackClass (prod.map a b) (pairClass w d c) =
      pairClass (fun i => a ≫ w i) (fun i => b ≫ d i) c := by
  rw [pairClass, pairClass, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pullbackClass_pullbackClass]
  refine congrArg (fun f => pullbackClass f c) (prod.hom_ext ?_ ?_)
  · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.map_fst, prod.map_fst, Category.assoc]
  · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.map_snd, prod.map_snd, Category.assoc]

/-- A pair of maps acts on classes one factor at a time. -/
theorem pullbackClass_prodMap (a : W ⟶ W₁) (b : D ⟶ D₁) (c : SheafClasses (prod W₁ D₁)) :
    pullbackClass (prod.map a b) c =
      pullbackClass (prod.map a (𝟙 D)) (pullbackClass (prod.map (𝟙 W₁) b) c) := by
  rw [pullbackClass_pullbackClass]
  refine congrArg (fun f => pullbackClass f c) (prod.hom_ext ?_ ?_)
  · rw [prod.map_fst, Category.assoc, prod.map_fst, Category.comp_id, prod.map_fst]
  · rw [prod.map_snd, Category.assoc, prod.map_snd, ← Category.assoc, prod.map_snd,
      Category.comp_id]

/-- The product of classes depends only on what the maps do to classes. -/
theorem pairClass_congr {w w' : Fin r → (W ⟶ W₁)} {d d' : Fin r → (D ⟶ D₁)}
    {c : SheafClasses (prod W₁ D₁)}
    (hw : ∀ i, pullbackClass (prod.map (w i) (𝟙 D)) = pullbackClass (prod.map (w' i) (𝟙 D)))
    (hd : ∀ i, pullbackClass (prod.map (𝟙 W₁) (d i)) c = pullbackClass (prod.map (𝟙 W₁) (d' i)) c) :
    pairClass w d c = pairClass w' d' c :=
  Finset.prod_congr rfl fun i _ => by
    rw [pullbackClass_prodMap, pullbackClass_prodMap (w' i), hw i, hd i]

/-- The product kernel of two classes along pairs of maps. -/
theorem pullbackClass_prodMap_kernelClass {W₂ D₂ : Prestack k} (a : W ⟶ W₁) (b : W ⟶ W₂)
    (u : D ⟶ D₁) (v : D ⟶ D₂) (c₁ : SheafClasses (prod W₁ D₁)) (c₂ : SheafClasses (prod W₂ D₂)) :
    pullbackClass (prod.map (prod.lift a b) (prod.lift u v)) (ProductKernel.kernelClass c₁ c₂) =
      pullbackClass (prod.map a u) c₁ * pullbackClass (prod.map b v) c₂ := by
  refine (ProductKernel.pullbackClass_lift c₁ c₂ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · rw [Category.assoc, prod.lift_fst, Category.assoc, prod.lift_fst]
    rfl
  · rw [Category.assoc, prod.lift_snd, Category.assoc, prod.lift_snd]
    rfl

/-- **A product of classes is trivial over a point** where each of them is. -/
theorem pullbackClass_lift_pairClass {q : point k ⟶ D} (w : Fin r → (W ⟶ W₁))
    (d : Fin r → (D ⟶ D₁)) {c : SheafClasses (prod W₁ D₁)}
    (h : ∀ i, pullbackClass (prod.lift (𝟙 W₁) (toPoint W₁ ≫ q ≫ d i)) c = 1) :
    pullbackClass (prod.lift (𝟙 W) (toPoint W ≫ q)) (pairClass w d c) = 1 := by
  rw [pairClass, map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [pullbackClass_pullbackClass, prod.lift_map]
  exact ProductKernel.pullbackClass_lift_const (h i) _ _ (Category.assoc _ _ _)

end SatakeTheory.Tori

end
