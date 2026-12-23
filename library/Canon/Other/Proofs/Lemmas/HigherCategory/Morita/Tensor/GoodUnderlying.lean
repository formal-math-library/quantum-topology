import Canon.Other.Proofs.Category.GammaCategory
import Canon.Other.Proofs.HigherCategory.Morita.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.DiagonalFinality
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.StableFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.GoodColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.UnderlyingEnMonoidal

/-!
# A good symmetric monoidal quasicategory has good relative tensor products

The index of a two-sided bar construction is sifted, so in a good symmetric monoidal quasicategory
bar constructions have colimits, and a cocone in a pair which is invertible in one component and
a colimit in the other is sent to a colimit by the tensor product.

See more: Haugseng, *The higher Morita category of E_n-algebras*, Lemma 4.19; Lurie, *Higher
topos theory*, Lemma 5.5.8.4.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

namespace Canon.SegalGamma

/-- Transports of a projection and of the folding map are one and the other. -/
theorem eqToHom_comp_proj {N M : ℕ} (h : N = M) (a : Fin N) :
    eqToHom (congrArg SegalGamma.mk h) ≫ SegalGamma.proj M (Fin.cast h a) =
      SegalGamma.proj N a := by
  subst h; simp

/-- Folding is natural in transports. -/
theorem eqToHom_comp_sumMap {N M : ℕ} (h : N = M) :
    eqToHom (congrArg SegalGamma.mk h) ≫ SegalGamma.sumMap M = SegalGamma.sumMap N := by
  subst h; simp

end Canon.SegalGamma

namespace Canon.SymmetricMonoidalQuasicategory

open MultiSimplex SSet

variable {n : ℕ}

/-- The map onto the end points goes to the map folding all the cells onto the point. -/
theorem gridDiagram_map_endsMap (C : SymmetricMonoidalQuasicategory.{u}) (k : MultiSimplex n) :
    ((C.gridDiagram n).obj (SegalGamma.mk 1)).map (endsMap k).op ≫
        C.diagram.map (eqToHom (congrArg SegalGamma.mk (card_one n))) =
      C.diagram.map (SegalGamma.sumMap _) := by
  refine (C.diagram.map_comp _ _).symm.trans (congrArg C.diagram.map ?_)
  refine SegalGamma.Hom.ext (funext fun β ↦ ?_)
  obtain ⟨d, rfl⟩ := (tupleEquiv k).surjective β
  let f := (SegalGamma.smash.map (X := (SegalGamma.mk 1, SegalGamma.mk (∏ i, (k i).len)))
    (Y := (SegalGamma.mk 1, SegalGamma.mk (∏ i, (one n i).len)))
    (𝟙 _, (SegalGamma.ofSimplices n).map (endsMap k).op)).toFun (tupleEquiv k d)
  change f.bind _ = some 0
  rw [show f = some (tupleEquiv (one n) fun _ ↦ (0 : Fin 1)) from
    (gridMap_eq_some_iff (endsMap k) d _).2 fun i ↦ ⟨Nat.zero_le _, (d i).2⟩]
  have hsome : ∀ {N : ℕ} (h : N = 1) (x : Fin N),
      (eqToHom (congrArg SegalGamma.mk h) : SegalGamma.mk N ⟶ SegalGamma.mk 1).toFun x =
        some 0 := by
    rintro N rfl x
    exact congrArg some (Subsingleton.elim _ _)
  exact hsome (card_one n) _

/-- A map keeps values in the core. -/
theorem range_comp_le_core {K X Y : SSet.{u}} {g : K ⟶ X} (h : Subcomplex.range g ≤ core X)
    (f : X ⟶ Y) : Subcomplex.range (g ≫ f) ≤ core Y := by
  rintro m _ ⟨x, rfl⟩ φ
  refine isEquivalenceEdge_of_edge_eq ?_ ((h m ⟨x, rfl⟩ φ).map fun I ↦ I.map f)
  exact (NatTrans.naturality_apply f φ.op _)

/-- The index of a bar construction is sifted. -/
theorem isSifted_barIndex {k : MultiSimplex n} (φ : one n ⟶ k) :
    IsSifted_o (SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex φ)ᵒᵖ)) := by
  obtain ⟨p, -⟩ := (isWeakEquivalence_terminalFrom_nerve_barIndex φ).bijective_mapπ₀.2
    (SSet.π₀.mk ((terminal.from (Δ[0] : SSet.{0})).app _ (stdSimplex.objEquiv.symm (𝟙 _))))
  induction p with | mk v =>
  have : Nonempty (BarIndex φ)ᵒᵖ := ⟨nerveEquiv v⟩
  exact isSifted_uliftFunctor_nerve _ (isWeakEquivalence_nerve_diag_barIndex φ)

/-- Tensoring keeps a colimit over a small sifted index, if the other component is an invertible
cocone and the index is weakly contractible. -/
theorem IsGood.isColimitCylinder_tensor {S : SymmetricMonoidalQuasicategory.{u + 1}} (hS : S.IsGood)
    {A : SSet.{0}} (hA : IsSifted_o (SSet.uliftFunctor.{u, 0}.obj A))
    (hA' : IsWeakEquivalence (terminal.from A))
    {k : SSet.uliftFunctor.{u + 1, 0}.obj A ⊗ Δ[1] ⟶ S.diagram.obj (SegalGamma.mk 2)}
    {w : (S.diagram.obj (SegalGamma.mk 2)) _⦋0⦌} (hk : ι₁ ≫ k = SSet.const w) {i j : Fin 2}
    (hij : i ≠ j) (hi : Subcomplex.range (k ≫ S.projMap i) ≤ core S.underlying)
    (hj : IsColimitCylinder (k ≫ S.projMap j) ((S.projMap j).app _ w)) :
    IsColimitCylinder (k ≫ S.tensor) (S.tensor.app _ w) := by
  have := S.isQuasicategory
  have hc : IsColimitCylinder k w := (S.isColimitCylinder_iff_proj hk).2 fun l ↦ by
    obtain rfl | h := eq_or_ne l i
    · exact isColimitCylinder_of_range_le_core hA'
        (by rw [← Category.assoc, hk, SSet.const_comp]) hi
    · obtain rfl : l = j := by omega
      exact hj
  obtain ⟨H, hH, hη⟩ := hc.exists_homotopy
  rw [← hH]
  exact (isColimitCylinder_comp_iff H S.tensor).2 (hS.isColimitCocone_map hA hA' _ _ hη)

/-- In every direction a good symmetric monoidal quasicategory has colimits of bar constructions,
which the tensor product preserves. -/
theorem IsGood.hasBarColimits {S : SymmetricMonoidalQuasicategory.{u + 1}} (hS : S.IsGood)
    (i : Fin n) : HasBarColimits ((lineThrough i).op ⋙ (S.underlyingEn n).diagram) := by
  have := S.isQuasicategory
  let L := (lineThrough i).op ⋙ (S.underlyingEn n).diagram
  have h₁ : L.obj (op (one 1)) = S.underlying :=
    (EnMonoidalQuasicategory.line_one_eq (S.underlyingEn n) i).trans
      (congrArg (fun N ↦ S.diagram.obj (SegalGamma.mk N)) (card_one n))
  intro s _
  refine ⟨?_, fun c c' hne d w θ hcore _ hc' ↦ ?_⟩
  · obtain ⟨k, z, hk, hc⟩ : ∃ k z,
        ι₀ ≫ k = barDiagram s ≫ eqToHom h₁ ∧ IsColimitCylinder k z := by
      obtain ⟨η, hη⟩ := hS.exists_isColimitCocone_level (m := 1) (isSifted_barIndex.{u} longEdge)
        (barDiagram s ≫ eqToHom h₁)
      obtain ⟨H, hH⟩ := coconeSpace_o.exists_ofHomotopy_eq η
      rw [← hH] at hη
      exact ⟨H.h, _, H.h₀, (isColimitCylinder_iff H).2 hη⟩
    have hc₁ := EnMonoidalQuasicategory.isColimitCylinder_eqToHom h₁.symm hc
    obtain ⟨H, -, hη⟩ := hc₁.exists_homotopy
    have e : ι₀ ≫ k ≫ eqToHom h₁.symm = barDiagram s := by
      rw [← Category.assoc, hk, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact e ▸ ⟨_, hη⟩
  · have htwo : (lineThrough i).obj two = box (twoIn i) := lineThrough_obj i two
    have hone : (lineThrough i).obj (one 1) = one n := (lineThrough_obj i _).trans (by simp)
    have hN : 1 * ∏ j, (box (twoIn i) j).len = 2 := by
      rw [one_mul, Fintype.prod_eq_single i fun j h ↦ by simp [h]]
      simp
    let cell : Cell two → Cell (box (twoIn i)) := fun c j ↦ ⟨if j = i then c 0 else 0, by
      show _ < twoIn i j
      by_cases h : j = i
      · subst h; simpa using (c 0).2
      · simp [h]⟩
    let σ : Cell two → Fin 2 := fun c ↦ Fin.cast hN (tupleEquiv _ (cell c))
    have hσ : σ c ≠ σ c' := fun h ↦ hne (funext fun t ↦ by
      have h' := congrArg Fin.val (congrFun ((tupleEquiv _).injective (Fin.cast_injective hN h)) i)
      rw [Subsingleton.elim t 0]
      exact Fin.ext (by simpa [cell] using h'))
    let e₂ : L.obj (op two) ⟶ S.diagram.obj (SegalGamma.mk 2) :=
      (S.underlyingEn n).diagram.map (eqToHom htwo.symm).op ≫
        S.diagram.map (eqToHom (congrArg SegalGamma.mk hN))
    have push : ∀ (f : one 1 ⟶ two) (g : one n ⟶ box (twoIn i))
        (p : SegalGamma.mk 2 ⟶ SegalGamma.mk 1),
        (lineThrough i).map f ≫ eqToHom htwo = eqToHom hone ≫ g →
        ((S.gridDiagram n).obj (SegalGamma.mk 1)).map g.op ≫
            S.diagram.map (eqToHom (congrArg SegalGamma.mk (card_one n))) =
          S.diagram.map (eqToHom (congrArg SegalGamma.mk hN) ≫ p) →
        L.map f.op ≫ eqToHom h₁ = e₂ ≫ S.diagram.map p := by
      intro f g p hfg hg
      have hf : (lineThrough i).map f = eqToHom hone ≫ g ≫ eqToHom htwo.symm := by
        rw [← reassoc_of% hfg, eqToHom_trans, eqToHom_refl, Category.comp_id]
      change (S.underlyingEn n).diagram.map ((lineThrough i).map f).op ≫ _ = _
      rw [hf, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
      have hb : (S.underlyingEn n).diagram.map (eqToHom hone).op ≫ eqToHom h₁ =
          S.diagram.map (eqToHom (congrArg SegalGamma.mk (card_one n))) := by
        rw [eqToHom_op, eqToHom_map, eqToHom_map, eqToHom_trans]
        rfl
      simp only [Category.assoc]
      rw [hb]
      exact ((congrArg (_ ≫ ·) (hg.trans (S.diagram.map_comp _ _))).trans
        (Category.assoc _ _ _).symm)
    have hcell : ∀ a : Cell two, (lineThrough i).map (cellMap a) ≫ eqToHom htwo =
        eqToHom hone ≫ cellMap (cell a) := fun a ↦ box_hom_ext fun j y ↦ by
      show ((eqToHom htwo j).toOrderHom (((lineThrough i).map (cellMap a) j).toOrderHom y) : ℕ) =
        ((cellMap (cell a) j).toOrderHom ((eqToHom hone j).toOrderHom y) : ℕ)
      rw [eqToHom_apply_val, lineThrough_map_apply, cellMap_apply, eqToHom_apply_val]
      by_cases h : j = i
      · subst h; rw [dif_pos rfl, cellMap_apply]; simp [cell]
      · simp [cell, h]
    have hlong : (lineThrough i).map longEdge ≫ eqToHom htwo =
        eqToHom hone ≫ endsMap (box (twoIn i)) := box_hom_ext fun j y ↦ by
      show ((eqToHom htwo j).toOrderHom (((lineThrough i).map longEdge j).toOrderHom y) : ℕ) =
        ((endsMap (box (twoIn i)) j).toOrderHom ((eqToHom hone j).toOrderHom y) : ℕ)
      rw [eqToHom_apply_val, lineThrough_map_apply, endsMap_apply, eqToHom_apply_val]
      by_cases h : j = i
      · subst h; rw [dif_pos rfl, endsMap_apply]; simp
      · simp [h]
    have hproj : ∀ a : Cell two, L.map (cellMap a).op ≫ eqToHom h₁ = e₂ ≫ S.projMap (σ a) :=
      fun a ↦ push _ _ _ (hcell a) ((S.gridDiagram_map_cellMap (cell a)).trans
        (congrArg S.diagram.map (SegalGamma.eqToHom_comp_proj hN (tupleEquiv _ (cell a))).symm))
    have hfold : L.map longEdge.op ≫ eqToHom h₁ = e₂ ≫ S.tensor :=
      push _ _ _ hlong ((S.gridDiagram_map_endsMap _).trans
        (congrArg S.diagram.map (SegalGamma.eqToHom_comp_sumMap hN).symm))
    have hk : ι₁ ≫ θ.h ≫ e₂ = SSet.const (e₂.app _ w) := by rw [θ.h₁_assoc, SSet.const_comp]
    have happ : ∀ {g : L.obj (op two) ⟶ L.obj (op (one 1))} {p},
        g ≫ eqToHom h₁ = e₂ ≫ p → (eqToHom h₁).app _ (g.app _ w) = p.app _ (e₂.app _ w) :=
      fun h ↦ ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) w
    have hcompare : ∀ a, (θ.h ≫ L.map (cellMap a).op) ≫ eqToHom h₁ =
        (θ.h ≫ e₂) ≫ S.projMap (σ a) := fun a ↦ by simp only [Category.assoc, hproj]
    have hi : Subcomplex.range ((θ.h ≫ e₂) ≫ S.projMap (σ c)) ≤ core S.underlying := by
      rw [← hcompare]
      exact range_comp_le_core hcore _
    have hj : IsColimitCylinder ((θ.h ≫ e₂) ≫ S.projMap (σ c'))
        ((S.projMap (σ c')).app _ (e₂.app _ w)) := by
      rw [← hcompare, ← happ (hproj c')]
      exact EnMonoidalQuasicategory.isColimitCylinder_eqToHom h₁
        ((isColimitCylinder_comp_iff θ _).2 hc')
    have ht := hS.isColimitCylinder_tensor (isSifted_barIndex.{u} longEdge)
      (isWeakEquivalence_terminalFrom_nerve_barIndex longEdge) hk hσ hi hj
    rw [Category.assoc, ← hfold, ← happ hfold] at ht
    refine (isColimitCylinder_comp_iff θ _).1 ?_
    have h := EnMonoidalQuasicategory.isColimitCylinder_eqToHom h₁.symm ht
    have hz : ∀ x, (eqToHom h₁.symm).app (op ⦋0⦌) ((eqToHom h₁).app _ x) = x := fun x ↦ by
      change (eqToHom h₁ ≫ eqToHom h₁.symm).app _ x = x
      simp
    rwa [hz, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h

/-- A good symmetric monoidal quasicategory has good relative tensor products for `E_n`-algebras,
in every dimension. -/
theorem IsGood.hasGoodEnRelativeTensorProducts {S : SymmetricMonoidalQuasicategory.{u + 1}}
    (hS : S.IsGood) (n : ℕ) : HasGoodEnRelativeTensorProducts (S.underlyingEn n) :=
  fun i ↦ hS.hasBarColimits i

end Canon.SymmetricMonoidalQuasicategory
