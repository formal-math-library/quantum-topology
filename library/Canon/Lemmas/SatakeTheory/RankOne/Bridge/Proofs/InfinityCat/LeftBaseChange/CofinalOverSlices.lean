import Canon.Bridge.Proofs.InfinityCat.Sifted.LeftBaseChange
import Canon.Lemmas.InfinityCat.Filtered.ConePoints
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.KanExtensions.CofinalDetection

/-!
# Over-slices of a left fibration with a cofinal index

Let `W ⟶ X` be the base change of a left fibration `p : Y ⟶ Z` along `c` and `T' ⟶ W` that of
`j : T ⟶ X`. A point of the over-slice of `T'` at a vertex `w` is a point of the over-slice `L`
of `T` at the image `S` of `w` with a path in `Y` over its leg, ending at the image of `w`. So if
`q : L ⟶ I` is cofinal and the legs come from a cocone `K` on `I`, the over-slice is the base
change of `q` along the left fibration of the paths over `K`, and it is weakly contractible as soon
as these paths are.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1 and Proposition 4.1.2.15.

## Main results

* `SSet.isContractible_overSlice_of_cofinal`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat SatakeTheory.RankOne.InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.altSliceOver

open _root_.InfinityCat.altSliceOver

variable {W P : SSet.{u}}

/-- A cylinder ending at a vertex is the cocone of a map to the slice over it. -/
theorem exists_cylinder_eq_cocone {x : W _⦋0⦌} (E : P ⊗ Δ[1] ⟶ W) (h : SSet.ι₁ ≫ E = SSet.const x) :
    ∃ s : P ⟶ altSliceOver (SSet.yonedaEquiv.symm x),
      s ▷ Δ[1] ≫ cocone x = E ∧ s ≫ altSliceOver.forget _ = SSet.ι₀ ≫ E := by
  have hx : (SSet.yonedaEquiv.symm x : Δ[0] ⟶ W) = SSet.const x :=
    ((Equiv.eq_symm_apply _).2 (SSet.yonedaEquiv_const x)).symm
  let s : P ⟶ altSliceOver (SSet.yonedaEquiv.symm x) :=
    altSliceOver.lift (fst P Δ[0] ▷ Δ[1] ≫ E) (SSet.ι₀ ≫ E)
      (by rw [SSet.ι₀_comp_assoc])
      (by rw [SSet.ι₁_comp_assoc, h, hx, SSet.comp_const, SSet.comp_const])
  refine ⟨s, ?_, lift_forget _ _ _ _⟩
  have e : CartesianMonoidalCategory.lift (𝟙 P) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ▷
    Δ[1] ≫
      (fst P Δ[0] ▷ Δ[1]) = 𝟙 _ := by
    rw [← comp_whiskerRight, CartesianMonoidalCategory.lift_fst, id_whiskerRight]
  rw [← cancel_epi (𝟙 _), ← e, Category.assoc, whiskerRight_comp_cocone, lift_eval, Category.assoc]

end SatakeTheory.RankOne.InfinityCat.altSliceOver

namespace SatakeTheory.RankOne.SSet

open _root_.SSet
open Eventual

/-- **The over-slice of a base-changed left fibration is weakly contractible** when the over-slice
of the base has a cofinal map to the index of a cocone whose paths are weakly contractible. -/
theorem isContractible_overSlice_of_cofinal {X Z Y T W T' I : SSet.{u}} {c : X ⟶ Z} {p : Y ⟶ Z}
    (hp : leftFibrations p) {wX : W ⟶ X} {wY : W ⟶ Y} (hW : IsPullback wX wY c p) {j : T ⟶ X}
    {tT : T' ⟶ T} {tW : T' ⟶ W} (hT : IsPullback tT tW j wX) (w : W _⦋0⦌)
    {q : (baseChange.complex (altSliceOver.forget (SSet.yonedaEquiv.symm (wX.app _ w)))
       j : SSet.{u}) ⟶
      I} (hq : InfinityCat.IsCofinal q) (K : I ⊗ Δ[1] ⟶ Z)
    (hqK : q ▷ Δ[1] ≫ K =
      ((baseChange.complex (altSliceOver.forget (SSet.yonedaEquiv.symm (wX.app _ w))) j).ι ≫
        snd _ _) ▷ Δ[1] ≫ altSliceOver.cocone (wX.app _ w) ≫ c)
    (hK : ι₁ ≫ K = const (c.app _ (wX.app _ w)))
    (hM : IsContractible (conePoints p K (wY.app _ w))) :
    IsContractible (baseChange.complex
      (altSliceOver.forget (SSet.yonedaEquiv.symm w)) tW : SSet.{u}) := by
  let S := wX.app _ w
  let L := baseChange.complex (altSliceOver.forget (SSet.yonedaEquiv.symm S)) j
  let A := baseChange.complex (altSliceOver.forget (SSet.yonedaEquiv.symm w)) tW
  let B := baseChange.complex (conePointsBase p K (wY.app _ w)) q
  have hend : ι₁ ≫ K = const (p.app _ (wY.app _ w)) := by
    rw [hK]
    exact congrArg (fun z => (const z : I ⟶ Z))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hW.w (op ⦋0⦌)) w)
  have hA : A.ι ≫ fst _ _ ≫ tW = A.ι ≫ snd _ _ ≫ altSliceOver.forget _ :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2
  have hL : L.ι ≫ fst _ _ ≫ j = L.ι ≫ snd _ _ ≫ altSliceOver.forget _ :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2
  have hB : B.ι ≫ fst _ _ ≫ q = B.ι ≫ snd _ _ ≫ conePointsBase p K (wY.app _ w) :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2
  -- from the over-slice to the paths
  let E : (A : SSet.{u}) ⊗ Δ[1] ⟶ W := (A.ι ≫ snd _ _) ▷ Δ[1] ≫ altSliceOver.cocone w
  have hE₀ : ι₀ ≫ E = A.ι ≫ fst _ _ ≫ tW := by
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hA, Category.assoc]
  have hE₁ : ι₁ ≫ E = const w := by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  obtain ⟨s, hs, hs₀⟩ := altSliceOver.exists_cylinder_eq_cocone (E ≫ wX) (x := S)
    (by rw [reassoc_of% hE₁, const_comp])
  rw [reassoc_of% hE₀] at hs₀
  let l : (A : SSet.{u}) ⟶ L := Subcomplex.lift (lift (A.ι ≫ fst _ _ ≫ tT) s) (by
    rintro m _ ⟨z, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hT.w m) _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs₀ m) z).symm)
  have hl₁ : l ≫ L.ι ≫ fst _ _ = A.ι ≫ fst _ _ ≫ tT := rfl
  have hl₂ : l ≫ L.ι ≫ snd _ _ = s := rfl
  let m : (A : SSet.{u}) ⟶ conePoints p K (wY.app _ w) := conePointsMk (E ≫ wY) (l ≫ q)
    (by
      rw [comp_whiskerRight_assoc, hqK, ← comp_whiskerRight_assoc, hl₂, reassoc_of% hs,
        Category.assoc, hW.w])
    (by rw [reassoc_of% hE₁, const_comp])
  let Φ : (A : SSet.{u}) ⟶ B := Subcomplex.lift (lift l m) (by
    rintro n _ ⟨z, rfl⟩
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (conePointsMk_base (E ≫ wY) (l ≫ q) _ _) n) z).symm)
  -- from the paths to the over-slice
  let lB : (B : SSet.{u}) ⟶ L := B.ι ≫ fst _ _
  let mB : (B : SSet.{u}) ⟶ conePoints p K (wY.app _ w) := B.ι ≫ snd _ _
  let F : (B : SSet.{u}) ⊗ Δ[1] ⟶ W :=
    hW.lift ((lB ≫ L.ι ≫ snd _ _) ▷ Δ[1] ≫ altSliceOver.cocone S) (conePointsEval mB) (by
      rw [conePointsEval_comp, Category.assoc, comp_whiskerRight, Category.assoc, ← hqK,
        ← comp_whiskerRight_assoc]
      exact congrArg (fun r => r ▷ Δ[1] ≫ K)
        ((Category.assoc _ _ _).trans (hB.trans (Category.assoc _ _ _).symm)))
  have hF₁ : ι₁ ≫ F = const w := by
    refine hW.hom_ext ?_ ?_
    · rw [Category.assoc, hW.lift_fst, ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const,
        const_comp]
    · rw [Category.assoc, hW.lift_snd, ι₁_conePointsEval, const_comp]
  obtain ⟨sB, hsB, hsB₀⟩ := altSliceOver.exists_cylinder_eq_cocone F hF₁
  let tB : (B : SSet.{u}) ⟶ T' := hT.lift (lB ≫ L.ι ≫ fst _ _) (ι₀ ≫ F) (by
    rw [Category.assoc ι₀ F, hW.lift_fst, ι₀_comp_assoc, altSliceOver.ι₀_cocone]
    simp only [Category.assoc, hL])
  let Ψ : (B : SSet.{u}) ⟶ A := Subcomplex.lift (lift tB sB) (by
    rintro n _ ⟨z, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hT.lift_snd _ _ _) n) z).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hsB₀ n) z).symm)
  have hΨ₁ : Ψ ≫ A.ι ≫ fst _ _ = tB := rfl
  have hΨ₂ : Ψ ≫ A.ι ≫ snd _ _ = sB := rfl
  have hΨE : Ψ ▷ Δ[1] ≫ E = F := by
    rw [← comp_whiskerRight_assoc, hΨ₂, hsB]
  have hΦ₁ : Φ ≫ lB = l := rfl
  have hΦ₂ : Φ ≫ mB = m := rfl
  have hΦF : Φ ▷ Δ[1] ≫ F = E := by
    refine hW.hom_ext ?_ ?_
    · rw [Category.assoc, hW.lift_fst, ← comp_whiskerRight_assoc, reassoc_of% hΦ₁, hl₂, hs]
    · rw [Category.assoc, hW.lift_snd, conePointsEval_naturality, hΦ₂, conePointsEval_mk]
  have hinv₁ : Φ ≫ Ψ = 𝟙 _ := by
    rw [← cancel_mono A.ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, hΨ₁, Category.id_comp]
      refine hT.hom_ext ?_ ?_
      · rw [Category.assoc, hT.lift_fst, reassoc_of% hΦ₁, hl₁, Category.assoc]
      · rw [Category.assoc, hT.lift_snd, ← ι₀_comp_assoc, hΦF, hE₀, Category.assoc]
    · rw [Category.assoc, Category.assoc, hΨ₂, Category.id_comp]
      refine altSliceOver.hom_ext_cocone ?_
      rw [comp_whiskerRight, Category.assoc, hsB, hΦF]
  have hinv₂ : Ψ ≫ Φ = 𝟙 _ := by
    have hlB : Ψ ≫ l = lB := by
      rw [← cancel_mono L.ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, hl₁, reassoc_of% hΨ₁, hT.lift_fst]
        simp only [lB, Category.assoc]
      · rw [Category.assoc, Category.assoc, hl₂]
        refine altSliceOver.hom_ext_cocone ?_
        rw [comp_whiskerRight, Category.assoc, hs, reassoc_of% hΨE, hW.lift_fst]
        simp only [lB, Category.assoc]
    rw [← cancel_mono B.ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.id_comp, hΦ₁, hlB]
    · rw [Category.assoc, Category.assoc, Category.id_comp, hΦ₂]
      refine conePoints_hom_ext ?_ ?_
      · rw [← conePointsEval_naturality, conePointsEval_mk, reassoc_of% hΨE, hW.lift_snd]
      · rw [Category.assoc, conePointsMk_base, reassoc_of% hlB]
        exact (Category.assoc _ _ _).trans (hB.trans (Category.assoc _ _ _).symm)
  -- the base change of the cofinal map along the left fibration of the paths
  refine InfinityCat.KanExtensions.isContractible_of_isWeakEquivalence_toPt ?_
  rw [stdSimplex.isTerminalObj₀.hom_ext (toPt_o _) (Φ ≫ (B.ι ≫ snd _ _) ≫ toPt_o _)]
  have : IsIso Φ := ⟨Ψ, hinv₁, hinv₂⟩
  exact (Canon.IsWeakEquivalence.of_isIso Φ).comp
    (((leftFibrations_conePointsBase hp hend).isWeakEquivalence_baseChange_snd hq).comp
      (isWeakEquivalence_toPt_of_isContractible hM))

end SatakeTheory.RankOne.SSet

end
