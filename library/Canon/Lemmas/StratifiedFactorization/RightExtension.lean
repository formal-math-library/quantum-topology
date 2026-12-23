import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.InfinityCat.LocalObjects.CoconeLifts
import Canon.Lemmas.InfinityCat.OverObjectsTarget
import Canon.Lemmas.StratifiedFactorization.StructureFamilies

/-!
# `Mfld(B)` is a right extension

A right fibration over the singular manifolds is a right extension of its restriction to the basics
if its objects over `X` are the compatible families of objects over the basics that map to `X`.
Such a right fibration is equivalent to `Mfld(B)` once its restriction is equivalent to `B`.

## Main results

* `InfinityCat.LiftsHomotopiesFromOne.kanComplex_fibre`: the fibres are Kan complexes.
* `BManifold.exists_isEquivalence_forget`: `Mfld(B)` is the right extension of `B`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  Limits InfinityCat

noncomputable section

namespace InfinityCat

universe u

open scoped SSet.modelCategoryQuillen

variable {R C : SSet.{u}} {π : R ⟶ C}

/-- The fibres of a map that lifts homotopies from the end `1` are Kan complexes. -/
theorem LiftsHomotopiesFromOne.kanComplex_fibre (hπ : LiftsHomotopiesFromOne π) {M : SSet.{u}}
    {i : M ⟶ R} {b : C _⦋0⦌}
    (h : IsPullback i (stdSimplex.isTerminalObj₀.from M) π (SSet.const b)) : KanComplex M := by
  have hl : leftFibrations (stdSimplex.isTerminalObj₀.from (opFunctor.obj M)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_op_fibre h)
      hπ.leftFibrations_op
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have := hl.fibration_of_kanComplex
  have : KanComplex M.op := CobordismProgram.kanComplex_of_fibration
    (stdSimplex.isTerminalObj₀.from (opFunctor.obj M))
  have : KanComplex M.op.op := kanComplex_op
  exact @HigherCat.kanComplex_of_isIso _ _ (opFunctorCompOpFunctorIso.app M).inv _ this

end InfinityCat

namespace BManifold

open basicsOver

variable {B : CategoryOfBasics} {E E' : SSet.{1}} {p : E ⟶ snglrNerve} {j : E' ⟶ E}
  {q : E' ⟶ bscNerve}

/-- The homotopies from the basics over `X` end at `X`. -/
theorem ι₁_homotopy_ofVertex (X : snglrNerve _⦋0⦌) :
    ι₁ ≫ homotopy (SSet.const X : Δ[0] ⟶ snglrNerve) = SSet.const X := by
  rw [ι₁_homotopy, comp_const]

/-- **`Mfld(B)` is the right extension of `B`.**  Let `p` be a right fibration over the singular
manifolds whose restriction `q` to the basics is equivalent to `B`.  If the base of the cone on the
basics over each `X` is orthogonal to `p`, then `p` is equivalent to `Mfld(B)`. -/
theorem exists_isEquivalence_forget [Quasicategory snglrNerve] (sq : IsPullback j q p bscNerveι)
    (hp : LiftsHomotopiesFromOne p) (hB : LiftsHomotopiesFromOne (forget B))
    (hO : ∀ X : snglrNerve _⦋0⦌, IsOrth p (coneDesc (homotopy (SSet.const X : Δ[0] ⟶ _)) X
      (ι₁_homotopy_ofVertex X)) (coneBase _))
    {r : E' ⟶ B.carrier} (hr : IsEquivalenceOver q B.toBsc r) :
    ∃ f : E ⟶ mfld B, f ≫ forget B = p ∧ IsEquivalence f := by
  obtain ⟨hrB, g, hgq, ⟨-, H₁, H₁₀, H₁₁, hH₁, -⟩, -, H₂, H₂₀, H₂₁, hH₂, -⟩ := hr
  obtain ⟨κ, hκ₁, hκ⟩ := (hp.isOrth_ι₁ (homotopy p)).exists_lift (base p) (ι₁_homotopy p).symm
  let ρ : basicsOver p ⟶ E' := sq.lift (ι₀ ≫ κ) (toBsc p) (by rw [Category.assoc, hκ, ι₀_homotopy])
  have hρj : ρ ≫ j = ι₀ ≫ κ := sq.lift_fst _ _ _
  have hρq : ρ ≫ q = toBsc p := sq.lift_snd _ _ _
  have hρr : (ρ ≫ r) ≫ B.toBsc = toBsc p := by rw [Category.assoc, hrB, hρq]
  let f : E ⟶ mfld B := ofBasicValue p (ρ ≫ r) hρr
  have hf : f ≫ forget B = p := ofBasicValue_forget p _ hρr
  have hfρ : comap f hf ≫ basicValue B = ρ ≫ r := comap_ofBasicValue p _ hρr
  refine ⟨f, hf, hp.isEquivalence_of_fibres hB hf fun X => ?_⟩
  let U := ofVertex X
  let h : U ⊗ Δ[1] ⟶ snglrNerve := homotopy _
  have key : ∀ {N : SSet.{1}} (u : N ⟶ E) (hu : u ≫ p = SSet.const X)
      (hu' : (u ≫ f) ≫ forget B = SSet.const X), ∃ (a : N ⊗ U ⟶ E') (k : (N ⊗ U) ⊗ Δ[1] ⟶ E),
        k ≫ p = snd _ _ ▷ Δ[1] ≫ h ∧ ι₁ ≫ k = fst _ _ ≫ u ∧ ι₀ ≫ k = a ≫ j ∧
          a ≫ q = snd _ _ ≫ toBsc _ ∧ fibreValue (u ≫ f) hu' = a ≫ r := by
    intro N u hu hu'
    refine ⟨ofProd N X ≫ comap u hu ≫ ρ, (ofProd N X ≫ comap u hu) ▷ Δ[1] ≫ κ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Category.assoc, hκ, comp_whiskerRight_assoc, whiskerRight_comap_homotopy]
      exact whiskerRight_ofProd_homotopy N X
    · rw [ι₁_comp_assoc, hκ₁, Category.assoc, comap_base, ← Category.assoc, ofProd_base]
    · rw [ι₀_comp_assoc, Category.assoc, Category.assoc, Category.assoc, hρj]
    · rw [Category.assoc, Category.assoc, hρq]
      exact ofProd_toBsc N X
    · rw [fibreValue, Category.assoc, Category.assoc, ← hfρ]
      rfl
  let i : (InfinityCat.fibre p X : SSet.{1}) ⟶ E := Subcomplex.ι _
  let i' : (InfinityCat.fibre (forget B) X : SSet.{1}) ⟶ mfld B := Subcomplex.ι _
  have hM : IsPullback i (stdSimplex.isTerminalObj₀.from _) p (SSet.const X) :=
    isPullback_fibre_const p X
  have hM' : IsPullback i' (stdSimplex.isTerminalObj₀.from _) (forget B) (SSet.const X) :=
    isPullback_fibre_const (forget B) X
  have hi : i ≫ p = SSet.const X := hM.w.trans (comp_const _ _)
  have hi' : i' ≫ forget B = SSet.const X := hM'.w.trans (comp_const _ _)
  have hif : (i ≫ f) ≫ forget B = SSet.const X := by rw [Category.assoc, hf, hi]
  let m := hM'.lift (i ≫ f) (stdSimplex.isTerminalObj₀.from _) (hif.trans (comp_const _ _).symm)
  have hm : m ≫ i' = i ≫ f := hM'.lift_fst _ _ _
  refine ⟨_, _, hp.kanComplex_fibre hM, hB.kanComplex_fibre hM', i, i', m, hM, hM', hm.symm, ?_⟩
  -- the inverse
  let ev := fibreValue i' hi'
  have hb : (ev ≫ g) ≫ q = snd _ _ ≫ toBsc _ := by rw [Category.assoc, hgq, fibreValue_toBsc]
  obtain ⟨k, v, hk, hv, hk₀, hk₁⟩ := (hO X).exists_cocone_lift ((ev ≫ g) ≫ j) (by
    rw [Category.assoc, sq.w, ← Category.assoc, hb, ι₀_homotopy, Category.assoc])
  let s := hM.lift v (stdSimplex.isTerminalObj₀.from _) (hv.trans (comp_const _ _).symm)
  have hs : s ≫ i = v := hM.lift_fst _ _ _
  refine HigherCat.isWeakEquivalence_of_homotopyInverse m s ?_ ?_
  · obtain ⟨a, k', hk', hk'₁, hk'₀, ha, hav⟩ := key i hi hif
    have hmv : m ▷ U ≫ ev = a ≫ r := by
      rw [← hav, ← fibreValue_comp m hi' (by rw [hm, hif])]
      congr 1
    have e₀ : (a ▷ Δ[1] ≫ H₁ ≫ j) ≫ p = fst _ _ ≫ snd _ _ ≫ ι₀ ≫ h := by
      rw [Category.assoc, Category.assoc, sq.w, reassoc_of% hH₁,
        whiskerRight_fst_assoc, reassoc_of% ha, ι₀_homotopy]
    have e₁ : ι₀ ≫ a ▷ Δ[1] ≫ H₁ ≫ j = ι₀ ≫ k' := by
      rw [ι₀_comp_assoc, reassoc_of% H₁₀, hk'₀]
    have e₂ : ι₁ ≫ a ▷ Δ[1] ≫ H₁ ≫ j = ι₀ ≫ m ▷ U ▷ Δ[1] ≫ k := by
      rw [ι₁_comp_assoc, reassoc_of% H₁₁, ι₀_comp_assoc, hk₀, ← Category.assoc, ← hmv]
      simp only [Category.assoc]
    obtain ⟨G, hG₀, hG₁, hG⟩ := (hO X).exists_vertex_homotopy (k₀ := k') (k₁ := m ▷ U ▷ Δ[1] ≫ k)
      (v₀ := i) (v₁ := m ≫ v) hk' (by rw [Category.assoc, hk]; rfl) hk'₁
      (by rw [ι₁_comp_assoc, hk₁, whiskerRight_fst_assoc]) hi
      (by rw [Category.assoc, hv, comp_const]) _ e₀ e₁ e₂
    refine (HigherCat.HomotopyClass.mk_eq_of_homotopy (HigherCat.homotopyOfEnds
      (hM.lift G (stdSimplex.isTerminalObj₀.from _) (hG.trans (comp_const _ _).symm))
      (hM.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
      (hM.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)))).symm
    · rw [Category.assoc, hM.lift_fst, hG₀, Category.id_comp]
    · rw [Category.assoc, hM.lift_fst, hG₁, Category.assoc, hs]
  · have hvf : (v ≫ f) ≫ forget B = SSet.const X := by rw [Category.assoc, hf, hv]
    obtain ⟨a, k', hk', hk'₁, hk'₀, ha, hav⟩ := key v hv hvf
    obtain ⟨H, hH₀, hH₁', hH⟩ := hp.exists_start_homotopy hk' hk (hk'₁.trans hk₁.symm)
    have hHp : H ≫ p = (fst _ _ ≫ snd _ _ ≫ toBsc _) ≫ bscNerveι := by
      rw [hH, ι₀_comp_assoc, show ι₀ ≫ h = toBsc _ ≫ bscNerveι from ι₀_homotopy _]
      simp only [Category.assoc]
      rfl
    let H' := sq.lift H (fst _ _ ≫ snd _ _ ≫ toBsc _) hHp
    have hH'₀ : ι₀ ≫ H' = a := by
      refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, sq.lift_fst, hH₀, hk'₀]
      · rw [Category.assoc, sq.lift_snd, ι₀_fst_assoc, ha]
    have hH'₁ : ι₁ ≫ H' = ev ≫ g := by
      refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, sq.lift_fst, hH₁', hk₀]
      · rw [Category.assoc, sq.lift_snd, ι₁_fst_assoc, hb]
    obtain ⟨w, hw, hwv⟩ := exists_fibreValue_eq (ev ≫ g ≫ r) (by
      rw [Category.assoc, Category.assoc, hrB, hgq, fibreValue_toBsc])
    obtain ⟨G₁, h₁₀, h₁₁, h₁⟩ := exists_homotopy_of_fibreValue hvf hw (H' ≫ r)
      (by rw [Category.assoc, hrB, sq.lift_snd]) (by rw [← Category.assoc, hH'₀, hav])
      (by rw [← Category.assoc, hH'₁, hwv, Category.assoc])
    obtain ⟨G₂, h₂₀, h₂₁, h₂⟩ := exists_homotopy_of_fibreValue hw hi' (ev ▷ Δ[1] ≫ H₂)
      (by rw [Category.assoc, hH₂, whiskerRight_fst_assoc, Category.assoc, hrB, hgq,
        fibreValue_toBsc])
      (by rw [ι₀_comp_assoc, H₂₀, hwv]) (by rw [ι₁_comp_assoc, H₂₁, Category.comp_id])
    let w' := hM'.lift w (stdSimplex.isTerminalObj₀.from _) (hw.trans (comp_const _ _).symm)
    refine Eq.trans (b := HigherCat.HomotopyClass.mk w') ?_ ?_
    · refine HigherCat.HomotopyClass.mk_eq_of_homotopy (HigherCat.homotopyOfEnds
        (hM'.lift G₁ (stdSimplex.isTerminalObj₀.from _) (h₁.trans (comp_const _ _).symm))
        (hM'.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
        (hM'.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)))
      · rw [Category.assoc, hM'.lift_fst, h₁₀, Category.assoc, hm, reassoc_of% hs]
      · rw [Category.assoc, hM'.lift_fst, h₁₁, hM'.lift_fst]
    · refine HigherCat.HomotopyClass.mk_eq_of_homotopy (HigherCat.homotopyOfEnds
        (hM'.lift G₂ (stdSimplex.isTerminalObj₀.from _) (h₂.trans (comp_const _ _).symm))
        (hM'.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
        (hM'.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)))
      · rw [Category.assoc, hM'.lift_fst, h₂₀, hM'.lift_fst]
      · rw [Category.assoc, hM'.lift_fst, h₂₁, Category.id_comp]

end BManifold
