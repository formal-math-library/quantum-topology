import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.Morita
import Canon.Lemmas.Checks.InfinityCat.Proofs.ClassifyingDiagram
import Canon.Lemmas.RefinedNotions.TCPresentation.Proofs.CompleteAlgebras
import Canon.Lemmas.RefinedNotions.TCPresentation.Proofs.CompleteRows

/-!
# The complete directions of the algebras of finitely cocomplete linear categories

The composite algebras in the rows of a bicategory form complete Segal spaces in every direction but
the first, the one of the bimodules: in the direction of the maps of algebras as the classifying
diagrams of ∞-categories, and in the direction of the rows because these are complete.

## Main results

* `RefinedNotions.isCompleteSegalSpace_slice_castAdd_last`,
  `RefinedNotions.isCompleteSegalSpace_slice_natAdd`: the two directions.
* `RefinedNotions.satisfiesCSS_succ_of_isAlgRowsEmbedding`: the case of the algebras in `Rex_k`.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite
open InfinityCat hiding sliceFunctor
open HigherCat HigherCat.Bridge ComparisonTheorems.TCPresentation

universe w v u

namespace RefinedNotions

section Lines

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hn : 1 ≤ n)
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (hY : IsAlgRows π n Y) (k : SegalGamma)

include hπ hdeg hn hgood hY

/-- The line of a `Γ`-object of composite algebras in rows in the direction of the maps of
algebras. -/
theorem nonempty_slice_castAdd_last_iso (K : Fin (n + 1 + m) → SimplexCategory) :
    Nonempty ((Y.obj k).slice (Fin.castAdd m (Fin.last n)) K ≅ InfinityCat.classifyingDiagram
      (rowAlg π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
        ((dropFunctor (n + 1) m).obj K) : SSet.{u})) := by
  let i := Fin.castAdd m (Fin.last n)
  let I := (initFunctor n).obj ((takeFunctor (n + 1) m).obj K)
  let l := (dropFunctor (n + 1) m).obj K
  have hI : (Functor.const SimplexCategory).obj I =
      sliceFunctor i K ⋙ takeFunctor (n + 1) m ⋙ initFunctor n := Functor.pi_ext _ _ fun t =>
    (sliceFunctor_comp_eval_of_ne (i := i) (j := Fin.castAdd m t.castSucc)
      (fun h => (Fin.castSucc_lt_last t).ne (Fin.castAdd_injective _ _ h)) K).symm
  have hl : (Functor.const SimplexCategory).obj l =
      sliceFunctor i K ⋙ dropFunctor (n + 1) m := Functor.pi_ext _ _ fun t =>
    (sliceFunctor_comp_eval_of_ne (i := i) (j := Fin.natAdd (n + 1) t)
      (fun h => by simp [i, Fin.ext_iff] at h; omega) K).symm
  have hj : 𝟭 SimplexCategory = sliceFunctor i K ⋙ takeFunctor (n + 1) m ⋙
      Pi.eval (fun _ => SimplexCategory) (Fin.last n) := (sliceFunctor_comp_eval_self i K).symm
  refine nonempty_restriction_iso hπ hdeg hn hgood hY k (sliceFunctor i K) (eqToIso hI)
    (eqToIso hl) (eqToIso hj) (InfinityCat.classifyingDiagram (rowAlg π n k I l : SSet.{u}))
    (fun j => chainsIncl k π I l j) (fun j => mono_chainsIncl k π I l j) (fun _ => rfl)
    fun {c c'} f => ?_
  show InfinityCat.coreMap ((MonoidalClosed.pre (SSet.stdSimplex.{u}.map f)).app _) ≫
    chainsIncl k π I l c = chainsIncl k π I l c' ≫ tripleMap 𝒱 k (𝟙 I) (𝟙 l) f
  rw [tripleMap_id_id, chainsIncl, chainsIncl]
  simp only [Category.assoc]
  refine (InfinityCat.coreMap_ι_assoc _ _).trans ?_
  rw [← (MonoidalClosed.pre (SSet.stdSimplex.{u}.map f)).naturality_assoc,
    ← (MonoidalClosed.pre (SSet.stdSimplex.{u}.map f)).naturality]

/-- In the direction of the maps of algebras composite algebras in rows form complete Segal
spaces. -/
theorem isCompleteSegalSpace_slice_castAdd_last (K : Fin (n + 1 + m) → SimplexCategory) :
    IsCompleteSegalSpace ((Y.obj k).slice (Fin.castAdd m (Fin.last n)) K) := by
  have := quasicategory_rowAlg (n := n) hπ k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
    ((dropFunctor (n + 1) m).obj K)
  obtain ⟨e⟩ := nonempty_slice_castAdd_last_iso hπ hdeg hn hgood hY k K
  exact (Checks.ClassifyingDiagram.isCompleteSegalSpace _).of_iso e.symm

/-- The line of a `Γ`-object of composite algebras in the direction of a row. -/
theorem nonempty_slice_natAdd_iso (i : Fin m) (K : Fin (n + 1 + m) → SimplexCategory) :
    Nonempty ((Y.obj k).slice (Fin.natAdd (n + 1) i) K ≅
      (sliceFunctor i ((dropFunctor (n + 1) m).obj K)).op ⋙
        rowAlgFunctor k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) hπ hdeg ⋙
          coreMaps (SSet.stdSimplex.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))) := by
  let i' := Fin.natAdd (n + 1) i
  let I := (initFunctor n).obj ((takeFunctor (n + 1) m).obj K)
  let l := (dropFunctor (n + 1) m).obj K
  let J := (takeFunctor (n + 1) m).obj K (Fin.last n)
  have hI : (Functor.const SimplexCategory).obj I =
      sliceFunctor i' K ⋙ takeFunctor (n + 1) m ⋙ initFunctor n := Functor.pi_ext _ _ fun t =>
    (sliceFunctor_comp_eval_of_ne (i := i') (j := Fin.castAdd m t.castSucc)
      (fun h => by simp [i', Fin.ext_iff] at h; omega) K).symm
  have hl : sliceFunctor i l = sliceFunctor i' K ⋙ dropFunctor (n + 1) m :=
    Functor.pi_ext _ _ fun t => by
      by_cases h : t = i
      · subst h
        exact (sliceFunctor_comp_eval_self t l).trans (sliceFunctor_comp_eval_self _ K).symm
      · exact (sliceFunctor_comp_eval_of_ne h l).trans (sliceFunctor_comp_eval_of_ne
          (j := Fin.natAdd (n + 1) t) (fun e => h (Fin.natAdd_injective _ _ e)) K).symm
  have hj : (Functor.const SimplexCategory).obj J = sliceFunctor i' K ⋙ takeFunctor (n + 1) m ⋙
      Pi.eval (fun _ => SimplexCategory) (Fin.last n) :=
    (sliceFunctor_comp_eval_of_ne (i := i') (j := Fin.castAdd m (Fin.last n))
      (fun h => by simp [i', Fin.ext_iff] at h; omega) K).symm
  let Δj := SSet.stdSimplex.{u}.obj J
  refine nonempty_restriction_iso hπ hdeg hn hgood hY k (sliceFunctor i' K) (eqToIso hI)
      (eqToIso hl) (eqToIso hj) _ (fun a => chainsIncl k π I ((sliceFunctor i l).obj a) J)
        (fun a => mono_chainsIncl k π I _ J) (fun _ => rfl) fun {a b} f => ?_
  show InfinityCat.coreMap _ ≫ chainsIncl k π I _ J =
    chainsIncl k π I _ J ≫ tripleMap 𝒱 k (𝟙 I) ((sliceFunctor i l).map f) (𝟙 J)
  have eS : shapeMap 𝒱 k (𝟙 I) ((sliceFunctor i l).map f) = (ihom (NDelta.over.{u} I)).map
      ((ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map ((sliceFunctor i l).map f).op) ▷
        NDelta.{u} n) := by
    refine (congrArg (_ ≫ ·) ((congrArg
      (fun F : NDelta.over.{u} I ⟶ NDelta.over.{u} I => (MonoidalClosed.pre F).app _)
      (show _ = 𝟙 _ from (NDelta.overFunctor.{u} n).map_id I)).trans ?_)).trans
        (Category.comp_id _)
    rw [MonoidalClosed.pre_id]
    rfl
  have eT : tripleMap 𝒱 k (𝟙 I) ((sliceFunctor i l).map f) (𝟙 J) =
      (ihom Δj).map (shapeMap 𝒱 k (𝟙 I) ((sliceFunctor i l).map f)) := by
    refine (congrArg (_ ≫ ·) ((congrArg
      (fun F : Δj ⟶ Δj => (MonoidalClosed.pre F).app _)
      (show _ = 𝟙 _ from SSet.stdSimplex.{u}.map_id J)).trans ?_)).trans (Category.comp_id _)
    rw [MonoidalClosed.pre_id]
    rfl
  rw [eT, eS]
  simp only [chainsIncl, Category.assoc]
  refine (InfinityCat.coreMap_ι_assoc _ _).trans (congrArg (SSet.Subcomplex.ι _ ≫ ·) ?_)
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact ((ihom Δj).map_comp _ _).symm.trans
    (congrArg _ ((rowAlgShift_incl k I hπ hdeg _).trans (Category.assoc _ _ _)))

end Lines

/-- In the direction of the rows composite algebras in the rows of a bicategory form complete Segal
spaces. -/
theorem isCompleteSegalSpace_slice_natAdd {B : Type u} [Bicategory.{w, v} B]
    {π : rows B ⟶ (Functor.const _).obj NFin.{max u v w}} {n : ℕ} (hn : 1 ≤ n)
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hdeg : ∀ (l : Fin 1 → SimplexCategory) (e : ((rows B).obj (op (zeroIndex 1))) _⦋1⦌),
      IsCoCartesianEdge (π.app (op (zeroIndex 1))) e →
        IsCoCartesianEdge (π.app (op l)) (((rows B).map (toZero l).op).app _ e))
    (hc : IsCompatibleRows (nerve (DeltaCat.{max u v w} 1)ᵒᵖ) π)
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max u v w} (n + 1 + 1)} (hY : IsAlgRows π n Y)
    (k : SegalGamma) (K : Fin (n + 1 + 1) → SimplexCategory) :
    IsCompleteSegalSpace ((Y.obj k).slice (Fin.natAdd (n + 1) 0) K) := by
  have := hπ (op (zeroIndex 1))
  obtain ⟨e⟩ := nonempty_slice_natAdd_iso hπ hdeg hn
    (fun _ _ hr => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric hc.1 hr) hY k 0 K
  refine (isCompleteSegalSpace_rowAlgFunctor k _ hπ hdeg (isIso_imageRowIncl_app B) _ _ ?_
    ((isNUpleSegal_of_isAlgRows_rows hn hπ hdeg hc hY k _ K).of_iso e)).of_iso e.symm
  exact isCompleteSegalSpace_chainNerve B _

/-- **The algebras in `Rex_k` are complete in the two directions after the one of the
bimodules.** -/
theorem satisfiesCSS_succ_of_isAlgRowsEmbedding {k : Type w} [CommRing k]
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (h : IsAlgRowsEmbedding (rexProj k) ι)
    (m : SegalGamma) (i : Fin (1 + 1)) : SatisfiesCSS (Y.obj m) i.succ := by
  have hπ := RexOp.isSymmetricMonoidal_rowsProj k
  revert i
  refine Fin.forall_fin_two.2 ⟨fun _ => ?_, fun _ => ?_⟩
  · exact isCompleteSegalSpace_slice_castAdd_last (n := 1) hπ
      (fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he) le_rfl
        (fun _ _ => hasGoodRelativeTensorProducts_rexProj k) ⟨ι, h⟩ m _
  · exact isCompleteSegalSpace_slice_natAdd (n := 1) le_rfl hπ
      (fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he)
        (isCompatibleRows_rexProj_realizations k) ⟨ι, h⟩ m _

end RefinedNotions
