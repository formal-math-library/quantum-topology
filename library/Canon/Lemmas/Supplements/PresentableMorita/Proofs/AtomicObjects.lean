import Canon.Lemmas.Checks.InfinityCat.Proofs.ClassifyingEquivalence
import Canon.Lemmas.HigherFusion.Condensation.Proofs.CompleteSource
import Canon.Lemmas.InfinityCat.BarTautologicalMap
import Canon.Lemmas.InfinityCat.Proofs.RigidifiedMappingSpaces
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.InfinityCat.SegalRow.Basic
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafMembers

/-!
# Atomic objects of free cocompletions

A small infinity-category in which all idempotents split contains the retracts of its objects in
every larger infinity-category.  So it contains all atomic objects of its free cocompletion.

## Main results

* `HigherFusion.condenses_of_retract`: retracts of objects of an infinity-category are condensates.
* `Supplements.exists_iso_of_retract`
* `Supplements.IsFreeCocompletion.exists_iso_of_isAtomic`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat HigherCat HigherCat.NUpleSimplicialSpace
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open Checks.FullyFaithfulSegal (objectOf objectOf_surjective objectOf_objMap)
open InfinityCat.BarTautological (diagramVertexEquiv diagramVertexEquiv_map)

namespace HigherFusion

/-- A triangle whose long edge is degenerate is a condensation. -/
theorem condenses_of_triangle {X : NUpleSimplicialSpace.{u} 1} {x y : X.Obj}
    (t : (X.zeroSlice _⦋2⦌) _⦋0⦌) (hx : triangleVertex X.zeroSlice t 1 = X.objZero x)
    (ht : (X.zeroSlice.δ 1).app (op ⦋0⦌) t = (X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero y)) :
    Condenses X x y := by
  have h₀ : triangleVertex X.zeroSlice t 0 = X.objZero y :=
    (edgeSource_δ X.zeroSlice t 1).symm.trans
      ((congrArg _ ht).trans (mapSpace.edgeSource_σ X.zeroSlice (X.objZero y)))
  have h₂ : triangleVertex X.zeroSlice t 2 = X.objZero y :=
    (edgeTarget_δ X.zeroSlice t 1).symm.trans
      ((congrArg _ ht).trans (mapSpace.edgeTarget_σ X.zeroSlice (X.objZero y)))
  let s := HigherCat.compSpace.point X.zeroSlice t h₀ hx h₂
  have e : (HigherCat.compSpace.composite X.zeroSlice (X.objZero y) (X.objZero x)
      (X.objZero y)).app (op ⦋0⦌) s = X.idHom y := by
    refine (HigherCat.compSpace.composite_point X.zeroSlice t h₀ hx h₂).trans ?_
    rw [idHom_eq_idPoint, mapSpace.idPoint_eq_point]
    congr 1
  let s' : (X.compSpace y x y).Obj := s
  have c : Edge (objMap (X.compComposite y x y) s') (X.idHom y) :=
    (show objMap (X.compComposite y x y) s' = X.idHom y from e) ▸ Edge.id _
  exact ⟨⟨s', c⟩⟩

/-- In the classifying diagram of an infinity-category an object condenses onto its retracts: the
triangle `s` is the retraction. -/
theorem condenses_of_retract {D : SSet.{u}} {x y : (classifyingSegalSpace.obj D).Obj}
    {s : D _⦋2⦌} (hx : D.δ 0 (D.δ 2 s) = objectOf x) (hy : D.δ 1 s = D.σ 0 (objectOf y)) :
    Condenses (classifyingSegalSpace.obj D) x y := by
  have h₀ (z : (classifyingSegalSpace.obj D).Obj) :
      diagramVertexEquiv D 0 ((classifyingSegalSpace.obj D).objZero z) = objectOf z :=
    (classifyingSegalSpace.evalAt_app_vertex ((classifyingSegalSpace.obj D).objZero z).1).symm
  have ht {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋2⦌) : diagramVertexEquiv D m (((classifyingDiagram D).map θ.op).app _
      ((diagramVertexEquiv D 2).symm s)) = D.map θ.op s :=
    (diagramVertexEquiv_map D θ _).trans (congrArg (D.map θ.op) (Equiv.apply_symm_apply _ _))
  refine condenses_of_triangle ((diagramVertexEquiv D 2).symm s) ?_ ?_
  · refine (diagramVertexEquiv D 0).injective ((ht (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).trans ?_)
    rw [h₀, show SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 =
      SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 from by ext j; fin_cases j; rfl, op_comp,
      Functor.map_comp_apply]
    exact hx
  · refine (diagramVertexEquiv D 1).injective ((ht (SimplexCategory.δ 1)).trans ?_)
    refine hy.trans (Eq.trans ?_ (diagramVertexEquiv_map D (SimplexCategory.σ 0) _).symm)
    exact congrArg (D.σ 0) (h₀ y).symm

end HigherFusion

namespace Supplements

/-- A small infinity-category in which all idempotents split contains the retracts of its objects in
every larger one. -/
theorem exists_iso_of_retract {C : CatObj.{w}}
    (hC : HigherFusion.IsCondensationComplete (classifying.obj C).obj) {X : SSet.{w + 1}}
    [Quasicategory X] (hX : HasSmallFillers.{w} X)
    {j : SSet.uliftFunctor.{w + 1}.obj C.carrier ⟶ X} (hj : InfinityCat.IsFullyFaithful j)
    {x : X _⦋0⦌} {c : (SSet.uliftFunctor.{w + 1}.obj C.carrier) _⦋0⦌}
    (r : Retract (hoObj x) (hoObj (j.app _ c))) :
    ∃ c, Nonempty (hoObj x ≅ hoObj (j.app _ c)) := by
  have : Quasicategory (SSet.uliftFunctor.{w + 1}.obj C.carrier) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  let S : Set (X _⦋0⦌) := insert x (Set.range (j.app (op ⦋0⦌)))
  have : ∀ n, Small.{w} ((SSet.uliftFunctor.{w + 1}.obj C.carrier).obj n) := fun n =>
    (SSet.Ulift.small_obj_iff _ n).2 inferInstance
  have : Small.{w} S := inferInstance
  let I : SSet.{w + 1} := (InfinityCat.fullSubcomplex X S : SSet.{w + 1})
  have : Quasicategory I := quasicategory_fullSubcomplex S
  have : Small.{w} (I _⦋0⦌) := small_of_injective
    (f := fun x : I _⦋0⦌ => (⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩ : S))
    fun x y h => Subtype.ext (congrArg (fun z : S => z.1) h)
  let j' : SSet.uliftFunctor.{w + 1}.obj C.carrier ⟶ I := Subcomplex.lift j (by
    rintro d _ ⟨y, rfl⟩ v
    exact Or.inr ⟨_, NatTrans.naturality_apply j v.op y⟩)
  have hj' : InfinityCat.IsFullyFaithful j' :=
    isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcomplex_ι S) hj
  obtain ⟨J, hJ, k, q, H, hkq, H₀, H₁, -, hH⟩ := (hX.fullSubcomplex S).exists_smallRetract
  obtain ⟨D, ⟨e⟩⟩ := SSet.Ulift.exists_iso.{w + 1, w} J
  have hJq : Quasicategory J := quasicategory_of_retract k q hkq
  have hDq : Quasicategory (SSet.uliftFunctor.{w + 1}.obj D) :=
    quasicategory_of_retract e.hom e.inv e.hom_inv_id
  have hD : Quasicategory D := (SSet.Ulift.quasicategory_iff D).1 hDq
  have hq : InfinityCat.IsEquivalence (q ≫ e.inv) := by
    refine ⟨inferInstance, inferInstance, e.hom ≫ k, ⟨H, H₀, H₁.trans (by simp), hH⟩, ?_⟩
    rw [Category.assoc, reassoc_of% hkq, e.hom_inv_id]
    exact areNaturallyEquivalent_refl _
  let F : C.carrier ⟶ D := SSet.Ulift.fullyFaithful.preimage (j' ≫ q ≫ e.inv)
  have hF : SSet.uliftFunctor.{w + 1}.map F = j' ≫ q ≫ e.inv :=
    SSet.Ulift.fullyFaithful.map_preimage _
  have hF' : InfinityCat.IsFullyFaithful F := isFullyFaithful_ulift_iff.1
    (hF ▸ isFullyFaithful_comp_of_quasicategory hj' hq.isFullyFaithful_mapSpace)
  have hr (z : I _⦋0⦌) : ∃ c, Nonempty (Retract (hoObj z) (hoObj (j'.app _ c))) := by
    obtain h | ⟨c', h⟩ := (vertex_mem_fullSubcomplex_iff _).1 z.2
    · have := full_mapHomotopyCategory_ι (C := X) S
      have := faithful_mapHomotopyCategory_ι (C := X) S
      let G := mapHomotopyCategory ((truncation 2).map (InfinityCat.fullSubcomplex X S).ι)
      have t : Retract (G.obj (hoObj z)) (G.obj (hoObj (j'.app _ c))) :=
        (Retract.ofIso (eqToIso (congrArg hoObj h))).trans r
      exact ⟨c, ⟨⟨G.preimage t.i, G.preimage t.r, G.map_injective ((G.map_comp _ _).trans
        ((congrArg₂ (· ≫ ·) (G.map_preimage _) (G.map_preimage _)).trans
          (t.retract.trans (G.map_id _).symm)))⟩⟩⟩
    · exact ⟨c', ⟨Retract.ofIso (eqToIso (congrArg hoObj (Subtype.ext h.symm)))⟩⟩
  have hex : HigherFusion.CondensatesExhaust (classifyingSegalSpace.map F) := fun y => by
    let y' : (SSet.uliftFunctor.{w + 1}.obj D) _⦋0⦌ := ⟨objectOf y⟩
    obtain ⟨c, ⟨t⟩⟩ := hr ((e.hom ≫ k).app _ y')
    obtain ⟨x₀, hx₀⟩ := objectOf_surjective c.down
    let t' : Retract (hoObj ((q ≫ e.inv).app _ ((e.hom ≫ k).app _ y')))
      (hoObj ((q ≫ e.inv).app _ (j'.app _ c))) :=
        t.map (mapHomotopyCategory ((truncation 2).map (q ≫ e.inv)))
    have e₁ : (q ≫ e.inv).app _ ((e.hom ≫ k).app _ y') = y' := by
      have : (e.hom ≫ k) ≫ q ≫ e.inv = 𝟙 _ := by
        rw [Category.assoc, reassoc_of% hkq, e.hom_inv_id]
      exact congrArg (fun f : SSet.uliftFunctor.{w + 1}.obj D ⟶ _ => f.app (op ⦋0⦌) y') this
    have e₂ : (q ≫ e.inv).app _ (j'.app _ c) = ⟨F.app _ c.down⟩ :=
      congrArg (fun f : SSet.uliftFunctor.{w + 1}.obj C.carrier ⟶
        SSet.uliftFunctor.{w + 1}.obj D => f.app (op ⦋0⦌) c) hF.symm
    rw [e₁, e₂] at t'
    obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq t'.i
    obtain ⟨p, hp⟩ := TwoCells.exists_homMk_eq t'.r
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff i p (Edge.id _)).2 (by
      rw [hi, hp]
      exact t'.retract.trans (HomotopyCategory.homMk_id _).symm)
    refine ⟨x₀, HigherFusion.condenses_of_retract (s := s.simplex.down) ?_ ?_⟩
    · rw [objectOf_objMap, hx₀]
      exact congrArg ULift.down
        ((congrArg ((SSet.uliftFunctor.{w + 1}.obj D).δ 0) s.d₂).trans i.tgt_eq)
    · exact congrArg ULift.down s.d₁
  have h := HigherFusion.Condensation.isDwyerKanEquivalence_of_condensatesExhaust
    (C := classifying.obj C) (D := classifying.obj (⟨D, hD⟩ : SSet.QCat.{w})) (classifying.map F)
    ((Checks.FullyFaithfulSegal.isFullyFaithful_classifyingSegalSpace_map_iff F).2 hF') hex hC
    fun _ _ => trivial
  have hE : InfinityCat.IsEquivalence F :=
    (isEquivalence_iff_isWeakEquivalence_classifyingSegalSpace_map F).2 fun K =>
      h.isWeakEquivalence_app_of_isCompleteNFoldSegal (classifying.obj C).property
        (classifying.obj (⟨D, hD⟩ : SSet.QCat.{w})).property K
  have hE' : InfinityCat.IsEquivalence j' :=
    hq.of_comp_right (hF ▸ CatTransfer.isEquivalence_uliftMap hE)
  obtain ⟨-, -, G, -, hG⟩ := hE'
  let x' : I _⦋0⦌ := ⟨x, (vertex_mem_fullSubcomplex_iff _).2 (Or.inl rfl)⟩
  obtain ⟨i⟩ := nonempty_hoIso_map (InfinityCat.fullSubcomplex X S).ι
    (vertexIso_app_of_areNaturallyEquivalent hG x')
  exact ⟨_, ⟨i.symm⟩⟩

/-- **Atomic objects of free cocompletions.**  If all idempotents split in a small
infinity-category, every atomic object of its free cocompletion is one of its objects. -/
theorem IsFreeCocompletion.exists_iso_of_isAtomic {C : CatObj.{w}}
    (hC : HigherFusion.IsCondensationComplete (classifying.obj C).obj) {X : SSet.{w + 1}}
    [Quasicategory X] {j : SSet.uliftFunctor.{w + 1}.obj C.carrier ⟶ X}
    (hj : IsFreeCocompletion.{w} j) (hX : HasSmallColimits.{w} X) {x : X _⦋0⦌}
    (hx : IsAtomic.{w} x) : ∃ c, Nonempty (hoObj x ≅ hoObj (j.app _ c)) := by
  have : Quasicategory (SSet.uliftFunctor.{w + 1}.obj C.carrier) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  have : ∀ n, Small.{w} ((SSet.uliftFunctor.{w + 1}.obj C.carrier).obj n) := fun n =>
    (SSet.Ulift.small_obj_iff _ n).2 inferInstance
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory (presheaves.{w} (SSet.uliftFunctor.{w + 1}.obj C.carrier)) := inferInstance
  obtain ⟨y, hy⟩ := InfinityFoundations.exists_isYonedaEmbedding
    (SSet.uliftFunctor.{w + 1}.obj C.carrier)
  obtain ⟨F, hF, -⟩ := hj.exists_isEquivalence (isFreeCocompletion_of_isYonedaEmbedding hy) hX
    (isPresentable_presheaves_small _ ‹_›).1
  obtain ⟨c, ⟨r⟩⟩ := hj.exists_retract hX hx
  exact exists_iso_of_retract hC (hasSmallFillers_presheaves.of_isEquivalence hF)
    (hj.isFullyFaithful hX) r

end Supplements
