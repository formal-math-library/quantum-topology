import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.SatakeTheory.Existence.PointwiseTensor.TwoCopies

/-!
# The unit law for pointwise tensor products

Let `q : X ⟶ S × N(Fin_*)` be a coCartesian family of symmetric monoidal infinity-categories.  A
section `U` of `q` that keeps coCartesian edges has the unit objects as its values.  The pointwise
tensor product with the values of `U` is naturally equivalent to the identity, and for some
pointwise tensor product it is the identity itself.

See more: Lurie, *Higher algebra*, 2.1.3 and 3.2.1.

## Main definitions and results

* `InfinityCat.PointwiseTensor.areNaturallyEquivalentOver_unit`: the unit law.
* `InfinityCat.PointwiseTensor.IsUnital`, `InfinityCat.PointwiseTensor.exists_isUnital`: a strict
  unit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace InfinityCat.PointwiseTensor

/-- The tuple as the first of two copies. -/
def intoFirst : 𝟭 FinPtd.{u} ⟶ double.{u} where
  app a := fun i : Fin a.card => some (finProdFinEquiv ((0 : Fin 2), i))
  naturality a b f := by
    funext (i : Fin a.card)
    change (f i).bind (fun y => some (finProdFinEquiv ((0 : Fin 2), y))) =
      (some (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 2), i))).1).bind fun x =>
        (f (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 2), i))).2).map fun y =>
          finProdFinEquiv (x, y)
    rw [Equiv.symm_apply_apply, Option.bind_some]
    cases f i <;> rfl

/-- The first copy is kept. -/
theorem intoFirst_copy_zero : intoFirst.{u} ≫ copy 0 = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => funext fun (i : Fin a.card) => ?_)
  change (if (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 2), i))).1 = 0 then
    some (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 2), i))).2 else none) = some i
  rw [Equiv.symm_apply_apply, if_pos rfl]

/-- Folding keeps the first copy. -/
theorem intoFirst_fold : intoFirst.{u} ≫ fold = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => funext fun (i : Fin a.card) => ?_)
  change some (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 2), i))).2 = some i
  rw [Equiv.symm_apply_apply]

/-- The empty tuple. -/
@[reducible] def empty : FinPtd.{u} ⥤ FinPtd.{u} :=
  (Functor.const _).obj (FinPtd.of 0)

/-- Forgetting the tuple. -/
def toEmpty : 𝟭 FinPtd.{u} ⟶ empty where
  app _ := fun _ => none
  naturality a _ f := funext fun i : Fin a.card => Option.bind_fun_none (f i)

/-- The empty tuple in each tuple. -/
def fromEmpty : empty ⟶ 𝟭 FinPtd.{u} where
  app _ := fun i : Fin 0 => i.elim0
  naturality _ _ _ := funext fun i : Fin 0 => i.elim0

/-- The first copy is forgotten by the second. -/
theorem intoFirst_copy_one : intoFirst.{u} ≫ copy 1 = toEmpty ≫ fromEmpty := by
  refine NatTrans.ext (funext fun a => funext fun (i : Fin a.card) => ?_)
  change (if (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 2), i))).1 = 1 then
    some (finProdFinEquiv.symm (finProdFinEquiv ((0 : Fin 2), i))).2 else none) = none
  rw [Equiv.symm_apply_apply, if_neg (by simp)]

variable {X S K : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} {F G : FinPtd.{u} ⥤ FinPtd.{u}}

/-- The base of a transport at the values of a functor. -/
theorem tupleHomotopy_comp (g : K ⟶ S ⊗ NFin.{u}) (A : FinPtd.{u} ⥤ FinPtd.{u}) (α : F ⟶ G) :
    tupleHomotopy (g ≫ tupleMap S A) α = tupleHomotopy g (Functor.whiskerLeft A α) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [tupleHomotopy, tupleHomotopy, lift_fst, lift_fst, Category.assoc, tupleMap_fst]
  · rw [tupleHomotopy, tupleHomotopy, lift_snd, lift_snd, Category.assoc, tupleMap_snd,
      ← whiskerRight_nerveMap_comp_nerveHomotopy]
    exact (congrArg (· ▷ Δ[1] ≫ _) (Category.assoc _ _ _).symm).trans
      (comp_whiskerRight_assoc _ _ _ _)

variable (τ : PointwiseTensor q) [Quasicategory S]

include τ in
/-- **Objects over the empty tuple** are naturally equivalent. -/
theorem areNaturallyEquivalentOver_of_empty (hq : IsCoCartesianFibration q)
    {g : K ⟶ S ⊗ NFin.{u}} {a b : K ⟶ X} (ha : a ≫ q = g ≫ tupleMap S empty)
    (hb : b ≫ q = g ≫ tupleMap S empty) : AreNaturallyEquivalentOver q a b := by
  have := hq.1
  let f : K ⟶ Limits.pullback q q := pullback.lift a b (ha.trans hb.symm)
  have hf : f ≫ pairsProj q = g ≫ tupleMap S empty := (pullback.lift_fst_assoc _ _ _ _).trans ha
  have h₀ := (τ.isOperation_first.precomp f).isTupleTransport
  have h₁ := (τ.isOperation_second.precomp f).isTupleTransport
  rw [hf, pullback.lift_fst] at h₀
  rw [hf, pullback.lift_snd] at h₁
  obtain ⟨d, hd, hda⟩ := h₀
  refine IsTupleTransport.equivalent hq (g := g ≫ tupleMap S empty) (α := copy 1) ⟨d, ?_, hda⟩ h₁
    (CatTransfer.areNaturallyEquivalentOver_rfl _)
  rw [hd, tupleHomotopy_comp, tupleHomotopy_comp]
  exact congrArg (tupleHomotopy g) (NatTrans.ext (funext fun a => funext fun i : Fin 0 => i.elim0))

omit [Quasicategory S] in
/-- The identity of tuples. -/
theorem tupleMap_id : tupleMap S (𝟭 FinPtd.{u}) = 𝟙 _ :=
  rfl

/-- **The unit law**: the tensor product with the values of a section that keeps coCartesian edges
is naturally equivalent to the identity. -/
theorem areNaturallyEquivalentOver_unit (hq : IsCoCartesianFamily q) {U : S ⊗ NFin.{u} ⟶ X}
    (hU : U ≫ q = 𝟙 _) (hUc : ∀ e, IsCoCartesianEdge q (U.app _ e)) {f : X ⟶ Limits.pullback q q}
    (hf₀ : f ≫ pullback.fst q q = 𝟙 X) (hf₁ : f ≫ pullback.snd q q = q ≫ U) :
    AreNaturallyEquivalentOver q (f ≫ τ.map) (𝟙 X) := by
  have := hq.1.1
  have hf : f ≫ pairsProj q = q := by rw [reassoc_of% hf₀]
  have h₀ := (τ.isOperation_first.precomp f).isTupleTransport
  have h₁ := (τ.isOperation_second.precomp f).isTupleTransport
  have h₂ := (τ.isOperation_product.precomp f).isTupleTransport
  rw [hf] at h₀ h₁ h₂
  rw [hf₀] at h₀
  rw [hf₁] at h₁
  have hid : 𝟙 X ≫ q = q ≫ tupleMap S (𝟭 FinPtd.{u}) := by
    rw [tupleMap_id, Category.id_comp, Category.comp_id]
  -- the objects with units as second copies
  obtain ⟨D, hD⟩ := exists_isTupleTransport hq.1 intoFirst hid
  obtain ⟨m₀, hm₀⟩ := exists_isTupleTransport hq.1 (copy 0) hD.finish_comp
  obtain ⟨m₁, hm₁⟩ := exists_isTupleTransport hq.1 (copy 1) hD.finish_comp
  obtain ⟨m₂, hm₂⟩ := exists_isTupleTransport hq.1 fold hD.finish_comp
  have e₀ : AreNaturallyEquivalentOver q (𝟙 X) m₀ :=
    IsTupleTransport.equivalent_of_id hq.1 (intoFirst_copy_zero ▸ hD.comp hq.1.1 hm₀)
  have e₂ : AreNaturallyEquivalentOver q (𝟙 X) m₂ :=
    IsTupleTransport.equivalent_of_id hq.1 (intoFirst_fold ▸ hD.comp hq.1.1 hm₂)
  -- the second copies are the values of the section
  obtain ⟨z, hz⟩ := exists_isTupleTransport hq.1 toEmpty hid
  obtain ⟨w, hw⟩ := exists_isTupleTransport hq.1 fromEmpty hz.finish_comp
  have hU₀ : ((q ≫ tupleMap S empty) ≫ U) ≫ q = q ≫ tupleMap S empty := by
    rw [Category.assoc, hU, Category.comp_id]
  have hUw := isTupleTransport_section hU hUc q fromEmpty
  rw [tupleMap_id, Category.comp_id] at hUw
  have e₁ : AreNaturallyEquivalentOver q (q ≫ U) m₁ :=
    CatTransfer.areNaturallyEquivalentOver_trans hq.1
      (hUw.equivalent hq.1 hw (τ.areNaturallyEquivalentOver_of_empty hq.1 hU₀ hz.finish_comp))
      ((hz.comp hq.1.1 hw).equivalent hq.1 (intoFirst_copy_one ▸ hD.comp hq.1.1 hm₁)
        (CatTransfer.areNaturallyEquivalentOver_rfl _))
  have hP := areNaturallyEquivalentOver_of_copies hq (m := ![𝟙 X, q ≫ U]) (m' := ![m₀, m₁])
    (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) (Fin.forall_fin_two.2 ⟨hm₀, hm₁⟩)
      (Fin.forall_fin_two.2 ⟨e₀, e₁⟩)
  exact CatTransfer.areNaturallyEquivalentOver_trans hq.1 (h₂.equivalent hq.1 hm₂ hP)
    (CatTransfer.areNaturallyEquivalentOver_symm hq.1 e₂)

omit [Quasicategory S] in
/-- The tensor product with the values of a section is the identity. -/
def IsUnital (U : S ⊗ NFin.{u} ⟶ X) : Prop :=
  ∃ f : X ⟶ Limits.pullback q q,
    f ≫ pullback.fst q q = 𝟙 X ∧ f ≫ pullback.snd q q = q ≫ U ∧ f ≫ τ.map = 𝟙 X

omit τ in
/-- **A pointwise tensor product with a strict unit**: some tensor product with the values of a
section that keeps coCartesian edges is the identity. -/
theorem exists_isUnital (hq : IsCoCartesianFamily q) {U : S ⊗ NFin.{u} ⟶ X} (hU : U ≫ q = 𝟙 _)
    (hUc : ∀ e, IsCoCartesianEdge q (U.app _ e)) : ∃ τ : PointwiseTensor q, τ.IsUnital U := by
  obtain ⟨τ⟩ := hq.nonempty_pointwiseTensor
  have := hq.1.1
  let f : X ⟶ Limits.pullback q q :=
    pullback.lift (𝟙 X) (q ≫ U) (by rw [Category.id_comp, Category.assoc, hU, Category.comp_id])
  have hf₀ : f ≫ pullback.fst q q = 𝟙 X := pullback.lift_fst _ _ _
  have hf₁ : f ≫ pullback.snd q q = q ≫ U := pullback.lift_snd _ _ _
  have hf : f ≫ pairsProj q = q := by rw [reassoc_of% hf₀]
  have : Mono f := mono_of_mono_fac hf₀
  obtain ⟨h, hh, hh₀, hh₁⟩ := (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq.1).1
    (τ.areNaturallyEquivalentOver_unit hq hU hUc hf₀ hf₁)
  obtain ⟨G, hG, hfG, hG₀, hGc⟩ := hq.1.exists_coCartesian_homotopy_of_mono f τ.map
    (fst _ _ ≫ pairsProj q) h (by rw [ι₀_fst_assoc, τ.map_comp])
    (by rw [hh.comp_eq, Category.assoc, τ.map_comp, whiskerRight_fst_assoc]) hh₀ hh.component
  have hGi : IsInvertibleTransformation G :=
    CatTransfer.isInvertibleTransformation_of_isVerticalHomotopy ⟨hG, hGc⟩
  obtain ⟨d, hd⟩ := τ.isOperation_product.exists_comp hq.1 G hG₀ rfl hG hGi
  exact ⟨⟨ι₁ ≫ G, τ.pair, τ.isCoCartesianEdge_pair, τ.first, τ.second, d, τ.isOperation_first,
    τ.isOperation_second, hd⟩, f, hf₀, hf₁, by rw [← ι₁_comp_assoc, hfG, hh₁]⟩

end InfinityCat.PointwiseTensor

end
