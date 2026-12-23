import Canon.Lemmas.CobordismSingularities.InclusionImage
import Canon.Lemmas.CobordismSingularities.StrataOverSlabs
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedCones
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedPaths
import Canon.Lemmas.Supplements.CobordismAction.Proofs.ConeSquare
import Canon.Lemmas.Supplements.CobordismAction.Proofs.StrataInclusion

/-!
# Strands and beads as attached boxes

The bordisms of a singularity datum arise from those without points of the greatest codimension by
attaching the cones of this codimension as boxes.

## Main results

* `CobordismSingularities.SingularityDatum.areAttached_cones`: the greatest codimension.
* `CobordismSingularities.SingularityDatum.areAttached_cones_below`: the one below it.
* `CobordismSingularities.SingularityDatum.mem_strataUpTo_map`: the faces of bordisms have strata of
  smaller codimension.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord
open CobordismLow.Local
open CobordismLow.Slices (elementMap)

noncomputable section

namespace CobordismSingularities.SingularityDatum

variable {n k : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The strata of the bordisms of a shorter datum. -/
theorem inclusion_castSucc (X : SingularityDatum n (k + 1)) {d : Index n} {l : SimplexCategoryᵒᵖ}
    (p : X.below.toShape.Tuple d.1 (fun i => (d.2.unop i).len) l.unop.len) (j : Fin (k + 1)) :
    (X.toLonger p).1.2 j.castSucc = fun β => GraphInf.shift 1 '' p.1.2 j β :=
  Fin.lastCases_castSucc (motive := fun j : Fin (k + 2) => Fin _ → Set (X.toShape.Graph j _)) j

/-- The inclusion of the shorter datum is injective. -/
instance mono_inclusion (X : SingularityDatum n (k + 1)) :
    Mono (Functor.uncurry.map X.inclusion) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun d => (NatTrans.mono_iff_mono_app _).2 fun l =>
    (mono_iff_injective _).2 fun p q h => ?_
  have h : X.toLonger p = X.toLonger q := h
  refine Reduction.level_ext (congrArg (fun p => p.1.1) h) fun j β =>
    Set.image_injective.2 (GraphInf.shift_injective 1) ?_
  exact congrFun ((X.inclusion_castSucc p j).symm.trans ((congrArg (fun p => p.1.2 j.castSucc)
    h).trans (X.inclusion_castSucc q j))) β

/-- **The cones of the greatest codimension are attached as boxes** to the bordisms without points
of this codimension. -/
theorem areAttached_cones (X : SingularityDatum n (k + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) : AreAttached C (X.strataUpTo k).ι
      (part (loopedFaces (Set.Iic X.coneDirection) (morphismIndex n (k + 1)))).ι
      fun x : X.Label (Fin.last (k + 1)) =>
        elementMap (F := Functor.uncurry.obj X.bord) (d := Index.mk 1 (morphismIndex n (k + 1)))
          (X.cone x) := by
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have h := areAttached_of_arrows hT (i := X.coneDirection) (hp := X.isTrivialOn_cone)
    (hq := X.isTrivialOn_linkObject) (ι := X.inclusion) (fun l L p => ?_)
    (fun x => (X.target_cone x).symm) (X.isCocartesianFor_cones hC hD)
  · have h' := h.map hT (r' := (X.strataUpTo k).ι) (e := X.toStrataUpTo) (e' := 𝟙 _) rfl
      (.of_isLocal X.isLocal_toStrataUpTo hT) (.of_isLocal (isLocal_of_isIso _) hT)
    exact h'
  · exact (X.exists_inclusion_eq_iff p).2 ⟨fun β => β.elim0, fun _ β => β.elim0⟩

/-- The cones of the greatest codimension but one are attached as boxes to the bordisms with points
of smaller codimension alone. -/
theorem areAttached_cones_below (X : SingularityDatum n (k + 2))
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    AreAttached C (Sub.homOfLE (X.strataUpTo_mono k.le_succ))
      (part (loopedFaces (Set.Iic X.below.coneDirection) (morphismIndex n (k + 1)))).ι
      fun x : X.below.Label (Fin.last (k + 1)) =>
        elementMap (F := Functor.uncurry.obj X.below.bord)
          (d := Index.mk 1 (morphismIndex n (k + 1))) (X.below.cone x) ≫ X.toStrataUpTo :=
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  (X.below.areAttached_cones hC hD).map hT (e := X.strataInclusion k) rfl
    (.of_isLocal (isLocal_of_levelwise (X.isWeakEquivalence_strataInclusion k.le_succ)) hT)
    (.of_isLocal X.isLocal_toStrataUpTo hT)

/-- Where the intervals of a direction coincide there are no strata of greater codimension. -/
theorem eq_empty_of_constant {X : SingularityDatum n k} {m l : ℕ} {K : Fin n → ℕ}
    (p : X.toShape.Tuple m K l) {a : Fin n}
    (h : ∀ s, (p.1.1 a).b 0 s = (p.1.1 a).b (Fin.last (K a)) s) {j : Fin (k + 1)}
    (hj : (a : ℕ) < j) (β : Fin m) : p.1.2 j β = ∅ := by
  let e d : Fin ((if d = a then 0 else 1) + 1) →o Fin (K d + 1) :=
    ⟨fun x => if (x : ℕ) = 0 then 0 else Fin.last _, fun x y hxy => by
      have hxy : (x : ℕ) ≤ y := hxy
      by_cases hx : (x : ℕ) = 0
      · exact (if_pos hx).trans_le (Fin.zero_le _)
      · exact ((if_neg hx).trans (if_neg (by omega)).symm).le⟩
  have key := (p.reindex e).eq_empty_of_lt (i := a) (if_pos rfl) hj β
  refine Set.eq_empty_of_forall_notMem fun z hz => Set.eq_empty_iff_forall_notMem.1 key z ⟨hz, ?_⟩
  intro d
  obtain ⟨h₀, h₁⟩ := p.subset_box j β hz d
  refine ⟨h₀, ?_⟩
  change _ < (p.1.1 d).b (e d (Fin.last _)) z.1.1.2.2
  by_cases hd : d = a
  · subst hd
    have : e d (Fin.last _) = 0 := if_pos (by simp)
    rw [this, h]
    exact h₁
  · have : e d (Fin.last _) = Fin.last _ := if_neg (by simp [hd])
    rw [this]
    exact h₁

/-- Over the faces with only one vertex in a direction of `A`, or without label, there are only
strata whose codimension is at most one of these directions. -/
theorem mem_strataUpTo_map (X : SingularityDatum n k) {A : Set (Fin n)} {j : ℕ}
    (hA : ∀ i ∈ A, (i : ℕ) ≤ j) {c : Fin n → SimplexCategory} {d : Index n} (f : Index.mk 1 c ⟶ d)
    (hf : face f ∈ loopedFaces A c) {l : SimplexCategoryᵒᵖ}
    (p : ((Functor.uncurry.obj X.bord).obj (Index.mk 1 c)).obj l) :
    (X.strataUpTo j).Mem (((Functor.uncurry.obj X.bord).map f).app l p) := by
  intro i hi β
  by_cases hl : (0 : Fin 1) ∈ labels f
  · obtain ⟨a, ha, hc⟩ := hf hl
    refine eq_empty_of_constant (X := X) _ (a := a) (fun s => ?_) ((hA a ha).trans_lt hi) β
    exact congrArg (fun x => (p.1.1 a).b x s) (Finset.card_le_one.1 hc _
      (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last _))))
  · refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨β', h⟩ := Set.mem_iUnion.1 hz.1
    obtain ⟨h, -⟩ := Set.mem_iUnion.1 h
    obtain rfl := Fin.fin_one_eq_zero β'
    exact hl (mem_labels.2 fun h' => Fin.succ_ne_zero β (h.symm.trans h'))

end CobordismSingularities.SingularityDatum

end
