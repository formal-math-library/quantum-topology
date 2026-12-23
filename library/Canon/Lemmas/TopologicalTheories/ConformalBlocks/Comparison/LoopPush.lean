/-
A pair of points pushed round a cut, read in the component of the unit.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutTwist

/-!
# The push of a loop frame

In the second cut surface of a loop frame the push is the double half turn of a four-pointed
sphere.  So on a vector whose components along the glued pair vanish but that of the unit, its
component of the unit is a scalar of the label of the first new point.

## Main results

* `FarTopology.ConformalBlocks.LoopFrame.glueSource_lower`: the scalar.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V : BordismB.ModularFunctor Λ}

/-- The double half turn fixes the four points. -/
theorem loopTurn_apply (x : (standardSphere 4).points) : loopTurn.1 x = x := by
  obtain ⟨j, rfl⟩ := (standardNumbering 4).surjective x
  have key : ∀ e : Morphism.MarkedDiffeo (standardSphere 4) (standardSphere 4),
      (∀ k, e.1 (standardPoint 4 k) = standardPoint 4 (Equiv.swap 0 (0 + 1) k)) →
      (e.trans e).1 (standardPoint 4 j) = standardPoint 4 j := fun e he => by
    change e.1 (e.1 (standardPoint 4 j)) = standardPoint 4 j
    rw [he, he, Equiv.swap_apply_self]
  exact key _ fun k => halfTurn_apply 4 _ 0 k

/-- The points `0`, `3` lie on the first sphere and no others. -/
theorem side_inl {p q : ((standardSphere 3).union (standardSphere 3)).points}
    {c : Module.RaySpace (TangentSpace (𝓡 2)
        (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2)
        (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
    {G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4)}
    (hG : ∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔ j = 0 ∨ j = 3)
    (j : Fin 4) :
    (∃ x : (standardSphere 3).points, G.collapse (standardPoint 4 j) =
      ((standardSphere 3).sumInl (standardSphere 3) x).1) ↔ j = 0 ∨ j = 3 :=
  ⟨fun ⟨x, hx⟩ => (hG j).1 ⟨x.1, hx⟩, fun hj => by
    obtain ⟨x, hx⟩ := (hG j).2 hj
    have hm := ((G.mem_points_iff _).1 (standardNumbering 4 j).2).2
    rw [hx] at hm
    exact ⟨⟨x, Finset.inl_mem_disjSum.1 hm⟩, hx⟩⟩

/-- The points `1`, `2` lie on the second sphere and no others. -/
theorem side_inr {p q : ((standardSphere 3).union (standardSphere 3)).points}
    {c : Module.RaySpace (TangentSpace (𝓡 2)
        (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2)
        (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
    {G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4)}
    (hG : ∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔ j = 0 ∨ j = 3)
    (j : Fin 4) :
    (∃ x : (standardSphere 3).points, G.collapse (standardPoint 4 j) =
      ((standardSphere 3).sumInr (standardSphere 3) x).1) ↔ j = 1 ∨ j = 2 := by
  constructor
  · rintro ⟨x, hx⟩
    by_contra h
    obtain ⟨y, hy⟩ := (hG j).2 ((by decide : ∀ j : Fin 4, ¬(j = 1 ∨ j = 2) → j = 0 ∨ j = 3) j h)
    exact Sum.inl_ne_inr (hy.symm.trans hx)
  · intro hj
    have hm := ((G.mem_points_iff _).1 (standardNumbering 4 j).2).2
    rcases h : G.collapse (standardNumbering 4 j).1 with x | x
    · exact absurd ((hG j).1 ⟨x, h⟩)
        ((by decide : ∀ j : Fin 4, j = 1 ∨ j = 2 → ¬(j = 0 ∨ j = 3)) j hj)
    · rw [h] at hm
      exact ⟨⟨x, Finset.inr_mem_disjSum.1 hm⟩, h⟩

variable {Y : MarkedSurface} {A B : SurfaceCut Y} {r : Y.points}
  {p q : ((standardSphere 3).union (standardSphere 3)).points}
  {c : Module.RaySpace (TangentSpace (𝓡 2)
      (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
  {G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4)}

namespace LoopFrame

/-- The turn of the four-pointed sphere beside the rest fixes the marked points. -/
theorem sum_loopTurn_apply (M : LoopFrame A B r G)
    (x : (M.rest.union (standardSphere 4)).points) :
    ((idDiffeo M.rest).sum loopTurn).1 x = x :=
  sum_apply_eq_self loopTurn_apply x

/-- The push fixes the marked points of the second cut surface. -/
theorem lower_apply (M : LoopFrame A B r G) (x : M.liftB.source.points) : M.lower.1 x = x :=
  apply_eq_self_of_isGluedMorphism M.isGluedLower M.sum_loopTurn_apply x

/-- The push fixes the marked points of the glued surface. -/
theorem upper_apply (M : LoopFrame A B r G) (x : M.liftB.target.points) : M.upper.1 x = x :=
  apply_eq_self_of_isGluedMorphism M.isGluedPush M.lower_apply x

/-- The turn in a component of the unit of the two spheres beside the rest. -/
theorem split_turn (M : LoopFrame A B r G)
    (hG : ∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔ j = 0 ∨ j = 3)
    {b : Λ} {s : Λ → ℂ}
    (hs : ∀ (ν : Λ) (x : V.obj (standardLabeled (loopLabels ν b))),
      (∀ κ, κ ≠ LabelSet.one →
        V.glueIso G (standardLabeled (loopLabels ν b)).label x κ = 0) →
      V.glueIso G (standardLabeled (loopLabels ν b)).label
          (V.map (fixHom loopTurn loopTurn_apply (standardLabeled (loopLabels ν b)).label) x)
          LabelSet.one =
        s ν • V.glueIso G (standardLabeled (loopLabels ν b)).label x LabelSet.one)
    (a : M.rest.points → Λ) (m : (standardSphere 4).points → Λ)
    (h1 : m (standardNumbering 4 1) = b) (h2 : m (standardNumbering 4 2) = LabelSet.dual b)
    (w : V.obj (Labeled.mk (M.rest.union (standardSphere 4)) (sumLabels a m)))
    (hw : ∀ κ, κ ≠ LabelSet.one → V.glueIso M.split (sumLabels a m) w κ = 0) :
    V.glueIso M.split (sumLabels a m)
        (V.map (fixHom ((idDiffeo M.rest).sum loopTurn) M.sum_loopTurn_apply (sumLabels a m)) w)
        LabelSet.one =
      s (m (standardNumbering 4 0)) •
        V.glueIso M.split (sumLabels a m) w LabelSet.one := by
  cases nonempty_fintype Λ
  classical
  let ι : ∀ κ, Labeled.mk (M.rest.union ((standardSphere 3).union (standardSphere 3)))
      (M.split.label (sumLabels a m) κ) ⟶
      (Labeled.mk M.rest a).sum
        (Labeled.mk ((standardSphere 3).union (standardSphere 3)) (G.label m κ)) := fun κ =>
    idHom (label_sumLabels_right G M.split M.split_collapse a m κ)
  have hsum : ∀ (κ : Λ) (u : V.obj (Labeled.mk _ (sumLabels a m))),
      V.unionIso _ _ (V.map (ι κ) (V.glueIso M.split (sumLabels a m) u κ)) =
        TensorProduct.map LinearMap.id
          (DirectSum.component ℂ Λ (fun κ => V.obj (Labeled.mk
            ((standardSphere 3).union (standardSphere 3)) (G.label m κ))) κ ∘ₗ
              (V.glueIso G m).toLinearMap)
          (V.unionIso (Labeled.mk M.rest a) (Labeled.mk (standardSphere 4) m) u) := fun κ u =>
    V.glueIso_sum_right G M.split m a ι (fun _ => rfl) M.split_collapse u κ
  refine (bijective_map V (ι LabelSet.one)).injective ((V.unionIso _ _).injective ?_)
  refine (hsum LabelSet.one _).trans (Eq.trans ?_
    ((congrArg (V.unionIso _ _) ((V.map (ι LabelSet.one)).hom.hom.map_smul _ _)).trans
      (((V.unionIso _ _).map_smul _ _).trans (congrArg _ (hsum LabelSet.one w)))).symm)
  have hu : V.unionIso (Labeled.mk M.rest a) (Labeled.mk (standardSphere 4) m)
      (V.map (fixHom ((idDiffeo M.rest).sum loopTurn) M.sum_loopTurn_apply (sumLabels a m)) w) =
      TensorProduct.map (V.map (𝟙 (Labeled.mk M.rest a))).hom.hom
        (V.map (fixHom loopTurn loopTurn_apply m)).hom.hom
        (V.unionIso (Labeled.mk M.rest a) (Labeled.mk (standardSphere 4) m) w) :=
    V.unionIso_map (𝟙 (Labeled.mk M.rest a)) (fixHom loopTurn loopTurn_apply m)
      (fixHom ((idDiffeo M.rest).sum loopTurn) M.sum_loopTurn_apply (sumLabels a m)) rfl w
  rw [hu, V.map_id]
  by_cases h03 : m (standardNumbering 4 0) = LabelSet.dual (m (standardNumbering 4 3))
  · have hm : m = (standardLabeled (loopLabels (m (standardNumbering 4 0)) b)).label := by
      funext x
      obtain ⟨j, rfl⟩ := (standardNumbering 4).surjective x
      rw [standardLabeled_label]
      fin_cases j
      · rfl
      · exact h1
      · exact h2
      · exact (LabelSet.dual_dual _).symm.trans (congrArg LabelSet.dual h03.symm)
    have hs' : ∀ x, (∀ κ, κ ≠ LabelSet.one → V.glueIso G m x κ = 0) →
        V.glueIso G m (V.map (fixHom loopTurn loopTurn_apply m) x) LabelSet.one =
          s (m (standardNumbering 4 0)) • V.glueIso G m x LabelSet.one := by
      generalize m (standardNumbering 4 0) = ν at hm ⊢
      subst hm
      exact hs ν
    -- the projection to the component of the unit fixes the tensor of `w`
    let proj : Λ → (V.obj (Labeled.mk (standardSphere 4) m) →ₗ[ℂ]
        V.obj (Labeled.mk (standardSphere 4) m)) := fun κ =>
      (V.glueIso G m).symm.toLinearMap ∘ₗ
        DirectSum.lof ℂ Λ (fun κ => V.obj (Labeled.mk
          ((standardSphere 3).union (standardSphere 3)) (G.label m κ))) κ ∘ₗ
        DirectSum.component ℂ Λ _ κ ∘ₗ (V.glueIso G m).toLinearMap
    set t := V.unionIso (Labeled.mk M.rest a) (Labeled.mk (standardSphere 4) m) w with ht
    have hpt : TensorProduct.map LinearMap.id (proj LabelSet.one) t = t := by
      have hone : (∑ κ, proj κ) = LinearMap.id := LinearMap.ext fun x => by
        refine (LinearMap.sum_apply _ _ _).trans ((map_sum (V.glueIso G m).symm _ _).symm.trans ?_)
        exact (congrArg _ (DirectSum.sum_univ_of _)).trans ((V.glueIso G m).symm_apply_apply x)
      conv_rhs => rw [← LinearMap.id_apply (R := ℂ) t, ← TensorProduct.map_id, ← hone]
      rw [show TensorProduct.map (LinearMap.id : V.obj (Labeled.mk M.rest a) →ₗ[ℂ] _) (∑ κ, proj κ)
          = ∑ κ, TensorProduct.map LinearMap.id (proj κ) from
        map_sum (TensorProduct.mapBilinear (RingHom.id ℂ) _ _ _ _ LinearMap.id) proj Finset.univ,
        LinearMap.sum_apply, Finset.sum_eq_single LabelSet.one]
      · intro κ _ hκ
        have h0 : TensorProduct.map LinearMap.id
            (DirectSum.component ℂ Λ (fun κ => V.obj (Labeled.mk
              ((standardSphere 3).union (standardSphere 3)) (G.label m κ))) κ ∘ₗ
                (V.glueIso G m).toLinearMap) t = 0 := by
          rw [ht, ← hsum κ w, hw κ hκ, map_zero, map_zero]
        rw [show proj κ = ((V.glueIso G m).symm.toLinearMap ∘ₗ
            DirectSum.lof ℂ Λ _ κ) ∘ₗ (DirectSum.component ℂ Λ _ κ ∘ₗ
              (V.glueIso G m).toLinearMap) from rfl,
          ← LinearMap.id_comp (LinearMap.id : V.obj (Labeled.mk M.rest a) →ₗ[ℂ] _),
          TensorProduct.map_comp, LinearMap.comp_apply, h0, map_zero]
      · simp
    rw [← hpt]
    simp only [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    rw [← LinearMap.smul_apply, ← TensorProduct.map_smul_right]
    congr 2
    refine LinearMap.ext fun x => ?_
    refine hs' (proj LabelSet.one x) fun κ hκ => ?_
    exact (congrFun (congrArg DFunLike.coe ((V.glueIso G m).apply_symm_apply _)) κ).trans
      (DFinsupp.single_eq_of_ne hκ)
  · have hzero : Subsingleton (V.obj (Labeled.mk ((standardSphere 3).union (standardSphere 3))
        (G.label m LabelSet.one))) := by
      refine (Module.finrank_zero_iff (R := ℂ)).1 ?_
      rw [LinearEquiv.finrank_eq (sumSplit V (sumLabels_restrict _).symm),
        Module.finrank_tensorProduct]
      rw [(finrank_sphereSide ((standardSphere 3).sumInl (standardSphere 3))
          (fun _ _ h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))) (by decide)
          (side_inl hG) m).2 h03, zero_mul]
    have hz : ∀ t, TensorProduct.map (LinearMap.id : V.obj (Labeled.mk M.rest a) →ₗ[ℂ] _)
        (DirectSum.component ℂ Λ (fun κ => V.obj (Labeled.mk
          ((standardSphere 3).union (standardSphere 3)) (G.label m κ))) LabelSet.one ∘ₗ
            (V.glueIso G m).toLinearMap) t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [TensorProduct.map_tmul]
        exact (congrArg _ (Subsingleton.elim _ 0)).trans (TensorProduct.tmul_zero _ _)
      | add x y hx hy => simp [hx, hy]
    rw [hz, hz, smul_zero]

/-- **The push on the component of the unit**: when only the component of the unit of `w` along
the glued pair is not zero, that of the pushed vector is the scalar of the label of the first new
point times it. -/
theorem glueSource_lower (M : LoopFrame A B r G)
    (hG : ∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔ j = 0 ∨ j = 3)
    {b : Λ} {s : Λ → ℂ}
    (hs : ∀ (ν : Λ) (x : V.obj (standardLabeled (loopLabels ν b))),
      (∀ κ, κ ≠ LabelSet.one →
        V.glueIso G (standardLabeled (loopLabels ν b)).label x κ = 0) →
      V.glueIso G (standardLabeled (loopLabels ν b)).label
          (V.map (fixHom loopTurn loopTurn_apply (standardLabeled (loopLabels ν b)).label) x)
          LabelSet.one =
        s ν • V.glueIso G (standardLabeled (loopLabels ν b)).label x LabelSet.one)
    (lB : M.liftB.source.points → Λ) {μ : Λ} (hμ : lB M.liftB.fst = μ)
    (hm : ∀ z, M.liftB.glueSource.label lB LabelSet.one (B.source.sumInr (standardSphere 3) z) =
      G.label (standardLabeled (loopLabels LabelSet.one b)).label LabelSet.one
        ((standardSphere 3).sumInr (standardSphere 3) z))
    (w : V.obj (Labeled.mk M.liftB.source lB))
    (hw : ∀ κ, κ ≠ LabelSet.one → V.glueIso M.liftB.glueSource lB w κ = 0) :
    V.glueIso M.liftB.glueSource lB (V.map (fixHom M.lower M.lower_apply lB) w) LabelSet.one =
      s μ • V.glueIso M.liftB.glueSource lB w LabelSet.one := by
  have hlab := label_label_eq_of_doubleCut M.split M.outer M.inner M.liftB.glueSource
    M.split_left M.split_right M.inner_fst M.inner_snd M.inner_comm lB
  let ι : ∀ κ ν, Labeled.mk _ (M.split.label (M.outer.label lB ν) κ) ⟶
      Labeled.mk _ (M.inner.label (M.liftB.glueSource.label lB κ) ν) := fun κ ν =>
    idHom (funext (hlab κ ν))
  have hcomm : ∀ (u : V.obj (Labeled.mk M.liftB.source lB)) κ ν,
      V.map (ι κ ν) (V.glueIso M.split (M.outer.label lB ν) (V.glueIso M.outer lB u ν) κ) =
        V.glueIso M.inner (M.liftB.glueSource.label lB κ)
          (V.glueIso M.liftB.glueSource lB u κ) ν :=
    V.glueIso_comm M.split M.outer M.inner M.liftB.glueSource lB ι (fun _ _ => rfl)
      M.split_left M.split_right M.inner_fst M.inner_snd M.inner_comm
  refine (V.glueIso M.inner _).injective (DFinsupp.ext fun ν => ?_)
  refine (hcomm _ LabelSet.one ν).symm.trans (Eq.trans ?_
    ((congrArg (fun u => u ν) (map_smul (V.glueIso M.inner _) _ _)).trans
      (DirectSum.smul_apply _ _ _)).symm)
  rw [V.glueIso_map M.outer M.outer lB lB (fixHom M.lower M.lower_apply lB)
    (fun ν => fixHom ((idDiffeo M.rest).sum loopTurn) M.sum_loopTurn_apply _)
    (fun _ => M.isGluedLower), ← hcomm w LabelSet.one ν]
  refine Eq.trans (congrArg (V.map (ι LabelSet.one ν)) ?_)
    ((V.map (ι LabelSet.one ν)).hom.hom.map_smul (s μ) _)
  have hw' : ∀ κ, κ ≠ LabelSet.one →
      V.glueIso M.split (M.outer.label lB ν) (V.glueIso M.outer lB w ν) κ = 0 := fun κ hκ =>
    (bijective_map V (ι κ ν)).injective <| by
      refine (hcomm w κ ν).trans ?_
      refine (congrArg (fun v => V.glueIso M.inner (M.liftB.glueSource.label lB κ) v ν)
        (hw κ hκ)).trans ?_
      refine Eq.trans ?_ (map_zero (V.map (ι κ ν)).hom.hom).symm
      exact congrArg (fun v : ⨁ ν', V.obj (Labeled.mk _
        (M.inner.label (M.liftB.glueSource.label lB κ) ν')) => v ν)
        (map_zero (V.glueIso M.inner (M.liftB.glueSource.label lB κ)))
  generalize V.glueIso M.outer lB w ν = u at hw' ⊢
  set a := fun x => M.outer.label lB ν (M.rest.sumInl (standardSphere 4) x)
  set m := fun x => M.outer.label lB ν (M.rest.sumInr (standardSphere 4) x) with hm_def
  have ho : M.outer.label lB ν = sumLabels a m := (sumLabels_restrict _).symm
  have h0 : m (standardNumbering 4 0) = μ := by
    rw [hm_def]
    exact (M.outer.label_collapse lB ν M.liftB.fst _ M.outer_fst).trans hμ
  have hj : ∀ j : Fin 4, j = 1 ∨ j = 2 →
      m (standardNumbering 4 j) = loopLabels LabelSet.one b j := by
    intro j hj
    obtain ⟨z, hz⟩ := (side_inr hG j).2 hj
    have e1 : M.split.label (M.outer.label lB ν) LabelSet.one
        (M.rest.sumInr _ ((standardSphere 3).sumInr (standardSphere 3) z)) =
        m (standardNumbering 4 j) :=
      M.split.label_collapse _ _ (M.rest.sumInr (standardSphere 4) (standardNumbering 4 j)) _
        ((M.split_collapse _).trans (congrArg Sum.inr hz))
    have e2 : M.inner.label (M.liftB.glueSource.label lB LabelSet.one) ν
        (M.rest.sumInr _ ((standardSphere 3).sumInr (standardSphere 3) z)) =
        M.liftB.glueSource.label lB LabelSet.one (B.source.sumInr (standardSphere 3) z) :=
      M.inner.label_collapse _ _ (B.source.sumInr (standardSphere 3) z) _ (M.inner_right z)
    exact e1.symm.trans ((hlab _ _ _).trans (e2.trans ((hm z).trans
      ((G.label_collapse _ _ (standardNumbering 4 j) _ hz).trans (standardLabeled_label _ _)))))
  rw [← h0]
  revert u
  rw [ho]
  intro u hw'
  exact M.split_turn hG hs a m (hj 1 (Or.inl rfl)) (hj 2 (Or.inr rfl)) u hw'

end LoopFrame

end FarTopology.ConformalBlocks
