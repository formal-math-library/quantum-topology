import Canon.Models.ChaoticNerve.Closure

universe u

noncomputable section

namespace SSet.ChaoticNerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

/-- A chaotic simplicial set with a vertex maps to the point by a trivial fibration: a lifting
problem against a monomorphism is solved on vertices, sending a vertex outside the image to the
given one. -/
theorem trivialFibration_of_isChaotic {P : SSet.{u}} (hP : IsChaotic P)
    (hne : Nonempty (P _⦋0⦌)) : trivialFibrations (toUnit P) := by
  obtain ⟨p⟩ := hne
  intro A B i hi
  have hm : Mono i := hi
  have hinj : Function.Injective (i.app (op ⦋0⦌)) :=
    (mono_iff_injective (i.app (op ⦋0⦌))).1 ((NatTrans.mono_iff_mono_app i).1 hm _)
  refine ⟨fun {t _} _ => ?_⟩
  classical
  obtain ⟨l, hl⟩ := (hP B).2 fun b => if h : ∃ a, i.app _ a = b then t.app _ h.choose else p
  refine ⟨⟨⟨l, hP.hom_ext fun a => ?_, toUnit_unique _ _⟩⟩⟩
  have h : ∃ a', i.app _ a' = i.app _ a := ⟨a, rfl⟩
  have hl' : l.app _ (i.app _ a) =
      if h : ∃ a', i.app _ a' = i.app _ a then t.app _ h.choose else p := congrFun hl _
  change l.app _ (i.app _ a) = t.app _ a
  rw [hl', dif_pos h]
  exact congrArg (t.app _) (hinj h.choose_spec)

/-- The constant map at a vertex `y` sends every vertex to `y`. -/
theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const (X := X) y).app _ x = y :=
  vtx_zero (Z := Y) y

/-- The mapping space of a chaotic simplicial set is chaotic. -/
theorem isChaotic_homSpace {Y : SSet.{u}} (hY : IsChaotic Y) (v w : Y _⦋0⦌) :
    IsChaotic (homSpace Y v w) := by
  unfold homSpace
  exact h_pullback _ _ (h_ihom _ _ hY) isChaotic_stdSimplex_zero (h_tensor _ _ hY hY)

/-- The mapping space between two vertices of a chaotic simplicial set has a vertex. -/
theorem nonempty_homSpace {Y : SSet.{u}} (hY : IsChaotic Y) (v w : Y _⦋0⦌) :
    Nonempty ((homSpace Y v w) _⦋0⦌) := by
  obtain ⟨k, hk⟩ := (hY (Δ[1] ⊗ Δ[0])).2 fun x =>
    if stdSimplex.obj₀Equiv x.1 = 0 then v else w
  have hev : ∀ (a : (Δ[1] : SSet.{u}) _⦋0⦌) (t : (Δ[0] : SSet.{u}) _⦋0⦌),
      ((ihom.ev Δ[1]).app Y).app _ (a, (curry k).app _ t) =
        if stdSimplex.obj₀Equiv a = 0 then v else w := fun a t => by
    have := congrArg (fun m : Δ[1] ⊗ Δ[0] ⟶ Y => m.app _ (a, t)) (uncurry_curry k)
    rw [uncurry_eq] at this
    exact this.trans (congrFun hk (a, t))
  refine ⟨yonedaEquiv (pullback.lift (curry k) (𝟙 _) ?_)⟩
  refine (h_tensor _ _ hY hY).hom_ext fun t => Prod.ext ?_ ?_
  · change ((ihom.ev Δ[1]).app Y).app _
        ((const (stdSimplex.obj₀Equiv.symm 0)).app _ ((curry k).app _ t), (curry k).app _ t) =
      (const v).app _ ((𝟙 Δ[0] : Δ[0] ⟶ Δ[0]).app _ t)
    rw [const_app_zero, hev, Equiv.apply_symm_apply, if_pos rfl]
    exact (const_app_zero v _).symm
  · change ((ihom.ev Δ[1]).app Y).app _
        ((const (stdSimplex.obj₀Equiv.symm 1)).app _ ((curry k).app _ t), (curry k).app _ t) =
      (const w).app _ ((𝟙 Δ[0] : Δ[0] ⟶ Δ[0]).app _ t)
    rw [const_app_zero, hev, Equiv.apply_symm_apply, if_neg (by decide)]
    exact (const_app_zero w _).symm

/-- H4: every vertex of a chaotic simplicial set is a zero object. -/
theorem h_zero : H_zero.{u} := fun _ hY v =>
  ⟨fun w => trivialFibration_of_isChaotic (isChaotic_homSpace hY v w) (nonempty_homSpace hY v w),
    fun w => trivialFibration_of_isChaotic (isChaotic_homSpace hY w v)
      (nonempty_homSpace hY w v)⟩

/-- H10: the core of a chaotic simplicial set is all of it. -/
theorem h_core : H_core.{u} := fun Z hZ => by
  refine le_antisymm le_top fun n σ _ e => ?_
  obtain ⟨j, hj⟩ := (hZ coherentIso.{u}).2 fun x =>
    cond (x.obj 0).as.down (Z.δ 0 (Z.map e.op σ)) (Z.δ 1 (Z.map e.op σ))
  refine ⟨j, h_edge Z hZ _ _ ?_ ?_⟩
  · change Z.map (SimplexCategory.δ 1).op (j.app _ coherentIso.hom.edge) = _
    rw [← NatTrans.naturality_apply j (SimplexCategory.δ 1).op coherentIso.hom.edge]
    change j.app _ (coherentIso.δ 1 coherentIso.hom.edge) = _
    rw [coherentIso.hom.src_eq]
    exact congrFun hj coherentIso.x₀
  · change Z.map (SimplexCategory.δ 0).op (j.app _ coherentIso.hom.edge) = _
    rw [← NatTrans.naturality_apply j (SimplexCategory.δ 0).op coherentIso.hom.edge]
    change j.app _ (coherentIso.δ 0 coherentIso.hom.edge) = _
    rw [coherentIso.hom.tgt_eq]
    exact congrFun hj coherentIso.x₁

/-- Every simplex of a chaotic simplicial set lies in its core. -/
theorem mem_coherentCore {Z : SSet.{u}} (hZ : IsChaotic Z) {n : SimplexCategoryᵒᵖ}
    (σ : Z.obj n) : σ ∈ (coherentCore Z).obj n := by
  rw [h_core Z hZ]
  trivial

end SSet.ChaoticNerve
