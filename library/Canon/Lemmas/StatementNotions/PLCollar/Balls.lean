/-
Cylinders and collars that are balls.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.CylinderCollars
import Canon.Lemmas.StatementNotions.OneBall.Affine
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Intervals
import Canon.Lemmas.StatementNotions.PLManifold.CubeManifold

/-!
# Cylinders and collars that are balls

The cylinder on a ball is a ball, also with a collar on one of its ends.

## Main results

* `PLBlob.Manifold.IsBall.cylinder`
* `PLBlob.BoundaryPart.isBall_collar_end`, `PLBlob.BoundaryPart.isBall_collar_start`
-/

open Set PLTopology

noncomputable section

namespace PLBlob

variable {k : ℕ} {Y : Manifold k}

/-- **The cylinder on a ball** is a ball. -/
theorem Manifold.IsBall.cylinder (h : Y.IsBall) (J : OneBall) : (Y.cylinder J).IsBall := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := OneBall.nonempty_hom J .unit
  have hm {t : ℝ} {y : Fin k → ℝ} :
      (Fin.cons t y : Fin (k + 1) → ℝ) ∈ cube (k + 1) ↔ t ∈ Icc 0 1 ∧ y ∈ cube k := by
    simp only [cube, mem_Icc, Pi.le_def, Fin.forall_fin_succ]
    exact and_and_and_comm
  let g (q : Y.cylinder .unit) : cubeManifold (k + 1) :=
    ⟨Fin.cons (Y.cylinderHeight _ q).1 (e (Y.cylinderProj _ q)).1,
      hm.2 ⟨(Y.cylinderHeight _ q).2, (e (Y.cylinderProj _ q)).2⟩⟩
  have hg : IsPL g :=
    isPL_cons (Y.isPL_cylinderHeight _) (e.isPL.comp (Y.isPL_cylinderProj _)) fun _ => rfl
  suffices Function.Bijective g from
    (exists_homeo_of_bijective hg this).elim fun g' _ => ⟨(Y.cylinderHomeo f).trans g'⟩
  refine ⟨fun q r h => ?_, fun z => ?_⟩
  · have h := congrArg (fun z : cubeManifold (k + 1) => z.1) h
    exact Manifold.cylinder_ext (Subtype.ext (congrFun h 0))
      (EquivLike.injective e (Subtype.ext (congrArg (fun z => Fin.tail z) h)))
  · have hz := hm.1 ((Fin.cons_self_tail z.1).symm ▸ z.2)
    refine ⟨⟨Fin.cons (z.1 0) (e.symm ⟨_, hz.2⟩).1, hz.1, (e.symm ⟨_, hz.2⟩).2⟩, Subtype.ext ?_⟩
    exact (congrArg (fun y : cube k => (Fin.cons (z.1 0) y.1 : Fin (k + 1) → ℝ))
      (e.apply_symm_apply ⟨_, hz.2⟩)).trans (Fin.cons_self_tail z.1)

namespace BoundaryPart

variable {a b : ℝ} {hab : a < b} {p : BoundaryPart (Y.cylinder (.mk hab)) Y}

/-- The cylinder on a ball with a collar on its second end. -/
theorem isBall_collar_end (hY : Y.IsBall) (hp : Manifold.incl _ ∘ p.incl = Y.cylinderEnd (.mk hab))
    (J : OneBall) : (p.collar J J.1.fst (.inl rfl)).IsBall := by
  obtain ⟨f⟩ := OneBall.nonempty_hom J (.mk (lt_add_one b))
  obtain ⟨e, -⟩ := exists_homeo_collar_end hab (lt_add_one b) hp
  obtain ⟨g⟩ := hY.cylinder (.mk (hab.trans (lt_add_one b)))
  exact ⟨((p.rightHomeo f).trans e).trans g⟩

/-- The cylinder on a ball with a collar on its first end. -/
theorem isBall_collar_start (hY : Y.IsBall)
    (hp : Manifold.incl _ ∘ p.incl = Y.cylinderStart (.mk hab)) (J : OneBall) :
    (p.collar J J.1.snd (.inr rfl)).IsBall := by
  obtain ⟨f⟩ := OneBall.nonempty_hom J (.mk (sub_one_lt a))
  obtain ⟨e, -⟩ := exists_homeo_collar_start (sub_one_lt a) hab hp
  obtain ⟨g⟩ := hY.cylinder (.mk ((sub_one_lt a).trans hab))
  exact ⟨((p.leftHomeo f).trans e).trans g⟩

end BoundaryPart

end PLBlob

end
