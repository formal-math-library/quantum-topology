import Canon.Other.Proofs.Manifold.ProductOrientation
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The orientation of a triple product

Regrouping the factors of a product of three oriented vector spaces, or manifolds, preserves the
product orientation.
-/

noncomputable section

open Module Set Filter
open scoped Manifold ContDiff

namespace Canon

/-- The regrouping of a triple product of oriented spaces preserves orientation. -/
theorem preservesOrientation_prodAssoc {E F G : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (o' : Orientation ℝ F (Fin (finrank ℝ F)))
    (o'' : Orientation ℝ G (Fin (finrank ℝ G))) :
    PreservesOrientation (LinearEquiv.prodAssoc ℝ E F G).toLinearMap
      (prodOrientation (prodOrientation o o') o'')
      (prodOrientation o (prodOrientation o' o'')) := by
  induction o using Module.Ray.ind with | h f hf =>
  induction o' using Module.Ray.ind with | h g hg =>
  induction o'' using Module.Ray.ind with | h k hk =>
  simp only [prodOrientation_rayOfNeZero]
  have h : finrank ℝ (E × F × G) = finrank ℝ ((E × F) × G) := by
    simp only [finrank_prod]; omega
  let u := finBasis ℝ E
  let v := finBasis ℝ F
  let w := finBasis ℝ G
  let b := (((u.prod v).reindex (prodFrameEquiv E F)).prod w).reindex (prodFrameEquiv (E × F) G)
  have hb : (b : Fin (finrank ℝ ((E × F) × G)) → (E × F) × G) = prodFrame (prodFrame u v) w := by
    funext i
    rw [prodFrame, Function.comp_apply, Basis.reindex_apply]
    rcases (prodFrameEquiv (E × F) G).symm i with j | j
    · simp only [Basis.prod_apply, Sum.elim_inl, Basis.reindex_apply, Function.comp_apply,
        prodFrame]
      rcases (prodFrameEquiv E F).symm j with l | l <;> simp
    · simp
  have hm : frameMap (LinearEquiv.prodAssoc ℝ E F G).toLinearMap h b =
      prodFrame u (prodFrame v w) := by
    funext i
    obtain ⟨s, rfl⟩ := (prodFrameEquiv E (F × G)).surjective i
    rcases s with j | j
    · have e : Fin.cast h (prodFrameEquiv E (F × G) (.inl j)) =
          prodFrameEquiv (E × F) G (.inl (prodFrameEquiv E F (.inl j))) := by
        apply Fin.ext; simp [prodFrameEquiv]
      simp only [frameMap, hb, e]
      simp [prodFrame]
    · obtain ⟨t, rfl⟩ := (prodFrameEquiv F G).surjective j
      rcases t with l | l
      · have e : Fin.cast h (prodFrameEquiv E (F × G) (.inr (prodFrameEquiv F G (.inl l)))) =
            prodFrameEquiv (E × F) G (.inl (prodFrameEquiv E F (.inr l))) := by
          apply Fin.ext; simp [prodFrameEquiv]
        simp only [frameMap, hb, e]
        simp [prodFrame]
      · have e : Fin.cast h (prodFrameEquiv E (F × G) (.inr (prodFrameEquiv F G (.inr l)))) =
            prodFrameEquiv (E × F) G (.inr l) := by
          apply Fin.ext; simp [prodFrameEquiv, finrank_prod]; omega
        simp only [frameMap, hb, e]
        simp [prodFrame]
  rw [preservesOrientation_rayOfNeZero_iff _ _ h b, hm, hb, prodForm_apply, prodForm_apply,
    prodForm_apply, prodForm_apply, mul_assoc (f u)]
  exact mul_self_pos.2 (mul_ne_zero ((f.map_basis_ne_zero_iff u).2 hf)
    (mul_ne_zero ((g.map_basis_ne_zero_iff v).2 hg) ((k.map_basis_ne_zero_iff w).2 hk)))

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [IsManifold I 1 M]
  [IsManifold J 1 N] [IsManifold K 1 P] in
/-- The differential of the regrouping of a triple product is the linear regrouping. -/
theorem differential_prodAssoc (p : (M × N) × P) :
    (differential ((I.prod J).prod K) (I.prod (J.prod K)) (Equiv.prodAssoc M N P) p).toLinearMap =
      (LinearEquiv.prodAssoc ℝ E F G).toLinearMap := by
  have h₁ : MDifferentiableAt ((I.prod J).prod K) I (fun q : (M × N) × P => q.1.1) p :=
    mdifferentiableAt_fst.comp p mdifferentiableAt_fst
  have h₂ : MDifferentiableAt ((I.prod J).prod K) J (fun q : (M × N) × P => q.1.2) p :=
    mdifferentiableAt_snd.comp p mdifferentiableAt_fst
  have h := mfderiv_prodMk h₁ (h₂.prodMk (mdifferentiableAt_snd (x := p)))
  rw [mfderiv_prodMk h₂ mdifferentiableAt_snd] at h
  rw [show mfderiv ((I.prod J).prod K) I (fun q : (M × N) × P => q.1.1) p = _ from
      mfderiv_comp p mdifferentiableAt_fst mdifferentiableAt_fst,
    show mfderiv ((I.prod J).prod K) J (fun q : (M × N) × P => q.1.2) p = _ from
      mfderiv_comp p mdifferentiableAt_snd mdifferentiableAt_fst] at h
  simp only [mfderiv_fst, mfderiv_snd] at h
  exact LinearMap.ext fun v => DFunLike.congr_fun h v

/-- Regrouping a triple product of oriented manifolds preserves orientation. -/
theorem isOrientationPreserving_prodAssoc (o : ManifoldOrientation I M)
    (o' : ManifoldOrientation J N) (o'' : ManifoldOrientation K P) :
    IsOrientationPreserving ((o.prod o').prod o'') (o.prod (o'.prod o''))
      (Equiv.prodAssoc M N P) := fun p => by
  rw [differential_prodAssoc]
  exact preservesOrientation_prodAssoc _ _ _

variable (I J K M N P) in
/-- The diffeomorphism `(M × N) × P ≃ M × (N × P)`, for any three models. -/
def prodAssocDiffeomorph (n : ℕ∞ω) :
    ((M × N) × P) ≃ₘ^n⟮(I.prod J).prod K, I.prod (J.prod K)⟯ (M × N × P) where
  toEquiv := Equiv.prodAssoc M N P
  contMDiff_toFun :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  contMDiff_invFun :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)

end Canon

end
