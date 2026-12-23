/-
Smooth manifolds as stratified manifolds with a single stratum of top dimension.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalProducts
import Canon.Lemmas.OrientedStratified.ModelsTopOriented
import Canon.Lemmas.OrientedStratified.SmoothAtlas
import Canon.Lemmas.OrientedStratified.TopOriented

/-!
# Smooth manifolds without lower strata

A smooth manifold with an orientation is a stratified manifold whose filtration has one step. This
applies to smooth structures on the sphere, which is oriented as the boundary of the ball.

## Main results

* `OrientedStratified.Stratification.exists_diffeomorph`: smooth manifolds as top strata.
* `OrientedStratified.Stratification.exists_isSphereOriented`: the orientation of the sphere.
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped ContDiff Manifold

namespace OrientedStratified.Stratification

variable {n : ℕ}

/-- A smooth manifold with an orientation is the top stratum of a stratified manifold. -/
theorem exists_diffeomorph {X M : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (k : M ≃ₜ X) (o : MaximalAtlas (degreeGroupoid (fullSpace n)) X) :
    ∃ S : Stratification fullSpace n X, S.orientation = o ∧ S.IsTopOriented ∧
      (∀ x, x ∈ S.stratum n) ∧ letI := (S.strataAtlas n).chartedSpace
        Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ S.stratum n) := by
  obtain ⟨a, hao, hk⟩ := MaximalAtlas.exists_isLocalDiffeomorph k o
  let F (j : ℕ) : Set X := {_x | n ≤ j}
  have hF : ∀ x, x ∈ stratumOf F n := fun x => ⟨le_refl n, fun i hi => not_le.2 hi⟩
  have hFo : IsOpenEmbedding (Subtype.val : stratumOf F n → X) :=
    (eq_univ_of_forall hF ▸ isOpen_univ : IsOpen (stratumOf F n)).isOpenEmbedding_subtypeVal
  have hj : ∀ j, n ≠ j → ∀ x, x ∉ stratumOf F j := fun j hj x hx =>
    hx.2 n (lt_of_le_of_ne hx.1 hj) (le_refl n)
  let S : Stratification fullSpace n X :=
    { skeleton := F
      monotone := fun i j hij x hx => le_trans (α := ℕ) hx hij
      skeleton_top := eq_univ_of_forall fun x => le_refl n
      orientation := o
      strataAtlas := fun j => if h : n = j then by
          subst h
          exact a.comap Subtype.val hFo.isLocalHomeomorph
        else .generate ∅ (fun x => absurd x.2 (hj j h x)) fun _ h => h.elim
      isModel := .inl rfl }
  have hS : ∀ x, (S.strataAtlas n).IsIsoAt a Subtype.val x := fun x => by
    show (dite (n = n) _ _ : MaximalAtlas _ _).IsIsoAt a Subtype.val x
    rw [dif_pos rfl]
    exact MaximalAtlas.isIsoAt_comap a _ hFo.isLocalHomeomorph x
  refine ⟨S, rfl, isTopOriented_of_forall fun x => topOrientedAt_of_restrict a hao fun hx => hS _,
    hF, ?_⟩
  let _ := a.chartedSpace
  let _ := (S.strataAtlas n).chartedSpace
  have h : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ fun m => (⟨k m, hF (k m)⟩ : S.stratum n) := fun m =>
    .of_comp_left (k.continuous.subtype_mk _).continuousAt (hS _).isLocalDiffeomorphAt (hk m)
  exact ⟨h.diffeomorphOfBijective ⟨fun x y hxy => k.injective (congrArg Subtype.val hxy),
    fun x => (k.surjective x).imp fun y hy => Subtype.ext hy⟩⟩

/-- The sphere of every dimension is oriented as the boundary of the ball. -/
theorem exists_isSphereOriented (n : ℕ) : ∃ o : MaximalAtlas (degreeGroupoid (fullSpace n))
    (UnitSphere n), ∀ S : Stratification fullSpace n (UnitSphere n), S.orientation = o →
      S.IsSphereOriented := by
  obtain ⟨o, ho⟩ := MaximalAtlas.exists_prod_eq (X := UnitSphere n)
    (fun x => ⟨chartAt (EuclideanSpace ℝ (Fin n)) x, mem_chart_source _ x⟩)
    ((eucAtlas (n + 1) _).comap _ DefectTQFT.isOpenEmbedding_exp_smul.isLocalHomeomorph)
  refine ⟨o, fun S hS p => ?_⟩
  subst hS
  have h : S.prodLine.orientation = _ := ho
  rw [h]
  exact MaximalAtlas.isIsoAt_comap _ _ _ p

end OrientedStratified.Stratification
