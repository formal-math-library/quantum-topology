/-
Sewn forms along a glued diffeomorphism.
-/
import Canon.TopologicalTheories.ConformalBlocks.Sewing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Compatible
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Pushforward

/-!
# Sewing and diffeomorphisms

The renumbering along a diffeomorphism which carries the two points of one glueing to those of
another takes sewing tensors to sewing tensors.  So forms sewn from forms pushed forward are the
push-forwards of sewn forms, up to the factors of the two sewings.

## Main results

* `FarTopology.ConformalBlocks.pullTensor_sewingTensor`: sewing tensors correspond.
* `FarTopology.ConformalBlocks.IsSewnAt.smul_eq_pushForm`: sewn forms correspond.
-/

open BordismB BordismB.MarkedSurface CFT
open scoped TensorProduct Manifold

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K m : ℕ} {S S' T T' : MarkedSurface}

/-- The renumbering of a tensor put at two indices. -/
theorem pullTensor_insertPair {φ : Morphism.MarkedDiffeo S T} {l : S.points → Weight N K}
    {l' : T.points → Weight N K}
    (hl : ∀ x : S.points, l' ⟨φ.1 x, (φ.2.apply_mem_points_iff x).2 x.2⟩ = l x)
    [DecidableEq (PointIndex S m)] [DecidableEq (PointIndex T m)] {i j : PointIndex S m}
    (hij : i ≠ j) (hij' : indexEquiv φ m i ≠ indexEquiv φ m j)
    (u : ∀ k, slModule hN (pointWeight hN l' k))
    (z : slModule hN (pointWeight hN l' (indexEquiv φ m i)) ⊗[ℂ]
      slModule hN (pointWeight hN l' (indexEquiv φ m j))) :
    pullTensor hN φ l l' hl (insertPair (H := fun k => slModule hN (pointWeight hN l' k)) hij' u z) =
      insertPair (H := fun k => slModule hN (pointWeight hN l k)) hij
        (fun k => moduleCast hN (pointWeight_indexEquiv hl k) (u (indexEquiv φ m k)))
        (TensorProduct.map (moduleCast hN (pointWeight_indexEquiv hl i)).toLinearMap
          (moduleCast hN (pointWeight_indexEquiv hl j)).toLinearMap z) := by
  induction z with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    simp only [insertPair, TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_coe, pullTensor_tprod]
    refine congrArg _ (funext fun k => ?_)
    rcases eq_or_ne k j with rfl | hkj
    · simp only [Function.update_self]
    rcases eq_or_ne k i with rfl | hki
    · simp [Function.update_of_ne hij, Function.update_of_ne hij']
    · simp [Function.update_of_ne hkj, Function.update_of_ne hki,
        Function.update_of_ne ((indexEquiv φ m).injective.ne hkj),
        Function.update_of_ne ((indexEquiv φ m).injective.ne hki)]

variable {p q : S.points} {p₂ q₂ : T.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {g₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}
  {G : S.Glueing p q g S'} {G₂ : T.Glueing p₂ q₂ g₂ T'}
  {φ : Morphism.MarkedDiffeo S T} {l : S'.points → LevelLabel hN K}
  {l₂ : T'.points → LevelLabel hN K} {γ : SewingFamily hN K}

/-- **Sewing tensors correspond.** -/
theorem pullTensor_sewingTensor (hp : markedEquiv φ p = p₂) (hq : markedEquiv φ q = q₂)
    {μ : LevelLabel hN K}
    (hl : ∀ x : S.points, labelWeight (Labeled.mk T (G₂.label l₂ μ))
      ⟨φ.1 x, (φ.2.apply_mem_points_iff x).2 x.2⟩ = labelWeight (Labeled.mk S (G.label l μ)) x)
    (d : ℤ) (u : ∀ k, slModule hN
      (pointWeight (m := m) hN (labelWeight (Labeled.mk T (G₂.label l₂ μ))) k)) :
    pullTensor hN φ (labelWeight (Labeled.mk S (G.label l μ)))
        (labelWeight (Labeled.mk T (G₂.label l₂ μ))) hl (sewingTensor G₂ γ l₂ μ d u) =
      sewingTensor G γ l μ d fun k => moduleCast hN (pointWeight_indexEquiv hl k)
        (u (indexEquiv φ m k)) := by
  subst hp hq
  unfold sewingTensor
  let := Classical.decEq (PointIndex S m)
  let := Classical.decEq (PointIndex T m)
  refine (pullTensor_insertPair hl
    (fun e => G.isGlueingMap.1 (Sum.inl_injective e)) _ u _).trans (congrArg _ ?_)
  exact map_moduleCast_trans _ _ _ _ _

/-- **Forms sewn from push-forwards are push-forwards of sewn forms**, up to the factors. -/
theorem IsSewnAt.smul_eq_pushForm (hp : φ.1 p = p₂) (hq : φ.1 q = q₂)
    {φ' : Morphism.MarkedDiffeo S' T'}
    (hh : ∀ y ∉ Set.range G.seam, G₂.collapse (φ'.1 y) = φ.1 (G.collapse y))
    (hl : ∀ μ (x : S.points), labelWeight (Labeled.mk T (G₂.label l₂ μ))
      ⟨φ.1 x, (φ.2.apply_mem_points_iff x).2 x.2⟩ = labelWeight (Labeled.mk S (G.label l μ)) x)
    (hl' : ∀ y : S'.points, labelWeight (Labeled.mk T' l₂)
      ⟨φ'.1 y, (φ'.2.apply_mem_points_iff y).2 y.2⟩ = labelWeight (Labeled.mk S' l) y)
    {h₁ h₂ : ℂ → ℂ} {t : ℝ} {c : PointedCurve S m} {d : PointedCurve T m}
    {Φ : FormFamily hN (labelWeight (Labeled.mk S' l))}
    {Ψ : ∀ μ, FormFamily hN (labelWeight (Labeled.mk S (G.label l μ)))}
    {Φ₂ : FormFamily hN (labelWeight (Labeled.mk T' l₂))}
    {Ψ₂ : ∀ μ, FormFamily hN (labelWeight (Labeled.mk T (G₂.label l₂ μ)))}
    (H : IsSewnAt G γ h₁ t l c Φ Ψ) (H₂ : IsSewnAt G₂ γ h₂ t l₂ d Φ₂ Ψ₂)
    {c' : PointedCurve S' m} {d' : PointedCurve T' m} (hc' : PointedCurve.IsPlumbed G c t c')
    (hd' : PointedCurve.IsPlumbed G₂ d t d') {z : ℂ}
    (hΨ : ∀ μ, Ψ₂ μ m d = z • pushForm hN φ _ _ (hl μ) (Ψ μ m c)) :
    h₁ t • Φ₂ m d' = (h₂ t * z) • pushForm hN φ' _ _ hl' (Φ m c') := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun u₂' => ?_)
  obtain ⟨u₂, hu, hk⟩ := exists_compatible_tensor G₂ l₂ u₂'
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ (congrArg (fun v => h₂ t * z * Φ m c' v) (pullTensor_tprod hl' u₂')).symm
  have key := H c' hc' (fun i => moduleCast hN (pointWeight_indexEquiv hl' i)
      (u₂' (indexEquiv φ' m i)))
    (fun μ k => moduleCast hN (pointWeight_indexEquiv (hl μ) k) (u₂ μ (indexEquiv φ m k))) ?_
    fun μ k => hk μ k
  · refine ((H₂ d' hd' u₂' u₂ hu hk).mul_left (h₁ t)).unique
      ((key.mul_left (h₂ t * z)).congr_fun fun i => ?_)
    have e : Ψ₂ i.1 m d (sewingTensor G₂ γ l₂ i.1 i.2 (u₂ i.1)) =
        z * Ψ i.1 m c (sewingTensor G γ l i.1 i.2 fun k =>
          moduleCast hN (pointWeight_indexEquiv (hl i.1) k) (u₂ i.1 (indexEquiv φ m k))) := by
      exact (congrArg (fun W => W (sewingTensor G₂ γ l₂ i.1 i.2 (u₂ i.1))) (hΨ i.1)).trans <|
        congrArg (fun v => z * Ψ i.1 m c v) (pullTensor_sewingTensor (Subtype.ext hp) (Subtype.ext hq) (hl i.1) i.2 (u₂ i.1))
    simp only [sewnTerm, sewingCoefficient, e]
    ring
  · intro μ y x hx
    have hy := hu μ (markedEquiv φ' y) (markedEquiv φ x)
      (((hh y ((G.mem_points_iff _).1 y.2).1).trans (congrArg φ.1 hx) : _))
    show moduleCast hN _ (moduleCast hN _ (u₂ μ (Sum.inl (markedEquiv φ x)))) =
      moduleCast hN _ (u₂' (Sum.inl (markedEquiv φ' y)))
    exact (moduleCast_trans _ _ _).trans ((moduleCast_trans _ _ _).symm.trans
      (congrArg (moduleCast hN _) hy))

end FarTopology.ConformalBlocks

end
