/-
Base change by gluing descends along forgetting a point.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Product
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetLifts

/-!
# Base change by gluing descends along forgetting a point

Base change of push-forward by forgetting against a gluing is asked for classes with a further
mark on either curve, or beside the node, when it is known for one mark more: pull back along
forgetting that mark, which is injective, and use base change of forgetting against forgetting.
Products of such maps change base factor by factor, by Künneth.

## Main definitions

* `StableMappingClass.Recon.IsSepBaseChange M g₁ n₁ g₂ n₂`, `IsNonsepBaseChange M g' n`: base
  change of forgetting against the gluings of these types.

## Main results

* `StableMappingClass.Recon.isPushforward_pullback_prodMap`: products change base by factors.
* `StableMappingClass.Recon.isSepBaseChange_of_succ_right`, `isSepBaseChange_of_succ_left`,
  `isNonsepBaseChange_of_succ`: the descents.
-/

open AlgebraicTopology Function ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

section Products

variable {X₁ X₂ Y₁ Y₂ X₁' X₂' Y₁' Y₂' : Type 1} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace X₁'] [TopologicalSpace X₂']
  [TopologicalSpace Y₁'] [TopologicalSpace Y₂']

/-- **Products change base factor by factor.** -/
theorem isPushforward_pullback_prodMap {f₁ : C(X₁, Y₁)} {f₂ : C(X₂, Y₂)} {f₁' : C(X₁', Y₁')}
    {f₂' : C(X₂', Y₂')} {I₁ : ComplexCohomology X₁ →ₗ[ℂ] ℂ} {I₂ : ComplexCohomology X₂ →ₗ[ℂ] ℂ}
    {J₁ : ComplexCohomology Y₁ →ₗ[ℂ] ℂ} {J₂ : ComplexCohomology Y₂ →ₗ[ℂ] ℂ}
    {I₁' : ComplexCohomology X₁' →ₗ[ℂ] ℂ} {I₂' : ComplexCohomology X₂' →ₗ[ℂ] ℂ}
    {J₁' : ComplexCohomology Y₁' →ₗ[ℂ] ℂ} {J₂' : ComplexCohomology Y₂' →ₗ[ℂ] ℂ}
    {Q : ComplexCohomology (X₁ × X₂) →ₗ[ℂ] ℂ} {R : ComplexCohomology (Y₁ × Y₂) →ₗ[ℂ] ℂ}
    {Q' : ComplexCohomology (X₁' × X₂') →ₗ[ℂ] ℂ} {R' : ComplexCohomology (Y₁' × Y₂') →ₗ[ℂ] ℂ}
    (hX : ∀ k, FiniteDimensional ℂ (singularCohomologyB ℂ X₁ ℂ k))
    (hex : ∀ u, ∃ v, IsPushforward (f₁.prodMap f₂) Q R u v)
    (hR : ∀ v, (∀ c, R (v * c) = 0) → v = 0)
    (hprod : ∀ a₁ b₁ a₂ b₂, IsPushforward f₁ I₁ J₁ a₁ b₁ → IsPushforward f₂ I₂ J₂ a₂ b₂ →
      IsPushforward (f₁.prodMap f₂) Q R (pairClass a₁ a₂) (pairClass b₁ b₂))
    (hprod' : ∀ a₁ b₁ a₂ b₂, IsPushforward f₁' I₁' J₁' a₁ b₁ →
      IsPushforward f₂' I₂' J₂' a₂ b₂ →
      IsPushforward (f₁'.prodMap f₂') Q' R' (pairClass a₁ a₂) (pairClass b₁ b₂))
    (hex₁ : ∀ a, ∃ b, IsPushforward f₁ I₁ J₁ a b) (hex₂ : ∀ a, ∃ b, IsPushforward f₂ I₂ J₂ a b)
    {h₁ : C(X₁', X₁)} {h₂ : C(X₂', X₂)} {k₁ : C(Y₁', Y₁)} {k₂ : C(Y₂', Y₂)}
    (hbc₁ : ∀ a b, IsPushforward f₁ I₁ J₁ a b →
      IsPushforward f₁' I₁' J₁' (ComplexCohomology.pullback h₁ a) (ComplexCohomology.pullback k₁ b))
    (hbc₂ : ∀ a b, IsPushforward f₂ I₂ J₂ a b →
      IsPushforward f₂' I₂' J₂' (ComplexCohomology.pullback h₂ a) (ComplexCohomology.pullback k₂ b))
    {u : ComplexCohomology (X₁ × X₂)} {v : ComplexCohomology (Y₁ × Y₂)}
    (huv : IsPushforward (f₁.prodMap f₂) Q R u v) :
    IsPushforward (f₁'.prodMap f₂') Q' R' (ComplexCohomology.pullback (h₁.prodMap h₂) u)
      (ComplexCohomology.pullback (k₁.prodMap k₂) v) := by
  induction mem_span_pairClass hX u using Submodule.span_induction generalizing v with
  | mem z hz =>
    obtain ⟨a₁, a₂, -, -, -, -, rfl⟩ := hz
    obtain ⟨b₁, hb₁⟩ := hex₁ a₁
    obtain ⟨b₂, hb₂⟩ := hex₂ a₂
    rw [IsPushforward.unique hR huv (hprod _ _ _ _ hb₁ hb₂), pullback_prodMap_pairClass,
      pullback_prodMap_pairClass]
    exact hprod' _ _ _ _ (hbc₁ _ _ hb₁) (hbc₂ _ _ hb₂)
  | zero =>
    rw [IsPushforward.unique hR huv isPushforward_zero, map_zero, map_zero]
    exact isPushforward_zero
  | add y z _ _ hy hz =>
    obtain ⟨vy, hvy⟩ := hex y
    obtain ⟨vz, hvz⟩ := hex z
    rw [IsPushforward.unique hR huv (IsPushforward.add hvy hvz), map_add, map_add]
    exact IsPushforward.add (hy hvy) (hz hvz)
  | smul t y _ hy =>
    obtain ⟨vy, hvy⟩ := hex y
    rw [IsPushforward.unique hR huv (IsPushforward.smul t hvy), map_smul, map_smul]
    exact IsPushforward.smul t (hy hvy)

end Products

variable (M : ModuliIntersectionData.{1})

/-- **Base change of forgetting against separating gluing** of this type: a class pushed forward
and pulled back to the pairs is the sum of its pull-backs to the pairs with the new point on
either curve, pushed forward. -/
def IsSepBaseChange (g₁ n₁ g₂ n₂ : ℕ) : Prop :=
  ∀ (g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hs : 2 < 2 * g + n)
    (hs₁ : 2 < 2 * g₁ + (n₁ + 1)) (hs₂ : 2 < 2 * g₂ + (n₂ + 1))
    (α : ComplexCohomology (M.space g (n + 1))) (β : ComplexCohomology (M.space g n))
    (c₁ c₂ : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))),
    IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n) α β →
      IsPushforward ((M.forget hs₁).prodMap (ContinuousMap.id (M.space g₂ (n₂ + 1))))
          (pairIntegral M g₁ (n₁ + 2) g₂ (n₂ + 1)) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
          (ComplexCohomology.pullback (glueSepLeft M h h') α) c₁ →
        IsPushforward ((ContinuousMap.id (M.space g₁ (n₁ + 1))).prodMap (M.forget hs₂))
            (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 2)) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
            (ComplexCohomology.pullback (glueSepRight M h h') α) c₂ →
          ComplexCohomology.pullback (M.glueSep h h').hom β = c₁ + c₂

/-- **Base change of forgetting against non-separating gluing** of this type. -/
def IsNonsepBaseChange (g' n : ℕ) : Prop :=
  ∀ (g : ℕ) (h : g' + 1 = g) (hs : 2 < 2 * g + n) (hs' : 2 < 2 * g' + (n + 2))
    (α : ComplexCohomology (M.space g (n + 1))) (β : ComplexCohomology (M.space g n)),
      IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n) α β →
        IsPushforward (M.forget hs') (M.integral g' (n + 3)) (M.integral g' (n + 2))
          (ComplexCohomology.pullback (glueNonsepNew M h) α)
          (ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom β)

variable {M} (hM : M.IsDeligneMumford) {g₁ n₁ g₂ n₂ g' n : ℕ}
include hM

/-- The push-forward of the identity is the identity. -/
theorem eq_of_isPushforward_id {g m : ℕ} (hs : 2 < 2 * g + m)
    {a b : ComplexCohomology (M.space g m)}
    (h : IsPushforward (ContinuousMap.id (M.space g m)) (M.integral g m) (M.integral g m) a b) :
    b = a :=
  IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM hs) h (isPushforward_id _ a)

/-- Products of push-forwards between stable spaces. -/
theorem isPushforward_pairClass {G₁ N₁ G₂ N₂ G₁' N₁' G₂' N₂' : ℕ} (h₂ : 2 < 2 * G₂ + N₂)
    (h₁' : 2 < 2 * G₁' + N₁') (h₂' : 2 < 2 * G₂' + N₂')
    {f₁ : C(M.space G₁ N₁, M.space G₁' N₁')} {f₂ : C(M.space G₂ N₂, M.space G₂' N₂')}
    {a₁ : ComplexCohomology (M.space G₁ N₁)} {b₁ : ComplexCohomology (M.space G₁' N₁')}
    {a₂ : ComplexCohomology (M.space G₂ N₂)} {b₂ : ComplexCohomology (M.space G₂' N₂')}
    (e₁ : IsPushforward f₁ (M.integral G₁ N₁) (M.integral G₁' N₁') a₁ b₁)
    (e₂ : IsPushforward f₂ (M.integral G₂ N₂) (M.integral G₂' N₂') a₂ b₂) :
    IsPushforward (f₁.prodMap f₂) (pairIntegral M G₁ N₁ G₂ N₂) (pairIntegral M G₁' N₁' G₂' N₂')
      (pairClass a₁ a₂) (pairClass b₁ b₂) :=
  isPushforward_prodMap (finiteDimensional_cohomology_space hM h₁') (pairIntegral_cross hM _ _ _ _)
    (pairIntegral_cross hM _ _ _ _) (integral_eq_zero_of_odd hM h₂)
    (integral_eq_zero_of_odd hM h₂') e₁ e₂

variable (hR : RelabelFacts M)
  (hbc : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1))
    (α : ComplexCohomology (M.space g (n + 1))) (β : ComplexCohomology (M.space g n)),
      IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β →
        IsPushforward (M.forget h') (M.integral g (n + 2)) (M.integral g (n + 1))
          (ComplexCohomology.pullback (forgetPenultimate M h') α)
          (ComplexCohomology.pullback (M.forget h) β))
include hR hbc

omit hM in
/-- Forgetting the point before the last changes base to forgetting it after relabelling. -/
theorem isPushforward_pullback_forgetPenultimate {g m : ℕ} (hs : 2 < 2 * g + (m + 1))
    {a : ComplexCohomology (M.space g (m + 2))} {b : ComplexCohomology (M.space g (m + 1))}
    (hab : IsPushforward (M.forget hs) (M.integral g (m + 2)) (M.integral g (m + 1)) a b) :
    IsPushforward (M.forget (show 2 < 2 * g + (m + 2) by omega)) (M.integral g (m + 3))
      (M.integral g (m + 2))
      (ComplexCohomology.pullback ((forgetPenultimate M (show 2 < 2 * g + (m + 2) by omega)).comp
        (M.relabel (g := g)
          (extendPerm (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))))).hom) a)
      (ComplexCohomology.pullback (forgetPenultimate M hs) b) := by
  have := isPushforward_forget_relabel M hR (show 2 < 2 * g + (m + 2) by omega)
    (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))
    (hbc g (m + 1) hs (by omega) a b hab)
  rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map] at this
  exact this

/-- **Descent by a point of the second curve.** -/
theorem isSepBaseChange_of_succ_right (H : IsSepBaseChange M g₁ n₁ g₂ (n₂ + 1)) :
    IsSepBaseChange M g₁ n₁ g₂ n₂ := by
  intro g n h h' hs hs₁ hs₂ α β c₁ c₂ hαβ e₁ e₂
  have h'' : n₁ + (n₂ + 1) = n + 1 := by omega
  have hs' : 2 < 2 * g + (n + 1) := by omega
  have hs₂' : 2 < 2 * g₂ + (n₂ + 2) := by omega
  set π : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2), M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :=
    (ContinuousMap.id _).prodMap (forgetPenultimate M hs₂)
  have k₁ := isPushforward_pullback_prodMap (hX := finiteDimensional_cohomology_space hM (by omega))
    (hex := fun u => (exists_linearPush_pair hM hs₁ hs₂ _ _).elim fun P hP => ⟨_, hP u⟩)
    (hR := fun _ => eq_zero_of_pairIntegral_mul hM hs₁ hs₂)
    (hprod := fun _ _ _ _ => isPushforward_pairClass hM hs₂ hs₁ hs₂)
    (hprod' := fun _ _ _ _ => isPushforward_pairClass hM (f₂ := ContinuousMap.id
      (M.space g₂ (n₂ + 2))) hs₂' hs₁ hs₂')
    (hex₁ := exists_isPushforward_space hM hs₁ _ _) (hex₂ := fun a => ⟨a, isPushforward_id _ a⟩)
    (h₁ := ContinuousMap.id _) (k₁ := ContinuousMap.id _) (h₂ := forgetPenultimate M hs₂)
    (k₂ := forgetPenultimate M hs₂) (f₁' := M.forget hs₁)
    (hbc₁ := fun a b hab => by
      simp only [ComplexCohomology.pullback, singularCohomologyRingMap_id]
      exact hab)
    (hbc₂ := fun a b hab => by
      rw [eq_of_isPushforward_id hM hs₂ hab]
      exact isPushforward_id _ _) e₁
  have k₂ := isPushforward_pullback_prodMap (hX := finiteDimensional_cohomology_space hM hs₁)
    (hex := fun u => (exists_linearPush_pair hM hs₁ hs₂ _ _).elim fun P hP => ⟨_, hP u⟩)
    (hR := fun _ => eq_zero_of_pairIntegral_mul hM hs₁ hs₂)
    (hprod := fun _ _ _ _ => isPushforward_pairClass hM (by omega) hs₁ hs₂)
    (hprod' := fun _ _ _ _ => isPushforward_pairClass hM (f₁ := ContinuousMap.id
      (M.space g₁ (n₁ + 1))) (f₂ := M.forget hs₂') (by omega) hs₁ hs₂')
    (hex₁ := fun a => ⟨a, isPushforward_id _ a⟩) (hex₂ := exists_isPushforward_space hM hs₂ _ _)
    (h₁ := ContinuousMap.id _) (k₁ := ContinuousMap.id _) (k₂ := forgetPenultimate M hs₂)
    (hbc₁ := fun a b hab => by
      simp only [ComplexCohomology.pullback, singularCohomologyRingMap_id]
      exact hab)
    (hbc₂ := fun a b hab => isPushforward_pullback_forgetPenultimate hR hbc hs₂ hab) e₂
  rw [singularCohomologyRingMap_map, ← forgetPenultimate_glueSepLeft M hM hR h h' h'' hs' hs₂,
    ← singularCohomologyRingMap_map] at k₁
  rw [singularCohomologyRingMap_map, ← forgetPenultimate_glueSepRight M hM hR h h' h'' hs' hs₂',
    ← singularCohomologyRingMap_map] at k₂
  have key := H g (n + 1) h h'' hs' hs₁ hs₂' _ _ _ _ (hbc g n hs hs' α β hαβ) k₁ k₂
  obtain ⟨pt⟩ : Nonempty (M.space 0 3) := (connectedSpace_space hM (by omega)).toNonempty
  obtain ⟨s, hsinv⟩ := exists_forgetPenultimate_rightInverse M hM hs₂ pt
  refine pullback_injective_of_rightInverse (f := π)
    (s := (ContinuousMap.id _).prodMap s) (ContinuousMap.ext fun x =>
      Prod.ext rfl (DFunLike.congr_fun hsinv x.2)) ?_
  rw [map_add, singularCohomologyRingMap_map]
  refine Eq.trans ?_ key
  rw [singularCohomologyRingMap_map]
  exact congrArg (fun F => ComplexCohomology.pullback F β) (ContinuousMap.ext fun x =>
    (forget_glueSep_right M hM h h' h'' hs hs₂ x.1 x.2).symm)

/-- **Descent by a point of the first curve.** -/
theorem isSepBaseChange_of_succ_left (H : IsSepBaseChange M g₁ (n₁ + 1) g₂ n₂) :
    IsSepBaseChange M g₁ n₁ g₂ n₂ := by
  intro g n h h' hs hs₁ hs₂ α β c₁ c₂ hαβ e₁ e₂
  have h'' : n₁ + 1 + n₂ = n + 1 := by omega
  have hs' : 2 < 2 * g + (n + 1) := by omega
  have hs₁' : 2 < 2 * g₁ + (n₁ + 2) := by omega
  set c := (Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (n + 1)) (Fin.last n))⁻¹
  set π : C(M.space g₁ (n₁ + 2) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :=
    (forgetPenultimate M hs₁).prodMap (ContinuousMap.id _)
  have k₁ := isPushforward_pullback_prodMap (hX := finiteDimensional_cohomology_space hM (by omega))
    (hex := fun u => (exists_linearPush_pair hM hs₁ hs₂ _ _).elim fun P hP => ⟨_, hP u⟩)
    (hR := fun _ => eq_zero_of_pairIntegral_mul hM hs₁ hs₂)
    (hprod := fun _ _ _ _ => isPushforward_pairClass hM hs₂ hs₁ hs₂)
    (hprod' := fun _ _ _ _ => isPushforward_pairClass hM (f₁ := M.forget hs₁') (f₂ :=
      ContinuousMap.id (M.space g₂ (n₂ + 1))) hs₂ hs₁' hs₂)
    (hex₁ := exists_isPushforward_space hM hs₁ _ _) (hex₂ := fun a => ⟨a, isPushforward_id _ a⟩)
    (h₂ := ContinuousMap.id _) (k₂ := ContinuousMap.id _) (k₁ := forgetPenultimate M hs₁)
    (hbc₁ := fun a b hab => isPushforward_pullback_forgetPenultimate hR hbc hs₁ hab)
    (hbc₂ := fun a b hab => by
      simp only [ComplexCohomology.pullback, singularCohomologyRingMap_id]
      exact hab) e₁
  have k₂ := isPushforward_pullback_prodMap (hX := finiteDimensional_cohomology_space hM hs₁)
    (hex := fun u => (exists_linearPush_pair hM hs₁ hs₂ _ _).elim fun P hP => ⟨_, hP u⟩)
    (hR := fun _ => eq_zero_of_pairIntegral_mul hM hs₁ hs₂)
    (hprod := fun _ _ _ _ => isPushforward_pairClass hM (by omega) hs₁ hs₂)
    (hprod' := fun _ _ _ _ => isPushforward_pairClass hM (f₁ := ContinuousMap.id
      (M.space g₁ (n₁ + 2))) (f₂ := M.forget hs₂) (by omega) hs₁' hs₂)
    (hex₁ := fun a => ⟨a, isPushforward_id _ a⟩) (hex₂ := exists_isPushforward_space hM hs₂ _ _)
    (h₂ := ContinuousMap.id _) (k₂ := ContinuousMap.id _) (h₁ := forgetPenultimate M hs₁)
    (k₁ := forgetPenultimate M hs₁)
    (hbc₁ := fun a b hab => by
      rw [eq_of_isPushforward_id hM hs₁ hab]
      exact isPushforward_id _ _)
    (hbc₂ := fun a b hab => by
      simp only [ComplexCohomology.pullback, singularCohomologyRingMap_id]
      exact hab) e₂
  rw [singularCohomologyRingMap_map,
    ← forgetPenultimate_relabel_glueSepLeft M hM hR h h' h'' hs' hs₁',
    ← singularCohomologyRingMap_map, ← singularCohomologyRingMap_map] at k₁
  rw [singularCohomologyRingMap_map,
    ← forgetPenultimate_relabel_glueSepRight M hM h h' h'' hs' hs₁,
    ← singularCohomologyRingMap_map, ← singularCohomologyRingMap_map] at k₂
  have key := H g (n + 1) h h'' hs' hs₁' hs₂ _ _ _ _
    (isPushforward_forget_relabel M hR hs' c (hbc g n hs hs' α β hαβ)) k₁ k₂
  obtain ⟨pt⟩ : Nonempty (M.space 0 3) := (connectedSpace_space hM (by omega)).toNonempty
  obtain ⟨s, hsinv⟩ := exists_forgetPenultimate_rightInverse M hM hs₁ pt
  refine pullback_injective_of_rightInverse (f := π)
    (s := s.prodMap (ContinuousMap.id _)) (ContinuousMap.ext fun x =>
      Prod.ext (DFunLike.congr_fun hsinv x.1) rfl) ?_
  rw [map_add, singularCohomologyRingMap_map]
  refine Eq.trans ?_ key
  rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map]
  exact congrArg (fun F => ComplexCohomology.pullback F β) (ContinuousMap.ext fun x =>
    (forget_glueSep_left M hM h h' h'' hs hs₁ x.1 x.2).symm)

/-- **Descent by a point beside the node.** -/
theorem isNonsepBaseChange_of_succ (H : IsNonsepBaseChange M g' (n + 1)) :
    IsNonsepBaseChange M g' n := by
  intro g h hs hs' α β hαβ
  have hs1 : 2 < 2 * g + (n + 1) := by omega
  have hs1' : 2 < 2 * g' + (n + 3) := by omega
  set cy := Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))
  set π : C(M.space g' (n + 3), M.space g' (n + 2)) :=
    (M.forget hs').comp (M.relabel (g := g') cy⁻¹).hom
  obtain ⟨b, hb⟩ := exists_isPushforward_space hM hs' (M.forget hs') (M.integral g' (n + 3))
    (ComplexCohomology.pullback (glueNonsepNew M h) α)
  suffices ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom β = b by rwa [this]
  have k := isPushforward_forget_relabel M hR hs1' cy⁻¹ (hbc g' (n + 2) hs' hs1' _ _ hb)
  rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map,
    ← forgetPenultimate_glueNonsepNew M hM hR h hs1 hs1', singularCohomologyRingMap_map,
    ← singularCohomologyRingMap_map] at k
  have key := H g h hs1 hs1' _ _ (hbc g n hs hs1 α β hαβ)
  have e := IsPushforward.unique (fun _ => eq_zero_of_integral_mul hM hs1') key k
  obtain ⟨pt⟩ : Nonempty (M.space 0 3) := (connectedSpace_space hM (by omega)).toNonempty
  have := subsingleton_space_zero_three hM
  refine pullback_injective_of_rightInverse (f := π)
    (s := (M.relabel (g := g') cy).hom.comp (sectionMap M (Fin.last (n + 1)) pt))
    (ContinuousMap.ext fun x => ?_) ?_
  · show M.forget hs' ((M.relabel (g := g') cy⁻¹).hom ((M.relabel (g := g') cy).hom _)) = x
    rw [relabel_relabel, inv_mul_cancel, relabel_one_apply]
    exact DFunLike.congr_fun (forget_comp_sectionMap hM hs' (Fin.last (n + 1)) pt) x
  refine Eq.trans ?_ e
  rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map]
  exact congrArg (fun F => ComplexCohomology.pullback F β) (ContinuousMap.ext fun x =>
    (forget_glueNonsep M hM h hs hs' x).symm)

end StableMappingClass.Recon
