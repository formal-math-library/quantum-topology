/-
The Euler class of the stratum of one separating node.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.DegreePart
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.Detection.NodeDivisible
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Transport
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.StableNode

/-!
# The Euler class at one separating node

The push-forwards of `1` from the two orders of the sides of a separating node add up to a class
supported on the boundary.  By the calculus of one-node push-forwards its pullback along the
gluing is `-2 (ψ' + ψ'')` plus push-forwards into the boundary of the two sides, which vanish on
the smooth curves.  So the gluings of two smooth curves have the Euler class `ψ' + ψ''`.

## Main results

* `StableMappingClass.Recon.hasEulerClass_nodeMap`: the Euler class.
* `StableMappingClass.Recon.isNodeDivisible_of_gluingCalculus`: the divisibility.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli Function

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g g₁ g₂ n n₁ n₂ : ℕ}

/-- A push-forward along a labelled gluing vanishes on the smooth curves. -/
theorem pullback_smoothInclusion_labelPush (hM : M.IsDeligneMumford) (C : GluingCalculus M)
    (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) :
    ComplexCohomology.pullback (smoothInclusion M g n) (labelPush M hg e y) = 0 := by
  have := card_labels e
  have := compactSpace_space hM g₁ (n₁ + 1)
  have := compactSpace_space hM g₂ (n₂ + 1)
  refine pullback_smoothInclusion_eq_zero_of_mem_boundary hM (by omega) (by omega) (fun x => ?_)
    (C.isPushforward_labelPush hg e h₁ h₂ y)
  simp only [ModularGluingData.boundary, Set.mem_union, Set.mem_iUnion, Set.mem_range]
  exact Or.inl ⟨g₁, n₁, g₂, n₂, hg, card_labels e, labelPerm e, x, rfl⟩

/-- **The Euler class of the gluings of two smooth curves** is `ψ' + ψ''`. -/
theorem hasEulerClass_nodeMap (hM : M.IsDeligneMumford) (C : GluingCalculus M)
    (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hs₁ : 2 < 2 * g₁ + (n₁ + 1))
    (hs₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    HasEulerClass (nodeMap M h h') (M.toModularGluingData.boundary g n)ᶜ 1
      (nodeEuler M g₁ n₁ g₂ n₂) := by
  classical
  subst h h'
  -- the indicator of the two orders of this split
  let P : ∀ a p, (Fin p → Fin (n₁ + n₂)) → Prop := fun a p f =>
    a = g₁ ∧ p = n₁ ∧ ∀ i, (f i : ℕ) < n₁
  let c : ∀ a p b q, (Fin p ⊕ Fin q ≃ Fin (n₁ + n₂)) → ℂ := fun a p b q e =>
    if P a p (e ∘ Sum.inl) ∨ P b q (e ∘ Sum.inr) then 1 else 0
  let Y : ∀ a p b q, a + b = g₁ + g₂ → (Fin p ⊕ Fin q ≃ Fin (n₁ + n₂)) →
      ComplexCohomology (M.space a (p + 1) × M.space b (q + 1)) := fun a p b q _ e =>
    c a p b q e • 1
  have hP : ∀ a p (f : Fin p → Fin (n₁ + n₂)) (σ : Equiv.Perm (Fin p)),
      P a p (f ∘ σ) ↔ P a p f := fun a p f σ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      (σ.surjective.forall (p := fun i => (f i : ℕ) < n₁)).symm
  have hY : IsPairFamily M (g := g₁ + g₂) (n := n₁ + n₂) Y := by
    refine ⟨fun a p b q hg e _ _ σ₁ σ₂ => ?_, fun a p b q hg hg' e _ _ => ?_⟩
    · simp only [Y, map_smul, map_one, c]
      refine congrArg (fun x : ℂ => x • _) (if_congr ?_ rfl rfl)
      rw [← hP a p (e ∘ Sum.inl) σ₁, ← hP b q (e ∘ Sum.inr) σ₂]
      rfl
    · simp only [Y, map_smul, map_one, c]
      exact congrArg (fun x : ℂ => x • _) (if_congr or_comm rfl rfl)
  set S := ∑ s : Split (g₁ + g₂) (n₁ + n₂), splitPush M s
    (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s))
  have hS0 : ComplexCohomology.pullback (smoothInclusion M (g₁ + g₂) (n₁ + n₂)) S = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [splitPush_eq_labelPush]
    exact pullback_smoothInclusion_labelPush hM C _ _ s.stable_fst s.stable_snd _
  have hblock : Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl) = 1 := by
    simp only [Y, c]
    rw [if_pos (Or.inl ⟨rfl, rfl, fun i => by simp [blockLabel]⟩), one_smul]
  have key := C.glueSep_labelPush g₁ n₁ g₂ n₂ hs₁ hs₂ Y hY Unit
    (fun _ => univ)
    (fun t _ => c t.genusFst t.legs.card (t.genusSnd + g₂) (t.legsᶜ.card + n₂)
      (blockLeft t.label n₂) • 1) (fun _ _ => 1)
    (fun _ => univ) (fun _ _ => 1)
    (fun t _ => c t.genusFst t.legs.card (g₁ + t.genusSnd) (n₁ + t.legsᶜ.card)
      (blockRight n₁ t.label) • 1)
    (fun t => by simp [Y]) (fun t => by simp [Y])
  rw [hblock, mul_one] at key
  have hE : IsPureDegree 2 (nodeEuler M g₁ n₁ g₂ n₂) := by
    have hpsi : ∀ {g n : ℕ} (a : Fin n), IsPureDegree 2 (M.psiClass (g := g) a) :=
      fun a => ⟨M.psi a, rfl⟩
    obtain ⟨a, ha⟩ := ((hpsi (Fin.last n₁)).pullback
      (smoothInclusion M g₁ (n₁ + 1))).pullback
        (ContinuousMap.fst : C(((M.toModularGluingData.boundary g₁ (n₁ + 1))ᶜ :
          Set (M.space g₁ (n₁ + 1))) × ((M.toModularGluingData.boundary g₂ (n₂ + 1))ᶜ :
          Set (M.space g₂ (n₂ + 1))), _))
    obtain ⟨b, hb⟩ := ((hpsi (Fin.last n₂)).pullback
      (smoothInclusion M g₂ (n₂ + 1))).pullback
        (ContinuousMap.snd : C(((M.toModularGluingData.boundary g₁ (n₁ + 1))ᶜ :
          Set (M.space g₁ (n₁ + 1))) × ((M.toModularGluingData.boundary g₂ (n₂ + 1))ᶜ :
          Set (M.space g₂ (n₂ + 1))), _))
    exact ⟨a + b, by rw [map_add, ← ha, ← hb]; rfl⟩
  let i₁ := smoothInclusion M g₁ (n₁ + 1)
  let i₂ := smoothInclusion M g₂ (n₂ + 1)
  have hfst : ∀ x : ComplexCohomology (M.space g₁ (n₁ + 1)),
      ComplexCohomology.pullback (i₁.prodMap i₂) (pullFst x) =
        pullFst (ComplexCohomology.pullback i₁ x) := fun x =>
    (singularCohomologyRingMap_map ℂ _ _ x).trans
      (singularCohomologyRingMap_map ℂ i₁ ContinuousMap.fst x).symm
  have hsnd : ∀ x : ComplexCohomology (M.space g₂ (n₂ + 1)),
      ComplexCohomology.pullback (i₁.prodMap i₂) (pullSnd x) =
        pullSnd (ComplexCohomology.pullback i₂ x) := fun x =>
    (singularCohomologyRingMap_map ℂ _ _ x).trans
      (singularCohomologyRingMap_map ℂ i₂ ContinuousMap.snd x).symm
  have hπ : ComplexCohomology.pullback
      (nodeMap M (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)) S =
      (-2 : ℂ) • nodeEuler M g₁ n₁ g₂ n₂ := by
    rw [nodeMap, ComplexCohomology.pullback, ← singularCohomologyRingMap_map]
    change ComplexCohomology.pullback (i₁.prodMap i₂) _ = _
    erw [key]
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_add, map_sum, map_sum]
    simp only [map_sum, map_mul]
    rw [Finset.sum_eq_zero (fun t _ => Finset.sum_eq_zero fun _ _ => ?_),
      Finset.sum_eq_zero (fun t _ => Finset.sum_eq_zero fun _ _ => ?_)]
    · simp only [smul_zero, add_zero]
      exact congrArg _ (congrArg₂ (· + ·) (hfst _) (hsnd _))
    · rw [hsnd, pullback_smoothInclusion_labelPush hM C t.genus_eq _ t.stable_fst t.stable_snd,
        map_zero, mul_zero]
    · rw [hfst, pullback_smoothInclusion_labelPush hM C t.genus_eq _ t.stable_fst t.stable_snd,
        map_zero, zero_mul]
  refine ⟨degreePart _ 2 S, -2, by norm_num, isPureDegree_degreePart 2 S, ?_, ?_⟩
  · change ComplexCohomology.pullback (smoothInclusion M (g₁ + g₂) (n₁ + n₂)) _ = 0
    rw [← degreePart_pullback, hS0, map_zero]
  · rw [← degreePart_pullback, hπ, map_smul, hE.degreePart_eq, if_pos rfl]

/-- **Classes vanishing on the smooth curves are divisible at separating nodes**, by the calculus
of one-node push-forwards. -/
theorem isNodeDivisible_of_gluingCalculus (hM : M.IsDeligneMumford) (C : GluingCalculus M) :
    IsNodeDivisible M := by
  intro g g₁ g₂ n n₁ n₂ h h' hn hs₁ hs₂ hinj q z hz hzW
  obtain ⟨y, -, hy⟩ := exists_mul_of_separatingNode hM h h' hn (by omega)
    (hasEulerClass_nodeMap hM C h h' hs₁ hs₂) hinj hz hzW
  exact ⟨y, hy⟩

end StableMappingClass.Recon
