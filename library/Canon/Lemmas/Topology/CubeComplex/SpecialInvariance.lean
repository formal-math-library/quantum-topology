/-
Invariance of specialness under a change of the characteristic maps.
-/
import Canon.Lemmas.Topology.CubeComplex.EndMap

/-!
# Specialness of equivalent cube complex structures

Two cube complex structures on one space, each combinatorial for the other through the identity,
have the same cubes up to reindexing and isometries. So they are special together; in
particular whether the quotient of a free cubical action is special does not depend on the
choice of quotient complex.
-/

universe u

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K L : CubeComplex X}

namespace IsCombinatorialMap

variable (h : K.IsCombinatorialMap L id) (h' : L.IsCombinatorialMap K id)

/-- Ends go back to themselves. -/
theorem mapEnd_id_mapEnd_id (a : K.End) : h'.mapEnd (h.mapEnd a) = a :=
  h'.mapEnd_eq fun t => (h.map_turn a t).symm

include h' in
/-- The identity is injective on ends. -/
theorem mapEnd_id_injective : Function.Injective h.mapEnd :=
  Function.LeftInverse.injective (mapEnd_id_mapEnd_id h h')

include h' in
/-- Adjacent ends stay adjacent. -/
theorem mapEnd_id_adjacent {a b : K.End} (hab : K.Adjacent a b) :
    L.Adjacent (h.mapEnd a) (h.mapEnd b) :=
  h.mapEnd_adjacent hab fun he => hab.1 (mapEnd_id_injective h h' he)

include h h' in
/-- Nonpositive curvature passes to an equivalent structure. -/
theorem isNonpositivelyCurved_of_id (hK : K.IsNonpositivelyCurved) :
    L.IsNonpositivelyCurved := by
  classical
  obtain ⟨hK₁, hK₂, hK₃⟩ := hK
  refine ⟨fun n e c i j a hi hj => ?_, fun n e₁ e₂ c₁ c₂ heq => ?_, fun s hs hpair => ?_⟩
  · obtain rfl := hi.eq_side
    obtain ⟨e', σ, hσ⟩ := h' n e
    obtain ⟨i, rfl⟩ := σ.perm.surjective i
    obtain ⟨j, rfl⟩ := σ.perm.surjective j
    refine congrArg σ.perm (hK₁ n e' _ i j _ (K.isEdgeAt_side e' (σ.cornerImage c) i) ?_)
    rw [← h'.mapEnd_side hσ c i, hj.eq_side, h'.mapEnd_side hσ c j]
    exact K.isEdgeAt_side _ _ _
  · obtain ⟨f₁, σ₁, h₁⟩ := h' (n + 1) e₁
    obtain ⟨f₂, σ₂, h₂⟩ := h' (n + 1) e₂
    obtain ⟨rfl, hc⟩ := hK₂ n f₁ f₂ (σ₁.cornerImage c₁) (σ₂.cornerImage c₂)
      (by rw [← h'.image_endsAt h₁, ← h'.image_endsAt h₂, heq])
    let y : Cube (n + 1) := fun k =>
      turn (σ₁.cornerImage c₁ k) ⟨1 / 3, by norm_num, by norm_num⟩
    have hy : IsInterior y := fun k => turn_mem_Ioo _ (by constructor <;> norm_num)
    have hx : L.map e₁ (σ₁.symm.apply y) = L.map e₂ (σ₂.symm.apply y) :=
      (h₁ _).trans ((congrArg (K.map f₁) (σ₁.apply_symm y)).trans
        ((congrArg (K.map f₁) (σ₂.apply_symm y)).symm.trans (h₂ _).symm))
    have hp := L.eq_of_interior_eq (σ₁.symm.isInterior_apply hy) (σ₂.symm.isInterior_apply hy) hx
    simp only [Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq] at hp
    refine ⟨hp.1, ?_⟩
    have hsymm : ∀ (σ : CubeIsometry (n + 1)) (c : Fin (n + 1) → Bool) (t : unitInterval),
        σ.symm.apply (fun k => turn (σ.cornerImage c k) t) = fun k => turn (c k) t :=
      fun σ c t => (congrArg σ.symm.apply (funext fun k => turn_xor _ _ _)).trans
        (σ.symm_apply fun k => turn (c k) t)
    have hpt := hp.2
    simp only [y] at hpt
    rw [hsymm, hc, hsymm] at hpt
    funext k
    have hv := congrArg Subtype.val (congrFun hpt k)
    revert hv
    cases c₁ k <;> cases c₂ k <;> simp [coe_turn] <;> norm_num
  · obtain ⟨n, e, c, hc⟩ := hK₃ (s.image h'.mapEnd) (hs.image _) (by
      rw [Finset.coe_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact mapEnd_id_adjacent h' h (hpair ha hb fun he => hne (he ▸ rfl)))
    obtain ⟨e', σ, hσ⟩ := h n e
    refine ⟨n, e', σ.cornerImage c, ?_⟩
    rw [← h.image_endsAt hσ, hc, Finset.coe_image, ← Set.image_comp]
    simp [mapEnd_id_mapEnd_id h' h]

include h h' in
/-- Specialness passes to an equivalent structure. -/
theorem isSpecial_of_id (hK : K.IsSpecial) : L.IsSpecial := by
  obtain ⟨hnpc, htwo, hself, hosc, hinter⟩ := hK
  refine ⟨isNonpositivelyCurved_of_id h h' hnpc, fun a ha => ?_, ?_, ?_, ?_⟩
  · refine htwo (h'.mapEnd a) ?_
    rw [← h'.mapEnd_reverse]
    exact h'.mapEnd_parallel ha
  · rintro ⟨a, b, hab, hsh⟩
    exact hself ⟨_, _, mapEnd_id_adjacent h' h hab, h'.mapEnd_sameHyperplane hsh⟩
  · rintro ⟨a, b, hne, ho, hpar, hnadj⟩
    refine hosc ⟨h'.mapEnd a, h'.mapEnd b, fun he => hne (mapEnd_id_injective h' h he),
      by rw [h'.origin_mapEnd, h'.origin_mapEnd, ho], h'.mapEnd_parallel hpar, fun hadj => ?_⟩
    have := mapEnd_id_adjacent h h' hadj
    rw [mapEnd_id_mapEnd_id h' h, mapEnd_id_mapEnd_id h' h] at this
    exact hnadj this
  · rintro ⟨a, b, a', b', hns, ⟨hadj, ha, hb⟩, ho, hnadj⟩
    refine hinter ⟨h'.mapEnd a, h'.mapEnd b, h'.mapEnd a', h'.mapEnd b', fun hs => ?_,
      ⟨mapEnd_id_adjacent h' h hadj, h'.mapEnd_sameHyperplane ha, h'.mapEnd_sameHyperplane hb⟩,
      by rw [h'.origin_mapEnd, h'.origin_mapEnd, ho], fun hadj' => ?_⟩
    · have := h.mapEnd_sameHyperplane hs
      rw [mapEnd_id_mapEnd_id h' h, mapEnd_id_mapEnd_id h' h] at this
      exact hns this
    · have := mapEnd_id_adjacent h h' hadj'
      rw [mapEnd_id_mapEnd_id h' h, mapEnd_id_mapEnd_id h' h] at this
      exact hnadj this

end IsCombinatorialMap

/-- Whether a quotient complex is special does not depend on the choice of it. -/
theorem IsQuotientComplex.isSpecial_iff {Y : Type u} [TopologicalSpace Y] {M : CubeComplex Y}
    {G : Type*} [Group G] [MulAction G Y]
    {L L' : CubeComplex (MulAction.orbitRel.Quotient G Y)}
    (hL : M.IsQuotientComplex G L) (hL' : M.IsQuotientComplex G L') :
    L.IsSpecial ↔ L'.IsSpecial :=
  ⟨(hL.isCombinatorialMap_id hL').isSpecial_of_id (hL'.isCombinatorialMap_id hL),
    (hL'.isCombinatorialMap_id hL).isSpecial_of_id (hL.isCombinatorialMap_id hL')⟩

end CubeComplex
