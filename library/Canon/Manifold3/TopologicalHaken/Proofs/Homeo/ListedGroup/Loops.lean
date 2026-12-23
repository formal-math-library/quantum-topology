/-
The fundamental group of a listed complex in the group of its face words.
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Paths

/-!
# Loops of a listed complex as closed walks

The fundamental group at a label embeds in the group of the face words with the values of the
closed walks as image, and is a retract of it.  Inclusions of listed complexes keep walks.

## Main definitions and results

* `LowDimensionalTopology.ListedGroup.loopValue`, `loopValue_injective`, `mem_range_loopValue`.
* `LowDimensionalTopology.ListedGroup.exists_loopValue_retraction`: homomorphisms of the fundamental group
  extend to the group of the face words.
* `LowDimensionalTopology.ListedGroup.joined_iff_exists_walk`.
* `LowDimensionalTopology.ListedGroup.labelTransport_inclusion`: inclusions keep the values.
-/

open Set Topology MulOpposite
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (wordGroup wordVal walkVal showsTrivial exists_showsTrivial
  eq_one_of_showsTrivial mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.ListedGroup

variable {c : ℕ × List (List ℕ)} {a b : ℕ} {l : List ℕ}

/-- The value of the inverse loop, a homomorphism on the fundamental group. -/
def loopValue (ha : SameMember c a a) :
    FundamentalGroup (tetrahedraSpace c) (labelVertex ha) →* wordGroup (faceWords c) :=
  ((labelTransport c).loopHom (labelVertex ha)).comp (MulEquiv.inv' _).toMonoidHom

theorem loopValue_mk {ha : SameMember c a a} (γ : Path (labelVertex ha) (labelVertex ha)) :
    loopValue ha (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      ((labelTransport c).toFun γ)⁻¹ := by
  rw [← (labelTransport c).loopHom_apply γ, ← map_inv]
  rfl

/-- **A loop is known by its value.** -/
theorem loopValue_injective (ha : SameMember c a a) : Function.Injective (loopValue ha) := by
  intro p q h
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  exact Path.Homotopic.Quotient.eq.2 (homotopic_iff_labelTransport.2
    (inv_inj.1 ((loopValue_mk γ).symm.trans (h.trans (loopValue_mk δ)))))

/-- **The values of loops are those of the closed walks.** -/
theorem mem_range_loopValue {ha : SameMember c a a} {g : wordGroup (faceWords c)} :
    g ∈ (loopValue ha).range ↔ ∃ l, isWalk c a a l ∧ walkVal (stepVal c) l = g := by
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨l, hl, hv⟩ := exists_walk_of_path γ
    exact ⟨_, (isWalk_reverse hl).1, by
      rw [(isWalk_reverse hl).2, ← hv]; exact (loopValue_mk γ).symm⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨γ, hγ⟩ := exists_path_of_walk hl ha ha
    refine inv_inv (walkVal (stepVal c) l) ▸ inv_mem ⟨_, (loopValue_mk γ).trans ?_⟩
    rw [hγ]

/-- Two labels are joined exactly by a walk. -/
theorem joined_iff_exists_walk (ha : SameMember c a a) (hb : SameMember c b b) :
    Joined (labelVertex ha) (labelVertex hb) ↔ ∃ l, isWalk c a b l := by
  refine ⟨fun ⟨γ⟩ => ?_, fun ⟨l, hl⟩ => ?_⟩
  · obtain ⟨l, hl, -⟩ := exists_walk_of_path γ
    exact ⟨l, hl⟩
  · obtain ⟨γ, -⟩ := exists_path_of_walk hl ha hb
    exact ⟨γ⟩

/-- The labels reached from `a` are closed under common members. -/
theorem exists_walk_of_sameMember {x y : ℕ} (hxy : SameMember c x y)
    (h : ∃ l, isWalk c a x l) : ∃ l, isWalk c a y l :=
  h.elim fun l hl => ⟨l ++ [y], (isWalk_concat hl hxy).1⟩

/-- **The fundamental group is a retract**: every homomorphism on it extends to the group of the
face words. -/
theorem exists_loopValue_retraction (ha : SameMember c a a) :
    ∃ r : wordGroup (faceWords c) →* FundamentalGroup (tetrahedraSpace c) (labelVertex ha),
      ∀ p, r (loopValue ha p) = p := by
  classical
  let π : ℕ → wordGroup (faceWords c) := fun v =>
    if v = a then 1 else if h : ∃ l, isWalk c a v l then walkVal (stepVal c) h.choose else 1
  have hwalk : ∀ v, (∃ l, isWalk c a v l) → ∃ l, isWalk c a v l ∧
      walkVal (stepVal c) l = π v := fun v hv => by
    by_cases hva : v = a
    · subst hva
      exact ⟨[v], isWalk_singleton.2 ⟨rfl, rfl, ha⟩, (if_pos rfl).symm⟩
    · exact ⟨_, hv.choose_spec, by simp only [π, if_neg hva, dif_pos hv]⟩
  let E := treeHom π (S := {x | ∃ l, isWalk c a x l}) fun x y h hx =>
    exists_walk_of_sameMember h hx
  have hrange : ∀ g, E g ∈ (loopValue ha).range := by
    suffices h : (⊤ : Subgroup _) ≤ (loopValue ha).range.comap E from fun g => h trivial
    rw [← PresentedGroup.closure_range_of
        (rels := NormalSurfaces.Conjugacy.relatorSet (faceWords c)),
      Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    show E (PresentedGroup.of k) ∈ (loopValue ha).range
    simp only [E, treeHom, PresentedGroup.toGroup.of, treeVal]
    split_ifs with hk
    · obtain ⟨hxy, hx⟩ := hk
      obtain ⟨l, hl, hlv⟩ := hwalk _ hx
      obtain ⟨l', hl', hlv'⟩ := hwalk _ (exists_walk_of_sameMember hxy hx)
      obtain ⟨h1, v1⟩ := isWalk_concat hl hxy
      obtain ⟨h2, v2⟩ := isWalk_append h1 (isWalk_reverse hl').1
      refine mem_range_loopValue.2 ⟨_, h2, ?_⟩
      rw [v2, v1, (isWalk_reverse hl').2, hlv, hlv', stepVal, Nat.pair_unpair]
    · exact one_mem _
  let e := MonoidHom.ofInjective (loopValue_injective ha)
  refine ⟨e.symm.toMonoidHom.comp (E.codRestrict _ hrange), fun p => ?_⟩
  obtain ⟨l, hl, hlv⟩ := mem_range_loopValue.1 ⟨p, rfl⟩
  have hπ : π a = 1 := if_pos rfl
  have hE : E (loopValue ha p) = loopValue ha p := by
    rw [← hlv, show E (walkVal (stepVal c) l) = π a * walkVal (stepVal c) l * (π a)⁻¹ from
      treeHom_walkVal π _ hl ⟨[a], isWalk_singleton.2 ⟨rfl, rfl, ha⟩⟩, hπ, inv_one, one_mul,
      mul_one]
  apply e.injective
  rw [MonoidHom.comp_apply]
  exact (e.apply_symm_apply _).trans (Subtype.ext hE)

/-- The space of some members lies in that of members containing them. -/
theorem tetrahedraSpace_subset {L : List (List ℕ)} (h : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M) :
    tetrahedraSpace (c.1, L) ⊆ tetrahedraSpace c := fun x hx => by
  obtain ⟨m, hm, hs, hz⟩ := mem_tetrahedraSpace.1 hx
  obtain ⟨M, hM, hsub⟩ := h m hm
  exact mem_tetrahedraSpace.2 ⟨M, hM, hs, fun i hi => hz i fun hin => hi (hsub hin)⟩

/-- **Inclusions keep the values.** -/
theorem labelTransport_inclusion {L : List (List ℕ)} (h : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M)
    {ha : SameMember (c.1, L) a a} {hb : SameMember (c.1, L) b b}
    (γ : Path (labelVertex ha) (labelVertex hb)) :
    (labelTransport c).toFun (γ.map (continuous_inclusion (tetrahedraSpace_subset h))) =
      subHom (faceWords_subset (c := c) (c' := (c.1, L)) le_rfl h)
        ((labelTransport (c.1, L)).toFun γ) := by
  obtain ⟨l, hl, hlv⟩ := exists_walk_of_path γ
  obtain ⟨δ, hδ⟩ := exists_walkPath hl
  let i : C(tetrahedraSpace (c.1, L), tetrahedraSpace c) :=
    ⟨inclusion (tetrahedraSpace_subset h), continuous_inclusion _⟩
  have h1 : (labelTransport (c.1, L)).toFun δ = walkVal (stepVal (c.1, L)) l :=
    hδ _ _ fun _ _ h => labelTransport_stepPath h
  have h2 : ((labelTransport c).comap i).toFun δ = walkVal (stepVal c) l :=
    hδ _ _ fun x y hxy => by
      have hxy' : SameMember c x y := by
        obtain ⟨hx, hy, m, hm, hxm, hym⟩ := hxy
        obtain ⟨M, hM, hsub⟩ := h m hm
        exact ⟨hx, hy, M, hM, hsub hxm, hsub hym⟩
      exact (labelTransport_stepPath hxy')
  have hγδ : γ.Homotopic δ := homotopic_iff_labelTransport.2 (hlv.trans h1.symm)
  rw [(labelTransport c).map_homotopic (hγδ.map i), hlv, subHom_walkVal]
  exact h2

end LowDimensionalTopology.ListedGroup
