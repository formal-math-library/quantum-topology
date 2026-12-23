import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Equivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Renamed
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Rotation

/-!
# Equivalences move along renamings of marks

Composed with the renamings of the two sides, an equivalence of a replacement is an equivalence of
the renamed replacement that induces the same map. Renamings can be undone, so equivalences move
back as well.

## Main definitions

* `DiagramMatching.Renamed.inverse`: a renaming undone.

## Main results

* `DiagramMatching.Renamed.exists_push_equivalence_apply`,
  `DiagramMatching.Renamed.exists_push_equivalence`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Renamed

variable {D D' : LinkDiagram} {L L' : DiagramMatching D D'} (R : L.Renamed L') {n : ℕ}
  {p : ZMod 2} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

include R in
/-- `exists_push_equivalence`, for any isomorphisms with the properties of the renamings. -/
private lemma exists_push_equivalence_aux {a : L'.marking.Chain →ₗ[ℚ] L.marking.Chain}
    {b : L.marking'.Chain →ₗ[ℚ] L'.marking'.Chain}
    (ha : R.leftReplacement.symm.IsHomotopyEquivalence n 0 a)
    (hb : R.rightReplacement.IsHomotopyEquivalence n 0 b)
    (hi : R.leftReplacement.symm.Induces n 0 a (GradedMap.id n D))
    (hi' : R.rightReplacement.Induces n 0 b (GradedMap.id n D'))
    (hf : L.IsHomotopyEquivalence n p f) (hp : resolutionParity D + p = resolutionParity D') :
    ∃ g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain, L'.IsHomotopyEquivalence n p g ∧
      (∀ v, g v = b (f (a v))) ∧ ∀ φ, L.Induces n 0 f φ → L'.Induces n 0 g φ := by
  have h₁ := hf.comp (L := R.leftReplacement.symm) rfl ha
  have h₂ := hb.comp (L := R.leftReplacement.symm.trans L rfl) rfl h₁
  rw [zero_add, add_zero] at h₂
  have hg : L'.IsHomotopyEquivalence n p (b ∘ₗ f ∘ₗ a) :=
    IsHomotopyEquivalence.restrict
      (L := (R.leftReplacement.symm.trans L rfl).trans R.rightReplacement rfl)
      h₂ (σ := L'.crossings) (hσ := R.crossings_le) (hslot := L'.slot_eq)
      (harc := L'.arc_eq) R.marks_le R.arcs_le
  refine ⟨_, hg, fun _ => rfl, fun φ hφ => ?_⟩
  have h₁' := hf.1.comp (L := R.leftReplacement.symm) rfl ha.1
  have i₁ := hφ.comp (L := R.leftReplacement.symm) rfl hi hf.1 ha.1 (add_zero _) hp
  rw [zero_add, zero_add] at h₁'
  rw [zero_add] at i₁
  have i₂ := hi'.comp (L := R.leftReplacement.symm.trans L rfl) rfl i₁ hb.1 h₁' hp (add_zero _)
  rw [GradedMap.id_comp, GradedMap.comp_id, zero_add] at i₂
  exact i₂

include R in
/-- An equivalence gives one of the renamed replacement that is the same up to the renamings and
induces the same map. -/
theorem exists_push_equivalence_apply (hf : L.IsHomotopyEquivalence n p f)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain, L'.IsHomotopyEquivalence n p g ∧
      (∀ v, g (LinkMarking.renameChains R.left v) = LinkMarking.renameChains R.right (f v)) ∧
      ∀ φ, L.Induces n 0 f φ → L'.Induces n 0 g φ := by
  have hl₁ := (LinkMarking.isHomotopyEquivalence_renameChains L.circleMarks_pos L'.circleMarks_pos
    R.left n).1
  have hsymm : R.leftReplacement.symm.IsHomotopyEquivalence n 0
      (LinkMarking.renameChains R.left).symm.toLinearMap := by
    refine ⟨(LinkMarking.isChainMap_renameChains R.left L.circleMarks_pos L'.circleMarks_pos n).2,
      (LinkMarking.renameChains R.left).toLinearMap, hl₁, ?_, ?_⟩
    · convert R.leftReplacement.symm.source.isNullHomotopic_zero (n := n) 0 0
      exact LinearMap.ext fun v => sub_eq_zero.2
        ((LinkMarking.renameChains R.left).apply_symm_apply v)
    · convert R.leftReplacement.symm.symm.source.isNullHomotopic_zero (n := n) 0 0
      exact LinearMap.ext fun v => sub_eq_zero.2
        ((LinkMarking.renameChains R.left).symm_apply_apply v)
  obtain ⟨g, hg, happly, hind⟩ := R.exists_push_equivalence_aux hsymm
    (LinkMarking.isHomotopyEquivalence_renameChains L.circleMarks_pos' L'.circleMarks_pos'
      R.right n)
    (R.left_follows.induces_id_symm L.circleMarks_pos L'.circleMarks_pos)
    (R.right_follows.induces_id L.circleMarks_pos' L'.circleMarks_pos') hf hp
  exact ⟨g, hg, fun v => (happly _).trans (by simp), hind⟩

include R in
/-- An equivalence gives one of the renamed replacement that induces the same map. -/
theorem exists_push_equivalence (hf : L.IsHomotopyEquivalence n p f)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain, L'.IsHomotopyEquivalence n p g ∧
      ∀ φ, L.Induces n 0 f φ → L'.Induces n 0 g φ :=
  have ⟨g, hg, _, hind⟩ := R.exists_push_equivalence_apply hf hp
  ⟨g, hg, hind⟩

/-- The inverse of a renaming of marks. -/
def inverseLeft : Marking.Relabelling L'.marking L.marking :=
  LinkMarking.relabellingOfMarks L'.circleMarks_pos L.circleMarks_pos R.left.mark.symm
    (fun y => by
      rw [R.slotVariable_left y, rename_rename]
      simp)
    fun a => by
      constructor
      · intro ha
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
        obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hq
        obtain ⟨i, rfl⟩ := R.left.arc.surjective k
        refine List.mem_iff_get.2 ⟨i, ?_⟩
        rw [R.left.get_arc]
        simp [Prod.map, rename_rename]
      · intro ha
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ha
        refine List.mem_map.2 ⟨_, List.get_mem _ (R.left.arc i), ?_⟩
        rw [R.left.get_arc]
        simp [Prod.map, rename_rename]

lemma inverseLeft_arc (i : Fin L.marking.arcs.length) :
    R.inverseLeft.arc (R.left.arc i) = i := by
  refine L.marking.nodup_arcs.injective_get ((R.inverseLeft.get_arc _).trans ?_)
  rw [R.left.get_arc]
  simp [inverseLeft, LinkMarking.relabellingOfMarks, Prod.map, rename_rename]

lemma follows_inverseLeft : LinkMarking.Follows R.inverseLeft D.identityRelabelling :=
  LinkMarking.follows_relabellingOfMarks fun m => by
    obtain ⟨m, rfl⟩ := R.left.mark.surjective m
    rw [Equiv.symm_apply_apply]
    exact ((R.left_follows.toMark m).trans
      (by rcases L.marking.toMark m with ⟨y, hy⟩ | f <;> rfl)).symm

/-- Renamings of marks can be undone. -/
def inverse : L'.Renamed L where
  left := R.inverseLeft
  right := R.symm.inverseLeft
  left_follows := R.follows_inverseLeft
  right_follows := R.symm.follows_inverseLeft
  crossings_eq := R.crossings_eq.symm
  mark_mem m m' := by
    obtain ⟨m, rfl⟩ := R.left.mark.surjective m
    obtain ⟨m', rfl⟩ := R.right.mark.surjective m'
    show R.right.mark.symm _ ∈ L.marks (R.left.mark.symm _) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, R.mark_mem]
  arc_mem j j' := by
    obtain ⟨j, rfl⟩ := R.left.arc.surjective j
    obtain ⟨j', rfl⟩ := R.right.arc.surjective j'
    show R.symm.inverseLeft.arc (R.symm.left.arc j') ∈ L.arcs _ ↔ _
    rw [R.inverseLeft_arc]
    erw [R.symm.inverseLeft_arc]
    exact (R.arc_mem j j').symm

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Renamed

end
