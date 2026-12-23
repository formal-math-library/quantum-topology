import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Equivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.NonNull
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferLift
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferMaps

/-!
# Equivalences transfer along marks added outside

Where marks are added outside the disc, the map on the coarser markings that belongs to an
equivalence is an equivalence, and so is an extension of an equivalence to the finer markings.

## Main definitions

* `DiagramMatching.Refinement.source`: the refinement of the first diagrams alone.

## Main results

* `DiagramMatching.Refinement.isHomotopyEquivalence_down`;
* `DiagramMatching.Refinement.Extends.isHomotopyEquivalence`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Refinement

variable {D D' : LinkDiagram} {L M : DiagramMatching D D'} (R : L.Refinement M)

private lemma mem_trans_symm {α β : Type} {f : α ≃. β} {a a' : α} :
    a' ∈ f.trans f.symm a ↔ a = a' ∧ f a ≠ none := by
  constructor
  · intro h
    obtain ⟨b, hb, hb'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    exact ⟨PEquiv.inj f hb ((PEquiv.mem_iff_mem _).1 hb'), fun he => Option.some_ne_none b
      (hb.symm.trans he)⟩
  · rintro ⟨rfl, h⟩
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
    exact (PEquiv.mem_trans _ _ _ _).2 ⟨b, hb, (PEquiv.mem_iff_mem _).2 hb⟩

private lemma trans_symm_eq_none {α β : Type} {f : α ≃. β} {a : α} :
    f.trans f.symm a = none ↔ f a = none := by
  rw [Option.eq_none_iff_forall_not_mem]
  simp only [mem_trans_symm, not_and, not_not]
  exact ⟨fun h => h a rfl, fun h _ _ => h⟩

private lemma trans_symm_symm {α β : Type} (f : α ≃. β) :
    (f.trans f.symm).symm = f.trans f.symm := by
  rw [PEquiv.symm_trans_rev, PEquiv.symm_symm]

/-- The refinement of the first diagrams, as replacements of the first diagram by itself. -/
def source : L.source.Refinement M.source where
  left := R.left
  right := R.left
  crossings_eq := congrArg (fun f => f.trans f.symm) R.crossings_eq
  mark_mem m m' h := by
    obtain ⟨rfl, hm⟩ := mem_trans_symm.1 h
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hm
    exact mem_trans_symm.2 ⟨rfl,
      fun he => Option.some_ne_none _ ((R.mark_mem m l hl).symm.trans he)⟩
  retract_mem x x' h := by
    obtain ⟨rfl, hx⟩ := mem_trans_symm.1 h
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hx
    exact mem_trans_symm.2 ⟨rfl, fun he =>
      Option.some_ne_none _ ((R.retract_mem x l hl).symm.trans he)⟩
  mem_range_mark x h := R.mem_range_mark x (trans_symm_eq_none.1 h)
  mem_range_mark' x h :=
    R.mem_range_mark x (trans_symm_eq_none.1 (trans_symm_symm M.marks ▸ h))
  arc_mem j j' h := by
    obtain ⟨rfl, hj⟩ := mem_trans_symm.1 h
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hj
    exact mem_trans_symm.2 ⟨rfl, fun he => Option.some_ne_none _ ((R.arc_mem j l hl).symm.trans he)⟩
  arc_eq_none j h := trans_symm_eq_none.2 (R.arc_eq_none j (trans_symm_eq_none.1 h))
  arc_eq_none' j h := by
    show (M.arcs.trans M.arcs.symm).symm _ = none
    rw [trans_symm_symm]
    exact trans_symm_eq_none.2 (R.arc_eq_none j (trans_symm_eq_none.1 (trans_symm_symm L.arcs ▸ h)))
  exists_arc_mem j hj :=
    have ⟨i, _, hi⟩ := R.exists_arc_mem j hj
    ⟨j, hj, mem_trans_symm.2 ⟨rfl, fun he => Option.some_ne_none i (hi.symm.trans he)⟩⟩
  exists_arc_mem' j hj :=
    have ⟨i, _, hi⟩ := R.exists_arc_mem j hj
    ⟨j, hj, mem_trans_symm.2 ⟨rfl, fun he => Option.some_ne_none i (hi.symm.trans he)⟩⟩
  slotVariable_mark c k h := R.slotVariable_mark c k (trans_symm_eq_none.1 h)
  slotVariable_mark' c k h :=
    R.slotVariable_mark c k (trans_symm_eq_none.1 (trans_symm_symm L.crossings ▸ h))
  arcs_get_mark j h := R.arcs_get_mark j (trans_symm_eq_none.1 h)
  arcs_get_mark' j h := R.arcs_get_mark j (trans_symm_eq_none.1 (trans_symm_symm L.arcs ▸ h))

variable {n : ℕ} {p : ZMod 2} {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}

/-- The map of the coarser replacement that belongs to an equivalence is one. -/
theorem isHomotopyEquivalence_down (hg : M.IsHomotopyEquivalence n p g) :
    L.IsHomotopyEquivalence n p (R.down g) := by
  obtain ⟨hg, g', hg', h₁, h₂⟩ := hg
  have key : ∀ {E E' : LinkDiagram} {L M : DiagramMatching E E'} (R : L.Refinement M)
      {f : M.marking.Chain →ₗ[ℚ] M.marking'.Chain} {f' : M.marking'.Chain →ₗ[ℚ] M.marking.Chain},
      M.IsOutsideLinear p 0 f → M.symm.IsOutsideLinear p 0 f' →
        M.source.IsNullHomotopic n 0 0 (f' ∘ₗ f - LinearMap.id) →
        L.source.IsNullHomotopic n 0 0 (R.symm.down f' ∘ₗ R.down f - LinearMap.id) := by
    intro E E' L M R f f' hf hf' h
    have he : R.source.down (f' ∘ₗ f - LinearMap.id) =
        (R.symm.down f' ∘ₗ R.down f - LinearMap.id : L.marking.Chain →ₗ[ℚ] L.marking.Chain) := by
      refine LinearMap.ext fun (u : L.marking.Chain) => ?_
      let k : L.marking'.Chain →ₗ[ℚ] L.marking.Chain := R.symm.down f'
      show R.left.project (f' (f (R.left.lift u)) - R.left.lift u) =
        k (R.right.project (f (R.left.lift u))) - u
      rw [map_sub, R.left.project_lift]
      exact congrArg (· - u) (R.symm.down_project hf' _).symm
    exact he ▸ R.source.isNullHomotopic_down h
  exact ⟨R.isChainMap_down hg, R.symm.down g', R.symm.isChainMap_down hg',
    key R hg.1 hg'.1 h₁, key R.symm hg'.1 hg.1 h₂⟩

/-- If extensions of a map and of one back undo each other up to homotopy below, they do above. -/
private lemma isNullHomotopic_comp_sub_id_up {E E' : LinkDiagram} {L M : DiagramMatching E E'}
    (R : L.Refinement M) {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    {f' : L.marking'.Chain →ₗ[ℚ] L.marking.Chain} {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}
    {g' : M.marking'.Chain →ₗ[ℚ] M.marking.Chain} (hf : L.IsOutsideLinear p 0 f)
    (hf' : L.symm.IsOutsideLinear p 0 f') (hg : M.IsOutsideLinear p 0 g)
    (hg' : M.symm.IsOutsideLinear p 0 g') (he : R.Extends g f) (he' : R.symm.Extends g' f')
    (h : L.source.IsNullHomotopic n 0 0 (f' ∘ₗ f - LinearMap.id)) :
    M.source.IsNullHomotopic n 0 0 (g' ∘ₗ g - LinearMap.id) := by
  have hpp : p + p = 0 := (by decide : ∀ x : ZMod 2, x + x = 0) p
  have key : ∀ {N : DiagramMatching E E'} {u : N.marking.Chain →ₗ[ℚ] N.marking'.Chain}
      {v : N.marking'.Chain →ₗ[ℚ] N.marking.Chain}, N.IsOutsideLinear p 0 u →
        N.symm.IsOutsideLinear p 0 v → N.source.IsOutsideLinear 0 0 (v ∘ₗ u - LinearMap.id) := by
    intro N u v hu hv
    have t := hv.comp (L := N) (L' := N.symm) rfl hu
    rw [hpp, add_zero] at t
    have t' : N.source.IsOutsideLinear 0 0 (v ∘ₗ u) := t
    have e : v ∘ₗ u - LinearMap.id =
        v ∘ₗ u + (-1 : ℚ) • (LinearMap.id : N.marking.Chain →ₗ[ℚ] N.marking.Chain) :=
      LinearMap.ext fun x : N.marking.Chain => by
        show v (u x) - x = v (u x) + (-1 : ℚ) • x
        rw [neg_one_smul ℚ x, sub_eq_add_neg]
    exact e ▸ t'.add (DiagramMatching.isOutsideLinear_source_id.smul (-1))
  have hl : ∀ u : L.marking.Chain, g (R.left.lift u) = R.right.lift (f u) :=
    fun u => LinearMap.congr_fun (he.comp_lift hg hf) u
  have hl' : ∀ u : L.marking'.Chain, g' (R.right.lift u) = R.left.lift (f' u) :=
    fun u => LinearMap.congr_fun (he'.comp_lift hg' hf') u
  refine (Extends.isNullHomotopic_iff (R := R.source) (key hg hg') (key hf hf') ?_).2 h
  intro (u : L.marking.Chain) _
  show g' (g (R.left.lift u)) - R.left.lift u = R.left.lift (f' (f u) - u)
  rw [map_sub, hl, hl']

variable {R} in
/-- The extension of an equivalence is an equivalence. -/
theorem Extends.isHomotopyEquivalence {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hg : M.IsOutsideLinear p 0 g) (hf : L.IsHomotopyEquivalence n p f) (he : R.Extends g f) :
    M.IsHomotopyEquivalence n p g := by
  obtain ⟨hf, f', hf', h₁, h₂⟩ := hf
  obtain ⟨g', hg', he'⟩ := R.symm.exists_isChainMap_extends hf'
  exact ⟨he.isChainMap hg hf, g', hg',
    isNullHomotopic_comp_sub_id_up R hf.1 hf'.1 hg hg'.1 he he' h₁,
    isNullHomotopic_comp_sub_id_up R.symm hf'.1 hf.1 hg'.1 hg he' he h₂⟩

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Refinement

end
