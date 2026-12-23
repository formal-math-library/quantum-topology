import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Collapse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.EmbeddingTransfer
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.NonNull
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Coarsen

/-!
# Markings that collapse outside only

Two replacements may differ by marks and arcs outside that collapse in the same way on both
diagrams, in whatever order these are numbered. Then they differ by steps that add one mark outside
and by renamings, so chain maps and equivalences of each give those of the other, with the same
maps in homology.

## Main definitions

* `DiagramMatching.OutsideCollapse`.

## Main results

* `DiagramMatching.OutsideCollapse.exists_up`, `DiagramMatching.OutsideCollapse.exists_down`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching

variable {D D' : LinkDiagram}

/-- The markings of `L` collapse onto those of `L₀` outside only: what is added is matched, and
matched marks are set equal to matched marks. -/
structure OutsideCollapse (L₀ L : DiagramMatching D D') where
  /-- The collapse of the marking of the first diagram. -/
  left : LinkMarking.Collapse L₀.marking L.marking
  /-- The collapse of the marking of the second diagram. -/
  right : LinkMarking.Collapse L₀.marking' L.marking'
  crossings_eq : L₀.crossings = L.crossings
  marks_iff : ∀ m m', right.mark m' ∈ L.marks (left.mark m) ↔ m' ∈ L₀.marks m
  retract_mem : ∀ x x', x' ∈ L.marks x → right.retract x' ∈ L₀.marks (left.retract x)
  isBoundary_mem : ∀ x, L.IsBoundary x → x ∈ Set.range left.mark
  arcs_iff : ∀ j j', right.arc j' ∈ L.arcs (left.arc j) ↔ j' ∈ L₀.arcs j
  mem_range_arc : ∀ j j', j' ∈ L.arcs j → (j ∈ Set.range left.arc ↔ j' ∈ Set.range right.arc)
  arcs_ne_none : ∀ j, j ∉ Set.range left.arc → L.arcs j ≠ none
  arcs_symm_ne_none : ∀ j', j' ∉ Set.range right.arc → L.arcs.symm j' ≠ none

namespace OutsideCollapse

variable {L₀ L : DiagramMatching D D'}

/-- An outside collapse onto a replacement of one that is renamed. -/
def renamed (C : OutsideCollapse L₀ L) {L' : DiagramMatching D D'} (Q : L.Renamed L') :
    OutsideCollapse L₀ L' where
  left := C.left.renamed Q.left Q.left_follows Q.slotVariable_left
  right := C.right.renamed Q.right Q.right_follows Q.slotVariable_right
  crossings_eq := C.crossings_eq.trans Q.crossings_eq.symm
  marks_iff m m' := (Q.mark_mem _ _).trans (C.marks_iff m m')
  retract_mem x x' h := by
    obtain ⟨x, rfl⟩ := Q.left.mark.surjective x
    obtain ⟨x', rfl⟩ := Q.right.mark.surjective x'
    show C.right.retract (Q.right.mark.symm _) ∈ L₀.marks (C.left.retract (Q.left.mark.symm _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact C.retract_mem _ _ ((Q.mark_mem x x').1 h)
  isBoundary_mem x h := by
    obtain ⟨x, rfl⟩ := Q.left.mark.surjective x
    obtain ⟨m, rfl⟩ := C.isBoundary_mem x (Q.isBoundary_of_left h)
    exact ⟨m, rfl⟩
  arcs_iff j j' := (Q.arc_mem _ _).trans (C.arcs_iff j j')
  mem_range_arc x x' h := by
    obtain ⟨x, rfl⟩ := Q.left.arc.surjective x
    obtain ⟨x', rfl⟩ := Q.right.arc.surjective x'
    show Q.left.arc x ∈ Set.range (Q.left.arc ∘ C.left.arc) ↔
      Q.right.arc x' ∈ Set.range (Q.right.arc ∘ C.right.arc)
    simp only [Set.range_comp, Function.Injective.mem_set_image (Equiv.injective _)]
    exact C.mem_range_arc x x' ((Q.arc_mem x x').1 h)
  arcs_ne_none j hj := by
    obtain ⟨j, rfl⟩ := Q.left.arc.surjective j
    rw [Ne, Q.arcs_eq_none_iff]
    exact C.arcs_ne_none j fun ⟨i, hi⟩ => hj ⟨i, congrArg Q.left.arc hi⟩
  arcs_symm_ne_none j hj := by
    obtain ⟨j, rfl⟩ := Q.right.arc.surjective j
    rw [Ne, Q.arcs_symm_eq_none_iff]
    exact C.arcs_symm_ne_none j fun ⟨i, hi⟩ => hj ⟨i, congrArg Q.right.arc hi⟩

/-- The collapse onto itself. -/
def refl (L₀ : DiagramMatching D D') : OutsideCollapse L₀ L₀ where
  left :=
    { mark := id
      retract := id
      retract_mark := fun _ => rfl
      toMark_retract := fun _ => rfl
      slotVariable_retract := fun _ => rename_id_apply _
      arc := id
      injective_arc := Function.injective_id
      arc_retract := fun _ => by simp
      arc_retract_of_notMem := fun j h => absurd ⟨j, rfl⟩ h }
  right :=
    { mark := id
      retract := id
      retract_mark := fun _ => rfl
      toMark_retract := fun _ => rfl
      slotVariable_retract := fun _ => rename_id_apply _
      arc := id
      injective_arc := Function.injective_id
      arc_retract := fun _ => by simp
      arc_retract_of_notMem := fun j h => absurd ⟨j, rfl⟩ h }
  crossings_eq := rfl
  marks_iff _ _ := Iff.rfl
  retract_mem _ _ h := h
  isBoundary_mem x _ := ⟨x, rfl⟩
  arcs_iff _ _ := Iff.rfl
  mem_range_arc j j' _ := iff_of_true ⟨j, rfl⟩ ⟨j', rfl⟩
  arcs_ne_none j h := absurd ⟨j, rfl⟩ h
  arcs_symm_ne_none j h := absurd ⟨j, rfl⟩ h

/-- The marks and arcs that `C₂` keeps are those that `C₁` keeps, mapped on. -/
structure IsMappedTo {L₁ L₂ : DiagramMatching D D'} (C₁ : OutsideCollapse L₀ L₁)
    (C₂ : OutsideCollapse L₀ L₂) (m : L₁.marking.InternalMark → L₂.marking.InternalMark)
    (a : Fin L₁.marking.arcs.length → Fin L₂.marking.arcs.length)
    (m' : L₁.marking'.InternalMark → L₂.marking'.InternalMark)
    (a' : Fin L₁.marking'.arcs.length → Fin L₂.marking'.arcs.length) : Prop where
  mark_left : ∀ x, C₂.left.mark x = m (C₁.left.mark x)
  arc_left : ∀ j, C₂.left.arc j = a (C₁.left.arc j)
  mark_right : ∀ x, C₂.right.mark x = m' (C₁.right.mark x)
  arc_right : ∀ j, C₂.right.arc j = a' (C₁.right.arc j)

/-- Where `f` sends a chain of a tangle in the coarser markings to one of another, `g` sends that
of the tangle in the finer to the same. -/
def Carries (C : OutsideCollapse L₀ L) (f : L₀.marking.Chain →ₗ[ℚ] L₀.marking'.Chain)
    (g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) : Prop :=
  ∀ {b b' : ℕ} {T : VirtualTangleDiagram b} {T' : VirtualTangleDiagram b'} {τ : Marking T}
    {τ' : Marking T'} (ι₀ : TangleEmbedding L₀.marking τ) (ι₀' : TangleEmbedding L₀.marking' τ')
    (ι : TangleEmbedding L.marking τ) (ι' : TangleEmbedding L.marking' τ'),
    ι.LiesOver C.left.mark C.left.arc ι₀ → ι'.LiesOver C.right.mark C.right.arc ι₀' →
      ∀ w w', f (ι₀.extend w) = ι₀'.extend w' → g (ι.extend w) = ι'.extend w'

/-- Where `g` sends a chain of a tangle in the finer markings to one of another, `f` sends that of
the tangle in the coarser to the same. -/
def CarriesBack (C : OutsideCollapse L₀ L) (f : L₀.marking.Chain →ₗ[ℚ] L₀.marking'.Chain)
    (g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) : Prop :=
  ∀ {b b' : ℕ} {T : VirtualTangleDiagram b} {T' : VirtualTangleDiagram b'} {τ : Marking T}
    {τ' : Marking T'} (ι₀ : TangleEmbedding L₀.marking τ) (ι₀' : TangleEmbedding L₀.marking' τ')
    (ι : TangleEmbedding L.marking τ) (ι' : TangleEmbedding L.marking' τ'),
    ι.LiesOver C.left.mark C.left.arc ι₀ → ι'.LiesOver C.right.mark C.right.arc ι₀' →
      ∀ w w', g (ι.extend w) = ι'.extend w' → f (ι₀.extend w) = ι₀'.extend w'

/-- Turning circles and merging one arc outside on both diagrams brings the marking closer to the
coarser. -/
lemma exists_step (C : OutsideCollapse L₀ L) (h : ¬ Function.Surjective C.left.arc) :
    ∃ (L₁ L₂ : DiagramMatching D D') (Q : L.Renamed L₁) (R : L₂.Refinement L₁)
      (C₂ : OutsideCollapse L₀ L₂),
      C₂.IsMappedTo (C.renamed Q) R.left.mark R.left.arc R.right.mark R.right.arc ∧
      Nat.card L₂.marking.InternalMark < Nat.card L.marking.InternalMark := by
  obtain ⟨j, hj⟩ := not_forall.1 h
  obtain ⟨j', hjj⟩ := Option.ne_none_iff_exists'.1 (C.arcs_ne_none j hj)
  have hj' : j' ∉ Set.range C.right.arc := fun h => hj ((C.mem_range_arc j j' hjj).2 h)
  obtain ⟨a, b, d, e, hne, hd, hab, hdr⟩ := C.left.exists_ends L₀.circleMarks_pos hj
  obtain ⟨b₁, b', a₁, a', hb, ha, e₁, e'⟩ := L.arc_eq j j' hjj
  obtain rfl : b₁ = b := X_injective (congrArg Prod.fst (e₁.symm.trans e))
  obtain rfl : a₁ = a := X_injective (congrArg Prod.snd (e₁.symm.trans e))
  have hne' : a' ≠ b' := fun h => hne (PEquiv.inj L.marks ha (h ▸ hb))
  obtain ⟨ρ, hρ, hrow⟩ := L.marking.exists_arc_ne_circleRow L.circleMarks_pos e hne
  obtain ⟨ρ', hρ', hrow'⟩ := L.marking'.exists_arc_ne_circleRow L.circleMarks_pos' e' hne'
  let L₁ := L.renamedTo L.circleMarks_pos L.circleMarks_pos' ρ ρ'
  let Q : L.Renamed L₁ := L.renamedToRenamed L.circleMarks_pos L.circleMarks_pos' ρ ρ' hρ hρ'
  let C' := C.renamed Q
  have hk : ρ.arc j ∉ Set.range C'.left.arc := fun ⟨i, hi⟩ => hj ⟨i, ρ.arc.injective hi⟩
  have hk' : ρ'.arc j' ∉ Set.range C'.right.arc := fun ⟨i, hi⟩ =>
    hj' ⟨i, ρ'.arc.injective hi⟩
  have hjj' : ρ'.arc j' ∈ L₁.arcs (ρ.arc j) := (Q.arc_mem j j').2 hjj
  have hdr' : ρ.mark d ∉ Set.range C'.left.mark := fun ⟨m, hm⟩ =>
    hdr ⟨m, ρ.mark.injective hm⟩
  have get₁ : L₁.marking.arcs.get (ρ.arc j) = (X (ρ.mark b₁), X (ρ.mark a₁)) :=
    (ρ.get_arc j).trans (by rw [e, Prod.map_apply, rename_X, rename_X])
  obtain ⟨L₂, R, hlt, ⟨hR, hM⟩, c', e₂, d', get₂, hne₂, hd₂, hdm, hR', hM'⟩ :=
    L₁.exists_refinement hjj' get₁ (ρ.mark.injective.ne hne)
      (hd.imp (congrArg ρ.mark) (congrArg ρ.mark)) (fun hB => hdr' (C'.isBoundary_mem _ hB))
      hrow hrow'
  have hab' : C'.left.retract (ρ.mark a₁) = C'.left.retract (ρ.mark b₁) := by
    show C.left.retract (ρ.mark.symm _) = C.left.retract (ρ.mark.symm _)
    simpa using hab
  have hdr₂ : d' ∉ Set.range C'.right.mark := fun ⟨m', hm'⟩ => by
    subst hm'
    have h₁ := C'.retract_mem _ _ hdm
    rw [C'.right.retract_mark] at h₁
    exact hdr' ⟨_, (PEquiv.inj L₁.marks ((C'.marks_iff _ _).2 h₁) hdm)⟩
  have hab₂ : C'.right.retract c' = C'.right.retract e₂ := by
    have := C'.right.arc_retract_of_notMem _ hk'
    simp only [get₂, rename_X] at this
    exact (X_injective this).symm
  obtain ⟨C₁, hmark, harc, hret⟩ := C'.left.exists_of_isMerge hk (ρ.mark.injective.ne hne)
    (hd.imp (congrArg ρ.mark) (congrArg ρ.mark)) hab' hdr' hR hM
  obtain ⟨C₂, hmark', harc', hret'⟩ :=
    C'.right.exists_of_isMerge hk' hne₂ hd₂ hab₂ hdr₂ hR' hM'
  have harcs : ∀ i i', R.right.arc i' ∈ L₁.arcs (R.left.arc i) ↔ i' ∈ L₂.arcs i := fun i i' => by
    refine ⟨fun h => ?_, R.arc_mem i i'⟩
    rcases hi : L₂.arcs i with _ | k
    · rw [Option.mem_def, R.arc_eq_none i hi] at h
      cases h
    · rw [Option.mem_def, Option.some_inj]
      exact R.right.strictMono_arc.injective
        (Option.some.inj ((R.arc_mem i k hi).symm.trans h))
  have hmarks : ∀ m m', R.right.mark m' ∈ L₁.marks (R.left.mark m) ↔ m' ∈ L₂.marks m :=
    fun m m' => ⟨fun h => by
      simpa [R.left.retract_mark, R.right.retract_mark] using R.retract_mem _ _ h, R.mark_mem m m'⟩
  have hinj : ∀ {E : LinkDiagram} {μ ν : LinkMarking E} (S : μ.Refinement ν),
      Function.Injective S.mark := fun S => S.markProjection.mark_injective
  refine ⟨L₁, L₂, Q, R,
    { left := C₁
      right := C₂
      crossings_eq := C'.crossings_eq.trans R.crossings_eq
      marks_iff := fun m m' => by rw [← hmarks, hmark, hmark', C'.marks_iff]
      retract_mem := fun x x' hx => by
        rw [← R.left.retract_mark x, hret, ← R.right.retract_mark x', hret']
        exact C'.retract_mem _ _ (R.mark_mem x x' hx)
      isBoundary_mem := fun x ⟨end₂, hend, hv⟩ => by
        have hb : L₁.IsBoundary (R.left.mark x) := by
          rcases end₂ with ⟨c, k⟩ | ⟨i, q⟩
          · refine ⟨.inl (c, k), (congrFun (congrArg DFunLike.coe R.crossings_eq) c).trans hend, ?_⟩
            show L₁.marking.slotVariable (c, k) = _
            rw [R.slotVariable_mark c k hend, show L₂.marking.slotVariable (c, k) = X x from hv,
              rename_X]
          · refine ⟨.inr (R.left.arc i, q), R.arc_eq_none i hend, ?_⟩
            change (if q then (L₂.marking.arcs.get i).1 else (L₂.marking.arcs.get i).2) = _ at hv
            show (if q then (L₁.marking.arcs.get (R.left.arc i)).1
              else (L₁.marking.arcs.get (R.left.arc i)).2) = _
            rw [R.arcs_get_mark i hend]
            cases q <;>
              simp only [Bool.false_eq_true, if_false, if_true, Prod.map_fst,
                  Prod.map_snd] at hv ⊢ <;>
              rw [hv, rename_X]
        obtain ⟨m, hm⟩ := C'.isBoundary_mem _ hb
        exact ⟨m, hinj R.left ((hmark m).trans hm)⟩
      arcs_iff := fun i i' => by rw [← harcs, harc, harc', C'.arcs_iff]
      mem_range_arc := fun i i' hi => by
        have h := C'.mem_range_arc _ _ (R.arc_mem i i' hi)
        refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ?_⟩
        · obtain ⟨v, hv⟩ := h.1 ⟨u, (harc u).symm.trans (congrArg R.left.arc hu)⟩
          exact ⟨v, R.right.strictMono_arc.injective ((harc' v).trans hv)⟩
        · obtain ⟨v, hv⟩ := h.2 ⟨u, (harc' u).symm.trans (congrArg R.right.arc hu)⟩
          exact ⟨v, R.left.strictMono_arc.injective ((harc v).trans hv)⟩
      arcs_ne_none := fun i hi => by
        obtain ⟨k, hk₁⟩ := Option.ne_none_iff_exists'.1 (C'.arcs_ne_none (R.left.arc i)
          fun ⟨u, hu⟩ => hi ⟨u, R.left.strictMono_arc.injective ((harc u).trans hu)⟩)
        obtain ⟨i', rfl⟩ := (hM'.range_arc k).2 fun he =>
          hM.arc_ne i (PEquiv.inj L₁.arcs hk₁ (he ▸ hjj'))
        exact fun h => Option.not_mem_none i' (h ▸ (harcs i i').1 hk₁)
      arcs_symm_ne_none := fun i' hi => by
        obtain ⟨k, hk₁⟩ := Option.ne_none_iff_exists'.1 (C'.arcs_symm_ne_none (R.right.arc i')
          fun ⟨u, hu⟩ => hi ⟨u, R.right.strictMono_arc.injective ((harc' u).trans hu)⟩)
        have hk₂ : R.right.arc i' ∈ L₁.arcs k := (PEquiv.mem_iff_mem _).1 hk₁
        obtain ⟨i, rfl⟩ := (hM.range_arc k).2 fun he =>
          hM'.arc_ne i' (Option.some.inj (hk₂.symm.trans (he ▸ hjj')))
        exact fun h => Option.not_mem_none i (h ▸ (PEquiv.mem_iff_mem _).2 ((harcs i i').1 hk₂)) },
    ⟨fun x => (hmark x).symm, fun i => (harc i).symm, fun x => (hmark' x).symm,
      fun i => (harc' i).symm⟩, hlt⟩

lemma surjective_right (C : OutsideCollapse L₀ L) (hl : Function.Surjective C.left.arc) :
    Function.Surjective C.right.arc := fun j' => by
  by_contra hj'
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (C.arcs_symm_ne_none j' hj')
  exact hj' ((C.mem_range_arc j j' ((PEquiv.mem_iff_mem _).1 hj)).1 (hl j))

/-- Where nothing collapses, the retractions rename. -/
def renamingToCoarse (C : OutsideCollapse L₀ L) (hl : Function.Surjective C.left.arc) :
    L.Renamed L₀ where
  left := C.left.relabelling L₀.circleMarks_pos L.circleMarks_pos hl
  right := C.right.relabelling L₀.circleMarks_pos' L.circleMarks_pos' (C.surjective_right hl)
  left_follows := C.left.follows_relabelling _ _ hl
  right_follows := C.right.follows_relabelling _ _ (C.surjective_right hl)
  crossings_eq := C.crossings_eq
  mark_mem m m' := by
    have hmark : ∀ {D : LinkDiagram} {μ ν : LinkMarking D} (E : LinkMarking.Collapse μ ν),
        Function.Surjective E.arc → ∀ x, E.mark (E.retract x) = x := fun E hE x =>
      (E.retract_bijective hE).1 (E.retract_mark _)
    show C.right.retract m' ∈ L₀.marks (C.left.retract m) ↔ _
    rw [← C.marks_iff, hmark _ hl, hmark _ (C.surjective_right hl)]
  arc_mem k k' := by
    obtain ⟨i, rfl⟩ := hl k
    obtain ⟨i', rfl⟩ := C.surjective_right hl k'
    rw [C.left.relabelling_arc_arc, C.right.relabelling_arc_arc, C.arcs_iff]

/-- Where nothing collapses, the coarser markings collapse onto the finer as well. -/
def inverse (C : OutsideCollapse L₀ L) (hl : Function.Surjective C.left.arc) :
    OutsideCollapse L L₀ :=
  (refl L).renamed (C.renamingToCoarse hl)

/-- What passes to renamed replacements and to ones with more marks outside passes along an
outside collapse, the kept marks and arcs going along. -/
theorem induction (P : ∀ M : DiagramMatching D D', OutsideCollapse L₀ M → Prop)
    (hrenamed : ∀ (L₁ L₂ : DiagramMatching D D') (C₁ : OutsideCollapse L₀ L₁)
      (C₂ : OutsideCollapse L₀ L₂) (Q : L₁.Renamed L₂),
      C₁.IsMappedTo C₂ Q.left.mark Q.left.arc Q.right.mark Q.right.arc → P L₁ C₁ → P L₂ C₂)
    (hrefine : ∀ (L₁ L₂ : DiagramMatching D D') (C₁ : OutsideCollapse L₀ L₁)
      (C₂ : OutsideCollapse L₀ L₂) (R : L₁.Refinement L₂),
      C₁.IsMappedTo C₂ R.left.mark R.left.arc R.right.mark R.right.arc → P L₁ C₁ → P L₂ C₂)
    (C : OutsideCollapse L₀ L) (h₀ : P L₀ (refl L₀)) : P L C := by
  induction hN : Nat.card L.marking.InternalMark using Nat.strong_induction_on generalizing L with
  | _ N ih =>
    by_cases hl : Function.Surjective C.left.arc
    · have hr := C.surjective_right hl
      let Q : L.Renamed L₀ := C.renamingToCoarse hl
      refine hrenamed _ _ _ C Q.inverse ⟨fun x => ?_, fun j => ?_, fun x => ?_, fun j => ?_⟩ h₀
      · exact (Q.left.mark.symm_apply_eq.2 (C.left.retract_mark x).symm).symm
      · refine ((congrArg Q.inverse.left.arc ?_).trans (Q.inverseLeft_arc _)).symm
        exact (C.left.relabelling_arc_arc L₀.circleMarks_pos L.circleMarks_pos hl j).symm
      · exact (Q.right.mark.symm_apply_eq.2 (C.right.retract_mark x).symm).symm
      · refine ((congrArg Q.inverse.right.arc ?_).trans (Q.symm.inverseLeft_arc _)).symm
        exact (C.right.relabelling_arc_arc L₀.circleMarks_pos' L.circleMarks_pos' hr j).symm
    · obtain ⟨L₁, L₂, Q, R, C₂, hmap, hlt⟩ := C.exists_step hl
      refine hrenamed _ _ (C.renamed Q) C Q.inverse
        ⟨fun x => ?_, fun j => ?_, fun x => ?_, fun j => ?_⟩
        (hrefine _ _ _ _ R hmap (ih _ (lt_of_lt_of_eq hlt hN) C₂ rfl))
      · exact (Q.left.mark.symm_apply_apply _).symm
      · exact (Q.inverseLeft_arc _).symm
      · exact (Q.right.mark.symm_apply_apply _).symm
      · exact (Q.symm.inverseLeft_arc _).symm

lemma IsMappedTo.liesOver_left {L₁ L₂ : DiagramMatching D D'} {C₁ : OutsideCollapse L₀ L₁}
    {C₂ : OutsideCollapse L₀ L₂} {m : L₁.marking.InternalMark → L₂.marking.InternalMark}
    {a : Fin L₁.marking.arcs.length → Fin L₂.marking.arcs.length}
    {m' : L₁.marking'.InternalMark → L₂.marking'.InternalMark}
    {a' : Fin L₁.marking'.arcs.length → Fin L₂.marking'.arcs.length}
    (h : C₁.IsMappedTo C₂ m a m' a') {b : ℕ} {T : VirtualTangleDiagram b} {τ : Marking T}
    {ι₀ : TangleEmbedding L₀.marking τ} {ι : TangleEmbedding L₂.marking τ}
    (hι : ι.LiesOver C₂.left.mark C₂.left.arc ι₀) :
    ι.LiesOver (m ∘ C₁.left.mark) (a ∘ C₁.left.arc) ι₀ :=
  ⟨hι.crossing_eq, fun y => (hι.mark_eq y).trans (h.mark_left _),
    fun j => (hι.arc_eq j).trans (h.arc_left _)⟩

lemma IsMappedTo.liesOver_right {L₁ L₂ : DiagramMatching D D'} {C₁ : OutsideCollapse L₀ L₁}
    {C₂ : OutsideCollapse L₀ L₂} {m : L₁.marking.InternalMark → L₂.marking.InternalMark}
    {a : Fin L₁.marking.arcs.length → Fin L₂.marking.arcs.length}
    {m' : L₁.marking'.InternalMark → L₂.marking'.InternalMark}
    {a' : Fin L₁.marking'.arcs.length → Fin L₂.marking'.arcs.length}
    (h : C₁.IsMappedTo C₂ m a m' a') {b : ℕ} {T : VirtualTangleDiagram b} {τ : Marking T}
    {ι₀ : TangleEmbedding L₀.marking' τ} {ι : TangleEmbedding L₂.marking' τ}
    (hι : ι.LiesOver C₂.right.mark C₂.right.arc ι₀) :
    ι.LiesOver (m' ∘ C₁.right.mark) (a' ∘ C₁.right.arc) ι₀ :=
  ⟨hι.crossing_eq, fun y => (hι.mark_eq y).trans (h.mark_right _),
    fun j => (hι.arc_eq j).trans (h.arc_right _)⟩

/-- Along a renaming tangles are carried with the chains. -/
lemma carries_renamed {L₁ L₂ : DiagramMatching D D'} {C₁ : OutsideCollapse L₀ L₁}
    {C₂ : OutsideCollapse L₀ L₂} (Q : L₁.Renamed L₂)
    (h : C₁.IsMappedTo C₂ Q.left.mark Q.left.arc Q.right.mark Q.right.arc)
    {g₁ : L₁.marking.Chain →ₗ[ℚ] L₁.marking'.Chain}
    {g₂ : L₂.marking.Chain →ₗ[ℚ] L₂.marking'.Chain}
    {f : L₀.marking.Chain →ₗ[ℚ] L₀.marking'.Chain} :
    ((∀ v, g₂ (LinkMarking.renameChains Q.left v) = LinkMarking.renameChains Q.right (g₁ v)) →
        C₁.Carries f g₁ → C₂.Carries f g₂) ∧
      ((∀ v, g₁ (LinkMarking.renameChains Q.inverse.left v) =
          LinkMarking.renameChains Q.inverse.right (g₂ v)) →
        C₁.CarriesBack f g₁ → C₂.CarriesBack f g₂) := by
  have key : ∀ {b b' : ℕ} {T : VirtualTangleDiagram b} {T' : VirtualTangleDiagram b'}
      {τ : Marking T} {τ' : Marking T'} (ι₀ : TangleEmbedding L₀.marking τ)
      (ι₀' : TangleEmbedding L₀.marking' τ') (ι : TangleEmbedding L₂.marking τ)
      (ι' : TangleEmbedding L₂.marking' τ'), ι.LiesOver C₂.left.mark C₂.left.arc ι₀ →
        ι'.LiesOver C₂.right.mark C₂.right.arc ι₀' → ∃ (κ : TangleEmbedding L₁.marking τ)
          (κ' : TangleEmbedding L₁.marking' τ'), κ.LiesOver C₁.left.mark C₁.left.arc ι₀ ∧
            κ'.LiesOver C₁.right.mark C₁.right.arc ι₀' ∧
              ι.LiesOver Q.left.mark Q.left.arc κ ∧ ι'.LiesOver Q.right.mark Q.right.arc κ' := by
    intro b b' T T' τ τ' ι₀ ι₀' ι ι' hι hι'
    obtain ⟨κ, hκ, hκι⟩ := TangleEmbedding.exists_liesOver (h.liesOver_left hι) Q.left.mark.symm
      Q.left.mark.symm_apply_apply
      (fun y => (congrArg (rename _) (Q.slotVariable_left y)).trans (by simp [rename_rename]))
      fun j => by rw [Q.left.get_arc]; simp [Prod.map, rename_rename]
    obtain ⟨κ', hκ', hκι'⟩ := TangleEmbedding.exists_liesOver (h.liesOver_right hι')
      Q.right.mark.symm Q.right.mark.symm_apply_apply
      (fun y => (congrArg (rename _) (Q.slotVariable_right y)).trans (by simp [rename_rename]))
      fun j => by rw [Q.right.get_arc]; simp [Prod.map, rename_rename]
    exact ⟨κ, κ', hκ, hκ', hκι, hκι'⟩
  constructor
  · intro hg hc b b' T T' τ τ' ι₀ ι₀' ι ι' hι hι' w w' hw
    obtain ⟨κ, κ', hκ, hκ', e, e'⟩ := key ι₀ ι₀' ι ι' hι hι'
    rw [← TangleEmbedding.renameChains_extend Q.crossing_left e w,
      ← TangleEmbedding.renameChains_extend Q.crossing_right e' w', hg,
      hc ι₀ ι₀' κ κ' hκ hκ' w w' hw]
  · intro hg hc b b' T T' τ τ' ι₀ ι₀' ι ι' hι hι' w w' hw
    obtain ⟨κ, κ', hκ, hκ', e, e'⟩ := key ι₀ ι₀' ι ι' hι hι'
    refine hc ι₀ ι₀' κ κ' hκ hκ' w w' ?_
    have i : κ.LiesOver Q.inverse.left.mark Q.inverse.left.arc ι :=
      ⟨fun x => (e.crossing_eq x).symm,
        fun y => ((Q.left.mark.symm_apply_eq).2 (e.mark_eq y)).symm,
        fun j => by rw [e.arc_eq]; exact (Q.inverseLeft_arc _).symm⟩
    have i' : κ'.LiesOver Q.inverse.right.mark Q.inverse.right.arc ι' :=
      ⟨fun x => (e'.crossing_eq x).symm,
        fun y => ((Q.right.mark.symm_apply_eq).2 (e'.mark_eq y)).symm,
        fun j => by rw [e'.arc_eq]; exact (Q.symm.inverseLeft_arc _).symm⟩
    rw [← TangleEmbedding.renameChains_extend Q.inverse.crossing_left i w, hg, hw]
    exact TangleEmbedding.renameChains_extend Q.inverse.crossing_right i' w'

/-- Along more marks outside tangles are carried with the chains. -/
lemma carries_refinement {L₁ L₂ : DiagramMatching D D'} {C₁ : OutsideCollapse L₀ L₁}
    {C₂ : OutsideCollapse L₀ L₂} (R : L₁.Refinement L₂)
    (h : C₁.IsMappedTo C₂ R.left.mark R.left.arc R.right.mark R.right.arc)
    {g₁ : L₁.marking.Chain →ₗ[ℚ] L₁.marking'.Chain}
    {g₂ : L₂.marking.Chain →ₗ[ℚ] L₂.marking'.Chain} {f : L₀.marking.Chain →ₗ[ℚ] L₀.marking'.Chain} :
    ((∀ u, g₂ (R.left.lift u) = R.right.lift (g₁ u)) → C₁.Carries f g₁ → C₂.Carries f g₂) ∧
      ((∀ u, g₁ u = R.right.project (g₂ (R.left.lift u))) →
        C₁.CarriesBack f g₁ → C₂.CarriesBack f g₂) := by
  have key : ∀ {b b' : ℕ} {T : VirtualTangleDiagram b} {T' : VirtualTangleDiagram b'}
      {τ : Marking T} {τ' : Marking T'} (ι₀ : TangleEmbedding L₀.marking τ)
      (ι₀' : TangleEmbedding L₀.marking' τ') (ι : TangleEmbedding L₂.marking τ)
      (ι' : TangleEmbedding L₂.marking' τ'), ι.LiesOver C₂.left.mark C₂.left.arc ι₀ →
        ι'.LiesOver C₂.right.mark C₂.right.arc ι₀' → ∃ (κ : TangleEmbedding L₁.marking τ)
          (κ' : TangleEmbedding L₁.marking' τ'), κ.LiesOver C₁.left.mark C₁.left.arc ι₀ ∧
            κ'.LiesOver C₁.right.mark C₁.right.arc ι₀' ∧
              (∀ w, R.left.lift (κ.extend w) = ι.extend w) ∧
                ∀ w', R.right.lift (κ'.extend w') = ι'.extend w' := by
    intro b b' T T' τ τ' ι₀ ι₀' ι ι' hι hι'
    obtain ⟨κ, hκ, hκι⟩ := TangleEmbedding.exists_liesOver (h.liesOver_left hι) R.left.retract
      R.left.retract_mark R.left.slotVariable_retract
      fun j => Prod.ext (R.left.arc_retract j).1 (R.left.arc_retract j).2
    obtain ⟨κ', hκ', hκι'⟩ := TangleEmbedding.exists_liesOver (h.liesOver_right hι') R.right.retract
      R.right.retract_mark R.right.slotVariable_retract
      fun j => Prod.ext (R.right.arc_retract j).1 (R.right.arc_retract j).2
    exact ⟨κ, κ', hκ, hκ', TangleEmbedding.lift_extend hκι, TangleEmbedding.lift_extend hκι'⟩
  constructor
  · intro hg hc b b' T T' τ τ' ι₀ ι₀' ι ι' hι hι' w w' hw
    obtain ⟨κ, κ', hκ, hκ', he, he'⟩ := key ι₀ ι₀' ι ι' hι hι'
    rw [← he, hg, hc ι₀ ι₀' κ κ' hκ hκ' w w' hw, he']
  · intro hg hc b b' T T' τ τ' ι₀ ι₀' ι ι' hι hι' w w' hw
    obtain ⟨κ, κ', hκ, hκ', he, he'⟩ := key ι₀ ι₀' ι ι' hι hι'
    refine hc ι₀ ι₀' κ κ' hκ hκ' w w' ?_
    rw [hg, he, hw, ← he', R.right.project_lift]

lemma carries_refl (f : L₀.marking.Chain →ₗ[ℚ] L₀.marking'.Chain) :
    (refl L₀).Carries f f ∧ (refl L₀).CarriesBack f f := by
  have key : ∀ {D : LinkDiagram} {μ : LinkMarking D} {b : ℕ} {T : VirtualTangleDiagram b}
      {τ : Marking T} {ι ι₀ : TangleEmbedding μ τ}, ι.LiesOver id id ι₀ → ι = ι₀ :=
    fun {D μ b T τ ι ι₀} h => by
      obtain ⟨c, a, m, _, _, _⟩ := ι
      obtain ⟨c₀, a₀, m₀, _, _, _⟩ := ι₀
      obtain rfl : c = c₀ := DFunLike.ext _ _ h.crossing_eq
      obtain rfl : m = m₀ := DFunLike.ext _ _ h.mark_eq
      obtain rfl : a = a₀ := DFunLike.ext _ _ h.arc_eq
      rfl
  constructor <;>
  · intro b b' T T' τ τ' ι₀ ι₀' ι ι' hι hι' w w' hw
    obtain rfl := key hι
    obtain rfl := key hι'
    exact hw

variable {n : ℕ} {p : ZMod 2} {q : ℤ}

/-- A chain map on the coarser markings gives one on the finer that induces the same maps in
homology, is null-homotopic exactly when it is and carries tangles as it does. -/
theorem exists_up (C : OutsideCollapse L₀ L) {f : L₀.marking.Chain →ₗ[ℚ] L₀.marking'.Chain}
    (hf : L₀.IsChainMap n p q f) (hp : resolutionParity D + p = resolutionParity D') :
    ∃ g, L.IsChainMap n p q g ∧ (L.IsNullHomotopic n p q g ↔ L₀.IsNullHomotopic n p q f) ∧
      (∀ φ : GradedMap n D D', L.Induces n q g φ ↔ L₀.Induces n q f φ) ∧ C.Carries f g := by
  refine C.induction (fun M E => ∃ g, M.IsChainMap n p q g ∧
    (M.IsNullHomotopic n p q g ↔ L₀.IsNullHomotopic n p q f) ∧
      (∀ φ : GradedMap n D D', M.Induces n q g φ ↔ L₀.Induces n q f φ) ∧ E.Carries f g) ?_ ?_
    ⟨f, hf, Iff.rfl, fun _ => Iff.rfl, (carries_refl f).1⟩
  · rintro L₁ L₂ C₁ C₂ Q hmap ⟨g, hg, hnull, hind, hc⟩
    obtain ⟨g', hg', happly, hind', hnull'⟩ := Q.exists_push_apply hg hp
    refine ⟨g', hg', hnull'.trans hnull, fun φ => ⟨fun hφ => ?_, fun hφ => hind' φ ((hind φ).2 hφ)⟩,
      (carries_renamed Q hmap).1 happly hc⟩
    obtain ⟨ψ, hψ⟩ := hg.exists_induces hp
    exact (hind φ).1 ((hind' ψ hψ).eq hφ hg' hp ▸ hψ)
  · rintro L₁ L₂ C₁ C₂ R hmap ⟨g, hg, hnull, hind, hc⟩
    obtain ⟨g', hg', he⟩ := R.exists_isChainMap_extends hg
    exact ⟨g', hg', (he.isNullHomotopic_iff hg'.1 hg.1).trans hnull,
      fun φ => (he.induces_iff hg' hg hp).trans (hind φ),
      (carries_refinement R hmap).1 (LinearMap.congr_fun (he.comp_lift hg'.1 hg.1)) hc⟩

/-- An equivalence on the coarser markings gives one on the finer that induces the same maps in
homology and carries tangles as it does. -/
theorem exists_up_equivalence (C : OutsideCollapse L₀ L)
    {f : L₀.marking.Chain →ₗ[ℚ] L₀.marking'.Chain}
    (hf : L₀.IsHomotopyEquivalence n p f) (hp : resolutionParity D + p = resolutionParity D') :
    ∃ g, L.IsHomotopyEquivalence n p g ∧
      (∀ φ : GradedMap n D D', L.Induces n 0 g φ ↔ L₀.Induces n 0 f φ) ∧ C.Carries f g := by
  refine C.induction (fun M E => ∃ g, M.IsHomotopyEquivalence n p g ∧
    (∀ φ : GradedMap n D D', M.Induces n 0 g φ ↔ L₀.Induces n 0 f φ) ∧ E.Carries f g) ?_ ?_
    ⟨f, hf, fun _ => Iff.rfl, (carries_refl f).1⟩
  · rintro L₁ L₂ C₁ C₂ Q hmap ⟨g, hg, hind, hc⟩
    obtain ⟨g', hg', happly, hind'⟩ := Q.exists_push_equivalence_apply hg hp
    refine ⟨g', hg', fun φ => ⟨fun hφ => ?_, fun hφ => hind' φ ((hind φ).2 hφ)⟩,
      (carries_renamed Q hmap).1 happly hc⟩
    obtain ⟨ψ, hψ⟩ := hg.1.exists_induces hp
    exact (hind φ).1 ((hind' ψ hψ).eq hφ hg'.1 hp ▸ hψ)
  · rintro L₁ L₂ C₁ C₂ R hmap ⟨g, hg, hind, hc⟩
    obtain ⟨g', hg', he⟩ := R.exists_isChainMap_extends hg.1
    exact ⟨g', he.isHomotopyEquivalence hg'.1 hg,
      fun φ => (he.induces_iff hg' hg.1 hp).trans (hind φ),
      (carries_refinement R hmap).1 (LinearMap.congr_fun (he.comp_lift hg'.1 hg.1.1)) hc⟩

/-- A chain map on the finer markings gives one on the coarser that induces the same maps in
homology, is null-homotopic if it is and carries tangles back. -/
theorem exists_down (C : OutsideCollapse L₀ L) {g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    (hg : L.IsChainMap n p q g) (hp : resolutionParity D + p = resolutionParity D') :
    ∃ f, L₀.IsChainMap n p q f ∧ (L.IsNullHomotopic n p q g → L₀.IsNullHomotopic n p q f) ∧
      (∀ φ : GradedMap n D D', L.Induces n q g φ → L₀.Induces n q f φ) ∧ C.CarriesBack f g := by
  revert g
  refine C.induction (fun M E => ∀ {g}, M.IsChainMap n p q g → ∃ f, L₀.IsChainMap n p q f ∧
    (M.IsNullHomotopic n p q g → L₀.IsNullHomotopic n p q f) ∧
      (∀ φ : GradedMap n D D', M.Induces n q g φ → L₀.Induces n q f φ) ∧ E.CarriesBack f g) ?_ ?_
    fun {g} hg => ⟨g, hg, id, fun _ => id, (carries_refl g).2⟩
  · intro L₁ L₂ C₁ C₂ Q hmap ih g hg
    obtain ⟨g', hg', happly, hind', hnull'⟩ := Q.inverse.exists_push_apply hg hp
    obtain ⟨f, hf, hnull, hind, hc⟩ := ih hg'
    exact ⟨f, hf, fun h => hnull (hnull'.2 h), fun φ h => hind φ (hind' φ h),
      (carries_renamed Q hmap).2 happly hc⟩
  · intro L₁ L₂ C₁ C₂ R hmap ih g hg
    obtain ⟨f, hf, hnull, hind, hc⟩ := ih (R.isChainMap_down hg)
    exact ⟨f, hf, fun h => hnull (R.isNullHomotopic_down h),
      fun φ h => hind φ (R.induces_down hg.1 h),
      (carries_refinement R hmap).2 (fun _ => rfl) hc⟩

/-- An equivalence on the finer markings gives one on the coarser that induces the same maps in
homology and carries tangles back. -/
theorem exists_down_equivalence (C : OutsideCollapse L₀ L)
    {g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hg : L.IsHomotopyEquivalence n p g)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ f, L₀.IsHomotopyEquivalence n p f ∧
      (∀ φ : GradedMap n D D', L.Induces n 0 g φ → L₀.Induces n 0 f φ) ∧ C.CarriesBack f g := by
  revert g
  refine C.induction (fun M E => ∀ {g}, M.IsHomotopyEquivalence n p g →
    ∃ f, L₀.IsHomotopyEquivalence n p f ∧
      (∀ φ : GradedMap n D D', M.Induces n 0 g φ → L₀.Induces n 0 f φ) ∧ E.CarriesBack f g) ?_ ?_
    fun {g} hg => ⟨g, hg, fun _ => id, (carries_refl g).2⟩
  · intro L₁ L₂ C₁ C₂ Q hmap ih g hg
    obtain ⟨g', hg', happly, hind'⟩ := Q.inverse.exists_push_equivalence_apply hg hp
    obtain ⟨f, hf, hind, hc⟩ := ih hg'
    exact ⟨f, hf, fun φ h => hind φ (hind' φ h), (carries_renamed Q hmap).2 happly hc⟩
  · intro L₁ L₂ C₁ C₂ R hmap ih g hg
    obtain ⟨f, hf, hind, hc⟩ := ih (R.isHomotopyEquivalence_down hg)
    exact ⟨f, hf, fun φ h => hind φ (R.induces_down hg.1.1 h),
      (carries_refinement R hmap).2 (fun _ => rfl) hc⟩

end OutsideCollapse

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching

end
