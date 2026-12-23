import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Matching
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.CarriedEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.OutsideComposition
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureRestriction

/-!
# A small inside in a wider one

Two replacements between the same diagrams, the second with a wider inside, may have common finer
markings: the first collapses outside onto one on these markings, and with the wider inside that
collapses outside and then inside onto the second. Then maps of the first give maps of the second,
pure ones pure ones, with the same maps in homology, and equivalences give equivalences.

## Main definitions

* `InnerTangle.Widening`: the common markings with both ways down.

## Main results

* `InnerTangle.Widening.isPure_wide`;
* `InnerTangle.Widening.exists_down`, `InnerTangle.Widening.exists_down_equivalence`;
* `InnerTangle.Widening.exists_isChainMap_induces`,
  `InnerTangle.Widening.exists_isPure_equivalence`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.InnerTangle

variable {D D' : LinkDiagram} {b₁ b : ℕ} {U U' : VirtualTangleDiagram b₁}
  {T T' : VirtualTangleDiagram b} {ρ : Marking U} {ρ' : Marking U'} {μ : Marking T}
  {μ' : Marking T'} {L₁ L₀ : DiagramMatching D D'}

/-- Markings of two diagrams onto which the replacement with a small inside collapses outside and
which, with a wider inside, collapse onto the replacement with that inside. -/
structure Widening (I₁ : InnerTangle L₁ ρ ρ') (I : InnerTangle L₀ μ μ') where
  /-- The marking of the wider inside in the first diagram. -/
  filled : Marking T
  /-- The marking of the wider inside in the second diagram. -/
  filled' : Marking T'
  /-- The marking of the first diagram. -/
  marking : LinkMarking D
  /-- The marking of the second diagram. -/
  marking' : LinkMarking D'
  circleMarks_pos : ∀ f, 0 < marking.circleMarks f
  circleMarks_pos' : ∀ f, 0 < marking'.circleMarks f
  /-- What is outside the small inside. -/
  matching : MarkingMatching marking marking'
  /-- What is outside the wider inside. -/
  wider : MarkingMatching marking marking'
  wider_le : wider ≤ matching
  /-- The replacement with the wider inside before its marks are merged. -/
  kept : DiagramMatching D D'
  /-- Outside the small inside all collapses. -/
  up : DiagramMatching.OutsideCollapse L₁
    (matching.toReplacement circleMarks_pos circleMarks_pos')
  /-- Outside the wider inside all collapses. -/
  down : DiagramMatching.OutsideCollapse kept
    (wider.toReplacement circleMarks_pos circleMarks_pos')
  /-- Inside all collapses. -/
  collapse : DiagramMatching.Collapse L₀ kept
  /-- The small inside. -/
  smallTangle : InnerTangle (matching.toReplacement circleMarks_pos circleMarks_pos')
    ρ ρ'
  /-- The wider inside. -/
  wideTangle : InnerTangle (wider.toReplacement circleMarks_pos circleMarks_pos') filled filled'
  /-- The wider inside, the outside collapsed. -/
  keptTangle : InnerTangle kept filled filled'
  smallTangle_liesOver : smallTangle.source.LiesOver up.left.mark up.left.arc I₁.source
  smallTangle_liesOver' :
    smallTangle.target.LiesOver up.right.mark up.right.arc I₁.target
  wideTangle_liesOver : wideTangle.source.LiesOver down.left.mark down.left.arc keptTangle.source
  wideTangle_liesOver' :
    wideTangle.target.LiesOver down.right.mark down.right.arc keptTangle.target
  mark_mem : ∀ m, smallTangle.source.mark m ∈ Set.range wideTangle.source.mark
  mark_mem' : ∀ m, smallTangle.target.mark m ∈ Set.range wideTangle.target.mark
  retract_mem : ∀ m, collapse.left.retract (keptTangle.source.mark m) ∈
    Set.range I.source.mark
  retract_boundary : ∀ j, collapse.left.retract (keptTangle.source.mark (.inr j)) =
    I.source.mark (.inr j)
  retract_mem' : ∀ m, collapse.right.retract (keptTangle.target.mark m) ∈
    Set.range I.target.mark
  retract_boundary' : ∀ j, collapse.right.retract (keptTangle.target.mark (.inr j)) =
    I.target.mark (.inr j)

namespace Widening

variable {I₁ : InnerTangle L₁ ρ ρ'} {I : InnerTangle L₀ μ μ'} (H : Widening I₁ I)

/-- The common replacement with the small inside. -/
def fine : DiagramMatching D D' :=
  H.matching.toReplacement H.circleMarks_pos H.circleMarks_pos'

/-- The common replacement with the wider inside. -/
abbrev wide : DiagramMatching D D' :=
  H.fine.restrict H.wider.crossings H.wider.marks H.wider.arcs H.wider_le.1
    (H.wider.toReplacement H.circleMarks_pos H.circleMarks_pos').slot_eq
    (H.wider.toReplacement H.circleMarks_pos H.circleMarks_pos').arc_eq

variable {n : ℕ} {p : ZMod 2} {q : ℤ} {g : H.fine.marking.Chain →ₗ[ℚ] H.fine.marking'.Chain}

/-- A map that is pure over the small inside is pure over the wider. -/
theorem isPure_wide {k : ZMod 2} (hg : H.fine.IsOutsideLinear p k g)
    (hpure : H.smallTangle.source.IsPure H.smallTangle.target g) :
    H.wideTangle.source.IsPure H.wideTangle.target g :=
  InnerTangle.isPure_restrict H.smallTangle (L := H.fine) (σ := H.wider.crossings)
    (τ := H.wider.marks) (α := H.wider.arcs) (hσ := H.wider_le.1)
    (hslot := (H.wider.toReplacement H.circleMarks_pos H.circleMarks_pos').slot_eq)
    (harc := (H.wider.toReplacement H.circleMarks_pos H.circleMarks_pos').arc_eq)
    H.wideTangle H.wider_le.2.1 H.wider_le.2.2 (fun _ => H.mark_mem' _) hg hpure

/-- A map over the small inside gives one on the common markings, pure if it is, with the same
maps in homology, null exactly when it is. -/
theorem exists_up {f : L₁.marking.Chain →ₗ[ℚ] L₁.marking'.Chain}
    (hf : L₁.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ g, ∃ hg : H.fine.IsChainMap n p q g, H.wide.IsChainMap n p q g ∧
      (H.fine.IsNullHomotopic n p q g ↔ L₁.IsNullHomotopic n p q f) ∧
      (∀ φ : GradedMap n D D', H.fine.Induces n q g φ ↔ L₁.Induces n q f φ) ∧
      (I₁.source.IsPure I₁.target f →
        H.smallTangle.source.IsPure H.smallTangle.target g ∧
          H.wideTangle.source.IsPure H.wideTangle.target g ∧
          InnerTangle.component (L := H.fine) H.smallTangle hg.1 0 =
            I₁.component hf.1 0) := by
  obtain ⟨g, hg, hnull, hind, hc⟩ := H.up.exists_up hf hp
  refine ⟨g, hg, hg.restrict H.wider_le.2.1 H.wider_le.2.2, hnull, hind, fun hpure => ?_⟩
  have hg' := hc.isPure H.smallTangle_liesOver H.smallTangle_liesOver' hpure
  exact ⟨hg', H.isPure_wide hg.1 hg',
    hc.component_eq _ _ H.smallTangle_liesOver H.smallTangle_liesOver' hf.1 hg.1 hpure⟩

/-- An equivalence over the small inside gives one on the common markings, pure if it is, with
the same maps in homology. -/
theorem exists_up_equivalence
    {f : L₁.marking.Chain →ₗ[ℚ] L₁.marking'.Chain}
    (hf : L₁.IsHomotopyEquivalence n p f)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ g, H.fine.IsHomotopyEquivalence n p g ∧ H.wide.IsHomotopyEquivalence n p g ∧
      (∀ φ : GradedMap n D D', H.fine.Induces n 0 g φ ↔ L₁.Induces n 0 f φ) ∧
      (I₁.source.IsPure I₁.target f →
        H.wideTangle.source.IsPure H.wideTangle.target g) := by
  obtain ⟨g, hg, hind, hc⟩ := H.up.exists_up_equivalence hf hp
  exact ⟨g, hg, hg.restrict H.wider_le.2.1 H.wider_le.2.2, hind, fun hpure =>
    H.isPure_wide hg.1.1 (hc.isPure H.smallTangle_liesOver H.smallTangle_liesOver' hpure)⟩

/-- The carriers of the collapse inside are pure. -/
theorem exists_isCarriage (n : ℕ) :
    ∃ (a : LinkMarking.Carrier L₀.marking H.kept.marking)
      (b : LinkMarking.Carrier L₀.marking' H.kept.marking'),
      a.retract = H.collapse.left.retract ∧ b.retract = H.collapse.right.retract ∧
      DiagramMatching.IsCarriage n a b ∧
      DiagramMatching.IsCarriage (L₀ := L₀.symm) (L := H.kept.symm) n b a ∧
      (∀ {f}, H.keptTangle.source.IsPure H.keptTangle.target f →
        I.source.IsPure I.target (a.carry b f)) ∧
      ∀ {f}, H.keptTangle.target.IsPure H.keptTangle.source f →
        I.target.IsPure I.source (b.carry a f) := by
  obtain ⟨a, b, ha, hb, hab, hba, hproj, hincl, hproj', hincl'⟩ :=
    H.collapse.exists_isCarriage_isPure I H.keptTangle H.retract_mem
      H.retract_boundary H.retract_mem' H.retract_boundary' n
  exact ⟨a, b, ha, hb, hab, hba, fun {_} hf => hproj'.comp (hf.comp hincl),
    fun {_} hf => hproj.comp (hf.comp hincl')⟩

/-- A pure map over the wider inside gives one on the coarser markings, with the same maps in
homology, null exactly when it is. -/
theorem exists_down {g : H.wide.marking.Chain →ₗ[ℚ] H.wide.marking'.Chain}
    (hg : H.wide.IsChainMap n p q g) (hpure : H.wideTangle.source.IsPure H.wideTangle.target g)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ F, L₀.IsChainMap n p q F ∧
      I.source.IsPure I.target F ∧
      (L₀.IsNullHomotopic n p q F ↔ H.wide.IsNullHomotopic n p q g) ∧
      ∀ φ : GradedMap n D D', L₀.Induces n q F φ ↔ H.wide.Induces n q g φ := by
  obtain ⟨f, hf, hfp, hnull, hind, -⟩ := H.down.exists_down_of_isPure H.wideTangle
    H.wideTangle_liesOver H.wideTangle_liesOver' hg hpure hp
  obtain ⟨a, b, -, -, hab, -, hcarry, -⟩ := H.exists_isCarriage n
  exact ⟨a.carry b f, hab.isChainMap hf, hcarry hfp,
    ⟨fun hF => hnull.2 (hab.isNullHomotopic_of_carry hf hF),
      fun hG => hab.isNullHomotopic (hnull.1 hG)⟩,
    fun φ => (hab.induces_iff hf hp).trans (hind φ).symm⟩

/-- A pure equivalence over the wider inside gives one on the coarser markings, with the same maps
in homology. -/
theorem exists_down_equivalence {g : H.wide.marking.Chain →ₗ[ℚ] H.wide.marking'.Chain}
    (hg : H.wide.IsHomotopyEquivalence n p g)
    (hpure : H.wideTangle.source.IsPure H.wideTangle.target g)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ F, L₀.IsHomotopyEquivalence n p F ∧
      I.source.IsPure I.target F ∧
      ∀ φ : GradedMap n D D', L₀.Induces n 0 F φ ↔ H.wide.Induces n 0 g φ := by
  obtain ⟨f, hf, hfp, hind, -⟩ := H.down.exists_down_equivalence_of_isPure H.wideTangle
    H.wideTangle_liesOver H.wideTangle_liesOver' hg hpure hp
  obtain ⟨a, b, -, -, hab, hba, hcarry, -⟩ := H.exists_isCarriage n
  exact ⟨a.carry b f, hab.isHomotopyEquivalence hba hf, hcarry hfp,
    fun φ => (hab.induces_iff hf.1 hp).trans (hind φ).symm⟩

include H in
/-- A map over a small inside gives one over a wider, with the same maps in homology. -/
theorem exists_isChainMap_induces
    {f : L₁.marking.Chain →ₗ[ℚ] L₁.marking'.Chain}
    (hf : L₁.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ F, L₀.IsChainMap n p q F ∧
      ∀ φ : GradedMap n D D', L₁.Induces n q f φ →
        L₀.Induces n q F φ := by
  obtain ⟨g, _hg, hw, -, hind, -⟩ := H.exists_up hf hp
  obtain ⟨f₁, hf₁, -, hind₁, -⟩ := H.down.exists_down (g := g) hw hp
  obtain ⟨F, hF, -, hFi⟩ := H.collapse.exists_isChainMap_induces hf₁ hp
  exact ⟨F, hF, fun φ hφ => (hFi φ).2 (hind₁ φ ((hind φ).2 hφ))⟩

include H in
/-- **A pure equivalence over a small inside gives one over a wider**, with the same maps in
homology. -/
theorem exists_isPure_equivalence
    {f : L₁.marking.Chain →ₗ[ℚ] L₁.marking'.Chain}
    (hf : L₁.IsHomotopyEquivalence n p f)
    (hpure : I₁.source.IsPure I₁.target f)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ F, L₀.IsHomotopyEquivalence n p F ∧
      I.source.IsPure I.target F ∧
      ∀ φ : GradedMap n D D', L₁.Induces n 0 f φ →
        L₀.Induces n 0 F φ := by
  obtain ⟨g, -, hw, hind, hg⟩ := H.exists_up_equivalence hf hp
  obtain ⟨F, hF, hFp, hFi⟩ := H.exists_down_equivalence hw (hg hpure) hp
  exact ⟨F, hF, hFp, fun φ hφ => (hFi φ).2 ((hind φ).2 hφ)⟩

end Widening

end Canon.LinkHomology.KhovanovRozansky.InnerTangle

end
