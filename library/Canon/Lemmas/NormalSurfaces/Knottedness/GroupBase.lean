/-
The cells and the edges of the base of a group inside the parallelity bundle.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.GroupPart
import Canon.Lemmas.NormalSurfaces.Knottedness.PortEntries

/-!
# The cells and edges of the base of a group

The verticals of a group are those over its components of the bundle and two at each side of its
plates. The cells of the base are those of the bundle and one for each plate. An edge of the bundle
takes a glued side of a plate with it, so only sides in lakes add edges.

## Main results

* `IsGroupPart.numCircles_cells`, `IsGroupPart.numCircles_edges`: the counts of both.
-/

namespace NormalSurfaces.Knottedness

open Function Relation StateCircles Finset
open PatternedComplex (Place cutEquiv)
open CompressedPattern (bundleCode plateVertical)

/-- The listed sides in lakes, counted. -/
theorem card_sidesInto_none {α : Type*} (rows : List (Option α × ℕ × Bool)) (sel : α → Bool) :
    Nat.card {i : Fin rows.length // (i : ℕ) ∈ sidesInto rows sel ∧ rows[(i : ℕ)].1 = none} =
      ((sidesInto rows sel).filter fun i => (rows[i]?).elim false fun r => r.1.isNone).length := by
  have hnd : (sidesInto rows sel).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup (hnd.filter _),
    ← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective (fun i => ⟨(i.1 : ℕ), List.mem_toFinset.2
    (List.mem_filter.2 ⟨i.2.1, by simp [i.1.2, i.2.2]⟩)⟩) ⟨fun i k e => ?_, fun a => ?_⟩
  · exact Subtype.ext (Fin.ext (congrArg Subtype.val e :))
  · obtain ⟨ha, hl⟩ := List.mem_filter.1 (List.mem_toFinset.1 a.2)
    have hlt := List.mem_range.1 (List.mem_of_mem_filter ha)
    exact ⟨⟨⟨a.1, hlt⟩, ha, by simpa [List.getElem?_eq_getElem hlt] using hl⟩, rfl⟩

namespace IsGroupPart

open PatternedComplex.Pattern (gapPair)

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern} {Q : PatternedComplex}
  {M : CodeMaps (PlateCode CutCode)} {code : Fin Q.size → PlateCode CutCode}
  {rows : List (Option CutCode × ℕ × Bool)} {σ : Equiv.Perm (Fin rows.length)} {group : List ℕ}
  {s : Finset (Place P.count)} {V : Finset (Fin Q.size)}
  (hG : IsGroupPart P m Q M code rows σ group s V)

/-- The flip on the gaps of the group. -/
def flipStep (x : {x // x ∈ s}) : {x // x ∈ s} :=
  ⟨P.flipGap x.1, (hG.closed.mem_flipGap_iff x.1).1 x.2⟩

/-- Crossing a strip on the gaps of the group. -/
noncomputable def mateStep (x : {x // x ∈ s}) : {x // x ∈ s} :=
  ⟨P.mateIn x.1, (hG.closed.mem_mateIn_iff x.1).1 x.2⟩

/-- Gluing within the bundle on the gaps of the group. -/
noncomputable def glueStep (x : {x // x ∈ s}) : {x // x ∈ s} :=
  ⟨P.glueIn x.1, (hG.closed.mem_glueIn_iff x.1).1 x.2⟩

/-- The side of a plate at a vertical off the gaps. -/
noncomputable def sideOf {v : V} (hv : v ∉ Set.range hG.vertical) : Fin rows.length :=
  (hG.exists_plateVertical_of_off hv).choose

include hG

/-- What the side of a vertical is. -/
theorem sideOf_spec {v : V} (hv : v ∉ Set.range hG.vertical) :
    (hG.sideOf hv : ℕ) ∈ sidesInto rows (m.isInGroup group) ∧
      ∃ b, code v = plateVertical (hG.sideOf hv) b := by
  obtain ⟨b, hb, e⟩ := (hG.exists_plateVertical_of_off hv).choose_spec
  exact ⟨hb, b, e⟩

/-- A vertical tells its side. -/
theorem sideOf_eq {v : V} (hv : v ∉ Set.range hG.vertical) {i : Fin rows.length} {b : Bool}
    (e : code v = plateVertical i b) : hG.sideOf hv = i := by
  obtain ⟨-, c, ec⟩ := hG.sideOf_spec hv
  exact Fin.ext (CompressedPattern.plateVertical_inj.1 (ec.symm.trans e)).1

/-- The Euler characteristic over the gaps from the steps. -/
theorem baseEuler_gaps : P.baseEuler s = (numCircles hG.flipStep hG.glueStep : ℤ) -
    numCircles hG.mateStep hG.glueStep + numCircles hG.flipStep hG.mateStep := by
  have hs := hG.closed
  rw [PatternedComplex.Pattern.baseEuler,
    card_quotient_comap_eq_numCircles hs.mem_flipGap_iff hs.mem_glueIn_iff (Equiv.refl _)
      (a' := hG.flipStep) (b' := hG.glueStep) (fun _ => rfl) (fun _ => rfl),
    card_quotient_comap_eq_numCircles hs.mem_mateIn_iff hs.mem_glueIn_iff (Equiv.refl _)
      (a' := hG.mateStep) (b' := hG.glueStep) (fun _ => rfl) (fun _ => rfl),
    card_quotient_comap_eq_numCircles hs.mem_flipGap_iff hs.mem_mateIn_iff (Equiv.refl _)
      (a' := hG.flipStep) (b' := hG.mateStep) (fun _ => rfl) (fun _ => rfl)]

variable (h : P.IsCompressedBy m) (hV : Q.IsProductSet V)

/-- The code of a flipped vertical. -/
theorem code_endPerm (v : V) : code (hV.endPerm v : V) = M.flip (code v) :=
  (hG.maps.flip v).symm

/-- The code of the vertical across a side. -/
theorem code_sidePerm (v : V) : code (hV.sidePerm v : V) = M.next (M.next (code v)) := by
  show code (Q.next (Q.next v)) = _
  rw [← hG.maps.next, ← hG.maps.next]

/-- The code of a glued vertical. -/
theorem code_gluePerm (v : V) : code (hV.gluePerm v : V) = M.glue (code v) := by
  rw [hG.gluePerm_apply hV, hG.maps.glue]

omit hG in
/-- The vertical across a side twice. -/
theorem sidePerm_sidePerm (v : V) : hV.sidePerm (hV.sidePerm v) = v :=
  Subtype.ext (hV.rim v.1 v.2)

omit hG in
/-- The flipped vertical twice. -/
theorem endPerm_endPerm (v : V) : hV.endPerm (hV.endPerm v) = v :=
  Subtype.ext (Q.flip_flip v.1)

/-- Gluing twice. -/
theorem gluePerm_gluePerm (v : V) : hV.gluePerm (hV.gluePerm v) = v :=
  Subtype.ext (by rw [hG.gluePerm_apply, hG.gluePerm_apply, Q.glue_glue])

/-- A listed side of a plate has its verticals in the group. -/
theorem exists_vertical_side (i : Fin rows.length)
    (hi : (i : ℕ) ∈ sidesInto rows (m.isInGroup group)) (b : Bool) :
    ∃ v : V, code v = plateVertical i b := by
  obtain ⟨d, e⟩ := hG.exists_side i hi b
  exact ⟨⟨d, (hG.mem_iff d).2 (.inr ⟨i, hi, b, e⟩)⟩, e⟩

/-- The vertical across a side has the same side. -/
theorem sideOf_sidePerm {v : V} (hv : v ∉ Set.range hG.vertical)
    (hv' : hV.sidePerm v ∉ Set.range hG.vertical) : hG.sideOf hv' = hG.sideOf hv := by
  obtain ⟨-, b, e⟩ := hG.sideOf_spec hv
  exact hG.sideOf_eq hv' (b := !b) (by rw [hG.code_sidePerm hV, e, hG.next_next_plateVertical])

/-- A flipped vertical has a side of the same plate. -/
theorem sameCycle_sideOf_endPerm {v : V} (hv : v ∉ Set.range hG.vertical)
    (hv' : hV.endPerm v ∉ Set.range hG.vertical) : σ.SameCycle (hG.sideOf hv) (hG.sideOf hv') := by
  obtain ⟨-, b, e⟩ := hG.sideOf_spec hv
  generalize hG.sideOf hv = i at e ⊢
  cases b
  · rw [hG.sideOf_eq hv' (i := σ i) (b := true) (by
      rw [hG.code_endPerm hV, e, (hG.flip_plateVertical i).1])]
    exact (Equiv.Perm.SameCycle.refl σ i).apply_right
  · obtain ⟨k, rfl⟩ := σ.surjective i
    rw [hG.sideOf_eq hv' (i := k) (b := false) (by
      rw [hG.code_endPerm hV, e, (hG.flip_plateVertical k).2])]
    exact (Equiv.Perm.SameCycle.refl σ k).apply_left

/-- A vertical at a side is the chosen one of that side or across it from that one. -/
theorem eq_or_eq_sidePerm {v w : V} {i : Fin rows.length} {b : Bool}
    (e : code v = plateVertical i b) (hw : code w = plateVertical i false) :
    w = v ∨ w = hV.sidePerm v := by
  cases b
  · exact .inl (Subtype.ext (hG.maps.injective (hw.trans e.symm)))
  · refine .inr (Subtype.ext (hG.maps.injective ?_))
    rw [hw, hG.code_sidePerm hV, e, hG.next_next_plateVertical]
    rfl

/-- A side in a lake is glued to no gap. -/
theorem not_glued_of_lake {v : V} {i : Fin rows.length}
    (hi : (i : ℕ) ∈ sidesInto rows (m.isInGroup group)) (hl : rows[(i : ℕ)].1 = none)
    (e : code v = plateVertical i false) : ¬ ∃ x, hV.gluePerm v = hG.vertical x := by
  rintro ⟨x, hx⟩
  refine hG.off_of_code e ⟨x, hx.symm.trans (Subtype.ext (hG.maps.injective ?_))⟩
  rw [hG.code_gluePerm hV, e, (hG.glue_lake i hi).2 hl]

include h

/-- Sides keep the verticals over the gaps apart. -/
theorem sidePerm_mem_range (v : V) :
    hV.sidePerm v ∈ Set.range hG.vertical → v ∈ Set.range hG.vertical := by
  rintro ⟨x, hx⟩
  refine ⟨hG.mateStep x, ?_⟩
  rw [← sidePerm_sidePerm hV v, ← hx, hG.sidePerm_vertical h hV]
  rfl

/-- Flips keep the verticals over the gaps apart. -/
theorem endPerm_mem_range (v : V) :
    hV.endPerm v ∈ Set.range hG.vertical → v ∈ Set.range hG.vertical := by
  rintro ⟨x, hx⟩
  refine ⟨hG.flipStep x, ?_⟩
  rw [← endPerm_endPerm hV v, ← hx, hG.endPerm_vertical h hV]
  rfl

/-! ### The cells -/

/-- **The cells of the base**: those of the bundle and one for each plate. -/
theorem numCircles_cells : numCircles hV.endPerm hV.sidePerm =
    numCircles hG.flipStep hG.mateStep +
      classesCount (plateSides rows) (sidesInto rows (m.isInGroup group)) := by
  classical
  rw [numCircles_eq_add_off hG.vertical_injective (a := hG.flipStep) (b := hG.mateStep)
    (fun x => hG.endPerm_vertical h hV x) (fun x => hG.sidePerm_vertical h hV x)
    (hG.endPerm_mem_range h hV) (hG.sidePerm_mem_range h hV)]
  let S := {i : Fin rows.length // (i : ℕ) ∈ sidesInto rows (m.isInGroup group)}
  have hnd : (sidesInto rows (m.isInGroup group)).Nodup := List.nodup_range.filter _
  rw [classesCount_eq_card (X := S) (f := fun i => (i.1 : ℕ))
    hnd (fun i k e => Subtype.ext (Fin.ext e))
    ((Equiv.Perm.SameCycle.setoid σ).comap Subtype.val)
    (fun a => ⟨fun ha => ⟨⟨⟨a, List.mem_range.1 (List.mem_of_mem_filter ha)⟩, ha⟩, rfl⟩,
      fun ⟨i, e⟩ => e ▸ i.2⟩)
    (fun i k => by
      rw [mem_plateSides_iff hG.succ_eq]
      exact ⟨fun ⟨l, hl, e⟩ => show σ.SameCycle i.1 k.1 from (Fin.ext e : l = k.1) ▸ hl,
        fun hik => ⟨k.1, hik, rfl⟩⟩)]
  refine congrArg (numCircles hG.flipStep hG.mateStep + ·) ?_
  let ψ : V → Option (Quotient ((Equiv.Perm.SameCycle.setoid σ).comap
      (Subtype.val : S → Fin rows.length))) := fun v =>
    if hv : v ∉ Set.range hG.vertical then
      some (Quotient.mk _ ⟨hG.sideOf hv, (hG.sideOf_spec hv).1⟩) else none
  have hψ : circleSetoid hV.endPerm hV.sidePerm ≤ Setoid.ker ψ := by
    refine circleSetoid_le (fun v => ?_) fun v => ?_ <;> show ψ v = ψ _
    · by_cases hv : v ∈ Set.range hG.vertical
      · obtain ⟨x, rfl⟩ := hv
        simp only [ψ, hG.endPerm_vertical h hV x]
        rw [dif_neg (fun e => e ⟨x, rfl⟩), dif_neg (fun e => e ⟨_, rfl⟩)]
      · have hv' : hV.endPerm v ∉ Set.range hG.vertical := fun e =>
          hv (hG.endPerm_mem_range h hV v e)
        simp only [ψ, dif_pos hv, dif_pos hv']
        exact congrArg some (Quotient.sound (hG.sameCycle_sideOf_endPerm hV hv hv'))
    · by_cases hv : v ∈ Set.range hG.vertical
      · obtain ⟨x, rfl⟩ := hv
        simp only [ψ, hG.sidePerm_vertical h hV x]
        rw [dif_neg (fun e => e ⟨x, rfl⟩), dif_neg (fun e => e ⟨_, rfl⟩)]
      · have hv' : hV.sidePerm v ∉ Set.range hG.vertical := fun e =>
          hv (hG.sidePerm_mem_range h hV v e)
        simp only [ψ, dif_pos hv, dif_pos hv', hG.sideOf_sidePerm hV hv hv']
  have hex : ∀ (i : S) (b : Bool), ∃ v : V, code v = plateVertical i.1 b := fun i b =>
    hG.exists_vertical_side i.1 i.2 b
  choose w hw using hex
  have hside : ∀ (i : S) (v : V) (b : Bool), code v = plateVertical i.1 b →
      circleSetoid hV.endPerm hV.sidePerm v (w i false) := by
    intro i v b e
    rcases hG.eq_or_eq_sidePerm hV e (hw i false) with e' | e' <;> rw [e']
    exact circleSetoid_right _ _ v
  have hcycle : ∀ i k : S, σ.SameCycle i.1 k.1 →
      circleSetoid hV.endPerm hV.sidePerm (w i false) (w k false) := by
    intro i k hik
    obtain ⟨n, hn⟩ := hik.exists_nat_pow_eq
    induction n generalizing k with
    | zero =>
      obtain rfl : i = k := Subtype.ext (by simpa using hn)
      exact Setoid.refl' _ _
    | succ n ih =>
      have hl : ((σ ^ n) i.1 : ℕ) ∈ sidesInto rows (m.isInGroup group) :=
        (mem_sidesInto_iff_of_sameCycle hG.succ_eq _ ⟨n, rfl⟩).1 i.2
      refine Setoid.trans' _ (ih ⟨_, hl⟩ ⟨n, rfl⟩ rfl) (Setoid.trans' _
        (circleSetoid_left _ _ _) (hside k _ true ?_))
      rw [hG.code_endPerm hV, hw, (hG.flip_plateVertical _).1, ← hn, pow_succ',
        Equiv.Perm.mul_apply]
  refine Nat.card_eq_of_bijective (Quotient.map
    (fun v => (⟨hG.sideOf v.2, (hG.sideOf_spec v.2).1⟩ : S)) fun u v huv => ?_) ⟨?_, fun q => ?_⟩
  · have e := hψ huv
    simp only [Setoid.ker_def, ψ, dif_pos u.2, dif_pos v.2, Option.some.injEq] at e
    exact Quotient.exact e
  · intro p q e
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    rename_i u v
    obtain ⟨-, b, eu⟩ := hG.sideOf_spec u.2
    obtain ⟨-, c, ev⟩ := hG.sideOf_spec v.2
    refine Quotient.sound (show circleSetoid hV.endPerm hV.sidePerm u.1 v.1 from ?_)
    exact (Setoid.trans' _ (hside ⟨_, (hG.sideOf_spec u.2).1⟩ u.1 b eu)
      (Setoid.trans' _ (hcycle ⟨_, _⟩ ⟨_, _⟩ (Quotient.exact e :))
        (Setoid.symm' _ (hside ⟨_, (hG.sideOf_spec v.2).1⟩ v.1 c ev))))
  · induction q using Quotient.inductionOn with
    | h i =>
      refine ⟨Quotient.mk _ ⟨w i false, hG.off_of_code (hw i false)⟩, congrArg (Quotient.mk _) ?_⟩
      exact Subtype.ext (hG.sideOf_eq (hG.off_of_code (hw i false)) (hw i false))

/-! ### The edges -/

/-- Across a side of a plate glued to the group lies the gap across the strip. -/
theorem gluePerm_sidePerm {v : V} {x : {x // x ∈ s}} (hv : v ∉ Set.range hG.vertical)
    (e : hV.gluePerm v = hG.vertical x) :
    hV.gluePerm (hV.sidePerm v) = hG.vertical (hG.mateStep x) := by
  have hu : Q.glue v = (hG.vertical x : Fin Q.size) := by rw [← hG.gluePerm_apply hV, e]
  have hk : Q.kind v = .glued := (Q.glue_ne_iff v).1 fun hfix =>
    hv ⟨x, Subtype.ext (hu.symm.trans hfix)⟩
  have hk' : Q.kind (Q.next v) = .glued := by
    rw [PatternedComplex.next_apply, Q.kind_next, hk]
  have h₁ := Q.next_glue_next v hk
  have h₂ := Q.next_glue_next (Q.next v) hk'
  simp only [← PatternedComplex.next_apply] at h₁ h₂
  have hrim := hV.rim _ (hG.vertical x).2
  have key : Q.glue (Q.next (Q.next v)) = Q.next (Q.next (hG.vertical x : Fin Q.size)) := by
    refine Q.next.injective (Q.next.injective ?_)
    rw [h₂, h₁, hrim, hu]
  refine Subtype.ext ?_
  rw [hG.gluePerm_apply hV]
  show Q.glue (Q.next (Q.next v)) = _
  rw [key, ← show hV.sidePerm (hG.vertical x) = hG.vertical (hG.mateStep x) from
    hG.sidePerm_vertical h hV x]
  rfl

/-- Across a side of a vertical glued to no gap lies one glued to none. -/
theorem not_glued_sidePerm {v : V} (hv : v ∉ Set.range hG.vertical)
    (hn : ¬ ∃ x, hV.gluePerm v = hG.vertical x) :
    ¬ ∃ x, hV.gluePerm (hV.sidePerm v) = hG.vertical x := fun ⟨x, hx⟩ =>
  hn ⟨hG.mateStep x, by
    have := hG.gluePerm_sidePerm h hV (fun e => hv (hG.sidePerm_mem_range h hV v e)) hx
    rwa [sidePerm_sidePerm] at this⟩

/-- A vertical off the gaps that is glued to none is glued to itself and its side is in a lake. -/
theorem gluePerm_eq_self_of_free {v : V} (hv : v ∉ Set.range hG.vertical)
    (hn : ¬ ∃ x, hV.gluePerm v = hG.vertical x) :
    hV.gluePerm v = v ∧ rows[(hG.sideOf hv : ℕ)].1 = none := by
  obtain ⟨hi, b, e⟩ := hG.sideOf_spec hv
  have self : ∀ u : V, u ∉ Set.range hG.vertical → (¬ ∃ x, hV.gluePerm u = hG.vertical x) →
      hV.gluePerm u = u := by
    intro u hu hnu
    obtain ⟨hk, c, eu⟩ := hG.sideOf_spec hu
    rcases hG.glue_side _ hk c with e' | ⟨x, hx, e'⟩
    · exact Subtype.ext (hG.maps.injective (by rw [hG.code_gluePerm hV, eu, e']))
    · exact absurd ⟨⟨x, hx⟩, hG.eq_vertical (by rw [hG.code_gluePerm hV, eu, e'])⟩ hnu
  refine ⟨self v hv hn, (hG.glue_lake _ hi).1 ?_⟩
  cases b
  · rw [← e, ← hG.code_gluePerm hV, self v hv hn]
  · have hv' : hV.sidePerm v ∉ Set.range hG.vertical := fun e' =>
      hv (hG.sidePerm_mem_range h hV v e')
    have hn' := hG.not_glued_sidePerm h hV hv hn
    have e' : code (hV.sidePerm v : V) = plateVertical (hG.sideOf hv) false := by
      rw [hG.code_sidePerm hV, e, hG.next_next_plateVertical]; rfl
    rw [← e', ← hG.code_gluePerm hV, self _ hv' hn']

/-- Gaps in one class across strips and gluings have verticals in one edge of the base. -/
theorem circleSetoid_vertical {x y : {x // x ∈ s}}
    (hxy : circleSetoid hG.mateStep hG.glueStep x y) :
    circleSetoid hV.sidePerm hV.gluePerm (hG.vertical x) (hG.vertical y) := by
  refine (circleSetoid_le (r := (circleSetoid hV.sidePerm hV.gluePerm).comap hG.vertical)
    (fun z => ?_) (fun z => ?_)) hxy
  · show circleSetoid hV.sidePerm hV.gluePerm _ (hG.vertical (hG.mateStep z))
    rw [← show hV.sidePerm (hG.vertical z) = hG.vertical (hG.mateStep z) from
      hG.sidePerm_vertical h hV z]
    exact circleSetoid_left _ _ _
  · show circleSetoid hV.sidePerm hV.gluePerm _ (hG.vertical (hG.glueStep z))
    by_cases hz : P.glueIn z.1 = z.1
    · rw [show hG.glueStep z = z from Subtype.ext hz]
    · rw [← show hV.gluePerm (hG.vertical z) = hG.vertical (hG.glueStep z) from
        hG.gluePerm_vertical hV z hz]
      exact circleSetoid_right _ _ _

omit h in
/-- A vertical over a gap is glued to that of the glued gap or off the gaps. -/
theorem gluePerm_vertical_or (x : {x // x ∈ s}) :
    hV.gluePerm (hG.vertical x) = hG.vertical (hG.glueStep x) ∨
      hV.gluePerm (hG.vertical x) ∉ Set.range hG.vertical := by
  by_cases hx : P.glueIn x.1 = x.1
  · rw [show hG.glueStep x = x from Subtype.ext hx]
    rcases hG.glue_port x.1 x.2 hx with e | ⟨i, -, b, e⟩
    · exact .inl (hG.eq_vertical (by rw [hG.code_gluePerm hV, hG.code_vertical, e]))
    · refine .inr (hG.off_of_code (i := i) (b := b) ?_)
      rw [hG.code_gluePerm hV, hG.code_vertical, e]
  · exact .inl (hG.gluePerm_vertical hV x hx)

/-- **The edges of the base**: those of the bundle and one for each side in a lake. -/
theorem numCircles_edges : numCircles hV.sidePerm hV.gluePerm =
    numCircles hG.mateStep hG.glueStep +
      ((sidesInto rows (m.isInGroup group)).filter fun i =>
        (rows[i]?).elim false fun r => r.1.isNone).length := by
  classical
  let L := {i : Fin rows.length //
    (i : ℕ) ∈ sidesInto rows (m.isInGroup group) ∧ rows[(i : ℕ)].1 = none}
  choose w hw using fun i : L => hG.exists_vertical_side i.1 i.2.1 false
  have hfix := fun {v : V} (hv : v ∉ Set.range hG.vertical) =>
    hG.gluePerm_eq_self_of_free h hV hv
  let q : {x // x ∈ s} → Quotient (circleSetoid hG.mateStep hG.glueStep) := Quotient.mk _
  let φ : V → Quotient (circleSetoid hG.mateStep hG.glueStep) ⊕ L := fun v =>
    if hv : v ∈ Set.range hG.vertical then .inl (q hv.choose)
    else if hg : ∃ x, hV.gluePerm v = hG.vertical x then .inl (q hg.choose)
    else .inr ⟨hG.sideOf hv, (hG.sideOf_spec hv).1, (hfix hv hg).2⟩
  have φι : ∀ x, φ (hG.vertical x) = .inl (q x) := fun x => by
    have hv : hG.vertical x ∈ Set.range hG.vertical := ⟨x, rfl⟩
    simp only [φ, dif_pos hv]
    rw [hG.vertical_injective hv.choose_spec]
  have φglue : ∀ {v : V} {x}, v ∉ Set.range hG.vertical → hV.gluePerm v = hG.vertical x →
      φ v = .inl (q x) := fun {v x} hv hx => by
    have hg : ∃ x, hV.gluePerm v = hG.vertical x := ⟨x, hx⟩
    simp only [φ, dif_neg hv, dif_pos hg]
    rw [hG.vertical_injective (hg.choose_spec.symm.trans hx)]
  have φfree : ∀ {v : V} (hv : v ∉ Set.range hG.vertical)
      (hn : ¬ ∃ x, hV.gluePerm v = hG.vertical x),
      φ v = .inr ⟨hG.sideOf hv, (hG.sideOf_spec hv).1, (hfix hv hn).2⟩ := fun {v} hv hn => by
    simp only [φ, dif_neg hv, dif_neg hn]
  have qglue : ∀ x, q x = q (hG.glueStep x) := fun x =>
    Quotient.sound (circleSetoid_right hG.mateStep hG.glueStep x)
  have qmate : ∀ x, q x = q (hG.mateStep x) := fun x =>
    Quotient.sound (circleSetoid_left hG.mateStep hG.glueStep x)
  have hφ : circleSetoid hV.sidePerm hV.gluePerm ≤ Setoid.ker φ := by
    refine circleSetoid_le (fun v => ?_) fun v => ?_ <;> show φ v = φ _
    · by_cases hv : v ∈ Set.range hG.vertical
      · obtain ⟨x, rfl⟩ := hv
        rw [φι, show hV.sidePerm (hG.vertical x) = hG.vertical (hG.mateStep x) from
          hG.sidePerm_vertical h hV x, φι, ← qmate]
      · have hv' : hV.sidePerm v ∉ Set.range hG.vertical := fun e =>
          hv (hG.sidePerm_mem_range h hV v e)
        by_cases hg : ∃ x, hV.gluePerm v = hG.vertical x
        · obtain ⟨x, hx⟩ := hg
          rw [φglue hv hx, φglue hv' (hG.gluePerm_sidePerm h hV hv hx), ← qmate]
        · have hg' := hG.not_glued_sidePerm h hV hv hg
          rw [φfree hv hg, φfree hv' hg']
          exact congrArg Sum.inr (Subtype.ext (hG.sideOf_sidePerm hV hv hv').symm)
    · by_cases hv : v ∈ Set.range hG.vertical
      · obtain ⟨x, rfl⟩ := hv
        rw [φι]
        rcases hG.gluePerm_vertical_or hV x with e | e
        · rw [e, φι, ← qglue]
        · exact (φglue e (hG.gluePerm_gluePerm hV _)).symm
      · by_cases hg : ∃ x, hV.gluePerm v = hG.vertical x
        · obtain ⟨x, hx⟩ := hg
          rw [φglue hv hx, hx, φι]
        · rw [(hfix hv hg).1]
  have hcanon : ∀ v, (∃ x, φ v = .inl (q x) ∧
      circleSetoid hV.sidePerm hV.gluePerm v (hG.vertical x)) ∨
      ∃ i : L, φ v = .inr i ∧ circleSetoid hV.sidePerm hV.gluePerm v (w i) := by
    intro v
    by_cases hv : v ∈ Set.range hG.vertical
    · obtain ⟨x, rfl⟩ := hv
      exact .inl ⟨x, φι x, Setoid.refl' _ _⟩
    by_cases hg : ∃ x, hV.gluePerm v = hG.vertical x
    · obtain ⟨x, hx⟩ := hg
      exact .inl ⟨x, φglue hv hx, hx ▸ circleSetoid_right _ _ v⟩
    refine .inr ⟨_, φfree hv hg, ?_⟩
    obtain ⟨-, b, e⟩ := hG.sideOf_spec hv
    rcases hG.eq_or_eq_sidePerm hV e (hw ⟨_, (hG.sideOf_spec hv).1, (hfix hv hg).2⟩) with e' | e'
      <;> rw [e']
    exact circleSetoid_left _ _ v
  have hφw : ∀ i : L, φ (w i) = .inr i := by
    intro i
    have hv := hG.off_of_code (hw i)
    rw [φfree hv (hG.not_glued_of_lake hV i.2.1 i.2.2 (hw i))]
    exact congrArg Sum.inr (Subtype.ext (hG.sideOf_eq hv (hw i)))
  rw [← card_sidesInto_none rows (m.isInGroup group), numCircles, numCircles, ← Nat.card_sum]
  refine Nat.card_eq_of_bijective (Quotient.lift φ fun u v huv => hφ huv) ⟨?_, fun r => ?_⟩
  · intro p r e
    induction p using Quotient.inductionOn
    induction r using Quotient.inductionOn
    rename_i u v
    refine Quotient.sound ?_
    change φ u = φ v at e
    rcases hcanon u with ⟨x, hx, hux⟩ | ⟨i, hi, hui⟩ <;>
      rcases hcanon v with ⟨y, hy, hvy⟩ | ⟨k, hk, hvk⟩
    · exact Setoid.trans' _ hux (Setoid.trans' _
        (hG.circleSetoid_vertical h hV
          (Quotient.exact (Sum.inl.inj (hx.symm.trans (e.trans hy)))))
        (Setoid.symm' _ hvy))
    · simp [hx, hk] at e
    · simp [hi, hy] at e
    · obtain rfl : i = k := Sum.inr.inj (hi.symm.trans (e.trans hk))
      exact Setoid.trans' _ hui (Setoid.symm' _ hvk)
  · rcases r with p | i
    · induction p using Quotient.inductionOn with
      | h x => exact ⟨Quotient.mk _ (hG.vertical x), φι x⟩
    · exact ⟨Quotient.mk _ (w i), hφw i⟩

end IsGroupPart

end NormalSurfaces.Knottedness
