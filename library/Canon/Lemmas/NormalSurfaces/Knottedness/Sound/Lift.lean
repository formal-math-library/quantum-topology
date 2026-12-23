/-
A cochain of the complex from values of crossing the sheets.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Retract

/-!
# Gluing cochains

Suppose that a group receives that of the open complex and has a value of crossing each region of
the surface, inverse on the glued region and compatible along the inner edges with the paths on the
two sides. Then the two together make a cochain of the complex: the potentials on the edges and
corners are corrected where the surface is crossed.

## Main results

* `PatternedComplex.Sheets.IsProper.exists_cochain`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Sheets

open Equiv StateCircles

variable {C : PatternedComplex} {S : C.Sheets}

/-- One step along the darts of an edge of the open complex. -/
def ChainStep (S : C.Sheets) (x y : Fin C.size) : Prop :=
  S.unglue.kind x = .glued ∧ y = C.flip (S.unglue.glue x)

/-- The end of the darts of an edge of the open complex in the direction of the steps. -/
def IsChainTop (S : C.Sheets) (x e : Fin C.size) : Prop :=
  Relation.ReflTransGen S.ChainStep x e ∧ S.unglue.kind e ≠ .glued

/-- An edge has one end in each direction. -/
theorem IsChainTop.eq {x e e' : Fin C.size} (h : S.IsChainTop x e) (h' : S.IsChainTop x e') :
    e = e' := by
  obtain ⟨hx, he⟩ := h
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases h'.1.cases_head with e₁ | ⟨y, hy, -⟩
    · exact e₁
    · exact absurd hy.1 he
  | @head a b hab _ ih =>
    rcases h'.1.cases_head with rfl | ⟨y, hy, hye⟩
    · exact absurd hab.1 h'.2
    · rw [hy.2, ← hab.2] at hye
      exact ih ⟨hye, h'.2⟩

/-- A step does not change the end. -/
theorem isChainTop_step_iff {x y e : Fin C.size} (hxy : S.ChainStep x y) :
    S.IsChainTop x e ↔ S.IsChainTop y e := by
  refine ⟨fun h => ?_, fun h => ⟨.head hxy h.1, h.2⟩⟩
  rcases h.1.cases_head with rfl | ⟨z, hz, hze⟩
  · exact absurd hxy.1 h.2
  · rw [hz.2, ← hxy.2] at hze
    exact ⟨hze, h.2⟩

/-- A dart of the boundary is an end. -/
theorem isChainTop_self {e : Fin C.size} (he : S.unglue.kind e ≠ .glued) : S.IsChainTop e e :=
  ⟨.refl, he⟩

/-- From behind a dart of the boundary the steps lead to the other one. -/
theorem isChainTop_flip {d : Fin C.size} (hd : S.unglue.kind d ≠ .glued) :
    S.IsChainTop (C.flip d) (S.openMate d) := by
  refine ⟨?_, kind_boundaryMate_ne (C := S.unglue) hd⟩
  obtain ⟨x, hx, hxe⟩ := exists_apply_eq_chainEnd S.unglue.flip_flip S.unglue.flip_ne
    S.unglue.glue_glue (glue_eq_self_iff.2 hd)
    (P := fun x => Relation.ReflTransGen S.ChainStep (C.flip d) (C.flip x)) .refl
    fun x hx hne => .tail hx ⟨(S.unglue.glue_ne_iff _).1 hne, rfl⟩
  change Relation.ReflTransGen S.ChainStep (C.flip d)
    (chainEnd S.unglue.flip S.unglue.glue S.unglue.flip_flip S.unglue.flip_ne S.unglue.glue_glue d)
  rw [← hxe]
  exact hx

open scoped Classical in
/-- A value at the ends of the edges, carried along the darts of each edge. -/
noncomputable def alongChain {H : Type*} [One H] (S : C.Sheets) (E : Fin C.size → H)
    (x : Fin C.size) : H :=
  if h : ∃ e, S.IsChainTop x e then E h.choose else 1

/-- The carried value is that at the end. -/
theorem alongChain_eq {H : Type*} [One H] (E : Fin C.size → H) {x e : Fin C.size}
    (h : S.IsChainTop x e) : S.alongChain E x = E e := by
  rw [alongChain, dif_pos ⟨e, h⟩, (Exists.choose_spec (⟨e, h⟩ : ∃ e, S.IsChainTop x e)).eq h]

/-- The carried value is constant along a step. -/
theorem alongChain_step {H : Type*} [One H] (E : Fin C.size → H) {x y : Fin C.size}
    (hxy : S.ChainStep x y) : S.alongChain E x = S.alongChain E y := by
  by_cases h : ∃ e, S.IsChainTop x e
  · obtain ⟨e, he⟩ := h
    rw [alongChain_eq E he, alongChain_eq E ((isChainTop_step_iff hxy).1 he)]
  · rw [alongChain, dif_neg h, alongChain, dif_neg]
    exact fun ⟨e, he⟩ => h ⟨e, (isChainTop_step_iff hxy).2 he⟩

namespace IsProper

variable (hS : S.IsProper)
include hS

/-- Where an edge of the complex crosses the surface, it goes on to the old dart on the other
side. -/
theorem mem_openMate_glue_eq_false {d : Fin C.size} (hd : S.mem d = false)
    (he : S.mem (S.openMate d) = true) :
    S.mem (S.openMate (C.glue (S.openMate d))) = false := by
  rw [hS.mem_openMate_glue _ he, S.openMate_openMate, hd]

/-- The other dart of the complex at an edge that crosses the surface. -/
theorem boundaryMate_of_mem {d : Fin C.size} (hk : C.kind d ≠ .glued)
    (he : S.mem (S.openMate d) = true) :
    C.boundaryMate d = S.openMate (C.glue (S.openMate d)) := by
  have hd : S.mem d = false := by
    cases hd : S.mem d
    · rfl
    · exact absurd (S.kind_of_mem d hd) hk
  have hge : S.mem (C.glue (S.openMate d)) = true := (S.mem_glue _).trans he
  have hf := hS.mem_openMate_glue_eq_false hd he
  have hfk : C.kind (S.openMate (C.glue (S.openMate d))) ≠ .glued := by
    rw [hS.kind_mate _ hge hf]
    exact RegionKind.noConfusion
  refine ((eq_or_eq_boundaryMate hk hfk ?_).resolve_left fun h => ?_).symm
  · exact Setoid.trans' _
      (circleSetoid_le_of_unglue (circleSetoid_boundaryMate (C := S.unglue) d))
      (Setoid.trans' _ (circleSetoid_right C.flip C.glue (S.openMate d))
        (circleSetoid_le_of_unglue (circleSetoid_boundaryMate (C := S.unglue) _)))
  · have := congrArg S.openMate h
    rw [S.openMate_openMate] at this
    exact (C.glue_ne_iff _).2 (S.kind_of_mem _ he) this

/-- Turning where an edge crosses the surface. -/
theorem turn_of_mem {d : Fin C.size} (hk : C.kind d ≠ .glued)
    (he : S.mem (S.openMate d) = true) :
    C.turn d = S.openTurn (C.glue (S.openMate d)) := by
  rw [turn_apply, hS.boundaryMate_of_mem hk he, S.openTurn_apply]

omit hS in
/-- Corners linked along a run are on the surface together and round one vertex. -/
theorem of_run {u w : Fin C.size}
    (h : Relation.EqvGen (fun x y => S.mem x = true ∧ S.mem y = true ∧ y = S.openTurn x) u w) :
    (S.mem u = true ↔ S.mem w = true) ∧ S.openTurn.SameCycle u w := by
  induction h with
  | rel u w h => exact ⟨iff_of_true h.1 h.2.1, ⟨1, by rw [h.2.2]; simp⟩⟩
  | refl u => exact ⟨Iff.rfl, Perm.SameCycle.refl _ _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

/-- Round a vertex all corners on the surface are on one side. -/
theorem side_eq_of_sameCycle {x y : Fin C.size} (hx : S.mem x = true) (hy : S.mem y = true)
    (h : S.openTurn.SameCycle x y) : S.side x = S.side y := by
  have hstep : ∀ a, S.mem a = true → S.mem (S.openTurn a) = true →
      S.side (S.openTurn a) = S.side a := fun a ha hb => by
    rw [S.mem_openTurn] at hb
    rw [S.openTurn_apply, S.side_next _ (of_decide_eq_true hb), hS.side_mate a ha hb]
  induction hS.one_run x y hx hy h with
  | rel a b hab =>
    obtain ⟨ha, hb, rfl⟩ := hab
    exact (hstep a ha hb).symm
  | refl a => rfl
  | symm a b hab ih =>
    exact (ih hy hx (h.symm)).symm
  | trans a b c hab hbc ih₁ ih₂ =>
    exact (ih₁ hx ((of_run hab).1.1 hx) (of_run hab).2).trans
      (ih₂ ((of_run hbc).1.2 hy) hy (of_run hbc).2)

/-- A value on the surface that is constant along runs gives one at each vertex: that of its
corners on the side `false`, and one where there is none. -/
theorem exists_cycleValue {β : Type*} [One β] (κ : Fin C.size → β)
    (hκstep : ∀ x, S.mem x = true → S.mem (S.openTurn x) = true → κ (S.openTurn x) = κ x) :
    ∃ K : Fin C.size → β, (∀ x y, S.openTurn.SameCycle x y → K x = K y) ∧
      ∀ x, S.mem x = true → K x = if S.side x then 1 else κ x := by
  classical
  let K : Fin C.size → β := fun d =>
    if h : ∃ y, S.openTurn.SameCycle d y ∧ S.mem y = true ∧ S.side y = false then κ h.choose else 1
  have hκ : ∀ x y, S.mem x = true → S.mem y = true → S.openTurn.SameCycle x y → κ x = κ y := by
    intro x y hx hy h
    induction hS.one_run x y hx hy h with
    | rel a b hab =>
      obtain ⟨ha, hb, rfl⟩ := hab
      exact (hκstep a ha hb).symm
    | refl a => rfl
    | symm a b hab ih => exact (ih hy hx h.symm).symm
    | trans a b c hab hbc ih₁ ih₂ =>
      exact (ih₁ hx ((of_run hab).1.1 hx) (of_run hab).2).trans
        (ih₂ ((of_run hbc).1.2 hy) hy (of_run hbc).2)
  have hKcycle : ∀ x y, S.openTurn.SameCycle x y → K x = K y := by
    intro x y h
    by_cases hx : ∃ z, S.openTurn.SameCycle x z ∧ S.mem z = true ∧ S.side z = false
    · have hy : ∃ z, S.openTurn.SameCycle y z ∧ S.mem z = true ∧ S.side z = false :=
        hx.imp fun z hz => ⟨h.symm.trans hz.1, hz.2⟩
      simp only [K, dif_pos hx, dif_pos hy]
      exact hκ _ _ hx.choose_spec.2.1 hy.choose_spec.2.1
        (hx.choose_spec.1.symm.trans (h.trans hy.choose_spec.1))
    · simp only [K, dif_neg hx]
      rw [dif_neg]
      exact fun ⟨z, hz, hz'⟩ => hx ⟨z, h.trans hz, hz'⟩
  have hKmem : ∀ x, S.mem x = true → K x = if S.side x then 1 else κ x := by
    intro x hx
    cases hs : S.side x
    · have h : ∃ z, S.openTurn.SameCycle x z ∧ S.mem z = true ∧ S.side z = false :=
        ⟨x, Perm.SameCycle.refl _ _, hx, hs⟩
      simp only [K, dif_pos h, Bool.false_eq_true, ↓reduceIte]
      exact (hκ _ _ hx h.choose_spec.2.1 h.choose_spec.1).symm
    · simp only [K, ↓reduceIte]
      rw [dif_neg]
      rintro ⟨z, hxz, hz, hzs⟩
      rw [hS.side_eq_of_sameCycle hx hz hxz, hzs] at hs
      exact Bool.false_ne_true hs
  exact ⟨K, hKcycle, hKmem⟩

variable {H : Type*} [Group H]

/-- The correction along an edge where the surface is crossed. -/
private noncomputable def edgeFix (S : C.Sheets) (of : S.unglue.Pi →* H) (g : Fin C.size → H)
    (e : Fin C.size) : H :=
  if S.mem (S.openMate e) = true ∧ (S.mem e = true → S.side e = false) then
    (of (S.unglue.piCochain.edge (C.flip (S.openMate e))))⁻¹ * (g (C.glue (S.openMate e)))⁻¹ *
      of (S.unglue.piCochain.edge (C.glue (S.openMate e)))
  else 1

/-- The correction at a corner of the surface. -/
private noncomputable def cornerFix (S : C.Sheets) (of : S.unglue.Pi →* H) (g : Fin C.size → H)
    (y : Fin C.size) : H :=
  (of (S.unglue.piCochain.corner y))⁻¹ * g y *
    of (S.unglue.piCochain.corner (mirrorDart (C := C) y))

omit hS in
/-- The crossings of the open complex from its corners. -/
private theorem map_crossing (of : S.unglue.Pi →* H) (d : Fin C.size) :
    of (S.unglue.crossing S.unglue.piCochain.corner d) =
      of (S.unglue.piCochain.corner d) *
        (of (S.unglue.piCochain.corner (S.openTurn d)))⁻¹ := by
  change of (S.unglue.piCochain.corner d *
    (S.unglue.piCochain.corner (S.openTurn d))⁻¹) = _
  rw [map_mul, map_inv]

omit hS in
/-- The crossings of the open complex from its edges. -/
private theorem map_edge (of : S.unglue.Pi →* H) {d : Fin C.size}
    (hd : S.unglue.kind d ≠ .glued) :
    of (S.unglue.piCochain.edge (C.flip d)) *
        (of (S.unglue.piCochain.edge (S.openMate d)))⁻¹ =
      of (S.unglue.crossing S.unglue.piCochain.corner d) := by
  rw [← map_inv, ← map_mul]
  exact congrArg of (S.unglue.piCochain.edge_corner d hd)

/-- The corrections at corners agree along runs. -/
private theorem cornerFix_openTurn (of : S.unglue.Pi →* H) (g : Fin C.size → H)
    (hnext : ∀ d, S.mem d = true → g (C.next d) = g d)
    (hcross : ∀ d, S.mem d = true → S.mem (S.openMate d) = true →
      of (S.unglue.crossing S.unglue.piCochain.corner d) * g (S.openMate d) =
        g d * of (S.unglue.crossing S.unglue.piCochain.corner (C.glue d)))
    {x : Fin C.size} (hx : S.mem x = true) (hy : S.mem (S.openTurn x) = true) :
    cornerFix S of g (S.openTurn x) = cornerFix S of g x := by
  have hx' : S.mem (S.openMate x) = true := (S.mem_openTurn x).symm.trans hy
  set q := S.unglue.piCochain.corner with hq
  set v := S.unglue.crossing q
  have hqv : ∀ d, of (v d) = of (q d) * (of (q (S.openTurn d)))⁻¹ := map_crossing of
  have key := hcross x hx hx'
  have hg : g (S.openTurn x) = g (S.openMate x) := by rw [S.openTurn_apply, hnext _ hx']
  have hm : mirrorDart (C := C) (S.openTurn x) = C.glue (S.openMate x) := by
    rw [S.openTurn_apply, S.mirrorDart_next hx']
  have hgx : S.mem (C.glue x) = true := (S.mem_glue x).trans hx
  have hgx' : S.mem (S.openMate (C.glue x)) = true := (hS.mem_openMate_glue x hx).trans hx'
  have hv' : v (C.glue x) = (v (S.openMate (C.glue x)))⁻¹ :=
    eq_inv_of_mul_eq_one_right
      (S.unglue.piCochain.crossing_mate (S.kind_unglue_ne_glued hgx))
  rw [hv', map_inv, hqv x, hqv (S.openMate (C.glue x)), S.openTurn_apply (S.openMate _),
    S.openMate_openMate, hS.mate_glue x hx hx'] at key
  simp only [cornerFix, ← hq, hg, hm]

  calc (of (q (S.openTurn x)))⁻¹ * g (S.openMate x) * of (q (C.glue (S.openMate x)))
      = (of (q x))⁻¹ * (of (q x) * (of (q (S.openTurn x)))⁻¹ * g (S.openMate x)) *
        of (q (C.glue (S.openMate x))) := by group
    _ = _ := by rw [key]; simp only [mirrorDart]; group

/-- The crossings with the corrections at corners. -/
private theorem crossing_fix (of : S.unglue.Pi →* H) (g : Fin C.size → H)
    (hnext : ∀ d, S.mem d = true → g (C.next d) = g d)
    (hglue : ∀ d, S.mem d = true → g (C.glue d) = (g d)⁻¹) {K : Fin C.size → H}
    (hKcycle : ∀ x y, S.openTurn.SameCycle x y → K x = K y)
    (hKmem : ∀ x, S.mem x = true → K x = if S.side x then 1 else cornerFix S of g x)
    {d : Fin C.size} (hk : C.kind d ≠ .glued) :
    C.crossing (fun z => of (S.unglue.piCochain.corner z) * K z) d =
      of (S.unglue.crossing S.unglue.piCochain.corner d) *
        if S.mem (S.openMate d) then g (S.openMate d) *
          of (S.unglue.crossing S.unglue.piCochain.corner (C.glue (S.openMate d))) else 1 := by
  set q := S.unglue.piCochain.corner with hq
  set v := S.unglue.crossing q
  have hqv : ∀ d, of (v d) = of (q d) * (of (q (S.openTurn d)))⁻¹ := map_crossing of
  have hd : S.mem d = false := by
    cases hd : S.mem d
    · rfl
    · exact absurd (S.kind_of_mem d hd) hk
  cases he : S.mem (S.openMate d)
  · have hold : S.IsOld d := ⟨hd, he, hk⟩
    change of (q d) * K d * (of (q (C.turn d)) * K (C.turn d))⁻¹ = of (v d) * _
    rw [hold.turn_eq, ← hKcycle d (S.openTurn d) ⟨1, by simp⟩, hqv d]
    simp only [Bool.false_eq_true, ↓reduceIte]
    group
  · change of (q d) * K d * (of (q (C.turn d)) * K (C.turn d))⁻¹ = of (v d) * _
    set e := S.openMate d with hedef
    have hge : S.mem (C.glue e) = true := (S.mem_glue e).trans he
    have hne : S.mem (C.next e) = true := (S.mem_next e).trans he
    have hm₁ : mirrorDart (C := C) (C.next e) = C.glue e := S.mirrorDart_next he
    have hm₂ : mirrorDart (C := C) (C.glue e) = C.next e := by rw [mirrorDart, C.glue_glue]
    have hturn : S.openTurn d = C.next e := S.openTurn_apply d
    have hKd : K d = K (C.next e) := hKcycle d _ ⟨1, by rw [← hturn]; simp⟩
    have hKt : K (S.openTurn (C.glue e)) = K (C.glue e) :=
      (hKcycle (C.glue e) _ ⟨1, by simp⟩).symm
    rw [hS.turn_of_mem hk he, ← hedef, hKd, hKt, hKmem _ hne, hKmem _ hge,
      S.side_next e (of_decide_eq_true he), S.side_glue e (of_decide_eq_true he), hqv d,
      hqv (C.glue e), hturn]
    cases hs : S.side e <;>
      simp only [cornerFix, ← hq, hm₁, hm₂, hnext e he, hglue e he, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] <;>
      group

/-- Along an edge the corrected potentials change by the regions crossed. -/
private theorem edgeFix_step (of : S.unglue.Pi →* H) (g : Fin C.size → H)
    (hglue : ∀ d, S.mem d = true → g (C.glue d) = (g d)⁻¹)
    (hcross : ∀ d, S.mem d = true → S.mem (S.openMate d) = true →
      of (S.unglue.crossing S.unglue.piCochain.corner d) * g (S.openMate d) =
        g d * of (S.unglue.crossing S.unglue.piCochain.corner (C.glue d)))
    {z : Fin C.size} (hk : C.kind z = .glued) :
    of (S.unglue.piCochain.edge z) * S.alongChain (edgeFix S of g) z =
      (if S.mem z then g z else of (S.unglue.piCochain.cross z)) *
        (of (S.unglue.piCochain.edge (C.flip (C.glue z))) *
          S.alongChain (edgeFix S of g) (C.flip (C.glue z))) := by
  set q := S.unglue.piCochain.corner with hq
  set v := S.unglue.crossing q
  set ed : Fin C.size → H := fun z => of (S.unglue.piCochain.edge z)
  have hed : ∀ z, of (S.unglue.piCochain.edge z) = ed z := fun _ => rfl
  set E := edgeFix S of g with hE
  have hev : ∀ d, S.unglue.kind d ≠ .glued →
      ed (C.flip d) * (ed (S.openMate d))⁻¹ = of (v d) := fun d hd => map_edge of hd
  by_cases hz : S.mem z = true
  · simp only [hz, ↓reduceIte]
    set w := C.glue z with hwdef
    have hw : S.mem w = true := (S.mem_glue z).trans hz
    have hz₂ := hS.mem_openMate_glue z hz
    have hwk := S.kind_unglue_ne_glued hw
    rw [alongChain_eq E (isChainTop_self (S.kind_unglue_ne_glued hz)),
      alongChain_eq E (isChainTop_flip hwk)]
    have hb : C.glue w = z := C.glue_glue z
    cases hze : S.mem (S.openMate z)
    · have h₂ : S.mem (S.openMate w) = false := hz₂.trans hze
      simp only [hE, edgeFix, hed, hze, h₂, S.openMate_openMate, hw, hb,
        Bool.false_eq_true, false_and,
        false_implies, and_self, ↓reduceIte]
      group
    · have h₂ : S.mem (S.openMate w) = true := hz₂.trans hze
      have hwz : S.side (S.openMate w) = S.side w := hS.side_mate w hw h₂
      have hsw : S.side w = !S.side z := S.side_glue z (of_decide_eq_true hz)
      simp only [hE, edgeFix, hed, hze, h₂, S.openMate_openMate, hw, hz, hb, hwz, hsw,
        true_and, forall_const]
      cases hs : S.side z
      · simp only [↓reduceIte, Bool.not_false, Bool.true_eq_false]
        set z' := S.openMate z with hz'def
        have key := hcross z hz hze
        have h₁ := hev z' (S.kind_unglue_ne_glued hze)
        have h₂' := hev w hwk
        rw [hS.mate_glue z hz hze] at h₂'
        rw [S.openMate_openMate] at h₁
        have hvinv : v z' = (v z)⁻¹ :=
          eq_inv_of_mul_eq_one_left
            (S.unglue.piCochain.crossing_mate (S.kind_unglue_ne_glued hz))
        rw [hvinv, map_inv] at h₁
        rw [hglue z' hze, mul_one]
        calc ed z * ((ed (C.flip z'))⁻¹ * (g z')⁻¹⁻¹ * ed (C.glue z'))
            = (ed (C.flip z') * (ed z)⁻¹)⁻¹ * g z' * ed (C.glue z') := by group
          _ = g z * (ed (C.flip w) * (ed (C.glue z'))⁻¹) * ed (C.glue z') := by
            rw [h₁, inv_inv, h₂', key]
          _ = _ := by group
      · simp only [↓reduceIte, Bool.not_true, Bool.true_eq_false]
        group
  · rw [Bool.not_eq_true] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hkD : S.unglue.kind z = .glued := (S.kind_of_not_mem hz).trans hk
    rw [← alongChain_step E (x := z) (y := C.flip (C.glue z))
      ⟨hkD, by rw [S.glue_of_not_mem hz]⟩]
    have := congrArg of (S.unglue.piCochain.edge_step z hkD)
    rw [map_mul, S.glue_of_not_mem hz] at this
    rw [← mul_assoc]
    exact congrArg (· * _) this

/-- Round a vertex the corrected potentials change by the crossings. -/
private theorem edgeFix_corner (of : S.unglue.Pi →* H) (g : Fin C.size → H)
    {d : Fin C.size} (hk : C.kind d ≠ .glued) {x : H}
    (hx : x = of (S.unglue.crossing S.unglue.piCochain.corner d) *
      if S.mem (S.openMate d) then g (S.openMate d) *
        of (S.unglue.crossing S.unglue.piCochain.corner (C.glue (S.openMate d))) else 1) :
    of (S.unglue.piCochain.edge (C.flip d)) * S.alongChain (edgeFix S of g) (C.flip d) *
      (of (S.unglue.piCochain.edge (C.boundaryMate d)) *
        S.alongChain (edgeFix S of g) (C.boundaryMate d))⁻¹ = x := by
  set q := S.unglue.piCochain.corner with hq
  set v := S.unglue.crossing q
  set ed : Fin C.size → H := fun z => of (S.unglue.piCochain.edge z)
  have hed : ∀ z, of (S.unglue.piCochain.edge z) = ed z := fun _ => rfl
  set E := edgeFix S of g with hE
  have hev : ∀ d, S.unglue.kind d ≠ .glued →
      ed (C.flip d) * (ed (S.openMate d))⁻¹ = of (v d) := fun d hd => map_edge of hd
  have hd : S.mem d = false := by
    cases hd : S.mem d
    · rfl
    · exact absurd (S.kind_of_mem d hd) hk
  have hkD : S.unglue.kind d ≠ .glued := by rwa [S.kind_of_not_mem hd]
  rw [alongChain_eq E (isChainTop_flip hkD)]
  cases he : S.mem (S.openMate d)
  · have hold : S.IsOld d := ⟨hd, he, hk⟩
    rw [hold.boundaryMate_eq,
      alongChain_eq E (isChainTop_self (e := S.openMate d)
        (kind_boundaryMate_ne (C := S.unglue) hkD)), hx]
    simp only [he, Bool.false_eq_true, ↓reduceIte]
    calc _ = ed (C.flip d) * (ed (S.openMate d))⁻¹ := by simp only [hed]; group
      _ = of (v d) := hev d hkD
      _ = _ := (mul_one _).symm
  · set e := S.openMate d with hedef
    have hge : S.mem (C.glue e) = true := (S.mem_glue e).trans he
    have hf : S.mem (S.openMate (C.glue e)) = false := hS.mem_openMate_glue_eq_false hd he
    rw [hS.boundaryMate_of_mem hk he,
      alongChain_eq E (isChainTop_self (e := S.openMate (C.glue e))
        (kind_boundaryMate_ne (C := S.unglue) (S.kind_unglue_ne_glued hge))), hx]
    have hEe : E e = 1 := by
      simp only [hE, edgeFix]
      rw [if_neg]
      simp [e, S.openMate_openMate, hd]
    have hEf : E (S.openMate (C.glue e)) =
        (ed (C.flip (C.glue e)))⁻¹ * (g e)⁻¹ * ed e := by
      simp [hE, edgeFix, hed, S.openMate_openMate, hge, hf, C.glue_glue]
    rw [hEe, hEf, ← hedef]
    simp only [he, ↓reduceIte]
    simp only [hed]
    calc _ = (ed (C.flip d) * (ed e)⁻¹) * g e *
          (ed (C.flip (C.glue e)) * (ed (S.openMate (C.glue e)))⁻¹) := by group
      _ = _ := by rw [hev (C.glue e) (S.kind_unglue_ne_glued hge), hev d hkD, mul_assoc]


/-- **Gluing cochains**: values of crossing the surface that agree along the inner edges make the
universal cochain of the open complex into one of the complex. -/
theorem exists_cochain (of : S.unglue.Pi →* H) (g : Fin C.size → H)
    (hnext : ∀ d, S.mem d = true → g (C.next d) = g d)
    (hglue : ∀ d, S.mem d = true → g (C.glue d) = (g d)⁻¹)
    (hcross : ∀ d, S.mem d = true → S.mem (S.openMate d) = true →
      of (S.unglue.crossing S.unglue.piCochain.corner d) * g (S.openMate d) =
        g d * of (S.unglue.crossing S.unglue.piCochain.corner (C.glue d))) :
    ∃ c : C.Cochain H, ∀ d, C.kind d ≠ .glued →
      C.crossing c.corner d = of (S.unglue.crossing S.unglue.piCochain.corner d) *
        if S.mem (S.openMate d) then g (S.openMate d) *
          of (S.unglue.crossing S.unglue.piCochain.corner (C.glue (S.openMate d)))
        else 1 := by
  classical
  obtain ⟨K, hKcycle, hKmem⟩ := hS.exists_cycleValue (cornerFix S of g)
    fun _ => hS.cornerFix_openTurn of g hnext hcross
  have hcr := fun d hk => hS.crossing_fix of g hnext hglue hKcycle hKmem (d := d) hk
  refine ⟨{
    cross := fun d => if S.mem d then g d else of (S.unglue.piCochain.cross d)
    edge := fun z => of (S.unglue.piCochain.edge z) * S.alongChain (edgeFix S of g) z
    corner := fun d => of (S.unglue.piCochain.corner d) * K d
    cross_next := ?_
    cross_glue := ?_
    edge_step := fun _ hk => hS.edgeFix_step of g hglue hcross hk
    edge_corner := fun d hk => hS.edgeFix_corner of g hk (hcr d hk) }, hcr⟩
  · intro d
    by_cases hd : S.mem d = true
    · simp only [hd, (S.mem_next d).trans hd, ↓reduceIte, hnext d hd]
    · rw [Bool.not_eq_true] at hd
      simp only [hd, (S.mem_next d).trans hd, Bool.false_eq_true, ↓reduceIte]
      exact congrArg of (S.unglue.piCochain.cross_next d)
  · intro d hk
    by_cases hd : S.mem d = true
    · simp only [hd, (S.mem_glue d).trans hd, ↓reduceIte, hglue d hd, inv_mul_cancel]
    · rw [Bool.not_eq_true] at hd
      simp only [hd, (S.mem_glue d).trans hd, Bool.false_eq_true, ↓reduceIte, ← map_mul]
      rw [← map_one of]
      have := S.unglue.piCochain.cross_glue d ((S.kind_of_not_mem hd).trans hk)
      rw [S.glue_of_not_mem hd] at this
      exact congrArg of this

end IsProper

end NormalSurfaces.Knottedness.PatternedComplex.Sheets
