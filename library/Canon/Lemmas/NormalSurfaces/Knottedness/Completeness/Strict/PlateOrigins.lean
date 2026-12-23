/-
The darts with plates that the darts of a purged complex come from.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.PurgeCells
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.Measure

/-!
# The darts with plates of a purged complex

Each dart of a purged complex has a dart of the complex with plates under it.  On glued darts this
is one to one and commutes with the maps of the complex, and the glued sides of a plate follow one
another as long as no bridge beyond them is lost.

## Main definitions

* `PatternedComplex.plateOrigin`.

## Main results

* `PatternedComplex.IsCollapseList.exists_recordBlocks`.
* `PatternedComplex.eqvGen_gluedStep_of_plate`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function Finset StateCircles

open scoped Classical

variable {X : PatternedComplex}

/-- A bridge glued to one that is not opened is not opened. -/
theorem openBridge_ne_true_of_glue {d : Fin X.size} (hd : X.kind d = .glued)
    (hf : X.kind (X.flip (X.glue d)) = .glued) (h : ¬ X.openBridge (X.glue d) = true) :
    ¬ X.openBridge d = true := fun ho => h <| by
  simp only [openBridge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ho ⊢
  obtain ⟨⟨-, hm⟩, z, hz, hk⟩ := ho
  exact ⟨⟨⟨(X.kind_glue d).trans hd, hf⟩, (X.mark_glue d).trans hm⟩, z,
    Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right _ _ d)) hz, hk⟩

/-- Each side of the plates is numbered with the chain of a record of the list, one record for
each plate. -/
theorem IsCollapseList.exists_recordBlocks {V : Finset (Fin X.size)} {rs : List X.CapRecord}
    (hrs : X.IsCollapseList V rs) {D : X.PlateData}
    (hplates : D.IsPlateOf (X.keptDarts rs) (X.receivedPlates rs)) :
    ∃ (rec : Fin D.sides → X.CapRecord)
      (f : ∀ i, Fin ((rec i).out.length + (rec i).lakes.1) → Fin D.sides),
      (∀ i, rec i ∈ rs) ∧ (∀ i k, D.side (f i k) = ((rec i).out.map X.glue)[(k : ℕ)]?) ∧
      (∀ i k, D.succ (f i k) =
        f i ⟨(k.1 + 1) % ((rec i).out.length + (rec i).lakes.1), Nat.mod_lt _ k.pos⟩) ∧
      (∀ i j, D.succ.SameCycle i j ↔ ∃ k, f i k = j) ∧
      (∀ i, ∃ k, D.succ.SameCycle i k ∧ ∃ o ∈ (rec i).out, D.side k = some (X.glue o)) ∧
      (∀ i k c, D.succ.SameCycle i k → D.side k = some c → ∃ o ∈ (rec i).out, c = X.glue o) ∧
      ∀ i k, D.succ.SameCycle i k → rec i = rec k := by
  have hblock : ∀ i : Fin D.sides, ∃ r ∈ rs,
      ∃ f : Fin (r.out.length + r.lakes.1) → Fin D.sides,
      (∀ k, D.side (f k) = (r.out.map X.glue)[(k : ℕ)]?) ∧
      (∀ k, D.succ (f k) = f ⟨(k.1 + 1) % (r.out.length + r.lakes.1), Nat.mod_lt _ k.pos⟩) ∧
      ∀ j, D.succ.SameCycle i j ↔ ∃ k, f k = j := fun i => by
    obtain ⟨p, hp, f, hside, hsucc, hcyc⟩ := hplates.exists_block_sides i
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    have hlen : r.out.length + r.lakes.1 = (r.out.map X.glue).length + r.lakes.1 := by simp
    refine ⟨r, hr, f ∘ Fin.cast hlen, fun k => hside _, fun k => ?_, fun j => ?_⟩
    · rw [Function.comp_apply, hsucc]
      exact congrArg f (Fin.ext (by simp))
    · rw [hcyc]
      exact ⟨fun ⟨k, hk⟩ => ⟨Fin.cast hlen.symm k, hk⟩, fun ⟨k, hk⟩ => ⟨_, hk⟩⟩
  choose rec hrecmem f hside hsucc hcyc using hblock
  have hone : ∀ i, ∃ k, D.succ.SameCycle i k ∧ ∃ o ∈ (rec i).out,
      D.side k = some (X.glue o) := fun i => by
    obtain ⟨o, ho⟩ : ∃ o, o ∈ (rec i).out := List.exists_mem_of_ne_nil _ fun e => by
      have := hrs.receiver _ (hrecmem i)
      simp [CapRecord.isInto, CapRecord.receiver, e] at this
    obtain ⟨m, hm', rfl⟩ := List.mem_iff_getElem.1 ho
    exact ⟨f i ⟨m, by omega⟩, (hcyc i _).2 ⟨_, rfl⟩, _, ho, by rw [hside]; simp [hm']⟩
  have hrecof : ∀ i k c, D.succ.SameCycle i k → D.side k = some c →
      ∃ o ∈ (rec i).out, c = X.glue o := fun i k c hik hc' => by
    obtain ⟨m, rfl⟩ := (hcyc i k).1 hik
    rw [hside] at hc'
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hc')
    exact ⟨o, ho, rfl⟩
  have hreccycle : ∀ i k, D.succ.SameCycle i k → rec i = rec k := fun i k hik => by
    obtain ⟨k₀, hk₀, o, ho, hs₀⟩ := hone i
    obtain ⟨o', ho', e⟩ := hrecof k k₀ _ (hik.symm.trans hk₀) hs₀
    by_contra hne
    have : Std.Symm fun r s : X.CapRecord => Disjoint r.node s.node := ⟨fun _ _ h => h.symm⟩
    exact disjoint_left.1 (hrs.disjoint.forall (hrecmem i) (hrecmem k) hne)
      (hrs.out_mem _ (hrecmem i) o ho).1
      (X.glue.injective e.symm ▸ (hrs.out_mem _ (hrecmem k) o' ho').1)
  exact ⟨rec, f, hrecmem, hside, hsucc, hcyc, hone, hrecof, hreccycle⟩

section Origins

variable {D : X.PlateData} {W : Finset (Fin (X.plated D).size)}
  {hW : (X.plated D).IsUngluable W} {L : List (Fin ((X.plated D).unglue hW).size)}
  (hL : ((X.plated D).unglue hW).IsClosedList L)
  (hE : (((X.plated D).unglue hW).restrict L hL).IsTruncatable
    (openBridge (((X.plated D).unglue hW).restrict L hL)))

/-- The dart with plates of a dart of the purged complex. -/
noncomputable def plateOrigin (e : Fin (truncateSeamed hE).size) : D.PlateDart :=
  D.dartNumber.symm (L.get (truncOrigin ((truncEquiv _).symm e)))

/-- The number of that dart. -/
theorem dartNumber_plateOrigin (e : Fin (truncateSeamed hE).size) :
    D.dartNumber (plateOrigin hL hE e) = L.get (truncOrigin ((truncEquiv _).symm e)) :=
  D.dartNumber.apply_symm_apply _

/-- An old dart keeps its number. -/
theorem dartNumber_plateOrigin_old (x : Fin (((X.plated D).unglue hW).restrict L hL).size) :
    D.dartNumber (plateOrigin hL hE (truncEquiv _ (.old x))) = L.get x :=
  (dartNumber_plateOrigin hL hE _).trans (by rw [Equiv.symm_apply_apply]; rfl)

/-- A glued dart of the purged complex is an old one, away from the regions unglued. -/
theorem glued_purged_spec {e : Fin (truncateSeamed hE).size}
    (he : (truncateSeamed hE).kind e = .glued) :
    let Y := ((X.plated D).unglue hW).restrict L hL
    let x : Fin Y.size := truncOrigin ((truncEquiv _).symm e)
    e = truncEquiv _ (.old x) ∧ L.get x ∉ W ∧ (X.plated D).kind (L.get x) = .glued ∧
      (truncateSeamed hE).next e = truncEquiv _ (.old (Y.next x)) ∧
      (truncateSeamed hE).glue e = truncEquiv _ (.old (Y.glue x)) ∧
      ((truncateSeamed hE).kind ((truncateSeamed hE).flip e) = .glued ↔
        ¬ Y.openBridge x = true ∧ Y.kind (Y.flip x) = .glued) ∧
      (¬ Y.openBridge x = true →
        (truncateSeamed hE).flip e = truncEquiv _ (.old (Y.flip x))) := by
  intro Y x
  obtain ⟨y, rfl, hy, h₁, h₂, h₃, h₄⟩ := exists_old_of_glued_truncate hE he
  have hxy : x = y := congrArg truncOrigin ((truncEquiv Y.openBridge).symm_apply_apply (.old y))
  rw [hxy]
  change ((X.plated D).unglue hW).kind (L.get y) = .glued at hy
  by_cases hy' : L.get y ∈ W
  · rw [kind_unglue_of_mem hW hy'] at hy
    cases hy
  · exact ⟨rfl, hy', (kind_unglue_of_not_mem hW hy').symm.trans hy, h₁, h₂, h₃, h₄⟩

/-- Glued darts come one to one. -/
theorem plateOrigin_inj {e e' : Fin (truncateSeamed hE).size}
    (he : (truncateSeamed hE).kind e = .glued) (he' : (truncateSeamed hE).kind e' = .glued)
    (h : plateOrigin hL hE e = plateOrigin hL hE e') : e = e' := by
  rw [(glued_purged_spec hL hE he).1, (glued_purged_spec hL hE he').1,
    hL.get_injective ((dartNumber_plateOrigin hL hE e).symm.trans
      (h ▸ dartNumber_plateOrigin hL hE e'))]

/-- The rims are kept. -/
theorem plateOrigin_next {e : Fin (truncateSeamed hE).size}
    (he : (truncateSeamed hE).kind e = .glued) :
    plateOrigin hL hE ((truncateSeamed hE).next e) = D.plateNext (plateOrigin hL hE e) := by
  obtain ⟨-, -, -, h₁, -⟩ := glued_purged_spec hL hE he
  apply D.dartNumber.injective
  rw [h₁, dartNumber_plateOrigin_old, ← PlateData.plated_next_apply, dartNumber_plateOrigin,
    next_apply]
  exact (get_restrict_rot hL _).trans (congrArg _ (get_restrict_flip hL _))

/-- An edge between glued regions is kept. -/
theorem plateOrigin_flip {e : Fin (truncateSeamed hE).size}
    (he : (truncateSeamed hE).kind e = .glued)
    (he' : (truncateSeamed hE).kind ((truncateSeamed hE).flip e) = .glued) :
    plateOrigin hL hE ((truncateSeamed hE).flip e) = D.plateFlip (plateOrigin hL hE e) := by
  obtain ⟨-, -, -, -, -, h₃, h₄⟩ := glued_purged_spec hL hE he
  apply D.dartNumber.injective
  rw [h₄ (h₃.1 he').1, dartNumber_plateOrigin_old, ← PlateData.plated_flip_apply,
    dartNumber_plateOrigin]
  exact get_restrict_flip hL _

/-- The gluing is kept. -/
theorem plateOrigin_glue {e : Fin (truncateSeamed hE).size}
    (he : (truncateSeamed hE).kind e = .glued) :
    plateOrigin hL hE ((truncateSeamed hE).glue e) = D.plateGlue (plateOrigin hL hE e) := by
  obtain ⟨-, hW', -, -, h₂, -⟩ := glued_purged_spec hL hE he
  apply D.dartNumber.injective
  rw [h₂, dartNumber_plateOrigin_old, ← PlateData.plated_glue_apply, dartNumber_plateOrigin]
  exact (get_restrict_glue hL _).trans ((glue_unglue hW _).trans (if_neg hW'))

/-- The origin of a glued dart is glued. -/
theorem plateKind_plateOrigin {e : Fin (truncateSeamed hE).size}
    (he : (truncateSeamed hE).kind e = .glued) :
    D.plateKind (plateOrigin hL hE e) = .glued := by
  obtain ⟨-, -, hk, -⟩ := glued_purged_spec hL hE he
  rwa [← dartNumber_plateOrigin hL hE, PlateData.plated_kind_apply] at hk

/-- A side of a plate without a receiver in the product part is left, glued as it was. -/
theorem exists_plateOrigin_side {V : Finset (Fin X.size)} (hV : X.IsProductSet V)
    (hWmem : ∀ d, d ∈ W ↔ (X.plated D).kind d = .glued ∧
      ¬ (d ∈ (X.plated D).productDarts
          ((D.verticals V (X.productDarts V)).map D.dartNumber.toEmbedding) ↔
        (X.plated D).glue d ∈ (X.plated D).productDarts
          ((D.verticals V (X.productDarts V)).map D.dartNumber.toEmbedding)))
    (hLmem : ∀ d, d ∈ L ↔ d ∉ (X.plated D).productDarts
      ((D.verticals V (X.productDarts V)).map D.dartNumber.toEmbedding))
    {k : Fin D.sides} {d : Fin X.size} (j : Fin 4)
    (hrecout : ∀ k' d', D.succ.SameCycle k k' → D.side k' = some d' → d' ∉ X.productDarts V)
    (hd : D.side k = some d) :
    D.dartNumber (.side (k, j)) ∉ W ∧
      (X.plated D).kind (D.dartNumber (.side (k, j))) = .glued ∧
      ∃ a, (truncateSeamed hE).kind a = .glued ∧ plateOrigin hL hE a = .side (k, j) := by
  let Y := ((X.plated D).unglue hW).restrict L hL
  have hcor : D.IsCorner (k, j) (X.next^[(j : ℕ)] d) := ⟨d, hd, rfl⟩
  have hk₀ : (X.plated D).kind (D.dartNumber (.side (k, j))) = .glued := by
    rw [PlateData.plated_kind_apply]
    exact D.plateKind_side hcor
  have hsideout : D.dartNumber (.side (k, j)) ∉ (X.plated D).productDarts
      ((D.verticals V (X.productDarts V)).map D.dartNumber.toEmbedding) := fun hp => by
    obtain ⟨k', hkk', d', hd', hp'⟩ := (D.mem_productDarts_side _ k (.inl ⟨j, rfl⟩)).1 hp
    exact hrecout k' d' hkk' hd' hp'
  have hW' : D.dartNumber (.side (k, j)) ∉ W := fun hw => ((hWmem _).1 hw).2
    (iff_of_false hsideout (by
      rw [PlateData.plated_glue_apply, D.plateGlue_side hcor]
      exact fun hp => hrecout k d (Perm.SameCycle.refl _ _) hd
        ((hV.iterate_next_mem_productDarts_iff d j).1 ((D.mem_productDarts_old _).1 hp))))
  let y := hL.placeEquiv ⟨_, (hLmem (D.dartNumber (.side (k, j)))).2 hsideout⟩
  have hy : L.get y = D.dartNumber (.side (k, j)) := hL.get_placeEquiv _
  refine ⟨hW', hk₀, truncEquiv Y.openBridge (.old y), ?_, D.dartNumber.injective ?_⟩
  · change truncKind ((truncEquiv Y.openBridge).symm (truncEquiv Y.openBridge (.old y))) =
      .glued
    rw [Equiv.symm_apply_apply]
    change ((X.plated D).unglue hW).kind (L.get y) = .glued
    rw [hy, kind_unglue_of_not_mem hW hW', hk₀]
  · exact (dartNumber_plateOrigin_old hL hE y).trans hy

/-- The glued darts from one side of a plate are joined along their region. -/
theorem eqvGen_gluedStep_of_side {a b : Fin (truncateSeamed hE).size} {k : Fin D.sides}
    {j j' : Fin 4} (hka : (truncateSeamed hE).kind a = .glued)
    (hkb : (truncateSeamed hE).kind b = .glued) (ha : plateOrigin hL hE a = .side (k, j))
    (hb : plateOrigin hL hE b = .side (k, j')) :
    Relation.EqvGen (truncateSeamed hE).GluedStep a b := by
  have key : ∀ n : ℕ, Relation.EqvGen (truncateSeamed hE).GluedStep a
        ((truncateSeamed hE).next^[n] a) ∧
      (truncateSeamed hE).kind ((truncateSeamed hE).next^[n] a) = .glued ∧
      plateOrigin hL hE ((truncateSeamed hE).next^[n] a) = D.plateNext^[n] (.side (k, j)) := by
    intro n
    induction n with
    | zero => exact ⟨.refl _, hka, ha⟩
    | succ n ih =>
      obtain ⟨ih₁, ih₂, ih₃⟩ := ih
      rw [iterate_succ_apply', iterate_succ_apply']
      have hkn : (truncateSeamed hE).kind ((truncateSeamed hE).next
          ((truncateSeamed hE).next^[n] a)) = .glued :=
        ((truncateSeamed hE).kind_next _).trans ih₂
      exact ⟨.trans _ _ _ ih₁ (.rel _ _ ⟨ih₂, hkn, .inl rfl⟩), hkn,
        (plateOrigin_next hL hE ih₂).trans (congrArg _ ih₃)⟩
  obtain ⟨n, hn⟩ : ∃ n, D.plateNext^[n] (.side (k, j)) = .side (k, j') :=
    ⟨(j - j').1, by fin_cases j <;> fin_cases j' <;> rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := key n
  exact plateOrigin_inj hL hE hkb h₂ (hb.trans (h₃.trans hn).symm) ▸ h₁

/-- Where no bridge beyond a plate is lost, the bridge from a glued side is glued and leads to the
next side. -/
theorem plateOrigin_flip_of_next_side {V : Finset (Fin X.size)} (hV : X.IsProductSet V)
    (hfit : D.IsFitting)
    (hWmem : ∀ d, d ∈ W ↔ (X.plated D).kind d = .glued ∧
      ¬ (d ∈ (X.plated D).productDarts
          ((D.verticals V (X.productDarts V)).map D.dartNumber.toEmbedding) ↔
        (X.plated D).glue d ∈ (X.plated D).productDarts
          ((D.verticals V (X.productDarts V)).map D.dartNumber.toEmbedding)))
    (hLmem : ∀ d, d ∈ L ↔ d ∉ (X.plated D).productDarts
      ((D.verticals V (X.productDarts V)).map D.dartNumber.toEmbedding))
    {out : List (Fin X.size)} {lakes : ℕ} {f : Fin (out.length + lakes) → Fin D.sides}
    (hside : ∀ k, D.side (f k) = (out.map X.glue)[(k : ℕ)]?)
    (hsucc : ∀ k, D.succ (f k) = f ⟨(k.1 + 1) % (out.length + lakes), Nat.mod_lt _ k.pos⟩)
    {i : Fin D.sides} (hcyc : ∀ j, D.succ.SameCycle i j ↔ ∃ k, f k = j)
    (hrecout : ∀ k d, D.succ.SameCycle i k → D.side k = some d → d ∉ X.productDarts V)
    (hlost : ∀ x u, plateOrigin hL hE x = .old u → (truncateSeamed hE).kind x = .glued →
      (∃ k j, D.succ.SameCycle i k ∧
        plateOrigin hL hE ((truncateSeamed hE).glue x) = .side (k, j)) →
      X.IsBridge u.1 → (truncateSeamed hE).kind ((truncateSeamed hE).flip x) = .glued)
    {m : ℕ} (hm' : m + 1 < out.length) {c : Fin (truncateSeamed hE).size}
    (hkc' : (truncateSeamed hE).kind c = .glued)
    (hc' : plateOrigin hL hE c = .side (f ⟨m, by omega⟩, 1)) :
    (truncateSeamed hE).kind ((truncateSeamed hE).flip c) = .glued ∧
      plateOrigin hL hE ((truncateSeamed hE).flip c) = .side (f ⟨m + 1, by omega⟩, 3) := by
  let Y := ((X.plated D).unglue hW).restrict L hL
  let at' := plateOrigin hL hE
  let low : Fin (truncateSeamed hE).size → Fin Y.size := fun e =>
    truncOrigin ((truncEquiv _).symm e)
  have hat : ∀ e, D.dartNumber (at' e) = L.get (low e) := dartNumber_plateOrigin hL hE
  replace hc' : at' c = .side (f ⟨m, by omega⟩, 1) := hc'
  have hsd : ∀ n (hn : n < out.length),
      D.side (f ⟨n, by omega⟩) = some (X.glue (out[n])) := fun n hn => by
    rw [hside]
    simp [hn]
  have hcy : ∀ n, D.succ.SameCycle i (f n) := fun n => (hcyc _).2 ⟨n, rfl⟩
  have hnextside : D.succ (f ⟨m, by omega⟩) = f ⟨m + 1, by omega⟩ := by
    rw [hsucc]
    exact congrArg f (Fin.ext (Nat.mod_eq_of_lt
      (show m + 1 < out.length + lakes by omega)))
  obtain ⟨hWn, hkn, -⟩ := exists_plateOrigin_side hL hE hV hWmem hLmem 3
    (fun k' d' hk' => hrecout k' d' ((hcy ⟨m + 1, by omega⟩).trans hk')) (hsd (m + 1) hm')
  obtain ⟨hWc, -⟩ := exists_plateOrigin_side hL hE hV hWmem hLmem 1
    (fun k' d' hk' => hrecout k' d' ((hcy ⟨m, by omega⟩).trans hk')) (hsd m (by omega))
  -- the receiving dart beyond and its bridge
  set x := (truncateSeamed hE).glue c with hx
  have hkx : (truncateSeamed hE).kind x = .glued :=
    ((truncateSeamed hE).kind_glue c).trans hkc'
  have hcor : D.IsCorner (f ⟨m, by omega⟩, 1) (X.next (X.glue (out[m]))) :=
    ⟨_, hsd m (by omega), rfl⟩
  have hxu : at' x = .old ⟨_, hcor.mem⟩ := by
    show plateOrigin hL hE x = _
    rw [hx, plateOrigin_glue hL hE hkc', show plateOrigin hL hE c = _ from hc',
      D.plateGlue_side hcor]
  have hbr : X.IsBridge (X.next (X.glue (out[m]))) := by
    refine ⟨hcor.kind_eq, ?_⟩
    rw [hfit.kind_flip_corner hcor]
    simp only [PlateData.plateFlip]
    exact D.plateKind_side (x := (D.succ (f ⟨m, by omega⟩), 3))
      ⟨_, hnextside ▸ hsd (m + 1) hm', rfl⟩
  have hxf := hlost x _ hxu hkx
    ⟨_, _, hcy _, by rw [hx, (truncateSeamed hE).glue_glue]; exact hc'⟩ hbr
  have hxlow : low x = Y.glue (low c) := by
    apply hL.get_injective
    rw [← hat, show at' x = D.plateGlue (at' c) from plateOrigin_glue hL hE hkc',
      ← PlateData.plated_glue_apply, hat c]
    exact ((get_restrict_glue hL _).trans ((glue_unglue hW _).trans
      (if_neg ((hat c) ▸ hc' ▸ hWc)))).symm
  -- so the bridge of the plate is not opened
  obtain ⟨-, hWl, hkl, -, -, hflipc, -⟩ := glued_purged_spec hL hE hkc'
  obtain ⟨-, -, -, -, -, hflipx, -⟩ := glued_purged_spec hL hE hkx
  obtain ⟨hEx, hYx⟩ := hflipx.1 hxf
  rw [show truncOrigin ((truncEquiv _).symm x) = Y.glue (low c) from hxlow] at hEx hYx
  have hYc : Y.kind (low c) = .glued := (kind_unglue_of_not_mem hW hWl).trans hkl
  have hcflip : (truncateSeamed hE).kind ((truncateSeamed hE).flip c) = .glued := by
    refine hflipc.2 ⟨openBridge_ne_true_of_glue hYc hYx hEx, ?_⟩
    have hgf : L.get (Y.flip (low c)) =
        D.dartNumber (.side (D.succ (f ⟨m, by omega⟩), 3)) :=
      (get_restrict_flip hL _).trans ((congrArg (X.plated D).flip
        ((hat c).symm.trans (congrArg D.dartNumber hc'))).trans
        (PlateData.plated_flip_apply _))
    refine (congrArg ((X.plated D).unglue hW).kind hgf).trans ?_
    rw [hnextside]
    exact (kind_unglue_of_not_mem hW hWn).trans hkn
  refine ⟨hcflip, ?_⟩
  rw [plateOrigin_flip hL hE hkc' hcflip, show plateOrigin hL hE c = _ from hc',
    show D.plateFlip (.side (f ⟨m, by omega⟩, 1)) =
    .side (D.succ (f ⟨m, by omega⟩), 3) from rfl, hnextside]

/-- **The glued sides of a plate follow one another**, when no bridge beyond them is lost. -/
theorem eqvGen_gluedStep_of_plate {V : Finset (Fin X.size)} (hV : X.IsProductSet V)
    (hfit : D.IsFitting)
    (hWmem : ∀ d, d ∈ W ↔ (X.plated D).kind d = .glued ∧
      ¬ (d ∈ (X.plated D).productDarts
          ((D.verticals V (X.productDarts V)).map D.dartNumber.toEmbedding) ↔
        (X.plated D).glue d ∈ (X.plated D).productDarts
          ((D.verticals V (X.productDarts V)).map D.dartNumber.toEmbedding)))
    (hLmem : ∀ d, d ∈ L ↔ d ∉ (X.plated D).productDarts
      ((D.verticals V (X.productDarts V)).map D.dartNumber.toEmbedding))
    {out : List (Fin X.size)} {lakes : ℕ} {f : Fin (out.length + lakes) → Fin D.sides}
    (hpos : 0 < out.length) (hside : ∀ k, D.side (f k) = (out.map X.glue)[(k : ℕ)]?)
    (hsucc : ∀ k, D.succ (f k) = f ⟨(k.1 + 1) % (out.length + lakes), Nat.mod_lt _ k.pos⟩)
    {i : Fin D.sides} (hcyc : ∀ j, D.succ.SameCycle i j ↔ ∃ k, f k = j)
    (hrecout : ∀ k d, D.succ.SameCycle i k → D.side k = some d → d ∉ X.productDarts V)
    (hlost : ∀ x u, plateOrigin hL hE x = .old u → (truncateSeamed hE).kind x = .glued →
      (∃ k j, D.succ.SameCycle i k ∧
        plateOrigin hL hE ((truncateSeamed hE).glue x) = .side (k, j)) →
      X.IsBridge u.1 → (truncateSeamed hE).kind ((truncateSeamed hE).flip x) = .glued)
    {e e' : Fin (truncateSeamed hE).size} (hk : (truncateSeamed hE).kind e = .glued)
    (hk' : (truncateSeamed hE).kind e' = .glued)
    (hv : ∃ k, D.succ.SameCycle i k ∧ ((∃ j, plateOrigin hL hE e = .side (k, j)) ∨
      ∃ b, plateOrigin hL hE e = .cover k b))
    (hv' : ∃ k, D.succ.SameCycle i k ∧ ((∃ j, plateOrigin hL hE e' = .side (k, j)) ∨
      ∃ b, plateOrigin hL hE e' = .cover k b)) :
    Relation.EqvGen (truncateSeamed hE).GluedStep e e' := by
  let Y := ((X.plated D).unglue hW).restrict L hL
  let at' := plateOrigin hL hE
  let low : Fin (truncateSeamed hE).size → Fin Y.size := fun e =>
    truncOrigin ((truncEquiv _).symm e)
  have hat : ∀ e, D.dartNumber (at' e) = L.get (low e) := dartNumber_plateOrigin hL hE
  have hold : ∀ a, (truncateSeamed hE).kind a = .glued →
      a = truncEquiv _ (.old (low a)) ∧ L.get (low a) ∉ W ∧
        (X.plated D).kind (L.get (low a)) = .glued ∧
        (truncateSeamed hE).next a = truncEquiv _ (.old (Y.next (low a))) ∧
        (truncateSeamed hE).glue a = truncEquiv _ (.old (Y.glue (low a))) ∧
        ((truncateSeamed hE).kind ((truncateSeamed hE).flip a) = .glued ↔
          ¬ Y.openBridge (low a) = true ∧ Y.kind (Y.flip (low a)) = .glued) ∧
        (¬ Y.openBridge (low a) = true →
          (truncateSeamed hE).flip a = truncEquiv _ (.old (Y.flip (low a)))) :=
    fun a ha => glued_purged_spec hL hE ha
  have hflip : ∀ a, (truncateSeamed hE).kind a = .glued →
      (truncateSeamed hE).kind ((truncateSeamed hE).flip a) = .glued →
      at' ((truncateSeamed hE).flip a) = D.plateFlip (at' a) :=
    fun a ha ha' => plateOrigin_flip hL hE ha ha'
  have hglue : ∀ a, (truncateSeamed hE).kind a = .glued →
      at' ((truncateSeamed hE).glue a) = D.plateGlue (at' a) :=
    fun a ha => plateOrigin_glue hL hE ha
  have hkind : ∀ (k : Fin D.sides) d j, D.succ.SameCycle i k → D.side k = some d →
      D.dartNumber (.side (k, j)) ∉ W ∧
      (X.plated D).kind (D.dartNumber (.side (k, j))) = .glued ∧
      ∃ a, (truncateSeamed hE).kind a = .glued ∧ at' a = .side (k, j) :=
    fun k d j hik hd => exists_plateOrigin_side hL hE hV hWmem hLmem j
      (fun k' d' hk' => hrecout k' d' (hik.trans hk')) hd
  have hregion : ∀ a b k j j', (truncateSeamed hE).kind a = .glued →
      (truncateSeamed hE).kind b = .glued → at' a = .side (k, j) → at' b = .side (k, j') →
      Relation.EqvGen (truncateSeamed hE).GluedStep a b :=
    fun a b k j j' hka hkb ha hb => eqvGen_gluedStep_of_side hL hE hka hkb ha hb
  -- each glued side is linked to the first
  have hchain : ∀ m (hm' : m < out.length) a,
      (truncateSeamed hE).kind a = .glued → at' a = .side (f ⟨m, by omega⟩, 1) →
      ∀ b, (truncateSeamed hE).kind b = .glued → at' b = .side (f ⟨0, by omega⟩, 1) →
      Relation.EqvGen (truncateSeamed hE).GluedStep b a := by
    intro m
    induction m with
    | zero => exact fun hm' a hka ha b hkb hb => hregion b a _ _ _ hkb hka hb ha
    | succ m ih =>
      intro hm' a hka ha b hkb hb
      obtain ⟨-, -, c, hkc', hc'⟩ := hkind _ _ 1 ((hcyc _).2 ⟨⟨m, by omega⟩, rfl⟩)
        (show D.side (f ⟨m, by omega⟩) = some (X.glue out[m]) by rw [hside]; simp)
      obtain ⟨hcflip, hc3⟩ := plateOrigin_flip_of_next_side hL hE hV hfit hWmem hLmem hside hsucc
        hcyc hrecout hlost hm' hkc' hc'
      refine .trans _ _ _ (ih (by omega) c hkc' hc' b hkb hb)
        (.trans _ _ _ (.rel _ _ ⟨hkc', hcflip, .inr rfl⟩) ?_)
      exact hregion _ a (f ⟨m + 1, by omega⟩) 3 1 hcflip hka hc3 ha
  -- both darts are at glued sides of the plate
  obtain ⟨-, -, b, hkb, hb⟩ := hkind (f ⟨0, by omega⟩) (X.glue out[0]) 1
    ((hcyc _).2 ⟨_, rfl⟩) (by rw [hside]; simp [hpos])
  have hloc : ∀ z, (truncateSeamed hE).kind z = .glued →
      (∃ k, D.succ.SameCycle i k ∧ ((∃ j, at' z = .side (k, j)) ∨ ∃ b, at' z = .cover k b)) →
      Relation.EqvGen (truncateSeamed hE).GluedStep b z := by
    rintro z hkz ⟨i₁, hi₁, hz⟩
    have hkp : D.plateKind (at' z) = .glued := plateKind_plateOrigin hL hE hkz
    rcases hz with ⟨j, hz⟩ | ⟨b', hz⟩
    · rw [hz] at hkp
      obtain ⟨m, rfl⟩ := (hcyc i₁).1 hi₁
      have hm' : m.1 < out.length := by
        by_contra hge
        simp [PlateData.plateKind, hside, Nat.not_lt.1 hge] at hkp
      obtain ⟨-, -, c, hkc, hc'⟩ := hkind (f m) (X.glue (out[m.1])) 1 hi₁
        (by rw [hside]; simp [hm'])
      exact .trans _ _ _ (hchain m.1 hm' c hkc hc' b hkb hb)
        (hregion c z _ _ _ hkc hkz hc' hz)
    · rw [hz] at hkp
      simp [PlateData.plateKind] at hkp
  exact .trans _ _ _ (.symm _ _ (hloc e hk hv)) (hloc e' hk' hv')

end Origins

end NormalSurfaces.Knottedness.PatternedComplex
