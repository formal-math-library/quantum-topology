/-
The core and the plated cells through a purge that keeps the potential.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.CollapsePlates
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Kept
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.Children
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.RankedOrigins

/-!
# The core through a purge that keeps the potential

When a purge keeps the potential, every core cell is left with its rank, so each of its glued darts
and bridges is left.  Hence a plate whose receivers are in the core is plated, as its sides follow
each other and four darts are glued to it at each receiver, and a plated cell stays plated.  When
the cut kept the potential as well, a kept cell from the core is in the core, so a plate with two
glued sides has its receivers there.

## Main results

* `PatternedComplex.HasRankedOrigins.exists_glued_core`.
* `PatternedComplex.Pattern.KeepsPotential.isCore_of_isCore_origin`.
* `PatternedComplex.HasRankedOrigins.isPlatedCell_of_plate`,
  `PatternedComplex.HasRankedOrigins.isPlatedCell_of_inl`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

/-- A glued dart is a bridge or is on a rim. -/
theorem card_glued_eq_bridgeDarts_add {C : PatternedComplex} (K : Finset (Fin C.size)) :
    ({x ∈ K | C.kind x = .glued} : Finset (Fin C.size)).card =
      (bridgeDarts K).card + (rimDarts K).card := by
  rw [← Finset.card_filter_add_card_filter_not
    (s := ({x ∈ K | C.kind x = .glued} : Finset (Fin C.size)))
    fun x => C.kind (C.flip x) = .glued]
  refine congrArg₂ (· + ·) (congrArg Finset.card ?_) (congrArg Finset.card ?_) <;>
    refine Finset.ext fun x => ?_ <;> simp only [bridgeDarts, rimDarts, Finset.mem_filter] <;>
    simp only [IsBridge, ne_eq, and_assoc]

variable {X C' : PatternedComplex}

/-- What is glued into a region of a receiver is in the node. -/
theorem IsCollapseList.glue_mem_node {V : Finset (Fin X.size)} {rs : List X.CapRecord}
    (hrs : X.IsCollapseList V rs) {r : X.CapRecord} (hr : r ∈ rs) {o u : Fin X.size}
    (ho : o ∈ r.out) (hu : X.SameRegion (X.glue o) u) : X.glue u ∈ r.node := by
  obtain ⟨hon, hgo⟩ := hrs.out_mem r hr o ho
  have hk : X.kind o = .glued := by
    by_contra hk
    exact hgo (by rwa [X.glue_eq_self hk])
  have := sameRegion_glue ((X.kind_glue o).trans hk) hu
  rw [X.glue_glue] at this
  have hcl := (hrs.collapsible r hr).closed
  exact cellDarts_subset_of_closed hcl.1 hcl.2 hon
    (PatternedComplex.mem_cellDarts.2 (cellSetoid_of_sameRegion this))

namespace HasRankedOrigins

variable {V : Finset (Fin X.size)} {rs : List X.CapRecord}
  {φ : Fin C'.size → Fin X.size ⊕ X.CapRecord} (h : HasRankedOrigins V rs φ)
  (hw : ∀ d, X.IsCore d → weight (cellDarts d) ≤ 120)
  (heq : C'.stagePotential = X.stagePotential)
include h hw heq

/-- **Each glued dart of the core is left**, and so is each bridge. -/
theorem exists_glued_core {u : Fin X.size} (hu : X.IsCore u) (hk : X.kind u = .glued) :
    ∃ x, φ x = .inl u ∧ C'.IsCore x ∧ C'.kind x = .glued ∧ (X.IsBridge u → C'.IsBridge x) := by
  let ψ : Fin C'.size → Fin X.size := fun e =>
    match φ e with
    | .inl v => v
    | .inr _ => u
  have hψ : ∀ {e v}, φ e = .inl v → ψ e = v := fun {e v} he => by simp only [ψ, he]
  have hcore : ∀ e, C'.IsCore e → φ e = .inl (ψ e) ∧ X.IsCore (ψ e) := fun e he => by
    obtain ⟨v, hv, hvc⟩ := h.core e he
    rw [hψ hv]
    exact ⟨hv, hvc⟩
  have hinj : ∀ e e', C'.IsCore e → C'.IsCore e' → X.cellSetoid (ψ e) (ψ e') →
      C'.cellSetoid e e' := fun e e' he he' =>
    (h.cell_old e e' _ _ (hcore e he).1 (hcore e' he').1).2
  have hdesc : X.IsDescent ψ := by
    refine ⟨fun e he => (hcore e he).2, fun e he =>
      h.rank e _ (hcore e he).1 he (hw _ (hcore e he).2), fun e e' he he' hee' _ =>
        hinj e e' he he' hee', fun d => lt_of_le_of_lt ?_ two_le_potentialBase⟩
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨hac, hda⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbc, hdb⟩ := Finset.mem_filter.1 hb
    exact eq_of_mem_coreCells hac hbc (hinj a b (Finset.mem_filter.1 hac).2.1
      (Finset.mem_filter.1 hbc).2.1 (Setoid.trans' _ (Setoid.symm' _ hda) hdb))
  obtain ⟨e, he, hue, hrank⟩ : ∃ e, C'.IsCore e ∧ X.cellSetoid u (ψ e) ∧
      C'.cellRank e = X.cellRank u := by
    by_contra hno
    refine absurd heq (Nat.ne_of_lt (hdesc.stagePotential_le_and.2
      ⟨u, hu, fun e he hue => lt_of_le_of_ne ?_ fun hr => hno ⟨e, he, hue, hr⟩⟩))
    rw [cellRank_eq_of_cellSetoid hue]
    exact hdesc.rank e he
  have hK : cellDarts (ψ e) = cellDarts u := (cellDarts_eq_of_cellSetoid hue).symm
  have hw' : weight (cellDarts e) ≤ weight (cellDarts u) :=
    (h.weight_le e _ (hcore e he).1).trans_eq (congrArg _ hK)
  have hc := (complexity_eq_of_cellRank_eq (hw u hu) (hw'.trans (hw u hu)) hrank).1
  have hcount : (bridgeDarts (cellDarts e)).card = (bridgeDarts (cellDarts u)).card ∧
      (rimDarts (cellDarts e)).card = (rimDarts (cellDarts u)).card := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := card_le_weight (cellDarts e)
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := card_le_weight (cellDarts u)
    have := hw u hu
    have := hw'.trans (hw u hu)
    have hdigit : ∀ {a b x y : ℕ}, x < 256 → y < 256 → a * 256 + x = b * 256 + y → a = b ∧ x = y :=
      fun hx hy hab => by omega
    simp only [complexity, censusCode] at hc
    obtain ⟨hc₁, -⟩ := hdigit (by omega) (by omega) hc
    obtain ⟨hc₂, hr⟩ := hdigit (by omega) (by omega) hc₁
    obtain ⟨hc₃, -⟩ := hdigit (by omega) (by omega) hc₂
    exact ⟨(hdigit (by omega) (by omega) hc₃).2, hr⟩
  -- the darts of the cell come from darts of the cell
  have hold : ∀ x ∈ cellDarts e, φ x = .inl (ψ x) ∧ ψ x ∈ cellDarts u := fun x hx => by
    have hex := PatternedComplex.mem_cellDarts.1 hx
    rcases hφ : φ x with v | r
    · rw [hψ hφ]
      exact ⟨rfl, hK ▸ PatternedComplex.mem_cellDarts.2
        ((h.cell_old e x _ v (hcore e he).1 hφ).1 hex)⟩
    · exact absurd (h.plate_congr x e r hφ (Setoid.symm' _ hex)) (by simp [(hcore e he).1])
  have hinj' : ∀ x ∈ cellDarts e, ∀ y ∈ cellDarts e, C'.kind x = .glued → C'.kind y = .glued →
      ψ x = ψ y → x = y := fun x hx y hy hkx hky hxy =>
    h.injective x y _ (hold x hx).1 (hxy ▸ (hold y hy).1) hkx hky
  have hbr : ∀ x ∈ bridgeDarts (cellDarts e), ψ x ∈ bridgeDarts (cellDarts u) := fun x hx => by
    obtain ⟨hx, hkx, hkf⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨(hold x hx).2, h.kind x _ (hold x hx).1 hkx,
      h.kind _ _ (h.flip x _ (hold x hx).1 hkx hkf) hkf⟩
  have hud : u ∈ cellDarts u := PatternedComplex.mem_cellDarts.2 (Setoid.refl' _ u)
  obtain ⟨x, hx, hxu⟩ := Finset.surj_on_of_inj_on_of_card_le
    (s := ({x ∈ cellDarts e | C'.kind x = .glued} : Finset (Fin C'.size)))
    (t := ({x ∈ cellDarts u | X.kind x = .glued} : Finset (Fin X.size))) (fun x _ => ψ x)
    (fun x hx => Finset.mem_filter.2 ⟨(hold x (Finset.mem_filter.1 hx).1).2,
      h.kind x _ (hold x (Finset.mem_filter.1 hx).1).1 (Finset.mem_filter.1 hx).2⟩)
    (fun x y hx hy => hinj' x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1
      (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2)
    (by rw [card_glued_eq_bridgeDarts_add, card_glued_eq_bridgeDarts_add]; omega)
    u (Finset.mem_filter.2 ⟨hud, hk⟩)
  obtain ⟨hxe, hxk⟩ := Finset.mem_filter.1 hx
  refine ⟨x, hxu ▸ (hold x hxe).1, he.congr (PatternedComplex.mem_cellDarts.1 hxe), hxk,
    fun hub => ?_⟩
  obtain ⟨y, hy, hyu⟩ := Finset.surj_on_of_inj_on_of_card_le
    (s := bridgeDarts (cellDarts e)) (t := bridgeDarts (cellDarts u)) (fun x _ => ψ x) hbr
    (fun x y hx hy => hinj' x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1
      (Finset.mem_filter.1 hx).2.1 (Finset.mem_filter.1 hy).2.1)
    hcount.1.ge u (Finset.mem_filter.2 ⟨hud, hub⟩)
  obtain rfl := hinj' x hxe y (Finset.mem_filter.1 hy).1 hxk (Finset.mem_filter.1 hy).2.1
    (hxu.symm.trans hyu)
  exact (Finset.mem_filter.1 hy).2

/-- A glued dart that leads to a dart of the core is glued to the core. -/
theorem isCore_glue {x : Fin C'.size} {u : Fin X.size} (hx : φ (C'.glue x) = .inl u)
    (hk : C'.kind x = .glued) (hu : X.IsCore u) : C'.IsCore (C'.glue x) := by
  have hkg : C'.kind (C'.glue x) = .glued := (C'.kind_glue x).trans hk
  obtain ⟨y, hy, hyc, hyk, -⟩ := h.exists_glued_core hw heq hu (h.kind _ _ hx hkg)
  exact h.injective y _ u hy hx hyk hkg ▸ hyc

/-- **A plate whose receivers are in the core is plated.** -/
theorem isPlatedCell_of_receivers_core (hrs : X.IsCollapseList V rs) {e : Fin C'.size}
    {r : X.CapRecord} (he : φ e = .inr r) (hout : ∀ o ∈ r.out, X.IsCore (X.glue o)) :
    C'.IsPlatedCell e := by
  have hrr := (h.plate e r he).1
  have hcol := hrs.collapsible r hrr
  have hbeyond : ∀ x, φ x = .inr r → C'.kind x = .glued →
      ∃ u, φ (C'.glue x) = .inl u ∧ X.IsCore u := fun x hx hkx => by
    obtain ⟨u, hu, o, ho, hou⟩ := h.exists_glue_plate hx hkx
    exact ⟨u, hu, (hout o ho).congr (cellSetoid_of_sameRegion hou)⟩
  refine ⟨(h.plate e r he).2.1, fun x hx hkx => ?_, fun x y hx hy hkx hky =>
    h.plate_linked x y r (h.plate_congr e x r he hx) (h.plate_congr e y r he hy) hkx hky
      fun z u hz hkz hgz hb => ?_, ?_⟩
  · obtain ⟨u, hu, huc⟩ := hbeyond x (h.plate_congr e x r he hx) hkx
    exact h.isCore_glue hw heq hu hkx huc
  · obtain ⟨u', hu', hc⟩ := hbeyond (C'.glue z) hgz ((C'.kind_glue z).trans hkz)
    rw [C'.glue_glue] at hu'
    obtain rfl : u = u' := Sum.inl.inj (hz.symm.trans hu')
    obtain ⟨y, hy, -, hyk, hyb⟩ := h.exists_glued_core hw heq hc hb.1
    obtain rfl := h.injective y z u hy hz hyk hkz
    exact (hyb hb).2
  · -- each dart of the chain leaves a glued dart of the plate
    have hnot : ∀ z ∈ r.out.flatMap regionQuad, ∃ x, φ x = .inl (X.glue z) ∧
        C'.kind x = .glued ∧ φ (C'.glue x) = .inr r := fun z hz => by
      obtain ⟨o, ho, hzo⟩ := List.mem_flatMap.1 hz
      obtain ⟨hon, hgo⟩ := hrs.out_mem r hrr o ho
      have hko : X.kind o = .glued := by
        by_contra hk
        exact hgo (by rwa [X.glue_eq_self hk])
      have hoz : X.SameRegion o z := by
        simp only [regionQuad, List.mem_cons, List.not_mem_nil, or_false] at hzo
        rcases hzo with rfl | rfl | rfl | rfl
        exacts [Perm.SameCycle.refl _ _, sameRegion_iterate_next 1 _, sameRegion_iterate_next 2 _,
          sameRegion_iterate_next 3 _]
      have hkz : X.kind z = .glued := (X.kind_eq_of_sameRegion hoz).trans hko
      obtain ⟨x, hx, -, hkx, -⟩ := h.exists_glued_core hw heq
        ((hout o ho).congr (cellSetoid_of_sameRegion (sameRegion_glue hko hoz)))
        ((X.kind_glue z).trans hkz)
      refine ⟨x, hx, hkx, ?_⟩
      rcases h.glue x _ hx hkx with hg | ⟨r', hr', o', ho', hreg⟩
      · rw [X.glue_glue] at hg
        exact absurd (hcol.regionQuad_subset hon hzo) ((Finset.mem_filter.1
          (h.kept _ _ hg).1).2 r hrr)
      · have hmem : z ∈ r'.node :=
          X.glue_glue z ▸ hrs.glue_mem_node (h.plate _ r' hr').1 ho' hreg
        suffices r' = r from this ▸ hr'
        by_contra hne
        have : Std.Symm fun r s : X.CapRecord => Disjoint r.node s.node := ⟨fun _ _ h => h.symm⟩
        exact Finset.disjoint_left.1 (hrs.disjoint.forall (h.plate _ r' hr').1 hrr hne) hmem
          (hcol.regionQuad_subset hon hzo)
    have : Nonempty (Fin C'.size) := ⟨e⟩
    choose! F hF₁ hF₂ hF₃ using hnot
    have hcard : (r.out.flatMap regionQuad).toFinset.card ≤
        ({x ∈ cellDarts e | C'.kind x = .glued} : Finset (Fin C'.size)).card := by
      refine Finset.card_le_card_of_injOn (fun z => C'.glue (F z)) (fun z hz => ?_)
        fun z hz z' hz' hzz => ?_
      · have hz := List.mem_toFinset.1 hz
        exact Finset.mem_filter.2 ⟨PatternedComplex.mem_cellDarts.2
          (h.cell_plate e _ r he (hF₃ z hz)), (C'.kind_glue _).trans (hF₂ z hz)⟩
      · have h₁ := hF₁ z (List.mem_toFinset.1 hz)
        rw [LeftInverse.injective C'.glue_glue hzz, hF₁ z' (List.mem_toFinset.1 hz')] at h₁
        exact LeftInverse.injective X.glue_glue (Sum.inl.inj h₁).symm
    have hlen : ∀ l : List (Fin X.size), (l.flatMap regionQuad).length = 4 * l.length := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        simp only [List.length_cons, List.length_nil]
        omega
    rw [List.toFinset_card_of_nodup hcol.nodup_chain.1, hlen] at hcard
    have := (h.plate_weight e r he).1
    omega

/-- **A plated cell stays plated**, with steady bridges on both sides. -/
theorem isPlatedCell_of_inl (hrs : X.IsCollapseList V rs) (hs : X.HasSteadyBridges)
    (hs' : C'.HasSteadyBridges) {e : Fin C'.size} {u : Fin X.size} (he : φ e = .inl u)
    (hu : X.IsPlatedCell u) : C'.IsPlatedCell e := by
  have hcell : ∀ {x}, C'.cellSetoid e x → ∃ v, φ x = .inl v ∧ X.cellSetoid u v := fun {x} hx => by
    rcases hφ : φ x with v | r
    · exact ⟨v, rfl, (h.cell_old e x u v he hφ).1 hx⟩
    · exact absurd (h.plate_congr x e r hφ (Setoid.symm' _ hx)) (by simp [he])
  -- each glued dart of the cell is left
  have hleft : ∀ v, X.cellSetoid u v → X.kind v = .glued →
      ∃ x, φ x = .inl v ∧ C'.kind x = .glued ∧ C'.cellSetoid e x ∧ C'.IsCore (C'.glue x) ∧
        (X.IsBridge v → C'.kind (C'.flip x) = .glued) := by
    intro v hv hkv
    obtain ⟨y, hy, hyc, hyk, hyb⟩ := h.exists_glued_core hw heq (hu.glue_core v hv hkv)
      ((X.kind_glue v).trans hkv)
    rcases h.glue y _ hy hyk with hg | ⟨r, hr, o, ho, hreg⟩
    · rw [X.glue_glue] at hg
      refine ⟨C'.glue y, hg, (C'.kind_glue y).trans hyk, (h.cell_old e _ u v he hg).2 hv,
        by rwa [C'.glue_glue], fun hb => ?_⟩
      have hgb : X.IsBridge (X.glue v) :=
        ⟨(X.kind_glue v).trans hb.1, (hs v hb.1).trans hb.2⟩
      exact (hs' y hyk).trans (hyb hgb).2
    · -- the cell is kept, so its darts are in no node
      have hrr := (h.plate _ r hr).1
      have hvn := hrs.glue_mem_node hrr ho hreg
      rw [X.glue_glue] at hvn
      have hcl := (hrs.collapsible r hrr).closed
      exact absurd (cellDarts_subset_of_closed hcl.1 hcl.2 hvn
        (PatternedComplex.mem_cellDarts.2 (Setoid.symm' _ hv)))
        ((Finset.mem_filter.1 (h.kept e u he).1).2 r hrr)
  refine ⟨fun hc => ?_, fun x hx hkx => ?_, fun x y hx hy hkx hky => ?_, ?_⟩
  · obtain ⟨v, hv, hvc⟩ := h.core e hc
    exact hu.not_core (Sum.inl.inj (he.symm.trans hv) ▸ hvc)
  · obtain ⟨v, hv, huv⟩ := hcell hx
    obtain ⟨x', hx', hkx', -, hc, -⟩ := hleft v huv (h.kind x v hv hkx)
    rwa [h.injective x x' v hv hx' hkx hkx']
  · obtain ⟨v, hv, huv⟩ := hcell hx
    obtain ⟨w, hw', huw⟩ := hcell hy
    let R : Fin X.size → Prop := fun b => ∃ z, φ z = .inl b ∧ C'.kind z = .glued ∧
      C'.cellSetoid e z ∧ Relation.EqvGen C'.GluedStep x z
    have hstep : ∀ a b, X.cellSetoid u a → X.GluedStep a b → X.cellSetoid u b ∧
        (R a ↔ R b) := by
      rintro a b hua ⟨hka, hkb, hab⟩
      have hub : X.cellSetoid u b := Setoid.trans' _ hua (hab.elim
        (fun e => e ▸ cellSetoid_of_sameRegion (Perm.SameCycle.refl X.next a).apply_right)
        fun e => e ▸ circleSetoid_right X.rot X.flip a)
      obtain ⟨z, hz, hkz, hez, -, hzb⟩ := hleft a hua hka
      obtain ⟨z', hz', hkz', -, -, -⟩ := hleft b hub hkb
      have hzz : C'.GluedStep z z' := by
        rcases hab with rfl | rfl
        · have hn := h.next z a hz hkz
          exact ⟨hkz, hkz', Or.inl (h.injective _ _ _ hz' hn hkz' ((C'.kind_next z).trans hkz))⟩
        · have hkf := hzb ⟨hka, hkb⟩
          exact ⟨hkz, hkz', Or.inr (h.injective _ _ _ hz' (h.flip z a hz hkz hkf) hkz' hkf)⟩
      refine ⟨hub, fun ⟨c, hc, hkc, _, hxc⟩ => ?_, fun ⟨c, hc, hkc, _, hxc⟩ => ?_⟩
      · refine ⟨z', hz', hkz', (h.cell_old e z' u b he hz').2 hub, ?_⟩
        exact .trans _ _ _ (h.injective c z a hc hz hkc hkz ▸ hxc) (.rel _ _ hzz)
      · refine ⟨z, hz, hkz, hez, ?_⟩
        exact .trans _ _ _ (h.injective c z' b hc hz' hkc hkz' ▸ hxc) (.symm _ _ (.rel _ _ hzz))
    suffices key : ∀ a b, Relation.EqvGen X.GluedStep a b →
        (X.cellSetoid u a ↔ X.cellSetoid u b) ∧ (X.cellSetoid u a → (R a ↔ R b)) by
      obtain ⟨z, hz, hkz, -, hxz⟩ := ((key v w (hu.linked v w huv huw (h.kind x v hv hkx)
        (h.kind y w hw' hky))).2 huv).1 ⟨x, hv, hkx, hx, .refl _⟩
      exact h.injective z y w hz hw' hkz hky ▸ hxz
    intro a b hab
    induction hab with
    | rel a b hab =>
      have hc : X.cellSetoid a b := hab.2.2.elim
        (fun e => e ▸ cellSetoid_of_sameRegion (Perm.SameCycle.refl X.next a).apply_right)
        fun e => e ▸ circleSetoid_right X.rot X.flip a
      exact ⟨⟨fun ha => Setoid.trans' _ ha hc, fun hb => Setoid.trans' _ hb (Setoid.symm' _ hc)⟩,
        fun ha => (hstep a b ha hab).2⟩
    | refl a => exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.2 hb)).symm⟩
    | trans a b c _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun ha => (ih.2 ha).trans (ih'.2 (ih.1.1 ha))⟩
  · have hg : ({v ∈ cellDarts u | X.kind v = .glued} : Finset (Fin X.size)).card ≤
        ({x ∈ cellDarts e | C'.kind x = .glued} : Finset (Fin C'.size)).card := by
      have : Nonempty (Fin C'.size) := ⟨e⟩
      choose! F hF₁ hF₂ hF₃ hF₄ hF₅ using hleft
      refine Finset.card_le_card_of_injOn F (fun v hv => ?_) fun v hv v' hv' hvv => ?_
      · obtain ⟨hv, hkv⟩ := Finset.mem_filter.1 hv
        have hv := PatternedComplex.mem_cellDarts.1 hv
        exact Finset.mem_filter.2 ⟨PatternedComplex.mem_cellDarts.2 (hF₃ v hv hkv), hF₂ v hv hkv⟩
      · obtain ⟨hv, hkv⟩ := Finset.mem_filter.1 hv
        obtain ⟨hv', hkv'⟩ := Finset.mem_filter.1 hv'
        have h₁ := hF₁ v (PatternedComplex.mem_cellDarts.1 hv) hkv
        rw [hvv, hF₁ v' (PatternedComplex.mem_cellDarts.1 hv') hkv'] at h₁
        exact (Sum.inl.inj h₁).symm
    have := hu.weight_le
    have := h.weight_le e u he
    omega

end HasRankedOrigins

namespace Pattern

variable {C : PatternedComplex} {P : C.Pattern} {rs : List (C.cut P).CapRecord}
  (hK : P.KeepsPotential)
  (hrs : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) rs)
  (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
include hK hrs hend

/-- **A kept cell outside the product part that comes from the core is in the core.** -/
theorem KeepsPotential.isCore_of_isCore_origin {u : Fin (C.cut P).size}
    (hu : u ∈ (C.cut P).keptDarts rs)
    (hp : u ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hd : C.IsCore (P.origin ((cutEquiv P).symm u))) : (C.cut P).IsCore u := by
  by_contra hno
  obtain ⟨v, rfl⟩ := (cutEquiv P).surjective u
  rw [Equiv.symm_apply_apply] at hd
  obtain ⟨w, hw, -⟩ := hK.exists_child hd
  have hcell : C.cellSetoid (P.origin w) (P.origin v) := Setoid.symm' _ hw.2
  obtain ⟨q, hq, hsep⟩ := hK.normal.exists_bounds_label_ne hK.spherical hcell
    fun hwv => hno (hw.1.congr hwv)
  have hsmall := hK.small _ (hK.normal.isCore_origin hK.spherical hK.capped hK.bridgeless hw.1)
  refine not_isBesidePrism_of_mem_keptDarts hK.normal hK.spherical hrs hend hu hp ?_
  rw [Equiv.symm_apply_apply]
  exact hK.normal.isBesidePrism_of_prismSide hK.spherical (hK.spherical.cut P) hK.capped
    hK.bridgeless hcell hq hsep ((hK.normal.complexity_cut_le hK.spherical hK.capped hK.bridgeless
      hsmall).2 (hK.complexity_eq_of_isCoreChild hw).1 q hq)

end Pattern

/-- **A plate with two glued sides is plated.** -/
theorem HasRankedOrigins.isPlatedCell_of_plate {C : PatternedComplex} {P : C.Pattern}
    {rs : List (C.cut P).CapRecord} {φ : Fin C'.size → Fin (C.cut P).size ⊕ (C.cut P).CapRecord}
    (h : HasRankedOrigins (P.bundleVerticals P.parallelGaps) rs φ) (hK : P.KeepsPotential)
    (hrs : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) rs)
    (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
    (hrecv : ∀ r ∈ rs, (∀ o ∈ r.out,
        (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
      ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
        (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
        (C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
          (r.out.length = 1 ∧
            24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o)))))))
    (heq : C'.stagePotential = (C.cut P).stagePotential) {e : Fin C'.size}
    {r : (C.cut P).CapRecord} (he : φ e = .inr r) (htwo : C'.HasTwoGluedRegions e) :
    C'.IsPlatedCell e := by
  obtain ⟨hrr, -, hnp⟩ := h.plate e r he
  have hlen : r.out.length ≠ 1 := fun hlen => by
    obtain ⟨x, y, hx, hy, hkx, hky, hxy⟩ := htwo
    exact hxy (h.sameRegion_of_plate (h.plate_congr e x r he hx) hlen hkx hky
      (Setoid.trans' _ (Setoid.symm' _ hx) hy))
  refine h.isPlatedCell_of_receivers_core (fun d hd => ?_) heq hrs he fun o ho => ?_
  · obtain ⟨v, rfl⟩ := (cutEquiv P).surjective d
    have hw := hK.small _ (hK.normal.isCore_origin hK.spherical hK.capped hK.bridgeless hd)
    exact (hK.normal.weight_cut_le hK.spherical hK.capped hK.bridgeless hw).trans hw
  · rcases hrecv r hrr with hp | hk
    · exact absurd (hp o ho) (hnp o ho)
    · obtain ⟨hok, hop, hor⟩ := hk o ho
      exact hK.isCore_of_isCore_origin hrs hend hok hop
        (hor.resolve_right fun h1 => hlen h1.1)

end NormalSurfaces.Knottedness.PatternedComplex
