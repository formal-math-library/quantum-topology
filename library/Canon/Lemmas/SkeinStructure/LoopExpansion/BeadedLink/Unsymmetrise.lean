/-
Marked diagrams on strands as symmetrisations of marked diagrams with free legs.
-/
import Canon.Jacobi.Symmetrization
import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.PBW.Section
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Fuse

/-!
# Marked diagrams on strands from marked diagrams with free legs

The series of a diagram with marked edges and legs on strands is the symmetrisation of a
combination, with coefficients that are the same in all degrees, of series of diagrams of the same
degree with free legs, whose marks are among the marks of the diagram and `1`: two orders of the
legs differ by STU by a diagram with one leg fewer, the new edge marked `1`.

## Main definitions

* `SkeinStructure.LoopExpansion.Beads.markedSpan k κ M δ`: the span of the series.

## Main results

* `SkeinStructure.LoopExpansion.Beads.markedSpan_le_map_symmetrizationAt`: at one site.
* `SkeinStructure.LoopExpansion.Beads.markedSpan_le_map_symmetrization`: along a list of sites.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram

namespace SkeinStructure.LoopExpansion.Beads

variable {S : Type}

/-- The span of the series of the diagrams of degree `δ` with marks in `M`. -/
def markedSpan (k : Type*) [CommRing k] (κ : S → SiteKind) (M : Set (PowerSeries k)) (δ : ℕ) :
    Submodule k (ℕ → TangleSpace k (withColour κ)) :=
  Submodule.span k {F | ∃ (D : TangleDiagram S) (f : HalfEdge D.V D.L → PowerSeries k),
    D.degree = δ ∧ (∀ h, f h ∈ M) ∧ F = expand k κ D f}

section

variable {k : Type*} [CommRing k] {κ : S → SiteKind} {M : Set (PowerSeries k)}

/-- A marked diagram lies in the span. -/
theorem expand_mem_markedSpan {D : TangleDiagram S} {f : HalfEdge D.V D.L → PowerSeries k}
    (hf : ∀ h, f h ∈ M) : expand k κ D f ∈ markedSpan k κ M D.degree :=
  Submodule.subset_span ⟨D, f, rfl, hf, rfl⟩

/-- Equal diagrams with equal marks have equal series. -/
theorem expand_congr {D E : TangleDiagram S} (h : D = E)
    {f : HalfEdge D.V D.L → PowerSeries k} {g : HalfEdge E.V E.L → PowerSeries k} (hfg : f ≍ g) :
    expand k κ D f = expand k κ E g := by
  subst h
  cases hfg
  rfl

end

variable [DecidableEq S] {k : Type*} [Field k] [CharZero k] {κ κ' : S → SiteKind} {s : S}

/-- Reordering the legs commutes with attaching legs. -/
theorem iso_setLegs_attach (κ : S → SiteKind) (D : TangleDiagram S) (s : S) {l : List D.L}
    (hl : l.Perm (D.legs s)) (n : HalfEdge D.V D.L → ℕ) :
    TangleDiagram.Iso (withColour κ) ((attach D n).setLegs (some s) (l.map Sum.inl))
      (attach (D.setLegs s l) n) := by
  refine TangleDiagram.Iso.of_same (V := D.V ⊕ Bead n) (L := D.L ⊕ Bead n) rfl
    (fun t => ?_) _ _ _ _ _ _ _ _
  cases t with
  | none => exact ((attach D n).setLegs_legs_of_ne (l.map Sum.inl)
      (Option.some_ne_none s).symm).symm
  | some t =>
    by_cases h : t = s
    · subst h
      exact (congrArg (List.map Sum.inl) (D.setLegs_legs_self hl)).trans
        ((attach D n).setLegs_legs_self (hl.map Sum.inl)).symm
    · exact (congrArg (List.map Sum.inl) (D.setLegs_legs_of_ne l h)).trans
        ((attach D n).setLegs_legs_of_ne _ fun e => h (Option.some_injective S e)).symm

variable (hs : κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
  (hκ : ∀ t, t ≠ s → κ' t = κ t)

omit [DecidableEq S] in
include hκ in
/-- Beside the colour the other sites keep their kinds. -/
theorem withColour_eq_of_ne : ∀ t, t ≠ some s → withColour κ' t = withColour κ t
  | none, _ => rfl
  | some t, h => hκ t fun e => h (congrArg some e)

variable (k) in
/-- The symmetrisation at a site, beside the colour of the beads. -/
abbrev colourSymmetrizationAt :
    TangleSpace k (withColour κ) →ₗ[k] TangleSpace k (withColour κ') :=
  symmetrizationAt k (some s) (withColour κ) (withColour κ') (Or.inl hs) (withColour_eq_of_ne hκ)

/-- The symmetrisation of a marked diagram. -/
theorem colourSymmetrizationAt_expand (D : TangleDiagram S)
    (f : HalfEdge D.V D.L → PowerSeries k) (d : ℕ) :
    colourSymmetrizationAt k hs hκ (expand k κ D f d) =
      ((D.numLegs s).factorial : k)⁻¹ • ∑ l ∈ (D.legs s).permutations.toFinset,
        expand k κ' (D.setLegs s l) f d := by
  classical
  have key : ∀ n : HalfEdge D.V D.L → ℕ, colourSymmetrizationAt k hs hκ (term k κ D n) =
      ((D.numLegs s).factorial : k)⁻¹ • ∑ l ∈ (D.legs s).permutations.toFinset,
        term k κ' (D.setLegs s l) n := fun n => by
    refine (TangleSpace.lift_of _ _ _ _ _ _ (attach D n)).trans ?_
    rw [List.sum_toFinset _ (List.nodup_permutations _ (D.legs_nodup s))]
    refine congrArg₂ (· • ·) (congrArg (fun j => ((Nat.factorial j : ℕ) : k)⁻¹)
      (List.length_map Sum.inl)) ?_
    change ((((D.legs s).map Sum.inl).permutations).map _).sum = _
    rw [← List.map_permutations]
    exact congrArg List.sum (List.map_map.trans (List.map_congr_left fun l hl =>
      (TangleSpace.of_iso (iso_setLegs_attach κ' D s (List.mem_permutations.1 hl) n)).symm))
  unfold expand
  simp only [map_sum, map_smul, key, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ => smul_comm _ _ _

include hs in
/-- **Marked diagrams on a strand come from marked diagrams with free legs at that site.** -/
theorem markedSpan_le_map_symmetrizationAt {M : Set (PowerSeries k)} (hM : 1 ∈ M) (δ : ℕ) :
    markedSpan k κ' M δ ≤
      (markedSpan k κ M δ).map ((colourSymmetrizationAt k hs hκ).compLeft ℕ) := by
  classical
  set W := (markedSpan k κ M δ).map ((colourSymmetrizationAt k hs hκ).compLeft ℕ) with hW
  suffices h : ∀ (n : ℕ) (D : TangleDiagram S) (f : HalfEdge D.V D.L → PowerSeries k),
      D.numLegs s ≤ n → D.degree = δ → (∀ h, f h ∈ M) → expand k κ' D f ∈ W by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, f, hD, hf, rfl⟩
    exact h _ D f le_rfl hD hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D f hn hD hf
  let G : List D.L → ℕ → TangleSpace k (withColour κ') := fun l => expand k κ' (D.setLegs s l) f
  have hswap : ∀ (u v : List D.L) (x y : D.L), (u ++ x :: y :: v).Perm (D.legs s) →
      G (u ++ x :: y :: v) - G (u ++ y :: x :: v) ∈ W := fun u v x y huv => by
    have hxy := TangleSpace.ne_of_perm_legs D huv
    set E := D.setLegs s (u ++ x :: y :: v) with hE
    let F : HalfEdge (E.fuse x y hxy).V (E.fuse x y hxy).L → PowerSeries k :=
      fun h => Sum.elim f (fun _ => 1) ((fuseEquiv x y hxy).symm h)
    have hF : ∀ i, F (fuseEquiv x y hxy (Sum.inr i)) = 1 := fun i =>
      congrArg (Sum.elim f fun _ => 1) ((fuseEquiv x y hxy).symm_apply_apply (Sum.inr i))
    have he : (fun h => F (fuseHalf E x y hxy h)) = f := funext fun h =>
      congrArg (Sum.elim f fun _ => 1) ((fuseEquiv x y hxy).symm_apply_apply (Sum.inl h))
    have hmem : expand k κ' (E.fuse x y hxy) F ∈ W :=
      ih _ (TangleSpace.numLegs_setLegs_fuse_lt D huv hxy hn) _ F le_rfl
        ((TangleDiagram.degree_fuse E hxy).trans hD) fun h => by
          obtain ⟨a | a, rfl⟩ := (fuseEquiv x y hxy).surjective h
          · exact (show F (fuseEquiv x y hxy (Sum.inl a)) = f a from
            congrArg (Sum.elim f fun _ => 1)
              ((fuseEquiv x y hxy).symm_apply_apply (Sum.inl a))).symm ▸ hf a
          · exact (hF a).symm ▸ hM
    have hl : E.legs s = u ++ x :: y :: v := D.setLegs_legs_self huv
    have hstu : expand k κ' (E.fuse x y hxy) F =
        expand k κ' E f - expand k κ' (D.setLegs s (u ++ y :: x :: v)) f := funext fun d => by
      rw [expand_stu E x y hxy k (Or.inl hs.2) hl F hF d]
      exact congrArg₂ (· - ·) (congrArg (fun g => expand k κ' E g d) he)
        ((congrArg (fun g => expand k κ' (E.permLegs (Equiv.swap x y)) g d) he).trans (congrFun
          (expand_congr (f := f) (g := f) (D.setLegs_permLegs_swap s huv) HEq.rfl) d))
    exact hstu ▸ hmem
  have hperm : ∀ l l' : List D.L, l.Perm l' → ∀ u : List D.L, (u ++ l).Perm (D.legs s) →
      G (u ++ l) - G (u ++ l') ∈ W := by
    intro l l' h
    induction h with
    | nil =>
      intro u _
      rw [sub_self]
      exact W.zero_mem
    | cons x _ ih' =>
      intro u hu
      simpa using ih' (u ++ [x]) (by simpa using hu)
    | swap x y l =>
      intro u hu
      exact hswap u l y x hu
    | trans h₁ _ ih₁ ih₂ =>
      intro u hu
      have := W.add_mem (ih₁ u hu) (ih₂ u ((h₁.symm.append_left u).trans hu))
      rwa [sub_add_sub_cancel] at this
  have hsum : ((D.numLegs s).factorial : k)⁻¹ • ∑ l ∈ (D.legs s).permutations.toFinset,
      expand k κ' (D.setLegs s l) f ∈ W := by
    refine ⟨expand k κ D f, hD ▸ expand_mem_markedSpan hf, funext fun d => ?_⟩
    rw [LinearMap.compLeft_apply, Function.comp_apply, colourSymmetrizationAt_expand,
      Pi.smul_apply, Finset.sum_apply]
  have hdiff : ((D.numLegs s).factorial : k)⁻¹ • ∑ l ∈ (D.legs s).permutations.toFinset,
      (expand k κ' (D.setLegs s l) f - expand k κ' D f) ∈ W := by
    refine W.smul_mem _ (W.sum_mem fun l hl => ?_)
    have hl' := List.mem_permutations.1 (List.mem_toFinset.1 hl)
    have := hperm l (D.legs s) hl' [] hl'
    rw [List.nil_append, List.nil_append] at this
    exact expand_congr (k := k) (κ := κ') (f := f) (g := f) (D.setLegs_self s) HEq.rfl ▸ this
  have := W.sub_mem hsum hdiff
  rwa [Finset.sum_sub_distrib, smul_sub, sub_sub_cancel, Finset.sum_const,
    List.card_toFinset, (List.nodup_permutations _ (D.legs_nodup s)).dedup,
    List.length_permutations, ← Nat.cast_smul_eq_nsmul k,
    show (D.legs s).length = D.numLegs s from rfl, inv_smul_smul₀
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at this

/-- Symmetrising along a list is symmetrising along its tail, then at its head. -/
theorem symmetrizationAt_comp_symmetrization {κ₀ : S → SiteKind} {l : List S}
    (hl : (s :: l).Nodup)
    (h : ∀ t ∈ s :: l, κ₀ t = SiteKind.asterisk ∧ κ' t = SiteKind.interval)
    (hκ₀ : ∀ t, t ∉ s :: l → κ' t = κ₀ t) (hl' : l.Nodup)
    (h' : ∀ t ∈ l, κ₀ t = SiteKind.asterisk ∧ κ t = SiteKind.interval)
    (hκ₁ : ∀ t, t ∉ l → κ t = κ₀ t) :
    (symmetrizationAt k s κ κ' (Or.inl hs) hκ).comp (symmetrization k l κ₀ κ hl' h' hκ₁) =
      symmetrization k (s :: l) κ₀ κ' hl h hκ₀ := by
  refine TangleSpace.hom_ext fun D => ?_
  refine (congrArg (symmetrizationAt k s κ κ' (Or.inl hs) hκ)
    (TangleSpace.lift_of _ _ _ _ _ _ D)).trans
    (Eq.trans ?_ (TangleSpace.lift_of _ _ _ _ _ _ D).symm)
  rw [map_smul, map_list_sum, List.map_map, List.map_cons, List.prod_cons, reorderings_cons,
    mul_comm, ← smul_smul]
  refine congrArg₂ (· • ·) rfl ?_
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, List.smul_sum,
    List.map_map]
  refine congrArg _ (List.map_congr_left fun E hE => ?_)
  refine (TangleSpace.lift_of _ _ _ _ _ _ E).trans ?_
  simp only [Function.comp_apply, numLegs_of_mem_reorderings hE, List.map_map]
  rfl

omit hs hκ in
/-- **Marked diagrams on strands come from marked diagrams with free legs**, along any list of
sites beside the colour. -/
theorem markedSpan_le_map_symmetrization {M : Set (PowerSeries k)} (hM : 1 ∈ M) (δ : ℕ) :
    ∀ (l : List S) (κ κ' : S → SiteKind) (hl : (l.map some).Nodup)
      (h : ∀ t ∈ l.map some,
        withColour κ t = SiteKind.asterisk ∧ withColour κ' t = SiteKind.interval)
      (hκ : ∀ t, t ∉ l.map some → withColour κ' t = withColour κ t),
      markedSpan k κ' M δ ≤ (markedSpan k κ M δ).map
        ((symmetrization k (l.map some) (withColour κ) (withColour κ') hl h hκ).compLeft ℕ)
  | [], κ, κ', hl, h, hκ => by
    obtain rfl : κ' = κ := funext fun t => hκ (some t) (by simp)
    intro F hF
    refine ⟨F, hF, funext fun d => ?_⟩
    refine LinearMap.congr_fun (TangleSpace.hom_ext
      (f := symmetrization k (([] : List S).map some) (withColour κ') (withColour κ') hl h hκ)
      (g := LinearMap.id) fun D => ?_) (F d)
    refine (TangleSpace.lift_of _ _ _ _ _ _ D).trans ?_
    simp
  | s :: l, κ, κ', hl, h, hκ => by
    let κm : S → SiteKind := Function.update κ' s SiteKind.asterisk
    have hl' := List.nodup_cons.1 hl
    have hsl : some s ∉ l.map some := hl'.1
    have hs : κm s = SiteKind.asterisk ∧ κ' s = SiteKind.interval :=
      ⟨Function.update_self _ _ _, (h (some s) List.mem_cons_self).2⟩
    have hκs : ∀ t, t ≠ s → κ' t = κm t := fun t ht => (Function.update_of_ne ht _ _).symm
    have h' : ∀ t ∈ l.map some,
        withColour κ t = SiteKind.asterisk ∧ withColour κm t = SiteKind.interval := fun t ht => by
      refine ⟨(h t (List.mem_cons_of_mem _ ht)).1, ?_⟩
      rw [← withColour_eq_of_ne hκs t fun e => hsl (e ▸ ht)]
      exact (h t (List.mem_cons_of_mem _ ht)).2
    have hκ' : ∀ t, t ∉ l.map some → withColour κm t = withColour κ t := fun t ht => by
      by_cases e : t = some s
      · subst e
        exact hs.1.trans (h (some s) List.mem_cons_self).1.symm
      · rw [← withColour_eq_of_ne hκs t e]
        exact hκ t fun hmem => ht ((List.mem_cons.1 hmem).resolve_left e)
    refine (markedSpan_le_map_symmetrizationAt hs hκs hM δ).trans
      ((Submodule.map_mono
        (markedSpan_le_map_symmetrization hM δ l κ κm hl'.2 h' hκ')).trans ?_)
    rw [← Submodule.map_comp]
    refine le_of_eq
      (congrArg (fun φ => Submodule.map φ _) (LinearMap.ext fun F => funext fun d => ?_))
    exact LinearMap.congr_fun
      (symmetrizationAt_comp_symmetrization (s := some s) (κ := withColour κm)
      ⟨hs.1, hs.2⟩ (withColour_eq_of_ne hκs) hl h hκ hl'.2 h' hκ') (F d)

end SkeinStructure.LoopExpansion.Beads

end
