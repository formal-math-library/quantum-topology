/-
Beads and the STU relation.
-/
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Iso

/-!
# Merging two legs of a marked diagram

When two legs are merged at a new vertex the old edges keep their marks and the new edge has the
mark `1`.

## Main results

* `SkeinStructure.LoopExpansion.Beads.iso_fuse_attach`: merging commutes with attaching legs.
* `SkeinStructure.LoopExpansion.Beads.expand_stu`: STU for marked diagrams.
-/

noncomputable section

open Jacobi Jacobi.Diagram

namespace SkeinStructure.LoopExpansion.Beads

variable {S : Type} (D : TangleDiagram S) (p q : D.L) (hpq : p ≠ q)

/-- An old half-edge in the diagram with the legs `p` and `q` merged. -/
def fuseHalf (h : HalfEdge D.V D.L) : HalfEdge (D.fuse p q hpq).V (D.fuse p q hpq).L :=
  fuseEquiv p q hpq (Sum.inl h)

/-- Old half-edges stay distinct. -/
theorem fuseHalf_injective : Function.Injective (fuseHalf D p q hpq) :=
  (fuseEquiv p q hpq).injective.comp Sum.inl_injective

/-- The old edges stay. -/
theorem fuse_pair_fuseHalf (h : HalfEdge D.V D.L) :
    (D.fuse p q hpq).graph.pair (fuseHalf D p q hpq h) =
      fuseHalf D p q hpq (D.graph.pair h) :=
  TangleDiagram.fuse_pair_emb D hpq h

/-- The two halves of the new edge are paired. -/
theorem fuse_pair_new (i : Fin 2) :
    (D.fuse p q hpq).graph.pair (fuseEquiv p q hpq (Sum.inr i)) =
      fuseEquiv p q hpq (Sum.inr (Equiv.swap 0 1 i)) := by
  unfold TangleDiagram.fuse
  dsimp only
  rw [ofPerm_pair_apply]
  rfl

/-- Removing a leg from a list commutes with the inclusion of the legs of a sum. -/
theorem map_inl_filterMap_ne {L B B' : Type*} [DecidableEq L] [DecidableEq (L ⊕ B)] (q : L)
    (l : List L)
    (g : {x : L ⊕ B // x ≠ Sum.inl q} → {x : L // x ≠ q} ⊕ B')
    (hg : ∀ x h h', g ⟨Sum.inl x, h⟩ = Sum.inl ⟨x, h'⟩) :
    (l.filterMap fun x => if h : x ≠ q then some (⟨x, h⟩ : {x // x ≠ q}) else none).map Sum.inl =
      ((l.map Sum.inl).filterMap fun x => if h : x ≠ Sum.inl q then
        some (⟨x, h⟩ : {x : L ⊕ B // x ≠ Sum.inl q}) else none).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = q
    · subst ha
      simpa using ih
    · rw [List.filterMap_cons, List.map_cons, List.filterMap_cons,
        dif_pos ha, dif_pos (Sum.inl_injective.ne ha), List.map_cons, List.map_cons, ih,
        hg a _ ha]

variable (m : HalfEdge (D.fuse p q hpq).V (D.fuse p q hpq).L → ℕ)
  (hm : ∀ i, m (fuseEquiv p q hpq (Sum.inr i)) = 0)
include hm

/-- The new vertices before and after merging are the same. -/
theorem bijective_sigmaMap_fuseHalf :
    Function.Bijective (fun b : Bead (fun h => m (fuseHalf D p q hpq h)) =>
      (⟨fuseHalf D p q hpq b.1, b.2⟩ : Bead m)) := by
  constructor
  · rintro ⟨h, i⟩ ⟨h', i'⟩ hb
    obtain ⟨h1, h2⟩ := Sigma.mk.inj hb
    obtain rfl := fuseHalf_injective D p q hpq h1
    exact Sigma.ext rfl h2
  · rintro ⟨y, i⟩
    obtain ⟨a | a, rfl⟩ := (fuseEquiv p q hpq).surjective y
    · exact ⟨⟨a, i⟩, rfl⟩
    · exact absurd i.pos (by rw [hm a]; exact Nat.lt_irrefl 0)

/-- The correspondence of the new vertices. -/
def fuseBead : Bead (fun h => m (fuseHalf D p q hpq h)) ≃ Bead m :=
  Equiv.ofBijective _ (bijective_sigmaMap_fuseHalf D p q hpq m hm)

/-- Merging two legs commutes with attaching legs along the old edges. -/
theorem iso_fuse_attach (κ : S → SiteKind) :
    TangleDiagram.Iso (withColour κ)
      ((attach D fun h => m (fuseHalf D p q hpq h)).fuse (Sum.inl p) (Sum.inl q)
        (Sum.inl_injective.ne hpq))
      (attach (D.fuse p q hpq) m) := by
  classical
  set n : HalfEdge D.V D.L → ℕ := fun h => m (fuseHalf D p q hpq h) with hn
  let σ := fuseBead D p q hpq m hm
  let f : Option (D.V ⊕ Bead n) ≃ Option D.V ⊕ Bead m :=
    { toFun := fun
        | none => Sum.inl none
        | some (Sum.inl v) => Sum.inl (some v)
        | some (Sum.inr b) => Sum.inr (σ b)
      invFun := fun
        | Sum.inl none => none
        | Sum.inl (some v) => some (Sum.inl v)
        | Sum.inr b => some (Sum.inr (σ.symm b))
      left_inv := by rintro (_ | v | b) <;> simp
      right_inv := by rintro ((_ | v) | b) <;> simp }
  let g : {l : D.L ⊕ Bead n // l ≠ Sum.inl q} ≃ {l : D.L // l ≠ q} ⊕ Bead m :=
    { toFun := fun
        | ⟨Sum.inl l, h⟩ => Sum.inl ⟨l, fun e => h (congrArg Sum.inl e)⟩
        | ⟨Sum.inr b, _⟩ => Sum.inr (σ b)
      invFun := fun
        | Sum.inl l => ⟨Sum.inl l.1, fun e => l.2 (Sum.inl_injective e)⟩
        | Sum.inr b => ⟨Sum.inr (σ.symm b), by simp⟩
      left_inv := by rintro ⟨l | b, h⟩ <;> simp
      right_inv := by rintro (l | b) <;> simp }
  let R := isoEquiv f g
  let φ' := fuseEquiv (V := D.V ⊕ Bead n) (L := D.L ⊕ Bead n) (Sum.inl p) (Sum.inl q)
    (Sum.inl_injective.ne hpq)
  have hL : ∀ x : BeadedHalfEdge n,
      R (φ' (Sum.inl x)) = embedHalf (fuseHalf D p q hpq) m x := by
    rintro (⟨v | b, j⟩ | l | b)
    · rfl
    · rfl
    · by_cases hq : l = q
      · subst hq
        simp [R, φ', f, g, embedHalf, fuseHalf, fuseEquiv, oldHalf]
        rfl
      · by_cases hp : l = p
        · subst hp
          simp [R, φ', f, g, embedHalf, fuseHalf, fuseEquiv, oldHalf, hq]
          rfl
        · simp [R, φ', f, g, embedHalf, fuseHalf, fuseEquiv, oldHalf, hq, hp]
          rfl
    · simp [R, φ', f, g, embedHalf, fuseEquiv]
      rfl
  have hR : ∀ i : Fin 2,
      R (φ' (Sum.inr i)) = oldHalf m (fuseEquiv p q hpq (Sum.inr i)) := by
    intro i
    fin_cases i <;> rfl
  refine ⟨f, g, ?_, ?_⟩
  · refine Diagram.ext fun y => ?_
    obtain ⟨x, rfl⟩ := R.surjective y
    obtain ⟨a | i, rfl⟩ := φ'.surjective x
    · have e1 : ((attach D n).fuse (Sum.inl p) (Sum.inl q) (Sum.inl_injective.ne hpq)).graph.pair
          (φ' (Sum.inl a)) = φ' (Sum.inl (attachFun D.graph n a)) :=
        TangleDiagram.fuse_pair_emb (attach D n) _ a
      refine Eq.trans ?_ (map_pair_apply R _ (φ' (Sum.inl a))).symm
      exact ((congrArg (attachFun (D.fuse p q hpq).graph m) (hL a)).trans
        (attachFun_natural (fuseHalf D p q hpq) m (fuse_pair_fuseHalf D p q hpq) a).symm).trans
        ((congrArg R e1).trans (hL _)).symm
    · have e1 : ((attach D n).fuse (Sum.inl p) (Sum.inl q) (Sum.inl_injective.ne hpq)).graph.pair
          (φ' (Sum.inr i)) = φ' (Sum.inr (Equiv.swap 0 1 i)) := by
        exact fuse_pair_new (attach D n) _ _ _ i
      refine Eq.trans ?_ (map_pair_apply R _ (φ' (Sum.inr i))).symm
      refine Eq.trans ?_ ((congrArg R e1).trans (hR _)).symm
      refine (congrArg (attachFun (D.fuse p q hpq).graph m) (hR i)).trans
        ((attachFun_oldHalf _ m _).trans ?_)
      unfold enter
      rw [dif_neg (by rw [hm]; exact Nat.lt_irrefl 0),
        dif_neg (by rw [fuse_pair_new, hm]; exact Nat.lt_irrefl 0), fuse_pair_new]
  · rintro (_ | s)
    · change List.Perm _ _
      refine (List.perm_ext_iff_of_nodup ((attach (D.fuse p q hpq) m).legs_nodup none)
        ((((attach D n).fuse (Sum.inl p) (Sum.inl q) _).legs_nodup none).map g.injective)).2
        fun a => ?_
      constructor <;> intro ha
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
        refine List.mem_map.2 ⟨⟨Sum.inr (σ.symm b), Sum.inr_ne_inl⟩, List.mem_filterMap.2
          ⟨Sum.inr (σ.symm b), List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ _)), ?_⟩,
          congrArg Sum.inr (σ.apply_symm_apply b)⟩
        exact dif_pos Sum.inr_ne_inl
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        obtain ⟨c', hc', hcc⟩ := List.mem_filterMap.1 hc
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc'
        obtain rfl := Option.some.inj ((dif_pos Sum.inr_ne_inl).symm.trans hcc)
        exact List.mem_map.2 ⟨σ b, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    · refine SiteKind.SameLegs.of_eq _ ?_
      exact map_inl_filterMap_ne (L := D.L) (B := Bead n) (B' := Bead m) q (D.legs s) g
        fun _ _ _ => rfl

omit hm

/-- Exchanging two legs commutes with attaching legs. -/
theorem iso_permLegs_attach (κ : S → SiteKind) (σ : Equiv.Perm D.L)
    (n : HalfEdge D.V D.L → ℕ) :
    TangleDiagram.Iso (withColour κ) ((attach D n).permLegs (σ.sumCongr (Equiv.refl _)))
      (attach (D.permLegs σ) n) := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_, fun s => SiteKind.SameLegs.of_eq _ ?_⟩
  · have e : isoEquiv (Equiv.refl (D.V ⊕ Bead n)) (Equiv.refl (D.L ⊕ Bead n)) = Equiv.refl _ :=
      Equiv.ext (by rintro (⟨v, j⟩ | l) <;> rfl)
    exact (map_refl _).symm.trans (congrArg (fun e => map e (attachGraph D.graph n)) e.symm)
  · refine Eq.trans ?_ (List.map_id _).symm
    rcases s with _ | s
    · exact Eq.symm (List.map_map (f := Sum.inr) (g := σ.sumCongr (Equiv.refl (Bead n)))
        (l := (Finset.univ : Finset (Bead n)).toList))
    · exact (List.map_map (f := σ) (g := Sum.inl) (l := D.legs s)).trans
        (List.map_map (f := Sum.inl) (g := σ.sumCongr (Equiv.refl (Bead n))) (l := D.legs s)).symm

variable (k : Type*) [CommRing k] {κ : S → SiteKind}

/-- STU with the same numbers of legs attached along the old edges. -/
theorem term_stu {s : S} {l₁ l₂ : List D.L}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (hl : D.legs s = l₁ ++ p :: q :: l₂)
    (m : HalfEdge (D.fuse p q hpq).V (D.fuse p q hpq).L → ℕ)
    (hm : ∀ i, m (fuseEquiv p q hpq (Sum.inr i)) = 0) :
    term k κ (D.fuse p q hpq) m = term k κ D (fun h => m (fuseHalf D p q hpq h)) -
      term k κ (D.permLegs (Equiv.swap p q)) (fun h => m (fuseHalf D p q hpq h)) := by
  have hl' : (attach D fun h => m (fuseHalf D p q hpq h)).legs (some s) =
      l₁.map Sum.inl ++ Sum.inl p :: Sum.inl q :: l₂.map Sum.inl :=
    (congrArg (List.map Sum.inl) hl).trans List.map_append
  have h1 := TangleSpace.of_iso (k := k) (iso_fuse_attach D p q hpq m hm κ)
  have h2 := TangleSpace.of_stu (k := k) (κ := withColour κ) (attach D _) (s := some s)
    (Sum.inl_injective.ne hpq) hs hl'
  have h3 := TangleSpace.of_iso (k := k) (iso_permLegs_attach D κ (Equiv.swap p q)
    fun h => m (fuseHalf D p q hpq h))
  have h4 : (Equiv.swap p q).sumCongr (Equiv.refl (Bead fun h => m (fuseHalf D p q hpq h))) =
      Equiv.swap (Sum.inl p) (Sum.inl q) :=
    Equiv.ext fun x => by
      rcases x with x | x <;> simp [Equiv.swap_apply_def]
  rw [h4] at h3
  exact h1.trans (h2.trans (congrArg (_ - ·) h3.symm))

/-- **STU for marked diagrams.** The new edge carries the mark `1`. -/
theorem expand_stu {s : S} {l₁ l₂ : List D.L}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (hl : D.legs s = l₁ ++ p :: q :: l₂)
    (F : HalfEdge (D.fuse p q hpq).V (D.fuse p q hpq).L → PowerSeries k)
    (hF : ∀ i, F (fuseEquiv p q hpq (Sum.inr i)) = 1) (d : ℕ) :
    expand k κ (D.fuse p q hpq) F d =
      expand k κ D (fun h => F (fuseHalf D p q hpq h)) d -
        expand k κ (D.permLegs (Equiv.swap p q)) (fun h => F (fuseHalf D p q hpq h)) d := by
  classical
  have hcoef : ∀ m : HalfEdge (D.fuse p q hpq).V (D.fuse p q hpq).L → ℕ,
      (∀ i, m (fuseEquiv p q hpq (Sum.inr i)) = 0) →
        ∏ y, PowerSeries.coeff (m y) (F y) =
          ∏ h, PowerSeries.coeff (m (fuseHalf D p q hpq h)) (F (fuseHalf D p q hpq h)) :=
    fun m hm => by
      refine ((Fintype.prod_equiv (fuseEquiv p q hpq) _
        (fun y => PowerSeries.coeff (m y) (F y)) fun _ => rfl).symm.trans
          (Fintype.prod_sum_type _)).trans ?_
      simp [fuseHalf, hm, hF]
  have hdeg : ∀ m : HalfEdge (D.fuse p q hpq).V (D.fuse p q hpq).L → ℕ,
      (∀ i, m (fuseEquiv p q hpq (Sum.inr i)) = 0) →
        (m ∈ degreeSet (D.fuse p q hpq) d ↔ (fun h => m (fuseHalf D p q hpq h)) ∈ degreeSet D d) :=
    fun m hm => by
      rw [mem_degreeSet, mem_degreeSet, TangleDiagram.degree_fuse]
      refine Eq.congr_left (congrArg (D.degree + ·) (((Fintype.sum_equiv (fuseEquiv p q hpq) _
        m fun _ => rfl).symm.trans (Fintype.sum_sum_type _)).trans ?_))
      simp [fuseHalf, hm]
  refine Eq.trans ?_ (Finset.sum_sub_distrib (s := degreeSet D d)
    (fun n => (∏ h, PowerSeries.coeff (n h) (F (fuseHalf D p q hpq h))) • term k κ D n)
    (fun n => (∏ h, PowerSeries.coeff (n h) (F (fuseHalf D p q hpq h))) •
      term k κ (D.permLegs (Equiv.swap p q)) n))
  refine (Finset.sum_bij_ne_zero (fun m _ _ => fun h => m (fuseHalf D p q hpq h))
    (fun m hm hne => ?_) (fun m hm hne m' hm' hne' he => ?_) (fun n hn _ => ?_)
    fun m hm hne => ?_)
  rotate_left 2
  · let m : HalfEdge (D.fuse p q hpq).V (D.fuse p q hpq).L → ℕ :=
      fun y => Sum.elim n (fun _ => 0) ((fuseEquiv p q hpq).symm y)
    have he : (fun h => m (fuseHalf D p q hpq h)) = n := funext fun h => by simp [m, fuseHalf]
    have hm0 : ∀ i, m (fuseEquiv p q hpq (Sum.inr i)) = 0 := fun i => by simp [m]
    refine ⟨m, (hdeg m hm0).2 (by rwa [he]), fun h0 => ?_, he⟩
    rename_i hne
    rw [hcoef m hm0, term_stu D p q hpq k hs hl m hm0, smul_sub] at h0
    refine hne ?_
    rw [← he]
    exact h0
  · rw [hcoef m (support m hne), term_stu D p q hpq k hs hl m (support m hne), smul_sub]
    rfl
  · exact (hdeg m (support m hne)).1 hm
  · funext y
    obtain ⟨a | a, rfl⟩ := (fuseEquiv p q hpq).surjective y
    · exact congrFun he a
    · rw [support m hne, support m' hne']
where
  support (m : HalfEdge (D.fuse p q hpq).V (D.fuse p q hpq).L → ℕ)
      (hne : (∏ y, PowerSeries.coeff (m y) (F y)) • term k κ (D.fuse p q hpq) m ≠ 0)
      (i : Fin 2) : m (fuseEquiv p q hpq (Sum.inr i)) = 0 := by
    by_contra hi
    refine hne ?_
    have h0 : ∏ y, PowerSeries.coeff (m y) (F y) = 0 :=
      Finset.prod_eq_zero (i := fuseEquiv p q hpq (Sum.inr i)) (Finset.mem_univ _)
        (by rw [hF, PowerSeries.coeff_one, if_neg hi])
    exact (congrArg (· • term k κ (D.fuse p q hpq) m) h0).trans (zero_smul _ _)

end SkeinStructure.LoopExpansion.Beads

end
