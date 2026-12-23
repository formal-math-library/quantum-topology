import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.Operators
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum

/-!
# Maps linear over the outside are their restrictions to the chains free of the outside

A chain is free of the outside when no crossing outside is wide and no row outside occurs in it.
A map that is linear over the outside sends such chains to such chains, is determined by them,
and can be prescribed on them by any map that is linear in the marks outside.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Outside

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D)

lemma rowDown_eq_zero_iff (r : Fin μ.numRows) (v : μ.Chain) :
    μ.rowDown r v = 0 ↔ ∀ s S, r ∈ S → v s S = 0 := by
  constructor
  · intro h s S hr
    have h' := congrFun (congrFun h s) (symmDiff S {r})
    rw [rowDown_apply_apply] at h'
    simp [Finset.mem_symmDiff, hr] at h'
    rcases h' with h' | h'
    · simp [koszulSign] at h'
    · exact h'
  · intro h
    funext s S
    rw [rowDown_apply_apply]
    by_cases hr : r ∈ S
    · simp [hr]
    · simp [hr, h s (symmDiff S {r}) (by simp [Finset.mem_symmDiff, hr])]

lemma wideDown_eq_zero_iff (c : Fin D.numCrossings) (v : μ.Chain) :
    μ.wideDown c v = 0 ↔ ∀ s S, c ∈ s → v s S = 0 := by
  constructor
  · intro h s S hc
    have h' := congrFun (congrFun h (symmDiff s {c})) S
    rw [wideDown_apply] at h'
    simp [Finset.mem_symmDiff, hc] at h'
    rcases h' with h' | h'
    · simp [koszulSign] at h'
    · exact h'
  · intro h
    funext s S
    rw [wideDown_apply]
    by_cases hc : c ∈ s
    · simp [hc]
    · simp [hc, h (symmDiff s {c}) S (by simp [Finset.mem_symmDiff, hc])]

end LinkMarking

namespace DiagramMatching

variable {D D' : LinkDiagram} (L : DiagramMatching D D')

/-- The chains free of the outside: no crossing outside is wide and no row outside occurs. -/
def outerFree : Submodule L.marking.Ring L.marking.Chain where
  carrier := {v | ∀ s S,
    ((∃ c ∈ s, L.crossings c ≠ none) ∨ ∃ r ∈ S, ∃ r', L.RowsMatch r r') → v s S = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hv hw s S h := by simp [hv s S h, hw s S h]
  smul_mem' P v hv s S h := by simp [hv s S h]

open scoped Classical in
/-- The projection to the chains free of the outside along the others. -/
def outerProjection : L.marking.Chain →ₗ[L.marking.Ring] L.marking.Chain where
  toFun v s S :=
    if (∃ c ∈ s, L.crossings c ≠ none) ∨ ∃ r ∈ S, ∃ r', L.RowsMatch r r' then 0 else v s S
  map_add' v w := by funext s S; simp only [Pi.add_apply]; split <;> simp
  map_smul' P v := by
    funext s S
    simp only [RingHom.id_apply, Pi.smul_apply]
    split <;> simp

open scoped Classical in
lemma outerProjection_mem (v : L.marking.Chain) : L.outerProjection v ∈ L.outerFree :=
  fun _ _ h => if_pos h

open scoped Classical in
lemma outerProjection_eq_self {v : L.marking.Chain} (hv : v ∈ L.outerFree) :
    L.outerProjection v = v := by
  funext s S
  show (if _ then _ else _) = _
  split
  · next h => exact (hv s S h).symm
  · rfl

/-- A row or a crossing outside. -/
abbrev OuterIndex : Type :=
  {x : Fin L.marking.numRows × Fin L.marking'.numRows // L.RowsMatch x.1 x.2} ⊕
    {y : Fin D.numCrossings × Fin D'.numCrossings // y.2 ∈ L.crossings y.1}

variable {L}

lemma rowsMatch_symm {r : Fin L.marking.numRows} {r' : Fin L.marking'.numRows}
    (h : L.RowsMatch r r') : L.symm.RowsMatch r' r := by
  rcases h with ⟨c, c', t, hc, h, h'⟩ | ⟨j, j', hj, h, h'⟩
  · exact .inl ⟨c', c, t, (PEquiv.mem_iff_mem _).2 hc, h', h⟩
  · exact .inr ⟨j', j, (PEquiv.mem_iff_mem _).2 hj, h', h⟩

lemma RowsMatch.right_unique {r : Fin L.marking.numRows} {r₁ r₂ : Fin L.marking'.numRows}
    (h₁ : L.RowsMatch r r₁) (h₂ : L.RowsMatch r r₂) : r₁ = r₂ := by
  rcases h₁ with ⟨c, c', t, hc, rfl, rfl⟩ | ⟨j, j', hj, rfl, rfl⟩ <;>
    rcases h₂ with ⟨d, d', u, hd, e, rfl⟩ | ⟨i, i', hi, e, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (finProdFinEquiv.injective ((Fin.castAdd_injective _ _) e))
    rw [Option.mem_unique hc hd]
  · exact absurd (congrArg Fin.val e)
      (Nat.ne_of_lt ((finProdFinEquiv (c, t)).isLt.trans_le (Nat.le_add_right _ _)))
  · exact absurd (congrArg Fin.val e).symm
      (Nat.ne_of_lt ((finProdFinEquiv (d, u)).isLt.trans_le (Nat.le_add_right _ _)))
  · obtain rfl := (Fin.natAdd_injective _ _) e
    rw [Option.mem_unique hj hi]

lemma RowsMatch.left_unique {r₁ r₂ : Fin L.marking.numRows} {r' : Fin L.marking'.numRows}
    (h₁ : L.RowsMatch r₁ r') (h₂ : L.RowsMatch r₂ r') : r₁ = r₂ :=
  RowsMatch.right_unique (L := L.symm) (rowsMatch_symm h₁) (rowsMatch_symm h₂)

variable (L)

/-- The raising operators of the outside on the first cube. -/
def upperSource : L.OuterIndex → (L.marking.Chain →ₗ[ℚ] L.marking.Chain) :=
  Sum.elim (fun x => L.marking.rowUp x.1.1) fun y => L.marking.wideUp y.1.1

/-- The lowering operators of the outside on the first cube. -/
def lowerSource : L.OuterIndex → (L.marking.Chain →ₗ[ℚ] L.marking.Chain) :=
  Sum.elim (fun x => L.marking.rowDown x.1.1) fun y => L.marking.wideDown y.1.1

/-- The raising operators of the outside on the second cube. -/
def upperTarget : L.OuterIndex → (L.marking'.Chain →ₗ[ℚ] L.marking'.Chain) :=
  Sum.elim (fun x => L.marking'.rowUp x.1.2) fun y => L.marking'.wideUp y.1.2

/-- The lowering operators of the outside on the second cube. -/
def lowerTarget : L.OuterIndex → (L.marking'.Chain →ₗ[ℚ] L.marking'.Chain) :=
  Sum.elim (fun x => L.marking'.rowDown x.1.2) fun y => L.marking'.wideDown y.1.2

/-- The sign between two operators of the outside. -/
def outerSign : L.OuterIndex → L.OuterIndex → ℚ
  | .inl _, .inl _ => -1
  | .inr _, .inr _ => -1
  | _, _ => 1

lemma _root_.Canon.LinkHomology.KhovanovRozansky.LinkMarking.isFermionFamily {ι κ : Type*}
    (μ : LinkMarking D) (ρ : ι → Fin μ.numRows) (hρ : Function.Injective ρ)
    (γ : κ → Fin D.numCrossings) (hγ : Function.Injective γ) (η : ι ⊕ κ → ι ⊕ κ → ℚ)
    (hrr : ∀ i j, η (.inl i) (.inl j) = -1) (hrc : ∀ i j, η (.inl i) (.inr j) = 1)
    (hcr : ∀ i j, η (.inr i) (.inl j) = 1) (hcc : ∀ i j, η (.inr i) (.inr j) = -1) :
    IsFermionFamily (Sum.elim (fun i => μ.rowUp (ρ i)) fun j => μ.wideUp (γ j))
      (Sum.elim (fun i => μ.rowDown (ρ i)) fun j => μ.wideDown (γ j)) η := by
  have hflip : ∀ {A B : (μ.Chain →ₗ[ℚ] μ.Chain)}, Skew A B B 1 → Skew B A A 1 := fun h =>
    .of_apply fun v => by simp [h.apply]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_, fun i j hij => ?_,
    fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · exact i.rec (fun _ => μ.rowUp_rowUp _) fun _ => μ.wideUp_wideUp _
  · exact i.rec (fun _ => μ.rowDown_rowDown _) fun _ => μ.wideDown_wideDown _
  · exact i.rec (fun _ => μ.rowDown_rowUp_add _) fun _ => μ.wideDown_wideUp_add _
  · rcases i with i | i <;> rcases j with j | j <;> simp [hrr, hrc, hcr, hcc]
  all_goals
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Sum.elim_inl, Sum.elim_inr, hrr, hrc, hcr, hcc]
  · exact (μ.skew_rows (hρ.ne fun e => hij (congrArg _ e))).1
  · exact (μ.skew_row_crossing _ _).1
  · exact hflip (μ.skew_row_crossing _ _).1
  · exact (μ.skew_crossings (hγ.ne fun e => hij (congrArg _ e))).1
  · exact (μ.skew_rows (hρ.ne fun e => hij (congrArg _ e))).2.1
  · exact (μ.skew_row_crossing _ _).2.1
  · exact hflip (μ.skew_row_crossing _ _).2.2.1
  · exact (μ.skew_crossings (hγ.ne fun e => hij (congrArg _ e))).2.1
  · exact (μ.skew_rows (hρ.ne fun e => hij (congrArg _ e))).2.2.1
  · exact (μ.skew_row_crossing _ _).2.2.1
  · exact hflip (μ.skew_row_crossing _ _).2.1
  · exact (μ.skew_crossings (hγ.ne fun e => hij (congrArg _ e))).2.2.1
  · exact (μ.skew_rows (hρ.ne fun e => hij (congrArg _ e))).2.2.2
  · exact (μ.skew_row_crossing _ _).2.2.2
  · exact hflip (μ.skew_row_crossing _ _).2.2.2
  · exact (μ.skew_crossings (hγ.ne fun e => hij (congrArg _ e))).2.2.2

lemma isFermionFamily_source :
    IsFermionFamily L.upperSource L.lowerSource L.outerSign := by
  refine L.marking.isFermionFamily _ ?_ _ ?_ L.outerSign (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl
  · rintro ⟨⟨r, r'⟩, hx⟩ ⟨⟨k, k'⟩, hy⟩ (h : r = k)
    subst h
    cases hx.right_unique hy
    rfl
  · rintro ⟨⟨c, c'⟩, hx⟩ ⟨⟨d, d'⟩, hy⟩ (h : c = d)
    subst h
    cases Option.mem_unique hx hy
    rfl

lemma isFermionFamily_target :
    IsFermionFamily L.upperTarget L.lowerTarget L.outerSign := by
  refine L.marking'.isFermionFamily _ ?_ _ ?_ L.outerSign (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl
  · rintro ⟨⟨r, r'⟩, hx⟩ ⟨⟨k, k'⟩, hy⟩ (h : r' = k')
    subst h
    cases hx.left_unique hy
    rfl
  · rintro ⟨⟨c, c'⟩, hx⟩ ⟨⟨d, d'⟩, hy⟩ (h : c' = d')
    subst h
    cases L.crossings.inj hx hy
    rfl

lemma mem_outerFree_iff (v : L.marking.Chain) :
    v ∈ L.outerFree ↔ ∀ i, L.lowerSource i v = 0 := by
  constructor
  · rintro h (⟨⟨r, r'⟩, hr⟩ | ⟨⟨c, c'⟩, hc⟩)
    · exact (L.marking.rowDown_eq_zero_iff r v).2 fun s S hS => h s S (.inr ⟨r, hS, r', hr⟩)
    · exact (L.marking.wideDown_eq_zero_iff c v).2 fun s S hs =>
        h s S (.inl ⟨c, hs, fun e => by
          rw [show c' ∈ L.crossings c ↔ L.crossings c = some c' from Iff.rfl, e] at hc
          cases hc⟩)
  · rintro h s S (⟨c, hc, hne⟩ | ⟨r, hr, r', hm⟩)
    · obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 hne
      exact (L.marking.wideDown_eq_zero_iff c v).1 (h (.inr ⟨(c, c'), hc'⟩)) s S hc
    · exact (L.marking.rowDown_eq_zero_iff r v).1 (h (.inl ⟨(r, r'), hm⟩)) s S hr

lemma mem_symm_outerFree_iff (w : L.marking'.Chain) :
    w ∈ L.symm.outerFree ↔ ∀ i, L.lowerTarget i w = 0 := by
  refine (L.symm.mem_outerFree_iff w).trans ⟨?_, ?_⟩
  · rintro h (⟨⟨r, r'⟩, hr⟩ | ⟨⟨c, c'⟩, hc⟩)
    · exact h (.inl ⟨(r', r), rowsMatch_symm hr⟩)
    · exact h (.inr ⟨(c', c), (PEquiv.mem_iff_mem L.crossings).2 hc⟩)
  · rintro h (⟨⟨r, r'⟩, hr⟩ | ⟨⟨c, c'⟩, hc⟩)
    · exact h (.inl ⟨(r', r), rowsMatch_symm (L := L.symm) hr⟩)
    · exact h (.inr ⟨(c', c), (PEquiv.mem_iff_mem L.crossings).1 hc⟩)

/-- The sign with which a map of parities `p`, `h` commutes with an operator of the outside. -/
def mapSign (p h : ZMod 2) : L.OuterIndex → ℚ :=
  Sum.elim (fun _ => (-1 : ℚ) ^ p.val) fun _ => (-1 : ℚ) ^ h.val

variable {L} {p h : ZMod 2} {f g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

lemma IsOutsideLinear.skew (hf : L.IsOutsideLinear p h f) (i : L.OuterIndex) :
    Skew f (L.upperSource i) (L.upperTarget i) (L.mapSign p h i) ∧
      Skew f (L.lowerSource i) (L.lowerTarget i) (L.mapSign p h i) := by
  rcases i with ⟨⟨r, r'⟩, hr⟩ | ⟨⟨c, c'⟩, hc⟩
  · exact hf.2.1 r r' hr
  · exact hf.2.2 c c' hc

/-- A map linear over the outside sends chains free of the outside to such chains. -/
theorem IsOutsideLinear.apply_mem (hf : L.IsOutsideLinear p h f) {v : L.marking.Chain}
    (hv : v ∈ L.outerFree) : f v ∈ L.symm.outerFree := by
  refine (L.mem_symm_outerFree_iff _).2 fun i => ?_
  have e := (hf.skew i).2.apply v
  rw [(L.mem_outerFree_iff v).1 hv i, map_zero] at e
  exact (smul_eq_zero.1 e.symm).resolve_left (by rcases i with i | i <;> simp [mapSign])

/-- Maps linear over the outside that agree on the chains free of the outside are equal. -/
theorem IsOutsideLinear.ext_outerFree (hf : L.IsOutsideLinear p h f)
    (hg : L.IsOutsideLinear p h g) (hfg : ∀ v ∈ L.outerFree, f v = g v) : f = g :=
  have := Fintype.ofFinite L.OuterIndex
  L.isFermionFamily_source.ext_of_skew (fun i => (hf.skew i).1) (fun i => (hg.skew i).1)
    fun v hv => hfg v ((L.mem_outerFree_iff v).2 hv)

variable (L) in
/-- A map on the chains free of the outside that is linear in the marks outside extends to a map
linear over the outside. -/
theorem exists_isOutsideLinear (p h : ZMod 2) (g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain)
    (hmarks : ∀ m m', m' ∈ L.marks m → ∀ v ∈ L.outerFree,
      g ((MvPolynomial.X m : L.marking.Ring) • v) =
        (MvPolynomial.X m' : L.marking'.Ring) • g v)
    (hfree : ∀ v ∈ L.outerFree, g v ∈ L.symm.outerFree) :
    ∃ f, L.IsOutsideLinear p h f ∧ ∀ v ∈ L.outerFree, f v = g v := by
  classical
  have := Fintype.ofFinite L.OuterIndex
  obtain ⟨f, hf, hfC, hker⟩ :=
    L.isFermionFamily_source.exists_skew_extension (ε := L.mapSign p h) L.isFermionFamily_target
      (fun i => by rcases i with i | i <;> simp [mapSign, ← mul_pow])
      (κ := {x : L.marking.InternalMark × L.marking'.InternalMark // x.2 ∈ L.marks x.1})
      (fun x => DistribSMul.toLinearMap ℚ L.marking.Chain (MvPolynomial.X x.1.1 : L.marking.Ring))
      (fun x => DistribSMul.toLinearMap ℚ L.marking'.Chain
        (MvPolynomial.X x.1.2 : L.marking'.Ring))
      (fun _ => 1)
      (fun x i => by
        rcases i with ⟨⟨r, r'⟩, hr⟩ | ⟨⟨c, c'⟩, hc⟩
        · exact ⟨L.marking.skew_smul_row _ r |>.1, L.marking.skew_smul_row _ r |>.2⟩
        · exact ⟨L.marking.skew_smul_crossing _ c |>.1, L.marking.skew_smul_crossing _ c |>.2⟩)
      (fun x i => by
        rcases i with ⟨⟨r, r'⟩, hr⟩ | ⟨⟨c, c'⟩, hc⟩
        · exact ⟨L.marking'.skew_smul_row _ r' |>.1, L.marking'.skew_smul_row _ r' |>.2⟩
        · exact ⟨L.marking'.skew_smul_crossing _ c' |>.1,
            L.marking'.skew_smul_crossing _ c' |>.2⟩)
      (g ∘ₗ L.outerProjection.restrictScalars ℚ)
      (fun x => .of_apply fun v => by
        simp [map_smul, hmarks _ _ x.2 _ (L.outerProjection_mem v)])
      (fun v hv => (L.mem_symm_outerFree_iff _).1 (hfree _ (L.outerProjection_mem v)))
  refine ⟨f, ⟨fun m m' hm v => ?_, fun r r' hr => hf (.inl ⟨(r, r'), hr⟩),
    fun c c' hc => hf (.inr ⟨(c, c'), hc⟩)⟩, fun v hv => ?_⟩
  · simpa using (hfC ⟨(m, m'), hm⟩).apply v
  · rw [hker v ((L.mem_outerFree_iff v).1 hv)]
    simp [L.outerProjection_eq_self hv]

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky
