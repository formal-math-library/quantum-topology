import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Transposition
import Mathlib.Algebra.Ring.Regular

/-!
# A crossing between two stacked parts

Where a circle crosses itself at `c` and the smoothing there cuts it into a lower and a higher
part, the crossing can be undone by a curl. The skein relation carries this identity over all
patterns that keep the one part below the other.
-/

open Finset Function

namespace Canon

namespace UnorientedDiagram

open SkeinState (switchAt IsSkeinFamilyOn)

variable {D : UnorientedDiagram} {R : Type*} [CommRing R] {a : Rˣ} {ε z δ : R}
  {π : Fin D.numCrossings → Fin 3} {h : Fin D.numCrossings × Fin 4 → ℕ}
  {F : (Fin D.numCrossings → Fin 3) → (Fin D.numCrossings → Bool) → R}
  {c : Fin D.numCrossings} {i : Fin 3}

/-- A union of circles remains one for a resolution whose passages on it stay inside it. -/
theorem IsCircleUnion.congr_resolve {π' : Fin D.numCrossings → Fin 3}
    {W : Finset (Fin D.numCrossings × Fin 4)} (hW : D.IsCircleUnion π W)
    (e : ∀ x ∈ W, D.resolve π' x ∈ W) : D.IsCircleUnion π' W := fun x hx => ⟨(hW x hx).1, e x hx⟩

/-- A unimodal height remains one for a resolution with the same passages on its domain. -/
theorem IsUnimodalOn.congr_resolve {π' : Fin D.numCrossings → Fin 3}
    {W : Finset (Fin D.numCrossings × Fin 4)} (hh : D.IsUnimodalOn π W h)
    (e : ∀ x ∈ W, D.resolve π' x = D.resolve π x) : D.IsUnimodalOn π' W h where
  resolve x hx := by rw [e x hx]; exact hh.resolve x hx
  eq_or x hx y hy he := by rw [e x hx]; exact hh.eq_or x hx y hy he
  cut := hh.cut

/-- Straight passage at a crossing between two neighbouring passages with a closed set below
their gap may be read in both orders. -/
theorem IsUnimodalOn.unsmooth (hh : D.IsUnimodalOn π univ h) (hi : i ≠ 2) (hc : π c = i)
    {u : Fin 4} (hu : u = 0 ∨ u = 2) (hlt : h (c, u) < h (c, u + 2))
    (hadj : ∀ y, ¬ (h (c, u) < h y ∧ h y < h (c, u + 2)))
    (hcl : D.cutCard (univ.filter (h · < h (c, u) + 1)) = 0) (b : Bool) :
    ∃ h', D.IsUnimodalOn (update π c 2) univ h' ∧ D.heightPattern h' c = b ∧
      (∀ y, y.1 ≠ c → h' y = h y) ∧ ∀ v, h' (c, v) = h (c, u) ∨ h' (c, v) = h (c, u + 2) := by
  classical
  set W₀ := (univ : Finset (Fin D.numCrossings × Fin 4)).filter (h · < h (c, u)) with hW₀
  have hres : ∀ v, h (c, pairing i v) = h (c, v) := fun v => by
    have := hh.resolve (c, v) (mem_univ _)
    simpa [UnorientedDiagram.resolve, hc] using this
  have hdec : ∀ (i : Fin 3) (u v : Fin 4), i ≠ 2 →
      v = u ∨ v = pairing i u ∨ v = u + 2 ∨ v = pairing i (u + 2) := by decide
  have hfour : ∀ v, h (c, v) = h (c, u) ∨ h (c, v) = h (c, u + 2) := fun v => by
    rcases hdec i u v hi with rfl | rfl | rfl | rfl <;> simp [hres]
  let lo : Fin 4 → Bool := fun v => decide (v = 1 ∨ v = 3) == b
  let h' : Fin D.numCrossings × Fin 4 → ℕ := fun y =>
    if y.1 = c then if lo y.2 then h (c, u) else h (c, u + 2) else h y
  have hlo : ∀ v, lo (pairing 2 v) = lo v := fun v => by
    simp only [lo]
    congr 1
    revert v
    decide
  have hpat : D.heightPattern h' c = b := by
    simp only [heightPattern, h', lo, if_true]
    cases b <;> simp [hlt, hlt.le]
  refine ⟨h', ⟨fun y _ => ?_, fun y _ y' _ he => ?_, fun m => ?_⟩, hpat, fun y hy => if_neg hy,
    fun v => by simp only [h', if_true]; split <;> simp⟩
  · obtain ⟨d, v⟩ := y
    by_cases hd : d = c
    · subst hd; simp [h', UnorientedDiagram.resolve, hlo]
    · simpa [h', UnorientedDiagram.resolve, hd] using hh.resolve (d, v) (mem_univ _)
  · obtain ⟨d, v⟩ := y
    obtain ⟨d', v'⟩ := y'
    simp only [h'] at he
    have hne : ∀ {x : Fin D.numCrossings × Fin 4}, x.1 ≠ c →
        h x ≠ h (c, u) ∧ h x ≠ h (c, u + 2) := fun {x} hx =>
      ⟨fun e => hx (by rcases hh.eq_or _ (mem_univ _) x (mem_univ _) e.symm with rfl | rfl <;> rfl),
       fun e => hx (by rcases hh.eq_or _ (mem_univ _) x (mem_univ _) e.symm with rfl | rfl <;> rfl)⟩
    by_cases hd : d = c <;> by_cases hd' : d' = c <;> simp only [hd, hd', if_true, if_false] at he
    · subst hd hd'
      have hL : lo v = lo v' := by
        cases e₁ : lo v <;> cases e₂ : lo v' <;> simp [e₁, e₂] at he ⊢ <;> omega
      have hdec' : ∀ (b : Bool) (v v' : Fin 4),
          (decide (v = 1 ∨ v = 3) == b) = (decide (v' = 1 ∨ v' = 3) == b) →
            v' = v ∨ v' = pairing 2 v := by decide
      simpa [UnorientedDiagram.resolve] using hdec' b v v' hL
    · have := hne (x := (d', v')) hd'
      split at he <;> omega
    · have := hne (x := (d, v)) hd
      split at he <;> omega
    · rcases hh.eq_or _ (mem_univ _) (d', v') (mem_univ _) he with e | e
      · exact Or.inl e
      · exact Or.inr (by simpa [UnorientedDiagram.resolve, hd] using e)
  · by_cases hm : m ≤ h (c, u) ∨ h (c, u + 2) < m
    · have : univ.filter (h' · < m) = univ.filter (h · < m) := by
        ext ⟨d, v⟩
        simp only [mem_filter, mem_univ, true_and, h']
        by_cases hd : d = c
        · subst hd
          have := hfour v
          simp only [if_true]
          split <;> omega
        · simp [hd]
      rw [this]; exact hh.cut m
    · push Not at hm
      obtain ⟨l, l', hlo', hl⟩ : ∃ l l' : Fin 4, (∀ v, lo v = true ↔ v = l ∨ v = l') ∧
          (l = u ∨ l = pairing i u) := by
        have : ∀ (b : Bool) (i : Fin 3) (u : Fin 4), i ≠ 2 → ∃ l l' : Fin 4,
            (∀ v, (decide (v = 1 ∨ v = 3) == b) = true ↔ v = l ∨ v = l') ∧
              (l = u ∨ l = pairing i u) := by decide
        exact this b i u hi
      have hhl : h (c, l) = h (c, u) := by rcases hl with rfl | rfl <;> simp [hres]
      have e : univ.filter (h' · < m) = W₀ ∪ {(c, l), (c, l')} := by
        ext ⟨d, v⟩
        simp only [hW₀, mem_filter, mem_univ, true_and, h', mem_union, mem_insert, mem_singleton,
          Prod.mk.injEq]
        by_cases hd : d = c
        · subst hd
          have := hfour v
          simp only [if_true, true_and]
          split
          next hv => exact ⟨fun _ => Or.inr ((hlo' v).1 hv), fun _ => by omega⟩
          next hv =>
            refine ⟨fun _ => by omega, ?_⟩
            rintro (_ | hv')
            exacts [by omega, absurd ((hlo' v).2 hv') hv]
        · have := hadj (d, v)
          simp only [hd, if_false, false_and, or_false]
          refine ⟨fun h => ?_, fun h => by omega⟩
          by_contra hlt'
          rcases hh.eq_or (c, u) (mem_univ _) (d, v) (mem_univ _) (by omega) with e | e <;>
            exact hd (congrArg Prod.fst e)
      have hd : Disjoint W₀ {(c, l), (c, l')} := disjoint_right.2 fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hW₀]
        · omega
        · have := hfour l'; omega
      rw [e]
      by_cases hW : D.edge (c, l) ∈ W₀
      · have := cutCard_union_add_two_le hd.symm (mem_insert_self _ _) hW
        rw [union_comm] at this
        have := D.cutCard_pair (c, l) (c, l')
        have : D.cutCard W₀ ≤ 2 := hh.cut _
        omega
      · rw [cutCard_union_of_closed hd fun x hx => ?_]
        · exact D.cutCard_pair _ _
        -- the arc through `(c, l)` is closed, so the passages below it are
        have hclosed := cutCard_eq_zero.1 hcl
        have hl1 : h (D.edge (c, l)) = h (c, l) := by
          have := hclosed (c, l) (by simp [hhl])
          simp [hW₀, hhl] at this hW ⊢
          omega
        have hl2 : D.edge (c, l) = (c, pairing i l) :=
          ((hh.eq_or _ (mem_univ _) _ (mem_univ _) hl1.symm).resolve_left (D.edge_ne _)).trans
            (by simp [UnorientedDiagram.resolve, hc])
        have hx' : h (D.edge x) < h (c, u) + 1 := by
          simpa using hclosed x (mem_filter.2 ⟨mem_univ _, by simp [hW₀] at hx; omega⟩)
        simp only [hW₀, mem_filter, mem_univ, true_and] at hx ⊢
        by_contra hge
        rcases hh.eq_or (c, l) (mem_univ _) (D.edge x) (mem_univ _) (by omega) with e | e
        · have : x = D.edge (c, l) := by rw [← e, D.edge_edge]
          rw [this, hl1] at hx
          omega
        · rw [show D.resolve π (c, l) = D.edge (c, l) by
            rw [hl2]; simp [UnorientedDiagram.resolve, hc]] at e
          rw [D.edge_injective e] at hx
          omega

/-- Undoing a curl multiplies the expected value by a power of `a`. -/
theorem mul_stackValue_update_two {col : Fin D.numCrossings × Fin 4 → Bool} (hi : i ≠ 2)
    (hc : π c = i) (hsep : ¬ D.resolveSetoid π (c, 0) (c, 2))
    (hcol₂ : D.IsOrientation (update π c 2) col) (hop : D.orientedPairing col c = i)
    (o : Fin D.numCrossings → Bool) :
    δ * D.stackValue a δ (update π c 2) col o =
      (↑(a ^ (if decide (i = 0) ^^ o c then (1 : ℤ) else -1)) : R) *
        D.stackValue a δ π col o := by
  obtain ⟨hself, -⟩ := exists_isOrientation_update_two hi hc hsep
  have hπ : update (update π c 2) c i = π := by rw [update_idem, ← hc, update_eq_self]
  obtain ⟨hn, -⟩ := resolveCircles_update_of_self hcol₂ (update_self ..) hself
  rw [hop, hπ] at hn
  have hw := stateWrithe_update (π := update π c 2) (col := col) (update_self ..) hi o
  rw [hπ, D.crossingSign_eq_orientedPairing, hop] at hw
  obtain ⟨r, hr⟩ : ∃ r, D.resolveCircles (update π c 2) + D.numFreeCircles = r + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by have := resolveCircles_pos c (update π c 2); omega)
  rw [stackValue, stackValue, hw, hn, hr,
    show D.resolveCircles (update π c 2) + 1 + D.numFreeCircles = r + 1 + 1 by omega]
  simp only [add_tsub_cancel_right, zpow_add, Units.val_mul, pow_succ]
  ring

/-- The patterns that put `M` below the rest at all crossings but `c`. -/
def IsSplitAt (π : Fin D.numCrossings → Fin 3) (M : Finset (Fin D.numCrossings × Fin 4))
    (c : Fin D.numCrossings) (o : Fin D.numCrossings → Bool) : Prop :=
  ∀ d, π d = 2 → d ≠ c → ((d, 0) ∈ M → (d, 1) ∉ M → o d = false) ∧
    ((d, 1) ∈ M → (d, 0) ∉ M → o d = true)

/-- The pattern of a height that puts `M` lowest splits at `M`. -/
theorem IsSplitAt.of_lt {M : Finset (Fin D.numCrossings × Fin 4)}
    (hM : ∀ x ∈ M, ∀ y ∉ M, h x < h y) : IsSplitAt π M c (D.heightPattern h) := fun d _ _ =>
  ⟨fun h₀ h₁ => by simpa [heightPattern] using (hM _ h₀ _ h₁).le,
    fun h₁ h₀ => by simpa [heightPattern] using hM _ h₁ _ h₀⟩

/-- The value of a height on `π` is the expected one exactly when it differs by a curl from the
value after smoothing `c`. -/
theorem hasStackValue_iff_mul_eq [IsDomain R] (hD : D.IsPlanar) (hδ : δ ≠ 0)
    (hF : IsSkeinFamilyOn ε z univ (fun _ => 2) F) (hi : i ≠ 2) (hc : π c = 2)
    (hsep : ¬ D.resolveSetoid (update π c i) (c, 0) (c, 2))
    {h' : Fin D.numCrossings × Fin 4 → ℕ}
    (hv : D.HasStackValue a δ F (update π c i) h) (hh' : D.IsUnimodalOn π univ h')
    (hpat : ∀ d, π d = 2 → d ≠ c → D.heightPattern h' d = D.heightPattern h d)
    {o : Fin D.numCrossings → Bool} (ho : ∀ d, π d = 2 → o d = D.heightPattern h' d) :
    D.HasStackValue a δ F π h' ↔
      δ * F π o = (↑(a ^ (if decide (i = 0) ^^ o c then (1 : ℤ) else -1)) : R) *
        F (update π c i) o := by
  obtain ⟨-, col, hcol₂, hcol, hop⟩ :=
    exists_isOrientation_update_two (π := update π c i) hi (update_self ..) hsep
  have hπ : update (update π c i) c 2 = π := by rw [update_idem, ← hc, update_eq_self]
  rw [hπ] at hcol₂
  have hoff : ∀ d, update π c i d = 2 → D.heightPattern h d = o d := fun d hd => by
    have hne : d ≠ c := fun e => hi (by simpa [e] using hd)
    rw [update_of_ne hne] at hd
    rw [ho d hd, hpat d hd hne]
  have e₁ : F (update π c i) o = D.stackValue a δ (update π c i) col o := by
    rw [← stackValue_congr hoff, ← hv col hcol]
    exact (hF _ fun x hx => absurd (mem_univ x) hx).1 fun d hd => (hoff d hd).symm
  have e₂ : F π (D.heightPattern h') = F π o :=
    (hF π fun x hx => absurd (mem_univ x) hx).1 fun d hd => (ho d hd).symm
  have e₃ := mul_stackValue_update_two (a := a) (δ := δ) hi (update_self ..) hsep
      (by rwa [hπ]) hop o
  rw [hπ] at e₃
  rw [e₁, ← e₃, mul_right_inj' hδ, ← e₂, ← stackValue_congr fun d hd => (ho d hd).symm]
  exact ⟨fun H => H col hcol₂, HasStackValue.of_exists hD hh' hcol₂⟩

/-- Between patterns that keep `M` below the rest the curl identity passes freely. -/
theorem mul_eq_of_isSplitAt [IsDomain R] (hD : D.IsPlanar) (hε : ε * ε = 1) (hδ : δ ≠ 0)
    (hF : IsSkeinFamilyOn ε z univ (fun _ => 2) F)
    (ih : ∀ π' : Fin D.numCrossings → Fin 3,
      (univ.filter (π' · = 2)).card < (univ.filter (π · = 2)).card →
      ∀ h, D.IsUnimodalOn π' univ h → D.HasStackValue a δ F π' h)
    (hc : π c = 2) (hi : i ≠ 2) {M : Finset (Fin D.numCrossings × Fin 4)}
    (hM : D.IsCircleUnion (update π c i) M) {u : Fin 4} (hu : u = 0 ∨ u = 2) (huM : (c, u) ∈ M)
    (hu'M : (c, u + 2) ∉ M) {o o' : Fin D.numCrossings → Bool} (ho : IsSplitAt π M c o)
    (ho' : IsSplitAt π M c o') (hoc : o c = o' c)
    (heq : δ * F π o = (↑(a ^ (if decide (i = 0) ^^ o c then (1 : ℤ) else -1)) : R) *
      F (update π c i) o) :
    δ * F π o' = (↑(a ^ (if decide (i = 0) ^^ o' c then (1 : ℤ) else -1)) : R) *
      F (update π c i) o' := by
  classical
  set U := univ.filter fun d : Fin D.numCrossings =>
    π d = 2 ∧ d ≠ c ∧ ((d, (0 : Fin 4)) ∈ M ↔ (d, (1 : Fin 4)) ∈ M) with hU
  set s : R := (↑(a ^ (if decide (i = 0) ^^ o c then (1 : ℤ) else -1)) : R) with hs
  rw [← hoc]
  have hFu := fun π' => hF π' fun x hx => absurd (mem_univ x) hx
  have hG : IsSkeinFamilyOn ε z U π fun ψ p => δ * F ψ p := fun ψ _ =>
    ⟨fun p q hpq => congrArg (δ * ·) ((hFu ψ).1 hpq), fun x _ hx p hp => by
      linear_combination δ * (hFu ψ).2 x (mem_univ x) hx p hp⟩
  have hG' : IsSkeinFamilyOn ε z U π fun ψ p => s * F (update ψ c i) p := fun ψ _ =>
    ⟨fun p q hpq => congrArg (s * ·) ((hFu _).1 fun d hd => hpq d (by
        have : d ≠ c := fun e => hi (by simpa [e] using hd)
        simpa [update_of_ne this] using hd)),
      fun x hx hx2 p hp => by
        have hne : x ≠ c := (mem_filter.1 hx).2.2.1
        have := (hFu (update ψ c i)).2 x (mem_univ x) (by rwa [update_of_ne hne]) p hp
        simp only [update_comm hne.symm] at this
        linear_combination s * this⟩
  have agree : ∀ p, IsSplitAt π M c p → p c = o c → ∀ ψ : Fin D.numCrossings → Fin 3,
      (∀ d ∉ U, ψ d = π d) → ∀ d ∉ U, ψ d = 2 → p d = o d := fun p hp hpc ψ hψ d hd hd2 => by
    rw [hψ d hd] at hd2
    rcases eq_or_ne d c with rfl | hne
    · exact hpc
    obtain ⟨a₁, a₂⟩ := hp d hd2 hne
    obtain ⟨b₁, b₂⟩ := ho d hd2 hne
    have : ¬ ((d, 0) ∈ M ↔ (d, 1) ∈ M) := fun e => hd (by simp [hU, hd2, hne, e])
    by_cases h0 : (d, 0) ∈ M <;> by_cases h1 : (d, 1) ∈ M
    · exact absurd (iff_of_true h0 h1) this
    · rw [a₁ h0 h1, b₁ h0 h1]
    · rw [a₂ h1 h0, b₂ h1 h0]
    · exact absurd (iff_of_false h0 h1) this
  refine SkeinState.IsSkeinFamilyOn.eq_of_forall_exists hε hG hG' (o₀ := o) (fun ψ hψ => ?_) π
    (fun _ _ => rfl) o' (agree o' ho' hoc.symm π fun _ _ => rfl)
  by_cases hψπ : ψ = π
  · subst hψπ
    exact ⟨o, fun _ _ _ => rfl, heq⟩
  have hψc : ψ c = 2 := by rw [hψ c (by simp [hU]), hc]
  have hlt : (univ.filter (ψ · = 2)).card < (univ.filter (π · = 2)).card := by
    obtain ⟨d, hd⟩ := Function.ne_iff.1 hψπ
    have hdU : d ∈ U := by by_contra h; exact hd (hψ d h)
    have hd2 := (mem_filter.1 hdU).2.1
    refine card_lt_card ⟨fun e he => ?_, fun hsub => hd ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at he ⊢
      by_cases heU : e ∈ U
      · exact (mem_filter.1 heU).2.1
      · rw [← hψ e heU]; exact he
    · rw [(mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ d, hd2⟩))).2, hd2]
  set ψ' := update ψ c i with hψ'
  have hM' : D.IsCircleUnion ψ' M := hM.congr_resolve fun ⟨d, v⟩ hx => by
    have hm : ∀ w, (d, w) ∈ M → (d, pairing (update π c i d) w) ∈ M := fun w h => (hM _ h).2
    rcases eq_or_ne d c with rfl | hne
    · simpa [hψ', UnorientedDiagram.resolve] using hm v hx
    · by_cases hdU : d ∈ U
      · obtain ⟨hd2, -, hiff⟩ := (mem_filter.1 hdU).2
        rw [update_of_ne hne, hd2] at hm
        have h20 : ((d, 2) ∈ M ↔ (d, 0) ∈ M) := ⟨fun h => hm 2 h, fun h => hm 0 h⟩
        have h31 : ((d, 3) ∈ M ↔ (d, 1) ∈ M) := ⟨fun h => hm 3 h, fun h => hm 1 h⟩
        have hall : ∀ w, (d, w) ∈ M ↔ (d, 0) ∈ M := fun w => by
          fin_cases w
          exacts [Iff.rfl, hiff.symm, h20, h31.trans hiff.symm]
        exact (hall _).2 ((hall v).1 hx)
      · simpa [hψ', UnorientedDiagram.resolve, update_of_ne hne, hψ d hdU] using hm v hx
  have hsep : ¬ D.resolveSetoid ψ' (c, 0) (c, 2) := fun e => by
    rcases hu with rfl | rfl
    · exact hu'M ((hM'.mem_iff_of_rel e).1 huM)
    · exact hu'M ((hM'.mem_iff_of_rel e).2 huM)
  obtain ⟨g, hg, hgfirst, -⟩ := exists_isUnimodalOn_start hM' huM
  have hMc := (IsCircleUnion.univ (D := D) ψ').sdiff hM'
  obtain ⟨g', hg', hg'first, -⟩ := exists_isUnimodalOn_start hMc (x := (c, u + 2)) (by simp [hu'M])
  set H := D.stack M (fun x => M.sup g - g x) g' with hH
  have hHu : D.IsUnimodalOn ψ' univ H := by
    have := (hg.reverse hM').union hg' hM' hMc disjoint_sdiff
    rwa [union_sdiff_of_subset (subset_univ M)] at this
  have hlast : ∀ y ∈ M, H y ≤ H (c, u) := fun y hy => by
    rw [hH, stack_of_mem hy, stack_of_mem huM]
    have := hgfirst y hy
    omega
  have hfirst : ∀ y ∉ M, H (c, u + 2) ≤ H y := fun y hy => by
    rw [hH, stack_of_notMem hy, stack_of_notMem hu'M]
    have := hg'first y (by simp [hy])
    omega
  have hbelow : univ.filter (H · < H (c, u) + 1) = M := by
    ext y
    by_cases hy : y ∈ M
    · have := hlast y hy
      simp [hy]; omega
    · have : H (c, u) < H y := stack_lt huM hy
      simp [hy]; omega
  obtain ⟨H', hH', hpc, hHoff, hHc⟩ := hHu.unsmooth hi (update_self ..) hu (stack_lt huM hu'M)
    (fun y hy => by
      by_cases hyM : y ∈ M
      · have := hlast y hyM; omega
      · have := hfirst y hyM; omega)
    (by rw [hbelow]; exact cutCard_eq_zero.2 fun x hx => (hM' x hx).1) (o c)
  rw [hψ', update_idem, ← hψc, update_eq_self] at hH'
  have hpat : ∀ d, d ≠ c → D.heightPattern H' d = D.heightPattern H d := fun d hd => by
    simp [heightPattern, hHoff, hd]
  have hsplit : IsSplitAt π M c (D.heightPattern H') := fun d hd2 hne => by
    rw [hpat d hne]
    exact IsSplitAt.of_lt (fun x hx y hy => stack_lt hx hy) d hd2 hne
  refine ⟨D.heightPattern H', fun d hd hd2 => agree _ hsplit hpc ψ hψ d hd hd2, ?_⟩
  have hψi : (univ.filter (ψ' · = 2)).card < (univ.filter (π · = 2)).card :=
    (SkeinState.card_filter_update_lt hψc hi).trans hlt
  have := (hasStackValue_iff_mul_eq hD hδ hF hi hψc hsep (ih _ hψi H hHu) hH'
    (fun d _ hne => hpat d hne) (o := D.heightPattern H') fun _ _ => rfl).1 (ih ψ hlt H' hH')
  rwa [hpc] at this

end UnorientedDiagram

end Canon
