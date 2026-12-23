/-
The value of the word of a sweep as a sum over colourings of the edges.
-/
import Canon.Bridge.Proofs.Hennings.SweepRuns
import Canon.Bridge.Proofs.QuantumInvariant.SweepStateSum.Lines

/-!
# The value of a sweep as a state sum

A picture of closed curves, each coloured by a module, is swept from the bottom.  With coordinates
on the modules, indexed by one type `ι`, the value of the sliced word of the sweep is the sum over
all families of indices on the edges of the products of the coefficients of the crossings and of
the extrema.

## Main definitions

* `Canon.BeadCalculus.Sweep.Picture.below`, `Canon.BeadCalculus.Sweep.Picture.above`: the edges at
  the passage of a crossing.
* `Canon.BeadCalculus.Sweep.Picture.crossWeight`, `Canon.BeadCalculus.Sweep.Picture.turnWeight`: the
  coefficients.

## Main results

* `Canon.BeadCalculus.Sweep.Steps.lineCov_evalPath`: the value of an unfinished sweep.
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset

universe u v

namespace Canon.BeadCalculus.Sweep

open SlicedTangle

section Families

variable {X ι : Type*} [DecidableEq X]

/-- Two neighbouring indices on a line are changed. -/
theorem map_update_pair {A R : List X} {a b : X} (h : (A ++ a :: b :: R).Nodup) (m : X → ι)
    (x y : ι) : A.map m ++ ([x, y] ++ R.map m) =
      (A ++ a :: b :: R).map (Function.update (Function.update m a x) b y) := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at h
  have hab : a ≠ b := fun e => h.2.1.1 (.inl e)
  rw [List.map_append, List.map_cons, List.map_cons]
  congr 1
  · refine List.map_congr_left fun e he => ?_
    rw [Function.update_of_ne (h.2.2 e he b (.inr (.inl rfl))),
      Function.update_of_ne (h.2.2 e he a (.inl rfl))]
  · simp only [List.cons_append, List.nil_append, Function.update_self]
    rw [Function.update_of_ne hab, Function.update_self]
    congr 2
    refine List.map_congr_left fun e he => ?_
    rw [Function.update_of_ne (show e ≠ b from fun e' => h.2.1.2.1 (e' ▸ he)),
      Function.update_of_ne (show e ≠ a from fun e' => h.2.1.1 (.inr (e' ▸ he)))]

variable [Fintype X] [Fintype ι] [DecidableEq ι]

/-- The families that agree with `m` outside the set `T`. -/
def familiesOver (T : Finset X) (m : X → ι) : Finset (X → ι) :=
  univ.filter fun μ => ∀ e ∉ T, μ e = m e

theorem mem_familiesOver {T : Finset X} {m μ : X → ι} :
    μ ∈ familiesOver T m ↔ ∀ e ∉ T, μ e = m e := by
  simp [familiesOver]

/-- One more free index is summed over. -/
theorem sum_familiesOver_insert {M : Type*} [AddCommMonoid M] {T : Finset X} {a : X} (ha : a ∉ T)
    (m : X → ι) (f : (X → ι) → M) :
    ∑ μ ∈ familiesOver (insert a T) m, f μ =
      ∑ x, ∑ μ ∈ familiesOver T (Function.update m a x), f μ := by
  rw [← Finset.sum_fiberwise _ fun μ : X → ι => μ a]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext μ
  simp only [mem_filter, mem_familiesOver, mem_insert, not_or]
  refine ⟨fun ⟨h, hx⟩ e he => ?_, fun h => ⟨fun e he => ?_, ?_⟩⟩
  · by_cases hea : e = a
    · rw [hea, hx, Function.update_self]
    · rw [Function.update_of_ne hea, h e ⟨hea, he⟩]
  · rw [h e he.2, Function.update_of_ne he.1]
  · rw [h a ha, Function.update_self]

end Families

variable {n : ℕ} {N : Fin n → ℕ} {C : Type}

/-- The event before an event on the same curve. -/
def predEv (e : Ev N) : Ev N := ⟨e.1, (finRotate _).symm e.2⟩

theorem predEv_succEv (e : Ev N) : predEv (succEv e) = e :=
  congrArg (Sigma.mk e.1) ((finRotate _).symm_apply_apply e.2)

theorem eq_predEv {a b : Ev N} (h : succEv a = b) : a = predEv b := by
  rw [← h, predEv_succEv]

namespace Picture

variable (P : Picture N C)

/-- The edge below the passage of a crossing. -/
def below (p : Ev N) : Ev N := if P.up p then predEv p else p

/-- The edge above the passage of a crossing. -/
def above (p : Ev N) : Ev N := if P.up p then p else predEv p

theorem below_upper {P : Picture N C} {a a' : Ev N} (h : P.lower a' = P.upper a)
    (hu : P.up a' = P.up a) : P.below (P.upper a) = a ∧ P.above (P.upper a) = a' := by
  cases ha : P.up a
  · have e : P.upper a = a := by simp [upper, ha]
    have e' : P.lower a' = succEv a' := by simp [lower, hu, ha]
    rw [e, e'] at h
    simp only [e, below, above, ha, Bool.false_eq_true, if_false, true_and]
    exact (eq_predEv h).symm
  · have e : P.upper a = succEv a := by simp [upper, ha]
    have e' : P.lower a' = a' := by simp [lower, hu, ha]
    rw [e, e'] at h
    rw [e, ← h]
    simp only [below, above, hu, ha, if_true, and_true]
    rw [h, predEv_succEv]

/-- The two edges at a minimum are the one before it and the one after it. -/
theorem eq_turn_of_lower {P : Picture N C} {ι k : Type*} {E : Fin n → ℤ → ι → ι → k}
    (hE : ∀ i t x y, E i t x y = E i t y x) {a b : Ev N} (hb : P.lower b = P.lower a)
    (hu : P.up b = !P.up a) (t : ℤ) (μ : Ev N → ι) :
    E a.1 t (μ a) (μ b) = E a.1 t (μ (P.lower a)) (μ (predEv (P.lower a))) := by
  cases ha : P.up a
  · have e : P.lower a = succEv a := by simp [lower, ha]
    have e' : P.lower b = b := by simp [lower, hu, ha]
    rw [← hb, e', ← eq_predEv (e.symm.trans (hb.symm.trans e')), hE]
  · have e : P.lower a = a := by simp [lower, ha]
    have e' : P.lower b = succEv b := by simp [lower, hu, ha]
    rw [e, ← eq_predEv (e'.symm.trans (hb.trans e))]

/-- The two edges at a maximum are the one before it and the one after it. -/
theorem eq_turn_of_upper {P : Picture N C} {ι k : Type*} {E : Fin n → ℤ → ι → ι → k}
    (hE : ∀ i t x y, E i t x y = E i t y x) {a b : Ev N} (hb : P.upper b = P.upper a)
    (hu : P.up b = !P.up a) (t : ℤ) (μ : Ev N → ι) :
    E a.1 t (μ a) (μ b) = E a.1 t (μ (P.upper a)) (μ (predEv (P.upper a))) := by
  cases ha : P.up a
  · have e : P.upper a = a := by simp [upper, ha]
    have e' : P.upper b = succEv b := by simp [upper, hu, ha]
    rw [e, ← eq_predEv (e'.symm.trans (hb.trans e))]
  · have e : P.upper a = succEv a := by simp [upper, ha]
    have e' : P.upper b = b := by simp [upper, hu, ha]
    rw [← hb, e', ← eq_predEv (e.symm.trans (hb.symm.trans e')), hE]

variable {ι k : Type*} [CommRing k] (X : TangleEnd (Fin n) → TangleEnd (Fin n) → Bool →
  ι → ι → ι → ι → k) (E : Fin n → ℤ → ι → ι → k) (l r : C → Ev N)

/-- The coefficient of a crossing for given indices on the edges; the strand from the lower left
passes it at the event `l c` and that from the lower right at `r c`. -/
def crossWeight (μ : Ev N → ι) (c : C) : k :=
  X (P.ty (P.below (l c))) (P.ty (P.below (r c))) (P.leftOver c) (μ (P.below (l c)))
    (μ (P.below (r c))) (μ (P.above (r c))) (μ (P.above (l c)))

/-- The coefficient of an extremum for given indices on the edges. -/
def turnWeight (μ : Ev N → ι) (p : Ev N) : k :=
  E p.1 (P.turn p) (μ p) (μ (predEv p))

end Picture

variable {P : Picture N C} {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
  {Q : ObjectProperty (Hopf.FDRep k A)} [Q.IsMonoidal] [RightRigidCategory Q.FullSubcategory]
  [BraidedCategory Q.FullSubcategory] [RibbonCategory Q.FullSubcategory]
  {F : Fin n → Q.FullSubcategory} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {cov : ∀ a : TangleEnd (Fin n), ι → (endObject F a).obj.V →ₗ[k] k}
  {X : TangleEnd (Fin n) → TangleEnd (Fin n) → Bool → ι → ι → ι → ι → k}
  {E : Fin n → ℤ → ι → ι → k}
  (hX : ∀ a b o x y, lineCov cov [b, a] [y, x] ∘ₗ
    ((Generator.crossing a b o).eval F (noCouponMap F)).hom.1 =
      ∑ p : ι × ι, X a b o p.1 p.2 y x • lineCov cov [a, b] [p.1, p.2])
  (hcup : ∀ a x y, lineCov cov [a, a.flip] [x, y] ∘ₗ
    ((Generator.cup a).eval F (noCouponMap F)).hom.1 =
      E a.1 (if a.2 then 0 else 1) x y • lineCov cov [] [])
  (hcap : ∀ a, lineCov cov [] [] ∘ₗ ((Generator.cap a).eval F (noCouponMap F)).hom.1 =
      ∑ p : ι × ι, E a.1 (if a.2 then -1 else 0) p.1 p.2 • lineCov cov [a, a.flip] [p.1, p.2])
  (hE : ∀ i t x y, E i t x y = E i t y x)
  {l r : C → Ev N} (hl : ∀ p c, P.kind p = some (c, P.leftOver c) → p = l c)
  (hr : ∀ p c, P.kind p = some (c, !P.leftOver c) → p = r c)

include hX hcup hcap hE hl hr in
/-- The coordinates of an unfinished sweep: the sum over the indices on the edges that are
finished. -/
theorem Steps.lineCov_evalPath [DecidableEq C]
    {w : List (Slice (Fin n) (NoCoupon (Fin n)))} {L : List (Ev N)} {B : Finset (Ev N)}
    {D : Finset C} (h : Steps P w L B D) (m : Ev N → ι) :
    lineCov cov (L.map P.ty) (L.map m)
        ((evalPath F (noCouponMap F) w h.isPath).hom.1 (1 : k)) =
      ∑ μ ∈ familiesOver (univ.filter fun e => P.upper e ∈ B) m,
        (∏ c ∈ D, P.crossWeight X l r μ c) *
          ∏ p ∈ B with P.kind p = none, P.turnWeight E μ p := by
  induction h generalizing m with
  | nil =>
    have e : familiesOver (univ.filter fun e => P.upper e ∈ (∅ : Finset (Ev N))) m = {m} := by
      ext μ
      simp [mem_familiesOver, funext_iff]
    rw [e, sum_singleton]
    simp only [prod_empty, filter_empty, mul_one]
    rfl
  | @cross w A R B D a b a' b' c h hpB hqB hpq hc hka hkb ha hb hua hub hA hB ih =>
    obtain ⟨hnd, hiff⟩ := h.nodup_and_mem_line_iff
    have hna : a ≠ b := fun e => hpq (by rw [e])
    have la := (hiff a).1 (by simp)
    have lb := (hiff b).1 (by simp)
    have hne_a : P.lower a ≠ P.upper a := fun e => hpB (e ▸ la.1)
    have hne_b : P.lower b ≠ P.upper b := fun e => hqB (e ▸ lb.1)
    simp only [Finset.mem_insert, not_or] at hA hB
    have hset : (univ.filter fun e => P.upper e ∈ insert (P.upper a) (insert (P.upper b) B)) =
        insert a (insert b (univ.filter fun e => P.upper e ∈ B)) := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      refine or_congr ⟨fun he => Picture.eq_of_upper_eq_lower ha hne_a he hA.1, fun he => he ▸ rfl⟩
        (or_congr ⟨fun he => Picture.eq_of_upper_eq_lower hb hne_b he hB.2.1, fun he => he ▸ rfl⟩
          Iff.rfl)
    have hfilter : ((insert (P.upper a) (insert (P.upper b) B)).filter fun p => P.kind p = none) =
        B.filter fun p => P.kind p = none := by
      rw [filter_insert, if_neg (by simp [hka]), filter_insert, if_neg (by simp [hkb])]
    rw [hset, hfilter, sum_familiesOver_insert (by simp [hna, hpB])]
    have key := lineCov_evalPath_snoc cov (noCouponMap F) h.isPath
      (Steps.cross h hpB hqB hpq hc hka hkb ha hb hua hub (by simp [hA]) (by simp [hB])).isPath
      univ (fun p : ι × ι => X (P.ty a) (P.ty b) (P.leftOver c) p.1 p.2 (m b') (m a'))
      (fun p => A.map m ++ ([p.1, p.2] ++ R.map m)) (A.map m ++ ([m b', m a'] ++ R.map m))
      (lineCov_comp_padEnds cov (A.map P.ty) (R.map P.ty) _ univ _ _ _ _ _ (by simp) rfl
        (fun _ _ => rfl) (hX _ _ _ _ _))
    have e₁ : (A ++ b' :: a' :: R).map m = A.map m ++ ([m b', m a'] ++ R.map m) := by simp
    rw [e₁]
    refine key.trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_familiesOver_insert (by simp [hqB])]
    refine sum_congr rfl fun y _ => ?_
    rw [map_update_pair hnd, ih, mul_sum]
    refine sum_congr rfl fun μ hμ => ?_
    rw [mem_familiesOver] at hμ
    rw [prod_insert hc, mul_assoc]
    congr 1
    have hva : μ a = x := by
      rw [hμ a (by simp [hpB]), Function.update_of_ne hna, Function.update_self]
    have hvb : μ b = y := by rw [hμ b (by simp [hqB]), Function.update_self]
    have hva' : μ a' = m a' := by
      rw [hμ a' (by simp [hA]), Function.update_of_ne (fun e => hA.2.1 (by rw [e])),
        Function.update_of_ne (fun e => hA.1 (by rw [e]))]
    have hvb' : μ b' = m b' := by
      rw [hμ b' (by simp [hB]), Function.update_of_ne (fun e => hB.2.1 (by rw [e])),
        Function.update_of_ne (fun e => hB.1 (by rw [e]))]
    rw [Picture.crossWeight, ← hl _ _ hka, ← hr _ _ hkb, (Picture.below_upper ha hua).1,
      (Picture.below_upper ha hua).2, (Picture.below_upper hb hub).1,
      (Picture.below_upper hb hub).2, hva, hvb, hva', hvb']
  | @cup w A R B D a b h hpB hb hu hk ht hA hB ih =>
    have hab : a ≠ b := fun e => by rw [e] at hu; cases hq : P.up b <;> simp [hq] at hu
    have hA' := hA
    have hB' := hB
    simp only [Finset.mem_insert, not_or] at hA' hB'
    have hset : (univ.filter fun e => P.upper e ∈ insert (P.lower a) B) =
        univ.filter fun e => P.upper e ∈ B := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      refine ⟨fun he => he.resolve_left fun e' => ?_, .inr⟩
      rcases Picture.eq_or_eq_of_ends hab (.inl e') (.inr rfl) (.inr hb) with rfl | rfl
      exacts [hA'.1 e', hB'.1 e']
    have hfilter : ((insert (P.lower a) B).filter fun p => P.kind p = none) =
        insert (P.lower a) (B.filter fun p => P.kind p = none) := by
      rw [filter_insert, if_pos hk]
    rw [hset, hfilter]
    have key := lineCov_evalPath_snoc cov (noCouponMap F) h.isPath
      (Steps.cup h hpB hb hu hk ht hA hB).isPath (univ : Finset Unit)
      (fun _ => E a.1 (if P.up a then 0 else 1) (m a) (m b))
      (fun _ => A.map m ++ ([] ++ R.map m)) (A.map m ++ ([m a, m b] ++ R.map m))
      (lineCov_comp_padEnds cov (A.map P.ty) (R.map P.ty) _ univ _ _ _ _ _ (by simp) rfl
        (fun _ _ => rfl) ((hcup (P.ty a) _ _).trans (by simp; rfl)))
    have e₁ : (A ++ a :: b :: R).map m = A.map m ++ ([m a, m b] ++ R.map m) := by simp
    have e₂ : A.map m ++ ([] ++ R.map m) = (A ++ R).map m := by simp
    rw [e₁]
    refine key.trans ?_
    rw [Fintype.sum_unique, e₂, ih, mul_sum]
    refine sum_congr rfl fun μ hμ => ?_
    rw [mem_familiesOver] at hμ
    rw [prod_insert (by simp [hpB]), mul_left_comm]
    congr 2
    have hva : μ a = m a := hμ a (by simp [hA'])
    have hvb : μ b = m b := hμ b (by simp [hB'])
    rw [← hva, ← hvb, Picture.turnWeight, ht, P.lower_fst]
    exact Picture.eq_turn_of_lower hE hb hu _ μ
  | @cap w A R B D a b h hpB hb hu hk ht ih =>
    obtain ⟨hnd, hiff⟩ := h.nodup_and_mem_line_iff
    have hab : a ≠ b := fun e => by rw [e] at hu; cases hq : P.up b <;> simp [hq] at hu
    have hset : (univ.filter fun e => P.upper e ∈ insert (P.upper a) B) =
        insert a (insert b (univ.filter fun e => P.upper e ∈ B)) := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      refine ⟨fun he => ?_, ?_⟩
      · rcases he with he | he
        · rcases Picture.eq_or_eq_of_ends hab (.inl he) (.inl rfl) (.inl hb) with rfl | rfl <;> simp
        · exact .inr (.inr he)
      · rintro (rfl | rfl | he)
        exacts [.inl rfl, .inl hb, .inr he]
    have hfilter : ((insert (P.upper a) B).filter fun p => P.kind p = none) =
        insert (P.upper a) (B.filter fun p => P.kind p = none) := by
      rw [filter_insert, if_pos hk]
    rw [hset, hfilter, sum_familiesOver_insert (by simp [hab, hpB])]
    have key := lineCov_evalPath_snoc cov (noCouponMap F) h.isPath
      (Steps.cap h hpB hb hu hk ht).isPath univ
      (fun p : ι × ι => E a.1 (if P.up a then -1 else 0) p.1 p.2)
      (fun p => A.map m ++ ([p.1, p.2] ++ R.map m)) (A.map m ++ ([] ++ R.map m))
      (lineCov_comp_padEnds cov (A.map P.ty) (R.map P.ty) _ univ _ _ _ _ _ (by simp) rfl
        (fun _ _ => rfl) (hcap (P.ty a)))
    have e₁ : (A ++ R).map m = A.map m ++ ([] ++ R.map m) := by simp
    rw [e₁]
    refine key.trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_familiesOver_insert (by simp [hb, hpB])]
    refine sum_congr rfl fun y _ => ?_
    rw [map_update_pair hnd, ih, mul_sum]
    refine sum_congr rfl fun μ hμ => ?_
    rw [mem_familiesOver] at hμ
    rw [prod_insert (by simp [hpB]), mul_left_comm]
    congr 2
    have hva : μ a = x := by
      rw [hμ a (by simp [hpB]), Function.update_of_ne hab, Function.update_self]
    have hvb : μ b = y := by rw [hμ b (by simp [hb, hpB]), Function.update_self]
    rw [← hva, ← hvb, Picture.turnWeight, ht, P.upper_fst]
    exact Picture.eq_turn_of_upper hE hb hu _ μ

end Canon.BeadCalculus.Sweep

end
