/-
The map from a planar algebra to functions on the loops of a graph, given a frame.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Frame

/-!
# The map to functions on loops

Given an edge frame, a box with `m` points whose outer shading is that of the depth of a vertex
`v` is drawn to the right of the projection at `v` and expanded in the boxes of the loops at
`v`.  The coefficients transform under cups, caps, insertions and reflection as functions on
loops do in the planar algebra of the graph, with the weights of the frame, and they determine
the box.

## Main definitions

* `PlanarEmbedding.EdgeFrame.phi`: the coefficient of a box at a loop.

## Main results

* `PlanarEmbedding.EdgeFrame.phi_cup`, `phi_cap`, `phi_ins`, `phi_adj`, `phi_unit`: the rules.
* `PlanarEmbedding.EdgeFrame.eq_zero_of_phi_root`, `eq_zero_of_phi_odd`: injectivity.
-/

noncomputable section

namespace PlanarEmbedding

open DartWalk Finset ComplexConjugate

/-- Two numbers of points with an even sum give the same shading. -/
theorem shade_eq_of_even (s : Bool) {i j : ℕ} (h : Even (i + j)) : shade s i = shade s j := by
  rw [← shade_add_even s i h, ← shade_add_even s j (show Even (i + i) from ⟨i, rfl⟩)]
  congr 1
  omega

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {K : SubfactorCalculus W} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace EdgeFrame

variable (F : EdgeFrame K V E) {s : Bool}

/-- The coefficient of a box at a loop from `v`: the box is drawn to the right of the projection
at `v` and paired with the box of the loop. -/
def phi (s : Bool) (v : V) (l : List E) : W s →ₗ[ℂ] ℂ :=
  F.pair v l ∘ₗ (K.ins (F.dep v)).flip (F.proj v)

/-- The definition of the coefficient. -/
theorem phi_apply (v : V) (l : List E) (y : W s) :
    F.phi s v l y = F.pair v l (K.ins (F.dep v) y (F.proj v)) := rfl

/-- A box to the right of the projection at `v` lies between `v` and itself. -/
theorem between_ins_proj {v : V} {m : ℕ} {y : W s} (hv : s = shade false (F.dep v))
    (hy : y ∈ K.gr s m) : F.Between v v m (K.ins (F.dep v) y (F.proj v)) := by
  have key : ∀ z ∈ K.gr s m,
      K.act (F.dep v) (F.dep v) (F.proj v) (K.ins (F.dep v) z (F.proj v)) =
        K.ins (F.dep v) z (F.proj v) := by
    intro z hz
    have h := K.act_ins (q := 0) ⟨F.dep v, rfl⟩ hv (F.proj_mem v) hz (F.proj_mem v)
      (Nat.zero_le _)
    rw [Nat.add_zero, F.proj_act] at h
    exact h
  refine ⟨K.mem_of_eq (K.ins_mem hv hy (F.proj_mem v) (Nat.le_add_right _ _)) (by omega),
    key y hy, ?_⟩
  rw [K.adj_ins hv hy (F.proj_mem v) (Nat.le_add_right _ _), Nat.add_sub_cancel, F.adj_proj]
  exact key _ (K.adj_mem hy)

/-- A box to the right of the projection at `v` is the combination of the boxes of the loops at
`v` with its coefficients. -/
theorem ins_proj_eq_sum {v : V} {m : ℕ} {y : W s} (hm : Even m)
    (hv : s = shade false (F.dep v)) (hy : y ∈ K.gr s m) :
    K.ins (F.dep v) y (F.proj v) =
      ∑ l ∈ walksTo F.src F.tgt v v m, F.phi s v l y • F.pathVec v l := by
  refine F.eq_sum_pair ?_ (F.between_ins_proj hv hy)
  rw [Nat.even_iff] at hm ⊢
  omega

/-- The shading to the right of a walk. -/
theorem shade_endV {v : V} {a : List E} (ha : IsWalk F.src F.tgt v a)
    (hv : s = shade false (F.dep v)) :
    shade s a.length = shade false (F.dep (endV F.tgt v a)) := by
  rw [hv, ← shade_add]
  exact shade_eq_of_even false (F.parity ha)

/-- A list of the length of a sum splits at the first summand. -/
theorem split_walk {v : V} {n : ℕ} {l : List E} (h : IsWalk F.src F.tgt v l)
    (hn : n ≤ l.length) :
    ∃ p r, l = p ++ r ∧ p.length = n ∧ IsWalk F.src F.tgt v p ∧
      IsWalk F.src F.tgt (endV F.tgt v p) r := by
  refine ⟨l.take n, l.drop n, (List.take_append_drop n l).symm,
    List.length_take_of_le hn, ?_⟩
  rwa [← isWalk_append, List.take_append_drop]

/-- The empty diagram has coefficient one at the empty loop. -/
theorem phi_unit {v : V} (hv : s = shade false (F.dep v)) : F.phi s v [] (K.unit s) = 1 := by
  rw [phi_apply, K.unit_ins hv (F.proj_mem v) (Nat.le_add_right _ _)]
  exact (F.pair_pathVec (a := []) (a' := []) trivial trivial rfl).trans (if_pos rfl)

/-- A minimum contributes the root of the weight of the region above it over the weight of the
region below it, and only on loops that go back along the same dart. -/
theorem phi_cup {v : V} {m : ℕ} {y : W s} {a b : List E} {e f : E} (hm : Even m)
    (hv : s = shade false (F.dep v)) (hy : y ∈ K.gr s m) (hlen : a.length + b.length = m)
    (hw : IsWalk F.src F.tgt v (a ++ e :: f :: b))
    (hend : endV F.tgt v (a ++ e :: f :: b) = v) :
    F.phi s v (a ++ e :: f :: b) (K.cup a.length y) =
      if f = F.rev e then
        (Real.sqrt (F.lam (F.tgt e) / F.lam (F.src e)) : ℂ) * F.phi s v (a ++ b) y
      else 0 := by
  obtain ⟨ha, hefb⟩ := (isWalk_append _ _ _).mp hw
  obtain ⟨hu, hfb⟩ := (isWalk_cons _ _ _).mp hefb
  obtain ⟨hf, hb⟩ := (isWalk_cons _ _ _).mp hfb
  set w : ℂ := (Real.sqrt (F.lam (F.tgt e) / F.lam (F.src e)) : ℂ)
  have term : ∀ l ∈ walksTo F.src F.tgt v v m,
      F.pair v (a ++ e :: f :: b) (K.cup (F.dep v + a.length) (F.pathVec v l)) =
        if f = F.rev e ∧ l = a ++ b then w else 0 := by
    intro l hl
    obtain ⟨hll, hlw, -⟩ := mem_walksTo.mp hl
    obtain ⟨p, r, rfl, hp, hwp, hwr⟩ := F.split_walk hlw (show a.length ≤ l.length by omega)
    rw [List.length_append] at hll
    have hP := F.pathVec_mem hwp
    have hR : F.pathVec (endV F.tgt v p) r ∈ K.gr false (F.dep (endV F.tgt v p) +
        (r.length + F.dep (endV F.tgt (endV F.tgt v p) r))) :=
      K.mem_of_eq (F.pathVec_mem hwr) (Nat.add_assoc _ _ _)
    have h1 : K.cup (F.dep v + p.length) (F.pathVec v (p ++ r)) =
        K.act (F.dep v + p.length) (F.dep (endV F.tgt v p)) (F.pathVec v p)
          (K.cup (F.dep (endV F.tgt v p)) (F.pathVec (endV F.tgt v p) r)) := by
      rw [F.pathVec_append hlw]
      exact (K.act_cup (q := 0) (F.parity hwp) hP hR (Nat.zero_le _)).symm
    have h2 : K.act (F.dep (endV F.tgt v p)) (F.dep (endV F.tgt v p))
        (F.proj (endV F.tgt v p)) (K.cup (F.dep (endV F.tgt v p))
          (F.pathVec (endV F.tgt v p) r)) =
        K.cup (F.dep (endV F.tgt v p)) (F.pathVec (endV F.tgt v p) r) := by
      have h := K.act_cup (q := 0) ⟨_, rfl⟩ (F.proj_mem _) hR (Nat.zero_le _)
      rw [Nat.add_zero, F.proj_pathVec hwr] at h
      exact h
    rw [← hp, h1, F.pair_append_act ha hwp hp.symm
      (K.mem_of_eq (K.cup_mem hR (Nat.le_add_right _ _)) (Nat.add_assoc _ _ _)) h2]
    by_cases hap : a = p
    · subst hap
      rw [← hu] at hR hwr ⊢
      have hpar : Even (F.dep (F.tgt e) + 1 + F.dep (F.src e)) := by
        convert F.dep_parity e using 1; omega
      have hkr : K.act (F.dep (F.tgt e)) (F.dep (F.src e) + 1) (K.adj (F.edge e))
          (K.cup (F.dep (F.src e)) (F.pathVec (F.src e) r)) =
          w • F.pathVec (F.tgt e) (F.rev e :: r) := by
        rw [K.act_cup_self hpar (F.adj_edge_mem e) hR, F.adj_edge, map_smul,
          LinearMap.smul_apply, pathVec_cons, F.src_rev, F.tgt_rev]
      rw [if_pos rfl, pair_cons, hkr, map_smul, F.pair_pathVec hfb
        ((isWalk_cons _ _ _).mpr ⟨F.src_rev e, by rw [F.tgt_rev]; exact hwr⟩)
        (by simp only [List.length_cons]; omega)]
      by_cases h : f = F.rev e ∧ b = r
      · rw [if_pos (show f :: b = F.rev e :: r by rw [h.1, h.2]), if_pos ⟨h.1, by rw [h.2]⟩,
          smul_eq_mul, mul_one]
      · rw [if_neg (fun h' => h (List.cons.inj h')),
          if_neg (fun h' => h ⟨h'.1, (List.append_cancel_left h'.2).symm⟩), smul_zero]
    · rw [if_neg hap, if_neg fun h' => hap ((List.append_inj h'.2 hp).1).symm]
  rw [phi_apply, K.ins_cup hv hy (F.proj_mem v) (Nat.le_add_right _ _) (by omega),
    F.ins_proj_eq_sum hm hv hy, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun l hl => by rw [term l hl]]
  by_cases hfe : f = F.rev e
  · have hmem : a ++ b ∈ walksTo F.src F.tgt v v m := by
      have hte : F.tgt f = endV F.tgt v a := by rw [hfe, F.tgt_rev, hu]
      refine mem_walksTo.mpr ⟨by simp [hlen], (isWalk_append _ _ _).mpr ⟨ha, hte ▸ hb⟩, ?_⟩
      rw [endV_append, ← hte]
      simpa using hend
    rw [if_pos hfe, Finset.sum_eq_single_of_mem _ hmem
      (fun l _ hl => by rw [if_neg (fun h => hl h.2), mul_zero]), if_pos ⟨hfe, rfl⟩]
    exact mul_comm _ _
  · rw [if_neg hfe]
    exact Finset.sum_eq_zero fun l _ => by rw [if_neg (fun h => hfe h.1), mul_zero]

/-- A maximum sums over the darts that may pass below it, with the root of the weight of the
region below it over the weight of the region above it. -/
theorem phi_cap {v : V} {m : ℕ} {y : W s} {a b : List E} (hm : Even m)
    (hv : s = shade false (F.dep v)) (hy : y ∈ K.gr s (m + 2))
    (hlen : a.length + b.length = m) (hw : IsWalk F.src F.tgt v (a ++ b))
    (hend : endV F.tgt v (a ++ b) = v) :
    F.phi s v (a ++ b) (K.cap a.length y) =
      ∑ e with F.src e = endV F.tgt v a,
        (Real.sqrt (F.lam (F.tgt e) / F.lam (F.src e)) : ℂ) *
          F.phi s v (a ++ e :: F.rev e :: b) y := by
  obtain ⟨ha, hb⟩ := (isWalk_append _ _ _).mp hw
  have hm2 : Even (m + 2) := by rw [Nat.even_iff] at hm ⊢; omega
  have term : ∀ l ∈ walksTo F.src F.tgt v v (m + 2),
      F.pair v (a ++ b) (K.cap (F.dep v + a.length) (F.pathVec v l)) =
        ∑ e with F.src e = endV F.tgt v a,
          if l = a ++ e :: F.rev e :: b then
            (Real.sqrt (F.lam (F.tgt e) / F.lam (F.src e)) : ℂ) else 0 := by
    intro l hl
    obtain ⟨hll, hlw, -⟩ := mem_walksTo.mp hl
    obtain ⟨p, r, rfl, hp, hwp, hwr⟩ := F.split_walk hlw (show a.length ≤ l.length by omega)
    rw [List.length_append] at hll
    obtain ⟨e, f, r, rfl⟩ : ∃ e f r', r = e :: f :: r' := by
      rcases r with _ | ⟨e, _ | ⟨f, r⟩⟩
      · simp at hll; omega
      · simp at hll; omega
      · exact ⟨e, f, r, rfl⟩
    obtain ⟨he, hfr⟩ := (isWalk_cons _ _ _).mp hwr
    obtain ⟨hf, hr⟩ := (isWalk_cons _ _ _).mp hfr
    simp only [List.length_cons] at hll
    set u := endV F.tgt v p with hu
    have hP := F.pathVec_mem hwp
    have hR : F.pathVec u (e :: f :: r) ∈
        K.gr false (F.dep u + (r.length + F.dep (endV F.tgt u (e :: f :: r))) + 2) :=
      K.mem_of_eq (F.pathVec_mem hwr) (by simp only [List.length_cons]; omega)
    have h1 : K.cap (F.dep v + p.length) (F.pathVec v (p ++ e :: f :: r)) =
        K.act (F.dep v + p.length) (F.dep u) (F.pathVec v p)
          (K.cap (F.dep u) (F.pathVec u (e :: f :: r))) := by
      rw [F.pathVec_append hlw]
      exact (K.act_cap (q := 0) hP hR (Nat.zero_le _)).symm
    have h2 : K.act (F.dep u) (F.dep u) (F.proj u) (K.cap (F.dep u) (F.pathVec u (e :: f :: r))) =
        K.cap (F.dep u) (F.pathVec u (e :: f :: r)) := by
      have h := K.act_cap (q := 0) (F.proj_mem u) hR (Nat.zero_le _)
      rw [Nat.add_zero, F.proj_pathVec hwr] at h
      exact h
    have h3 : K.cap (F.dep u) (F.pathVec u (e :: f :: r)) =
        if F.rev e = f then
          (Real.sqrt (F.lam (F.tgt e) / F.lam (F.src e)) : ℂ) • F.pathVec u r else 0 := by
      rw [pathVec_cons, ← he, ← K.act_succ]
      conv_lhs => rw [show F.edge e = F.edge (F.rev (F.rev e)) by rw [F.rev_rev], F.edge_rev,
        map_smul, LinearMap.smul_apply, F.src_rev, F.tgt_rev]
      have h := F.adj_edge_pathVec (F.src_rev e) hfr
      rw [F.src_rev, F.tgt_rev] at h
      rw [h]
      split_ifs <;> simp
    rw [← hp, h1, F.pair_append_act ha hwp hp.symm
      (r := r.length + F.dep (endV F.tgt u (e :: f :: r)))
      (K.cap_mem hR (Nat.le_add_right _ _)) h2, h3]
    by_cases hap : a = p
    · subst hap
      rw [if_pos rfl, Finset.sum_eq_single_of_mem e (by simp [he, hu])
        (fun d _ hd => if_neg fun h => hd (List.cons.inj (List.append_cancel_left h)).1.symm)]
      by_cases hfe : F.rev e = f
      · subst hfe
        rw [F.tgt_rev, he] at hr
        rw [if_pos rfl, map_smul, F.pair_pathVec hb hr (by omega)]
        by_cases hbr : b = r
        · subst hbr
          rw [if_pos rfl, if_pos rfl, smul_eq_mul, mul_one]
        · rw [if_neg hbr, smul_zero,
            if_neg fun h => hbr (List.cons.inj (List.cons.inj (List.append_cancel_left h)).2).2.symm]
      · rw [if_neg hfe, map_zero,
          if_neg fun h => hfe (List.cons.inj (List.cons.inj (List.append_cancel_left h)).2).1.symm]
    · rw [if_neg hap]
      exact (Finset.sum_eq_zero fun d _ =>
        if_neg fun h => hap (List.append_inj h hp).1.symm).symm
  rw [phi_apply, K.ins_cap hv hy (F.proj_mem v) (Nat.le_add_right _ _) (by omega),
    F.ins_proj_eq_sum hm2 hv hy, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun l hl => by rw [term l hl, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  replace he : F.src e = endV F.tgt v a := (Finset.mem_filter.mp he).2
  have hmem : a ++ e :: F.rev e :: b ∈ walksTo F.src F.tgt v v (m + 2) := by
    refine mem_walksTo.mpr ⟨by simp; omega, ?_, ?_⟩
    · simp [ha, hb, he, F.src_rev, F.tgt_rev]
    · simpa [he, F.tgt_rev] using hend
  rw [Finset.sum_eq_single_of_mem _ hmem (fun l _ hl => by rw [if_neg hl, mul_zero]), if_pos rfl]
  exact mul_comm _ _

/-- Inserting a box multiplies the coefficients, on loops through which the inserted part
returns to its starting vertex, and gives zero on the others. -/
theorem phi_ins {t : Bool} {v : V} {m : ℕ} {x : W t} {y : W s} {a c b : List E} (hm : Even m)
    (hc : Even c.length) (hv : s = shade false (F.dep v)) (ht : t = shade s a.length)
    (hx : x ∈ K.gr t c.length) (hy : y ∈ K.gr s m) (hlen : a.length + b.length = m)
    (hw : IsWalk F.src F.tgt v (a ++ (c ++ b))) (hend : endV F.tgt v (a ++ (c ++ b)) = v) :
    F.phi s v (a ++ (c ++ b)) (K.ins a.length x y) =
      if endV F.tgt (endV F.tgt v a) c = endV F.tgt v a then
        F.phi t (endV F.tgt v a) c x * F.phi s v (a ++ b) y
      else 0 := by
  obtain ⟨ha, hcb⟩ := (isWalk_append _ _ _).mp hw
  obtain ⟨hcw, hb⟩ := (isWalk_append _ _ _).mp hcb
  set u := endV F.tgt v a with hu
  have htu : t = shade false (F.dep u) := ht.trans (F.shade_endV ha hv)
  have term : ∀ l ∈ walksTo F.src F.tgt v v m,
      F.pair v (a ++ (c ++ b)) (K.ins (F.dep v + a.length) x (F.pathVec v l)) =
        if l = a ++ b ∧ endV F.tgt u c = u then F.phi t u c x else 0 := by
    intro l hl
    obtain ⟨hll, hlw, -⟩ := mem_walksTo.mp hl
    obtain ⟨p, r, rfl, hp, hwp, hwr⟩ := F.split_walk hlw (show a.length ≤ l.length by omega)
    rw [List.length_append] at hll
    set up := endV F.tgt v p with hup
    have htp : t = shade false (F.dep up) := (ht.trans (by rw [hp])).trans (F.shade_endV hwp hv)
    have hP := F.pathVec_mem hwp
    have hR : F.pathVec up r ∈ K.gr false (F.dep up + (r.length + F.dep (endV F.tgt up r))) :=
      K.mem_of_eq (F.pathVec_mem hwr) (Nat.add_assoc _ _ _)
    have h1 : K.ins (F.dep v + p.length) x (F.pathVec v (p ++ r)) =
        K.act (F.dep v + p.length) (F.dep up) (F.pathVec v p)
          (K.ins (F.dep up) x (F.pathVec up r)) := by
      rw [F.pathVec_append hlw]
      exact (K.act_ins (q := 0) (F.parity hwp) htp hP hx hR (Nat.zero_le _)).symm
    have h2 : K.act (F.dep up) (F.dep up) (F.proj up) (K.ins (F.dep up) x (F.pathVec up r)) =
        K.ins (F.dep up) x (F.pathVec up r) := by
      have h := K.act_ins (q := 0) ⟨_, rfl⟩ htp (F.proj_mem up) hx hR (Nat.zero_le _)
      rw [Nat.add_zero, F.proj_pathVec hwr] at h
      exact h
    rw [← hp, h1, F.pair_append_act ha hwp hp.symm
      (r := r.length + F.dep (endV F.tgt up r) + c.length)
      (K.mem_of_eq (K.ins_mem htp hx hR (Nat.le_add_right _ _)) (by simp only [hup]; omega)) h2]
    by_cases hap : a = p
    · subst hap
      rw [if_pos rfl]
      have h3 : K.ins (F.dep u) x (F.pathVec u r) = ∑ d ∈ walksTo F.src F.tgt u u c.length,
          F.phi t u d x • K.act (F.dep u + d.length) (F.dep (endV F.tgt u d)) (F.pathVec u d)
            (F.pathVec u r) := by
        conv_lhs => rw [← F.proj_pathVec hwr,
          ← K.ins_act_left htp (F.proj_mem _) hx hR le_rfl, F.ins_proj_eq_sum hc htu hx,
          map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hdl, -, hde⟩ := mem_walksTo.mp hd
        rw [map_smul, LinearMap.smul_apply, hdl, hde]
      rw [h3, map_sum]
      have h4 : ∀ d ∈ walksTo F.src F.tgt u u c.length,
          F.pair u (c ++ b) (F.phi t u d x • K.act (F.dep u + d.length)
            (F.dep (endV F.tgt u d)) (F.pathVec u d) (F.pathVec u r)) =
          if c = d ∧ b = r then F.phi t u d x else 0 := by
        intro d hd
        obtain ⟨hdl, hdw, hde⟩ := mem_walksTo.mp hd
        rw [map_smul, F.pair_append_act hcw hdw hdl.symm (by rw [hde]; exact hR)
          (by rw [hde]; exact F.proj_pathVec hwr)]
        by_cases hcd : c = d
        · subst hcd
          rw [hde] at hb ⊢
          rw [if_pos rfl, F.pair_pathVec hb hwr (by omega)]
          by_cases hbr : b = r <;> simp [hbr]
        · rw [if_neg hcd, smul_zero, if_neg fun h => hcd h.1]
      rw [Finset.sum_congr rfl h4]
      by_cases hce : endV F.tgt u c = u
      · rw [Finset.sum_eq_single_of_mem c (mem_walksTo.mpr ⟨rfl, hcw, hce⟩)
          (fun d _ hd => if_neg fun h => hd h.1.symm)]
        by_cases hbr : b = r
        · subst hbr
          rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, hce⟩]
        · rw [if_neg fun h => hbr h.2,
            if_neg fun h => hbr (List.append_cancel_left h.1).symm]
      · rw [if_neg fun h => hce h.2]
        exact Finset.sum_eq_zero fun d hd => if_neg fun h => hce (by
          rw [h.1]; exact (mem_walksTo.mp hd).2.2)
    · rw [if_neg hap, if_neg fun h => hap (List.append_inj h.1 hp).1.symm]
  rw [phi_apply, K.ins_ins hv ht hy hx (F.proj_mem v) (Nat.le_add_right _ _) (by omega),
    F.ins_proj_eq_sum hm hv hy, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun l hl => by rw [term l hl]]
  by_cases hce : endV F.tgt u c = u
  · have hmem : a ++ b ∈ walksTo F.src F.tgt v v m := by
      refine mem_walksTo.mpr ⟨by simp [hlen], (isWalk_append _ _ _).mpr ⟨ha, by rwa [hce] at hb⟩, ?_⟩
      rw [endV_append, endV_append, ← hu, hce] at hend
      rw [endV_append, ← hu, hend]
    rw [if_pos hce, Finset.sum_eq_single_of_mem _ hmem
      (fun l _ hl => by rw [if_neg (fun h => hl h.1), mul_zero]), if_pos ⟨rfl, hce⟩]
    exact mul_comm _ _
  · rw [if_neg hce]
    exact Finset.sum_eq_zero fun l _ => by rw [if_neg (fun h => hce h.2), mul_zero]

/-- Reflection of the box of a walk is a multiple of the box of the walk backwards. -/
theorem adj_pathVec {v : V} {l : List E} (h : IsWalk F.src F.tgt v l) :
    K.adj (F.pathVec v l) = (Real.sqrt (F.lam (endV F.tgt v l) / F.lam v) : ℂ) •
      F.pathVec (endV F.tgt v l) (revWalk F.rev l) := by
  induction l generalizing v with
  | nil =>
    rw [endV_nil, revWalk_nil, pathVec_nil, F.adj_proj, div_self (F.lam_pos v).ne',
      Real.sqrt_one, Complex.ofReal_one, one_smul]
  | cons e l ih =>
    obtain ⟨rfl, hl⟩ := (isWalk_cons _ _ _).mp h
    rw [endV_cons, revWalk_cons]
    set w := endV F.tgt (F.tgt e) l with hw
    obtain ⟨hback, hbackend⟩ := isWalk_revWalk (rev := F.rev) F.src_rev F.tgt_rev hl
    rw [← hw] at hback hbackend
    have hwalk : IsWalk F.src F.tgt w (revWalk F.rev l ++ [F.rev e]) := by
      simp [hback, hbackend, F.src_rev]
    have hg : F.pathVec (F.tgt e) l ∈ K.gr false (F.dep (F.tgt e) + (l.length + F.dep w)) :=
      K.mem_of_eq (F.pathVec_mem hl) (by rw [← hw]; omega)
    have hpar : Even (F.dep (F.tgt e) + (l.length + F.dep w)) := by
      rw [← Nat.add_assoc]
      exact F.parity hl
    rw [pathVec_cons, K.adj_act hpar (F.edge_mem e) hg, ih hl, ← hw, F.adj_edge,
      F.pathVec_append hwalk, hbackend, pathVec_singleton, length_revWalk,
      Nat.add_comm (F.dep w) l.length]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [← Complex.ofReal_mul,
      ← Real.sqrt_mul (div_pos (F.lam_pos _) (F.lam_pos _)).le]
    congr 3
    field_simp [(F.lam_pos (F.tgt e)).ne', (F.lam_pos (F.src e)).ne']

/-- The coefficient of the reflected box is the conjugate one at the loop backwards. -/
theorem phi_adj {v : V} {m : ℕ} {y : W s} {l : List E} (hm : Even m)
    (hv : s = shade false (F.dep v)) (hy : y ∈ K.gr s m)
    (hl : l ∈ walksTo F.src F.tgt v v m) :
    F.phi s v l (K.adj y) = conj (F.phi s v (revWalk F.rev l) y) := by
  have hrev : ∀ {d : List E}, d ∈ walksTo F.src F.tgt v v m →
      revWalk F.rev d ∈ walksTo F.src F.tgt v v m := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := mem_walksTo.mp hd
    obtain ⟨h4, h5⟩ := isWalk_revWalk (rev := F.rev) F.src_rev F.tgt_rev h2
    rw [h3] at h4 h5
    exact mem_walksTo.mpr ⟨by rw [length_revWalk, h1], h4, h5⟩
  have h : K.ins (F.dep v) (K.adj y) (F.proj v) =
      K.adj (K.ins (F.dep v) y (F.proj v)) := by
    rw [K.adj_ins hv hy (F.proj_mem v) (Nat.le_add_right _ _), Nat.add_sub_cancel, F.adj_proj]
  rw [phi_apply, h, F.ins_proj_eq_sum hm hv hy, map_sum, map_sum]
  obtain ⟨hll, hlw, -⟩ := mem_walksTo.mp hl
  rw [Finset.sum_eq_single_of_mem (revWalk F.rev l) (hrev hl)]
  · obtain ⟨-, h2, h3⟩ := mem_walksTo.mp (hrev hl)
    rw [map_smulₛₗ, map_smul, F.adj_pathVec h2, h3, div_self (F.lam_pos v).ne', Real.sqrt_one,
      Complex.ofReal_one, one_smul, revWalk_revWalk F.rev_rev,
      F.pair_pathVec hlw hlw rfl, if_pos rfl, smul_eq_mul, mul_one]
  · intro d hd hne
    obtain ⟨hdl, hdw, hde⟩ := mem_walksTo.mp hd
    rw [map_smulₛₗ, map_smul, F.adj_pathVec hdw, hde, map_smul]
    obtain ⟨hdl', hdw', -⟩ := mem_walksTo.mp (hrev hd)
    rw [F.pair_pathVec hlw hdw' (by omega),
      if_neg fun h' => hne (by rw [h', revWalk_revWalk F.rev_rev]), smul_zero, smul_zero]

/-- A box with unshaded outer region all of whose coefficients at the root vanish is zero. -/
theorem eq_zero_of_phi_root {r : V} (hd : F.dep r = 0) (hp : F.proj r = K.unit false) {m : ℕ}
    {y : W false} (hm : Even m) (hy : y ∈ K.gr false m)
    (h : ∀ l ∈ walksTo F.src F.tgt r r m, F.phi false r l y = 0) : y = 0 := by
  have h1 := F.ins_proj_eq_sum (v := r) hm (by rw [hd]; rfl) hy
  rw [hd, hp, K.ins_unit hy] at h1
  rw [h1, Finset.sum_eq_zero fun l hl => by rw [h l hl, zero_smul]]

/-- A box with shaded outer region all of whose coefficients next to the root vanish is zero. -/
theorem eq_zero_of_phi_odd {r : V} (hd : F.dep r = 0) (hp : F.proj r = K.unit false) {m : ℕ}
    {y : W true} (hm : Even m) (hy : y ∈ K.gr true m)
    (h : ∀ e, F.src e = r →
      ∀ l ∈ walksTo F.src F.tgt (F.tgt e) (F.tgt e) m, F.phi true (F.tgt e) l y = 0) :
    y = 0 := by
  have hC : ∀ b, K.cup 0 (K.unit b) ∈ K.gr b 2 := fun b => K.cup_mem (K.unit_mem b) le_rfl
  have hZ : K.ins 1 y (K.cup 0 (K.unit false)) = 0 := by
    have hc := F.complete r
    rw [hd, hp] at hc
    rw [← hc, map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    obtain rfl : F.src e = r := (Finset.mem_filter.mp he).2
    have ht : true = shade false (F.dep (F.tgt e)) := by
      have h1 := F.dep_parity e
      rw [hd, Nat.zero_add] at h1
      exact shade_eq_of_even false (i := 1) h1
    have hz : K.ins (F.dep (F.tgt e)) y (F.proj (F.tgt e)) = 0 := by
      rw [F.ins_proj_eq_sum hm ht hy]
      exact Finset.sum_eq_zero fun l hl => by rw [h e rfl l hl, zero_smul]
    have hadj : K.adj (F.edge e) ∈ K.gr false (F.dep (F.tgt e) + 1) :=
      K.mem_of_eq (F.adj_edge_mem e) (by rw [hd])
    have h0 : K.ins (F.dep (F.tgt e) + 0) y (K.adj (F.edge e)) = 0 := by
      rw [Nat.add_zero, ← F.proj_adj_edge e,
        ← K.ins_act_left ht (F.proj_mem _) hy hadj le_rfl, hz, map_zero, LinearMap.zero_apply]
    have h1 := K.act_ins (c := 1) (q := 0) (r := 1)
      (by have := F.dep_parity e; rwa [hd, Nat.zero_add] at this) ht
      (K.mem_of_eq (F.edge_mem e) (by rw [hd, Nat.zero_add])) hy hadj (Nat.zero_le _)
    rw [h0, map_zero] at h1
    simpa using h1.symm
  have h2 : K.ins 2 y (K.cup 1 (K.cup 0 (K.unit true))) = 0 := by
    have h3 := K.ins_ins (s := true) (t := false) (u := true) (p := 1) (q := 1) rfl rfl (hC false)
      hy (hC true) (by omega) (by omega)
    rw [hZ, map_zero, LinearMap.zero_apply,
      K.ins_cup (show false = shade true 1 from rfl) (K.unit_mem false) (hC true) (by omega) le_rfl,
      K.unit_ins (show false = shade true 1 from rfl) (hC true) (by omega)] at h3
    simpa using h3.symm
  have hD : K.cup 1 (K.cup 0 (K.unit true)) ∈ K.gr true (2 + 2) := K.cup_mem (hC true) (by omega)
  have h4 : K.ins 0 y (K.cup 0 (K.unit true)) = 0 := by
    have h5 := K.cap_ins_left (p := 0) (q := 0) (shade_zero true).symm hy hD le_rfl (by omega)
    rwa [Nat.zero_add, h2, map_zero, K.cap_cup_succ (hC true) (by omega), eq_comm] at h5
  have h6 := K.cap_ins_right (p := 0) (q := 0) (shade_zero true).symm hy
    (show K.cup 0 (K.unit true) ∈ K.gr true (0 + 2) from hC true) le_rfl le_rfl
  rw [h4, map_zero, K.cap_cup_self (K.unit_mem true) le_rfl, map_smul, K.ins_unit hy, eq_comm,
    smul_eq_zero] at h6
  exact h6.resolve_left (Complex.ofReal_ne_zero.mpr K.δ_pos.ne')

end EdgeFrame

end PlanarEmbedding

end
