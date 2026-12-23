import Canon.Models.PLTorus.Header


open FirstHomology Geometry Geometry.SimplicialComplex

noncomputable section

namespace PLTorusModel

section Cycles

variable {X : Type} [TopologicalSpace X] (P : PLManifold 2 X)

theorem segPth_fst (s : Finset (EuclideanSpace ℝ (Fin P.N))) (hs : s ∈ P.complex.faces)
    (x y : EuclideanSpace ℝ (Fin P.N)) (hx : x ∈ convexHull ℝ (s : Set _))
    (hy : y ∈ convexHull ℝ (s : Set _)) :
    (segPth P s hs x y hx hy).1 = P.homeo ⟨x, P.complex.convexHull_subset_space hs hx⟩ := by
  rw [← (segPth P s hs x y hx hy).2.2.source]
  exact congrArg P.homeo (Subtype.ext (AffineMap.lineMap_apply_zero x y))

theorem segPth_snd (s : Finset (EuclideanSpace ℝ (Fin P.N))) (hs : s ∈ P.complex.faces)
    (x y : EuclideanSpace ℝ (Fin P.N)) (hx : x ∈ convexHull ℝ (s : Set _))
    (hy : y ∈ convexHull ℝ (s : Set _)) :
    (segPth P s hs x y hx hy).2.1 = P.homeo ⟨y, P.complex.convexHull_subset_space hs hy⟩ := by
  rw [← (segPth P s hs x y hx hy).2.2.target]
  exact congrArg P.homeo (Subtype.ext (AffineMap.lineMap_apply_one x y))

theorem Edge.fst_mem (e : Edge P) : e.1.1 ∈ P.complex.space :=
  P.complex.subset_space e.2.choose_spec.1 e.2.choose_spec.2.2.1

theorem Edge.snd_mem (e : Edge P) : e.1.2 ∈ P.complex.space :=
  P.complex.subset_space e.2.choose_spec.1 e.2.choose_spec.2.2.2.1

theorem bd_single (γ : Pth X) :
    bd ℝ X (Finsupp.single γ 1) = Finsupp.single γ.2.1 1 - Finsupp.single γ.1 1 := by
  rw [bd, Finsupp.linearCombination_single, one_smul]

open scoped Classical in
theorem bd_apply (z : Pth X →₀ ℝ) (y : X) :
    bd ℝ X z y =
      z.sum fun γ r => r * ((if γ.2.1 = y then 1 else 0) - if γ.1 = y then 1 else 0) := by
  rw [bd, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun γ _ => ?_
  rw [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply,
    smul_eq_mul]

open scoped Classical in
theorem bd_edgeSing_apply (c : Edge P →₀ ℝ) (y : X) :
    bd ℝ X (edgeSing P c) y = c.sum fun e r => r *
      ((if P.homeo ⟨e.1.2, Edge.snd_mem P e⟩ = y then 1 else 0) -
        if P.homeo ⟨e.1.1, Edge.fst_mem P e⟩ = y then 1 else 0) := by
  rw [bd_apply, edgeSing, Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _)]
  refine Finsupp.sum_congr fun e _ => ?_
  rw [edgePth, segPth_snd, segPth_fst]

open scoped Classical in
theorem edgeBdry_apply (c : Edge P →₀ ℝ) (x : EuclideanSpace ℝ (Fin P.N)) :
    edgeBdry P c x = c.sum fun e r => r *
      ((if e.1.2 = x then 1 else 0) - if e.1.1 = x then 1 else 0) := by
  rw [edgeBdry, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun e _ => ?_
  rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> ring

theorem bd_edgeSing_homeo (c : Edge P →₀ ℝ) {x : EuclideanSpace ℝ (Fin P.N)}
    (hx : x ∈ P.complex.space) : bd ℝ X (edgeSing P c) (P.homeo ⟨x, hx⟩) = edgeBdry P c x := by
  rw [bd_edgeSing_apply, edgeBdry_apply]
  refine Finsupp.sum_congr fun e _ => ?_
  simp only [P.homeo.injective.eq_iff, Subtype.mk.injEq]

theorem edgeBdry_apply_of_notMem (c : Edge P →₀ ℝ) {x : EuclideanSpace ℝ (Fin P.N)}
    (hx : x ∉ P.complex.space) : edgeBdry P c x = 0 := by
  rw [edgeBdry_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  beta_reduce
  rw [if_neg (ne_of_mem_of_not_mem (Edge.snd_mem P e) hx),
    if_neg (ne_of_mem_of_not_mem (Edge.fst_mem P e) hx), sub_zero, mul_zero]

end Cycles

theorem edgeCycleGoal : EdgeCycleGoal := by
  intro X _ P c
  rw [Zc, LinearMap.mem_ker]
  constructor
  · intro h
    ext x
    by_cases hx : x ∈ P.complex.space
    · rw [← bd_edgeSing_homeo P c hx, h, Finsupp.zero_apply, Finsupp.zero_apply]
    · rw [edgeBdry_apply_of_notMem P c hx, Finsupp.zero_apply]
  · intro h
    ext y
    obtain ⟨⟨x, hx⟩, rfl⟩ := P.homeo.surjective y
    rw [bd_edgeSing_homeo P c hx, h, Finsupp.zero_apply, Finsupp.zero_apply]

section Dual

variable {X : Type} [TopologicalSpace X] (P : PLManifold 2 X)

theorem bary_mem_space {t : Finset (EuclideanSpace ℝ (Fin P.N))} (ht : t ∈ P.complex.faces) :
    bary P t ∈ P.complex.space :=
  P.complex.convexHull_subset_space ht
    (bary_mem P subset_rfl (P.complex.nonempty_of_mem_faces ht))

theorem bary_eq_sum {t : Finset (EuclideanSpace ℝ (Fin P.N))} (hc : t.card = 3) :
    bary P t = ∑ y ∈ t, (3 : ℝ)⁻¹ • y := by
  rw [bary, Finset.centerMass, Finset.sum_const, hc, nsmul_eq_mul, mul_one]
  simp only [one_smul, id, Nat.cast_ofNat]
  exact Finset.smul_sum

theorem bary_injOn {t t' : Finset (EuclideanSpace ℝ (Fin P.N))} (ht : t ∈ P.complex.faces)
    (ht' : t' ∈ P.complex.faces) (hc : t.card = 3) (hc' : t'.card = 3)
    (h : bary P t = bary P t') : t = t' := by
  classical
  by_contra hne
  have hsub : ¬ t ⊆ t' := fun hs => hne (Finset.eq_of_subset_of_card_le hs (by rw [hc, hc']))
  obtain ⟨x, hxt, hxt'⟩ := Finset.not_subset.1 hsub
  have hb : bary P t ∈ convexHull ℝ ((t ∩ t' : Finset _) : Set _) := by
    rw [Finset.coe_inter]
    exact P.complex.inter_subset_convexHull ht ht'
      ⟨bary_mem P subset_rfl (P.complex.nonempty_of_mem_faces ht),
        h ▸ bary_mem P subset_rfl (P.complex.nonempty_of_mem_faces ht')⟩
  obtain ⟨w, -, hw1, hwx⟩ := Finset.mem_convexHull'.1 hb
  have key := (P.complex.indep ht).eq_of_sum_eq_sum_subtype (w₁ := fun _ => (3 : ℝ)⁻¹)
    (w₂ := fun y => if y ∈ t' then w y else 0) ?_ ?_ x hxt
  · rw [if_neg hxt'] at key
    norm_num at key
  · rw [Finset.sum_const, hc, Finset.sum_ite_mem, hw1]
    norm_num
  · rw [← bary_eq_sum P hc]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, hwx]

theorem bd_dualChain (f : DualEdge P) :
    bd ℝ X (dualChain P f) = Finsupp.single (P.homeo ⟨_, bary_mem_space P f.2.2.1⟩) 1 -
      Finsupp.single (P.homeo ⟨_, bary_mem_space P f.2.1⟩) 1 := by
  simp only [dualChain, map_add, bd_single, segPth_fst, segPth_snd]
  abel

open scoped Classical in
theorem bd_dualSing_apply (d : DualEdge P →₀ ℝ) (y : X) :
    bd ℝ X (dualSing P d) y = d.sum fun f r => r *
      ((if P.homeo ⟨_, bary_mem_space P f.2.2.1⟩ = y then 1 else 0) -
        if P.homeo ⟨_, bary_mem_space P f.2.1⟩ = y then 1 else 0) := by
  rw [dualSing, map_finsuppSum, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun f _ => ?_
  rw [map_smul, bd_dualChain, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply,
    Finsupp.single_apply, smul_eq_mul]

open scoped Classical in
theorem dualBdry_apply (d : DualEdge P →₀ ℝ) (u : Finset (EuclideanSpace ℝ (Fin P.N))) :
    dualBdry P d u = d.sum fun f r => r *
      ((if f.1.2 = u then 1 else 0) - if f.1.1 = u then 1 else 0) := by
  rw [dualBdry, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun f _ => ?_
  rw [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> ring

open scoped Classical in
theorem bd_dualSing_homeo (d : DualEdge P →₀ ℝ) {u : Finset (EuclideanSpace ℝ (Fin P.N))}
    (hu : u ∈ P.complex.faces) (hc : u.card = 3) :
    bd ℝ X (dualSing P d) (P.homeo ⟨_, bary_mem_space P hu⟩) = dualBdry P d u := by
  rw [bd_dualSing_apply, dualBdry_apply]
  refine Finsupp.sum_congr fun f _ => ?_
  have e2 : P.homeo ⟨_, bary_mem_space P f.2.2.1⟩ = P.homeo ⟨_, bary_mem_space P hu⟩ ↔
      f.1.2 = u := by
    rw [P.homeo.injective.eq_iff, Subtype.mk.injEq]
    exact ⟨bary_injOn P f.2.2.1 hu f.2.2.2.2.1 hc, fun h => h ▸ rfl⟩
  have e1 : P.homeo ⟨_, bary_mem_space P f.2.1⟩ = P.homeo ⟨_, bary_mem_space P hu⟩ ↔
      f.1.1 = u := by
    rw [P.homeo.injective.eq_iff, Subtype.mk.injEq]
    exact ⟨bary_injOn P f.2.1 hu f.2.2.2.1 hc, fun h => h ▸ rfl⟩
  rw [if_congr e2 rfl rfl, if_congr e1 rfl rfl]

end Dual

theorem dualCycleGoal : DualCycleGoal := by
  classical
  intro X _ P d
  rw [Zc, LinearMap.mem_ker]
  constructor
  · intro h
    ext u
    by_cases hu : u ∈ P.complex.faces ∧ u.card = 3
    · rw [← bd_dualSing_homeo P d hu.1 hu.2, h, Finsupp.zero_apply, Finsupp.zero_apply]
    · rw [dualBdry_apply, Finsupp.zero_apply]
      refine Finset.sum_eq_zero fun f _ => ?_
      beta_reduce
      rw [if_neg fun (e : f.1.2 = u) => hu ⟨e ▸ f.2.2.1, e ▸ f.2.2.2.2.1⟩,
        if_neg fun (e : f.1.1 = u) => hu ⟨e ▸ f.2.1, e ▸ f.2.2.2.1⟩, sub_zero, mul_zero]
  · intro h
    ext y
    by_cases hy : ∃ (u : Finset (EuclideanSpace ℝ (Fin P.N))) (hu : u ∈ P.complex.faces),
        u.card = 3 ∧ P.homeo ⟨_, bary_mem_space P hu⟩ = y
    · obtain ⟨u, hu, hc, rfl⟩ := hy
      rw [bd_dualSing_homeo P d hu hc, h, Finsupp.zero_apply, Finsupp.zero_apply]
    · rw [bd_dualSing_apply, Finsupp.zero_apply]
      refine Finset.sum_eq_zero fun f _ => ?_
      beta_reduce
      rw [if_neg fun e => hy ⟨_, f.2.2.1, f.2.2.2.2.1, e⟩,
        if_neg fun e => hy ⟨_, f.2.1, f.2.2.2.1, e⟩, sub_zero, mul_zero]

section Orient

variable {X : Type} [TopologicalSpace X] {P : PLManifold 2 X} (o : P.complex.Orientation 2)

theorem o_rot (p q a : EuclideanSpace ℝ (Fin P.N)) : o.toFun ![p, q, a] = o.toFun ![a, p, q] := by
  have h := o.toFun_comp_perm ![a, p, q] (finRotate 3)
  have hs : Equiv.Perm.sign (finRotate 3) = 1 := by decide
  have hf : (![a, p, q] ∘ finRotate 3 : Fin 3 → _) = ![p, q, a] := by
    funext i
    fin_cases i <;> rfl
  rw [hf, hs] at h
  rw [h, Units.val_one, one_mul]

theorem o_swap (p q a : EuclideanSpace ℝ (Fin P.N)) :
    o.toFun ![q, p, a] = -o.toFun ![p, q, a] := by
  have h := o.toFun_comp_perm ![p, q, a] (Equiv.swap 0 1)
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have hf : (![p, q, a] ∘ Equiv.swap (0 : Fin 3) 1 : Fin 3 → _) = ![q, p, a] := by
    funext i
    fin_cases i <;> rfl
  rw [hf, hs] at h
  rw [h, Units.val_neg, Units.val_one, neg_one_mul]

theorem o_eq_zero_of_eq₀₂ (p q : EuclideanSpace ℝ (Fin P.N)) : o.toFun ![p, q, p] = 0 :=
  o.toFun_eq_zero _ fun h => absurd (h.1 (show ![p, q, p] 0 = ![p, q, p] 2 from rfl))
    (by decide)

theorem o_eq_zero_of_eq₁₂ (p q : EuclideanSpace ℝ (Fin P.N)) : o.toFun ![p, q, q] = 0 :=
  o.toFun_eq_zero _ fun h => absurd (h.1 (show ![p, q, q] 1 = ![p, q, q] 2 from rfl))
    (by decide)

theorem o_eq_zero_of_eq₀₁ (p q : EuclideanSpace ℝ (Fin P.N)) : o.toFun ![p, p, q] = 0 :=
  o.toFun_eq_zero _ fun h => absurd (h.1 (show ![p, p, q] 0 = ![p, p, q] 1 from rfl))
    (by decide)

theorem inj_three {p q a : EuclideanSpace ℝ (Fin P.N)} (hpq : p ≠ q) (hpa : p ≠ a)
    (hqa : q ≠ a) : Function.Injective ![p, q, a] := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact absurd h hpq
      | exact absurd h.symm hpq
      | exact absurd h hpa
      | exact absurd h.symm hpa
      | exact absurd h hqa
      | exact absurd h.symm hqa

theorem image_three (p q a : EuclideanSpace ℝ (Fin P.N)) :
    Finset.univ.image ![p, q, a] = insert a ({p, q} : Finset _) := by
  ext x
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    fin_cases i
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact Finset.mem_insert_self _ _
  · intro h
    rcases Finset.mem_insert.1 h with rfl | h
    · exact Finset.mem_image.2 ⟨2, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_insert.1 h with rfl | h
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    rw [Finset.mem_singleton.1 h]
    exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩

theorem image_two (p q : EuclideanSpace ℝ (Fin P.N)) :
    Finset.univ.image ![p, q] = ({p, q} : Finset _) := by
  ext x
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    fin_cases i
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · intro h
    rcases Finset.mem_insert.1 h with rfl | h
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    rw [Finset.mem_singleton.1 h]
    exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩

theorem ne_fst_of_notMem {p q a : EuclideanSpace ℝ (Fin P.N)} (ha : a ∉ ({p, q} : Finset _)) :
    p ≠ a := fun h => ha (h ▸ Finset.mem_insert_self p {q})

theorem ne_snd_of_notMem {p q a : EuclideanSpace ℝ (Fin P.N)} (ha : a ∉ ({p, q} : Finset _)) :
    q ≠ a := fun h => ha (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))

theorem o_unit {p q a : EuclideanSpace ℝ (Fin P.N)} (hpq : p ≠ q) (ha : a ∉ ({p, q} : Finset _))
    (hf : insert a ({p, q} : Finset _) ∈ P.complex.faces) :
    o.toFun ![p, q, a] = 1 ∨ o.toFun ![p, q, a] = -1 :=
  o.toFun_eq_one_or _ ⟨inj_three hpq (ne_fst_of_notMem ha) (ne_snd_of_notMem ha),
    by rw [image_three]; exact hf⟩

theorem o_opp {p q a b : EuclideanSpace ℝ (Fin P.N)} (hpq : p ≠ q) (ha : a ∉ ({p, q} : Finset _))
    (hb : b ∉ ({p, q} : Finset _)) (hab : a ≠ b)
    (hfa : insert a ({p, q} : Finset _) ∈ P.complex.faces)
    (hfb : insert b ({p, q} : Finset _) ∈ P.complex.faces) :
    o.toFun ![p, q, a] = -o.toFun ![p, q, b] := by
  rw [o_rot, o_rot o p q b]
  refine o.opposite a b ![p, q] hab ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [image_two]
    exact P.complex.down_closed hfa (Finset.subset_insert _ _) ⟨p, Finset.mem_insert_self _ _⟩
  · exact inj_three (ne_fst_of_notMem ha).symm (ne_snd_of_notMem ha).symm hpq
  · rw [show (Fin.cons a ![p, q] : Fin 3 → _) = ![a, p, q] from rfl, image_three]
    convert hfa using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact inj_three (ne_fst_of_notMem hb).symm (ne_snd_of_notMem hb).symm hpq
  · rw [show (Fin.cons b ![p, q] : Fin 3 → _) = ![b, p, q] from rfl, image_three]
    convert hfb using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

include o in
theorem not_three {p q a b c : EuclideanSpace ℝ (Fin P.N)} (hpq : p ≠ q)
    (ha : a ∉ ({p, q} : Finset _)) (hb : b ∉ ({p, q} : Finset _)) (hc : c ∉ ({p, q} : Finset _))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfa : insert a ({p, q} : Finset _) ∈ P.complex.faces)
    (hfb : insert b ({p, q} : Finset _) ∈ P.complex.faces)
    (hfc : insert c ({p, q} : Finset _) ∈ P.complex.faces) : False := by
  have h1 := o_opp o hpq ha hb hab hfa hfb
  have h2 := o_opp o hpq ha hc hac hfa hfc
  have h3 := o_opp o hpq hb hc hbc hfb hfc
  rcases o_unit o hpq hc hfc with h | h <;> rw [h] at h2 h3 <;> rw [h3] at h1 <;>
    rw [h1] at h2 <;> exact absurd h2 (by decide)

end Orient

section Combi

variable {E : Type} [DecidableEq E]

theorem exists_insert_of_subset {s m : Finset E} (hs : s.card = 3) (hm : m.card = 2)
    (h : m ⊆ s) : ∃ a, a ∉ m ∧ s = insert a m := by
  have h1 : (s \ m).card = 1 := by rw [Finset.card_sdiff_of_subset h, hs, hm]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have has : a ∈ s \ m := ha ▸ Finset.mem_singleton_self a
  refine ⟨a, (Finset.mem_sdiff.1 has).2, ?_⟩
  rw [← Finset.sdiff_union_of_subset h, ha, Finset.insert_eq]

theorem insert_inter_insert {a b : E} {m : Finset E} (hab : a ≠ b) (ha : a ∉ m) :
    insert a m ∩ insert b m = m := by
  ext x
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h, rfl | h'⟩
    · exact absurd rfl hab
    · exact h'
    · exact h
    · exact h
  · intro h
    exact ⟨Or.inr h, Or.inr h⟩

theorem insert_inj_of_notMem {a b : E} {m : Finset E} (ha : a ∉ m)
    (h : insert a m = insert b m) : a = b := by
  have := h ▸ Finset.mem_insert_self a m
  rcases Finset.mem_insert.1 this with h' | h'
  · exact h'
  · exact absurd h' ha

end Combi

section Vanish

variable {X : Type} [TopologicalSpace X] {P : PLManifold 2 X} (o : P.complex.Orientation 2)

theorem crossSign_of_ne {e : Edge P} {f : DualEdge P} (h : f.1.1 ∩ f.1.2 ≠ {e.1.1, e.1.2}) :
    crossSign P o e f = 0 := by
  rw [crossSign, if_neg h]

theorem crossSign_of_eq {e : Edge P} {f : DualEdge P} {a : EuclideanSpace ℝ (Fin P.N)}
    (h : f.1.1 ∩ f.1.2 = {e.1.1, e.1.2}) (ha : a ∉ ({e.1.1, e.1.2} : Finset _))
    (hs : f.1.2 = insert a {e.1.1, e.1.2}) :
    crossSign P o e f = o.toFun ![e.1.1, e.1.2, a] := by
  rw [crossSign, if_pos h, hs, Finset.insert_sdiff_of_notMem _ ha, Finset.sdiff_self,
    Finset.sum_insert (Finset.notMem_empty a), Finset.sum_empty, add_zero]

omit o in
theorem DualEdge.exists_insert (f : DualEdge P) : ∃ a b, a ∉ f.1.1 ∩ f.1.2 ∧
    b ∉ f.1.1 ∩ f.1.2 ∧ a ≠ b ∧ f.1.1 = insert a (f.1.1 ∩ f.1.2) ∧
      f.1.2 = insert b (f.1.1 ∩ f.1.2) := by
  obtain ⟨a, ha, h1⟩ := exists_insert_of_subset f.2.2.2.1 f.2.2.2.2.2 Finset.inter_subset_left
  obtain ⟨b, hb, h2⟩ :=
    exists_insert_of_subset f.2.2.2.2.1 f.2.2.2.2.2 Finset.inter_subset_right
  refine ⟨a, b, ha, hb, fun hab => ?_, h1, h2⟩
  have h3 : f.1.1 = f.1.2 := h1.trans (by rw [hab]; exact h2.symm)
  have h4 := f.2.2.2.2.2
  rw [← h3, Finset.inter_self, f.2.2.2.1] at h4
  exact absurd h4 (by decide)

omit o in
theorem DualEdge.inter_mem (f : DualEdge P) : f.1.1 ∩ f.1.2 ∈ P.complex.faces :=
  P.complex.down_closed f.2.1 Finset.inter_subset_left
    (Finset.card_pos.1 (by rw [f.2.2.2.2.2]; norm_num))

theorem tri_sum {t : Finset (EuclideanSpace ℝ (Fin P.N))} (ht : t ∈ P.complex.faces)
    (htc : t.card = 3) {c : Edge P →₀ ℝ} (hc : IsTriangleBoundary P o t c) (f : DualEdge P) :
    (c.sum fun e r => r * crossSign P o e f) =
      (if f.1.2 = t then 1 else 0) - if f.1.1 = t then 1 else 0 := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha12, h1, h2⟩ := f.exists_insert
  have hmf := f.inter_mem
  have hmc := f.2.2.2.2.2
  obtain ⟨m, hm⟩ : ∃ m, f.1.1 ∩ f.1.2 = m := ⟨_, rfl⟩
  rw [hm] at ha₁ ha₂ h1 h2 hmf hmc
  by_cases hmt : m ⊆ t
  swap
  · have hs1 : f.1.1 ≠ t := fun h => hmt (h ▸ h1 ▸ Finset.subset_insert _ _)
    have hs2 : f.1.2 ≠ t := fun h => hmt (h ▸ h2 ▸ Finset.subset_insert _ _)
    rw [if_neg hs1, if_neg hs2, sub_zero]
    refine Finset.sum_eq_zero fun e _ => ?_
    beta_reduce
    by_cases hε : f.1.1 ∩ f.1.2 = {e.1.1, e.1.2}
    · rw [hc e, if_neg, zero_mul]
      rintro ⟨hp, hq, -⟩
      exact hmt (hm ▸ hε ▸ Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq))
    · rw [crossSign_of_ne o hε, mul_zero]
  obtain ⟨a, ha, rfl⟩ := exists_insert_of_subset htc hmc hmt
  obtain ⟨p₀, q₀, hpq₀, hm2⟩ := Finset.card_eq_two.1 hmc
  obtain ⟨p, q, hpq, hmpq, hpos⟩ : ∃ p q, p ≠ q ∧ m = {p, q} ∧ o.toFun ![p, q, a] = 1 := by
    rcases o_unit o hpq₀ (hm2 ▸ ha) (hm2 ▸ ht) with h | h
    · exact ⟨p₀, q₀, hpq₀, hm2, h⟩
    · exact ⟨q₀, p₀, hpq₀.symm, hm2.trans (Finset.pair_comm _ _), by rw [o_swap, h, neg_neg]⟩
  subst hmpq
  let e₀ : Edge P := ⟨(p, q), {p, q}, hmf, Finset.card_pair hpq, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hpq⟩
  have hce₀ : c e₀ = 1 := by
    rw [hc e₀, if_pos]
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      a, Finset.mem_insert_self _ _, hpos⟩
  rw [Finsupp.sum, Finset.sum_eq_single_of_mem e₀
    (Finsupp.mem_support_iff.2 (by rw [hce₀]; exact one_ne_zero)) (fun e _ hne => ?_), hce₀,
    one_mul, crossSign_of_eq o (e := e₀) hm ha₂ h2]
  · by_cases haa : a₂ = a
    · subst haa
      have hs1 : f.1.1 ≠ insert a₂ {p, q} :=
        fun h => ha12 (insert_inj_of_notMem ha₁ (h1.symm.trans h))
      rw [if_pos h2, if_neg hs1, sub_zero, hpos, Int.cast_one]
    · have hs2 : f.1.2 ≠ insert a {p, q} :=
        fun h => haa (insert_inj_of_notMem ha₂ (h2.symm.trans h))
      have hneg : o.toFun ![p, q, a₂] = -1 := by
        rw [o_opp o hpq ha₂ ha haa (h2 ▸ f.2.2.1) ht, hpos]
      have ha1 : a₁ = a := by
        by_contra h
        exact not_three o hpq ha ha₁ ha₂ (Ne.symm h) (Ne.symm haa) ha12 ht (h1 ▸ f.2.1)
          (h2 ▸ f.2.2.1)
      rw [if_neg hs2, if_pos (h1.trans (by rw [ha1])), hneg, Int.cast_neg, Int.cast_one]
      ring
  · by_cases hε : f.1.1 ∩ f.1.2 = {e.1.1, e.1.2}
    · have hset := congrArg (fun u : Finset _ => (u : Set (EuclideanSpace ℝ (Fin P.N))))
        (hε.symm.trans hm)
      simp only [Finset.coe_pair] at hset
      rcases Set.pair_eq_pair_iff.1 hset with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · exact absurd (Subtype.ext (Prod.ext hp hq)) hne
      · rw [hc e, if_neg, zero_mul]
        rintro ⟨-, -, x, hx, hox⟩
        rw [hp, hq] at hox
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [o_swap, hpos] at hox
          exact absurd hox (by decide)
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [o_eq_zero_of_eq₁₂] at hox
          exact absurd hox (by decide)
        rw [Finset.mem_singleton.1 hx, o_eq_zero_of_eq₀₂] at hox
        exact absurd hox (by decide)
    · rw [crossSign_of_ne o hε, mul_zero]

end Vanish

theorem triangleVanishGoal : TriangleVanishGoal := by
  intro X _ P o t ht htc c hc d hd
  have hB := (dualCycleGoal P d).1 hd
  have key : crossing P o c d = dualBdry P d t := by
    rw [crossing, Finsupp.sum_comm, dualBdry_apply]
    refine Finsupp.sum_congr fun f _ => ?_
    beta_reduce
    rw [← tri_sum o ht htc hc f, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun e _ => ?_
    ring
  rw [key, hB, Finsupp.zero_apply]

section Loop

variable {X : Type} [TopologicalSpace X] {P : PLManifold 2 X} (o : P.complex.Orientation 2)

omit o in
theorem Edge.ne (e : Edge P) : e.1.1 ≠ e.1.2 := e.2.choose_spec.2.2.2.2

omit o in
theorem Edge.pair_mem (e : Edge P) : ({e.1.1, e.1.2} : Finset _) ∈ P.complex.faces := by
  obtain ⟨s, hs, hc, hp, hq, -⟩ := e.2
  have h : ({e.1.1, e.1.2} : Finset _) = s :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq))
      (by rw [hc, Finset.card_pair e.ne])
  rw [h]
  exact hs

include o in
theorem eq_or_eq_of_two {p q a a' b : EuclideanSpace ℝ (Fin P.N)} (hpq : p ≠ q)
    (ha : a ∉ ({p, q} : Finset _)) (ha' : a' ∉ ({p, q} : Finset _))
    (hb : b ∉ ({p, q} : Finset _)) (haa : a ≠ a')
    (hfa : insert a ({p, q} : Finset _) ∈ P.complex.faces)
    (hfa' : insert a' ({p, q} : Finset _) ∈ P.complex.faces)
    (hfb : insert b ({p, q} : Finset _) ∈ P.complex.faces) : b = a ∨ b = a' := by
  by_contra h
  rw [not_or] at h
  exact not_three o hpq ha ha' hb haa (Ne.symm h.1) (Ne.symm h.2) hfa hfa' hfb

theorem loop_edge {v w : EuclideanSpace ℝ (Fin P.N)} (hvw : v ≠ w)
    (H : {t | t ∈ P.complex.faces ∧ t.card = 3 ∧ ({v, w} : Finset _) ⊆ t}.ncard = 2)
    {d : DualEdge P →₀ ℝ} (hd : IsVertexLoop P o v d) :
    ∃ f₀ : DualEdge P, ∃ a, f₀.1.1 ∩ f₀.1.2 = {v, w} ∧ a ∉ ({v, w} : Finset _) ∧
      f₀.1.2 = insert a {v, w} ∧ o.toFun ![v, w, a] = 1 ∧ d f₀ = 1 ∧
      ∀ f : DualEdge P, f ≠ f₀ → f.1.1 ∩ f.1.2 = {v, w} → d f = 0 := by
  obtain ⟨s₁, s₂, hs12, hS⟩ := Set.ncard_eq_two.1 H
  have h1 : s₁ ∈ {t | t ∈ P.complex.faces ∧ t.card = 3 ∧ ({v, w} : Finset _) ⊆ t} :=
    hS ▸ Set.mem_insert _ _
  have h2 : s₂ ∈ {t | t ∈ P.complex.faces ∧ t.card = 3 ∧ ({v, w} : Finset _) ⊆ t} :=
    hS ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  obtain ⟨b₁, hb₁, rfl⟩ := exists_insert_of_subset h1.2.1 (Finset.card_pair hvw) h1.2.2
  obtain ⟨b₂, hb₂, rfl⟩ := exists_insert_of_subset h2.2.1 (Finset.card_pair hvw) h2.2.2
  have hb12 : b₁ ≠ b₂ := fun h => hs12 (by rw [h])
  obtain ⟨a, a', ha, ha', haa, hfa, hfa', hpos, hneg⟩ : ∃ a a', a ∉ ({v, w} : Finset _) ∧
      a' ∉ ({v, w} : Finset _) ∧ a ≠ a' ∧ insert a ({v, w} : Finset _) ∈ P.complex.faces ∧
      insert a' ({v, w} : Finset _) ∈ P.complex.faces ∧ o.toFun ![v, w, a] = 1 ∧
      o.toFun ![v, w, a'] = -1 := by
    have hop := o_opp o hvw hb₁ hb₂ hb12 h1.1 h2.1
    rcases o_unit o hvw hb₁ h1.1 with h | h
    · exact ⟨b₁, b₂, hb₁, hb₂, hb12, h1.1, h2.1, h, by rw [h] at hop; linarith⟩
    · exact ⟨b₂, b₁, hb₂, hb₁, hb12.symm, h2.1, h1.1, by rw [h] at hop; linarith, h⟩
  have hcard : ∀ x, x ∉ ({v, w} : Finset _) → (insert x ({v, w} : Finset _)).card = 3 :=
    fun x hx => by rw [Finset.card_insert_of_notMem hx, Finset.card_pair hvw]
  have hI : insert a' ({v, w} : Finset _) ∩ insert a {v, w} = {v, w} :=
    insert_inter_insert (Ne.symm haa) ha'
  let f₀ : DualEdge P := ⟨(insert a' {v, w}, insert a {v, w}), hfa', hfa, hcard a' ha',
    hcard a ha, by rw [hI, Finset.card_pair hvw]⟩
  have hI' : f₀.1.1 ∩ f₀.1.2 = {v, w} := hI
  refine ⟨f₀, a, hI', ha, rfl, hpos, ?_, fun f hne hf => ?_⟩
  · rw [hd f₀, if_pos]
    rw [hI']
    exact ⟨Finset.mem_insert_self _ _, w, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      a, Finset.mem_insert_self _ _, hpos⟩
  · rw [hd f, if_neg]
    rintro ⟨-, q', hq', x, hx, hox⟩
    obtain ⟨b₁', b₂', hb₁', hb₂', hb12', hf1, hf2⟩ := f.exists_insert
    rw [hf] at hb₁' hb₂' hf1 hf2 hq'
    have hb2 := eq_or_eq_of_two o hvw ha ha' hb₂' haa hfa hfa' (hf2 ▸ f.2.2.1)
    have hb1 := eq_or_eq_of_two o hvw ha ha' hb₁' haa hfa hfa' (hf1 ▸ f.2.1)
    rw [hf2] at hx
    rcases Finset.mem_insert.1 hq' with hq | hq
    · rw [hq, o_eq_zero_of_eq₀₁] at hox
      exact absurd hox (by decide)
    rw [Finset.mem_singleton.1 hq] at hox
    rcases Finset.mem_insert.1 hx with hx | hx
    · rw [hx] at hox
      rcases hb2 with hb2 | hb2
      · rcases hb1 with hb1 | hb1
        · exact hb12' (hb1.trans hb2.symm)
        · exact hne (Subtype.ext (Prod.ext (hf1.trans (by rw [hb1]))
            (hf2.trans (by rw [hb2]))))
      · rw [hb2, hneg] at hox
        exact absurd hox (by decide)
    rcases Finset.mem_insert.1 hx with hx | hx
    · rw [hx, o_eq_zero_of_eq₀₂] at hox
      exact absurd hox (by decide)
    rw [Finset.mem_singleton.1 hx, o_eq_zero_of_eq₁₂] at hox
    exact absurd hox (by decide)

theorem vert_sum {v : EuclideanSpace ℝ (Fin P.N)}
    (H : ∀ s ∈ P.complex.faces, v ∈ s → s.card = 2 →
      {t | t ∈ P.complex.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    {d : DualEdge P →₀ ℝ} (hd : IsVertexLoop P o v d) (e : Edge P) :
    (d.sum fun f s => s * crossSign P o e f) =
      (if e.1.1 = v then 1 else 0) - if e.1.2 = v then 1 else 0 := by
  by_cases h1 : e.1.1 = v
  · subst h1
    obtain ⟨f₀, a, hI, ha, h2, hpos, hd₀, huniq⟩ := loop_edge o e.ne
      (H _ e.pair_mem (Finset.mem_insert_self _ _) (Finset.card_pair e.ne)) hd
    rw [if_pos rfl, if_neg e.ne.symm, sub_zero, Finsupp.sum, Finset.sum_eq_single_of_mem f₀
      (Finsupp.mem_support_iff.2 (by rw [hd₀]; exact one_ne_zero)) (fun f _ hne => ?_), hd₀,
      one_mul, crossSign_of_eq o hI ha h2, hpos, Int.cast_one]
    by_cases hε : f.1.1 ∩ f.1.2 = {e.1.1, e.1.2}
    · rw [huniq f hne hε, zero_mul]
    · rw [crossSign_of_ne o hε, mul_zero]
  by_cases h2 : e.1.2 = v
  · subst h2
    have hpm : ({e.1.2, e.1.1} : Finset _) ∈ P.complex.faces := by
      rw [Finset.pair_comm]
      exact e.pair_mem
    obtain ⟨f₀, a, hI, ha, h2, hpos, hd₀, huniq⟩ := loop_edge o e.ne.symm
      (H _ hpm (Finset.mem_insert_self _ _) (Finset.card_pair e.ne.symm)) hd
    have hI' : f₀.1.1 ∩ f₀.1.2 = {e.1.1, e.1.2} := hI.trans (Finset.pair_comm _ _)
    have ha' : a ∉ ({e.1.1, e.1.2} : Finset _) := by
      rw [Finset.pair_comm]
      exact ha
    have h2' : f₀.1.2 = insert a {e.1.1, e.1.2} := h2.trans (by rw [Finset.pair_comm])
    rw [if_neg h1, if_pos rfl, zero_sub, Finsupp.sum, Finset.sum_eq_single_of_mem f₀
      (Finsupp.mem_support_iff.2 (by rw [hd₀]; exact one_ne_zero)) (fun f _ hne => ?_), hd₀,
      one_mul, crossSign_of_eq o hI' ha' h2', o_swap, hpos, Int.cast_neg, Int.cast_one]
    by_cases hε : f.1.1 ∩ f.1.2 = {e.1.1, e.1.2}
    · rw [huniq f hne (hε.trans (Finset.pair_comm _ _)), zero_mul]
    · rw [crossSign_of_ne o hε, mul_zero]
  rw [if_neg h1, if_neg h2, sub_zero]
  refine Finset.sum_eq_zero fun f _ => ?_
  beta_reduce
  by_cases hε : f.1.1 ∩ f.1.2 = {e.1.1, e.1.2}
  · rw [hd f, if_neg, zero_mul]
    rintro ⟨hv, -⟩
    rw [hε] at hv
    rcases Finset.mem_insert.1 hv with h | h
    · exact h1 h.symm
    · exact h2 (Finset.mem_singleton.1 h).symm
  · rw [crossSign_of_ne o hε, mul_zero]

end Loop

theorem vertexVanishGoal : VertexVanishGoal := by
  intro X _ P o v H d hd c hc
  have hB := (edgeCycleGoal P c).1 hc
  have key : crossing P o c d =
      c.sum fun e r => r * ((if e.1.1 = v then 1 else 0) - if e.1.2 = v then 1 else 0) := by
    rw [crossing]
    refine Finsupp.sum_congr fun e _ => ?_
    beta_reduce
    rw [← vert_sum o H hd e, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun f _ => ?_
    ring
  have hsum : crossing P o c d + edgeBdry P c v = 0 := by
    rw [key, edgeBdry_apply, ← Finsupp.sum_add]
    refine Finset.sum_eq_zero fun e _ => ?_
    beta_reduce
    ring
  rw [hB, Finsupp.zero_apply, add_zero] at hsum
  exact hsum

end PLTorusModel
