import Canon.Other.Proofs.Lemmas.Knot.Tangle.Picture

/-!
# A set of space has one code

Of two pictures of tangle codes in one set, one of them with embedded arcs that meet only at their
ends, the codes are isomorphic if the ends are at the same points and as many circles are left
over. The circles are the components that meet no crossing and no end, so their number is also
determined by the set. The parameters and directions of the strands do not enter, so this applies
where strands have been cut and joined anew.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.Picture.isIso_of_isEmbedded`
-/

noncomputable section

open Set Filter Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The circles beside the picture in `A`: closed connected sets, disjoint from each other, from
`A` and from the points with two branches. -/
structure IsLoopFamily (A dbl : Set E) {k : ℕ} (f : Fin k → Set E) : Prop where
  isConnected : ∀ i, IsConnected (f i)
  isClosed : ∀ i, IsClosed (f i)
  disjoint : Pairwise fun i j => Disjoint (f i) (f j)
  disjoint_picture : ∀ i, Disjoint (f i) A
  disjoint_dbl : ∀ i, Disjoint (f i) dbl

/-- A connected set in the union of two closed sets without common point that meets the first lies
in it. -/
lemma _root_.IsPreconnected.subset_of_closed_union {X : Type*} [TopologicalSpace X] {S U V : Set X}
    (hS : IsPreconnected S) (hU : IsClosed U) (hV : IsClosed V) (h : S ⊆ U ∪ V)
    (hd : S ∩ (U ∩ V) = ∅) (hne : (S ∩ U).Nonempty) : S ⊆ U := by
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS U V hU hV h hd with h' | h'
  · exact h'
  · obtain ⟨x, hx, hxU⟩ := hne
    exact ((eq_empty_iff_forall_notMem.1 hd) x ⟨hx, hxU, h' hx⟩).elim

/-- Two paths that leave a point with velocities `w` and `v ≠ 0` and have common values at small
times have positively proportional velocities. -/
lemma exists_pos_smul_of_meet {γ δ : ℝ → E} {w v : E} (hγ : HasDerivWithinAt γ w (Ici 0) 0)
    (hδ : HasDerivWithinAt δ v (Ici 0) 0) (hw : w ≠ 0) (hv : v ≠ 0) (h0 : γ 0 = δ 0)
    {t u : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) (hu : ∀ n, 0 < u n)
    (hu0 : Tendsto u atTop (𝓝 0)) (he : ∀ n, δ (u n) = γ (t n)) :
    ∃ a : ℝ, 0 < a ∧ w = a • v := by
  have slope : ∀ {φ : ℝ → E} {z : E} {r : ℕ → ℝ}, HasDerivWithinAt φ z (Ici 0) 0 →
      (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
      Tendsto (fun n => (r n)⁻¹ • (φ (r n) - φ 0)) atTop (𝓝 z) := fun hd hr hr0 =>
    ((hasDerivWithinAt_iff_tendsto_slope.1 hd).comp (tendsto_nhdsWithin_iff.2
      ⟨hr0, .of_forall fun n => ⟨(hr n).le, (hr n).ne'⟩⟩)).congr fun n => by simp [slope_def_module]
  set q : ℕ → ℝ := fun n => u n / t n
  have hq : ∀ n, (t n)⁻¹ • (γ (t n) - γ 0) = q n • ((u n)⁻¹ • (δ (u n) - δ 0)) := fun n => by
    rw [smul_smul, he, h0]
    congr 1
    have := (hu n).ne'
    simp only [q]
    field_simp
  let ℓ := innerSL ℝ v
  have hpos : 0 < ℓ v := by simp only [ℓ, innerSL_apply_apply]; exact real_inner_self_pos.2 hv
  have W := slope hγ ht ht0
  have Z := slope hδ hu hu0
  have hZ : Tendsto (fun n => ℓ ((u n)⁻¹ • (δ (u n) - δ 0))) atTop (𝓝 (ℓ v)) :=
    (ℓ.continuous.tendsto _).comp Z
  have hqlim : Tendsto q atTop (𝓝 (ℓ w / ℓ v)) := by
    refine (((ℓ.continuous.tendsto _).comp W).div hZ hpos.ne').congr' ?_
    filter_upwards [hZ.eventually_ne hpos.ne'] with n hn
    show ℓ ((t n)⁻¹ • (γ (t n) - γ 0)) / ℓ ((u n)⁻¹ • (δ (u n) - δ 0)) = q n
    rw [hq, ℓ.map_smul (q n), smul_eq_mul, mul_div_assoc, div_self hn, mul_one]
  have hwa : w = (ℓ w / ℓ v) • v :=
    tendsto_nhds_unique W ((hqlim.smul Z).congr fun n => (hq n).symm)
  refine ⟨_, lt_of_le_of_ne (ge_of_tendsto' hqlim fun n => div_nonneg (hu n).le (ht n).le)
    fun e => hw ?_, hwa⟩
  rw [hwa, ← e, zero_smul]

/-- Two anticlockwise fours of directions at a crossing, positively proportional slot by slot of
the same parity, differ by no turn or by a half turn. -/
lemma exists_rotation {v v' : Fin 4 → E}
    (hv : ∀ s, 0 < Link.planeCross (v s 0, v s 1) (v (s + 1) 0, v (s + 1) 1))
    (hv' : ∀ s, 0 < Link.planeCross (v' s 0, v' s 1) (v' (s + 1) 0, v' (s + 1) 1))
    {σ : Fin 4 → Fin 4} (hσ : ∀ s, ∃ a : ℝ, 0 < a ∧ v' s = a • v (σ s))
    (hpar : ∀ s, (σ s : ℕ) % 2 = (s : ℕ) % 2) :
    ∃ r : Bool, ∀ s, σ s = s + if r then 2 else 0 := by
  have hsucc : ∀ s, σ (s + 1) = σ s + 1 := by
    intro s
    obtain ⟨a, ha, ea⟩ := hσ s
    obtain ⟨a', ha', ea'⟩ := hσ (s + 1)
    have hQc := hv' s
    rw [ea, ea'] at hQc
    simp only [Link.planeCross, PiLp.smul_apply, smul_eq_mul] at hQc
    have hodd : ((s + 1 : Fin 4) : ℕ) % 2 ≠ (s : ℕ) % 2 :=
      (show ∀ s : Fin 4, ((s + 1 : Fin 4) : ℕ) % 2 ≠ (s : ℕ) % 2 by decide) s
    rcases (show σ (s + 1) = σ s + 1 ∨ σ (s + 1) + 1 = σ s by
      have key : ∀ p q : Fin 4, (q : ℕ) % 2 ≠ (p : ℕ) % 2 → q = p + 1 ∨ q + 1 = p := by decide
      exact key _ _ (by rw [hpar, hpar]; exact hodd)) with h | h
    · exact h
    · exfalso
      have hk := hv (σ (s + 1))
      rw [h] at hk
      simp only [Link.planeCross] at hk
      nlinarith [mul_pos (mul_pos ha ha') hk]
  refine ⟨decide (σ 0 = 2), fun s => ?_⟩
  have key : ∀ p : Fin 4, (p : ℕ) % 2 = 0 → p = 0 ∨ p = 2 := by decide
  have e1 : σ 1 = σ 0 + 1 := hsucc 0
  have e2 : σ 2 = σ 1 + 1 := hsucc 1
  have e3 : σ 3 = σ 2 + 1 := hsucc 2
  rcases key (σ 0) (hpar 0) with e | e <;> fin_cases s <;> simp [e, e1, e2, e3]

namespace UnorientedVirtualTangleDiagram.Picture

variable {b : ℕ} {D U : UnorientedVirtualTangleDiagram b} {A A' dbl : Set E}
  (P : D.Picture A dbl) (Q : U.Picture A' dbl)

/-- The interior of the path along an edge. -/
def inside (x : D.Place) : Set E := P.arc x '' Ioo (0 : ℝ) 1

/-- The arcs of the picture meet each other and the ends only at their own ends, the ends are
apart and no two crossings lie over one point of the plane. -/
structure IsEmbedded : Prop where
  notMem_end : ∀ x i, ∀ t ∈ Ioo (0 : ℝ) 1, P.arc x t ≠ P.pos (.inr i)
  disjoint : ∀ x y, (P.inside x ∩ P.inside y).Nonempty → y = x ∨ y = D.edge x
  end_injective : Function.Injective fun i => P.pos (.inr i)
  shadow_injective : ∀ c c', (P.pos (.inl (c, 0)) 0, P.pos (.inl (c, 0)) 1) =
    (P.pos (.inl (c', 0)) 0, P.pos (.inl (c', 0)) 1) → c = c'

lemma inside_edge (x : D.Place) : P.inside (D.edge x) = P.inside x := by
  ext q
  constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  · rw [P.arc_edge x t (Ioo_subset_Icc_self ht)]
  · rw [P.arc_edge x _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]

lemma inside_nonempty (x : D.Place) : (P.inside x).Nonempty :=
  ⟨_, mem_image_of_mem _ (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)⟩

lemma isClosed_arc (x : D.Place) : IsClosed (P.arc x '' Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn (P.continuousOn_arc x)).isClosed

include P in
lemma carrier_eq : A = ⋃ x, P.arc x '' Icc (0 : ℝ) 1 :=
  Set.ext fun q => (P.cover q).trans (by simp)

include P in
lemma isClosed_carrier : IsClosed A := P.carrier_eq.symm ▸ isClosed_iUnion_of_finite P.isClosed_arc

/-- The branch points at a crossing: the lower one at the even, the upper at the odd slots. -/
lemma pos_slot (c : Fin D.numCrossings) (s : Fin 4) :
    P.pos (.inl (c, s)) = if (s : ℕ) % 2 = 0 then P.pos (.inl (c, 0)) else P.pos (.inl (c, 1)) := by
  fin_cases s
  exacts [rfl, rfl, P.pos_add_two c 0, P.pos_add_two c 1]

lemma pos_slot_eq_iff (c : Fin D.numCrossings) (s s' : Fin 4) :
    P.pos (.inl (c, s)) = P.pos (.inl (c, s')) ↔ (s : ℕ) % 2 = (s' : ℕ) % 2 := by
  have hne : P.pos (.inl (c, 0)) ≠ P.pos (.inl (c, 1)) := fun h =>
    (P.height_lt c).ne (congrArg (fun q : E => q 2) h)
  rw [P.pos_slot c s, P.pos_slot c s']
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one s' with h' | h' <;> simp [h, h', hne, hne.symm]

lemma shadow_slot (c : Fin D.numCrossings) (s : Fin 4) :
    (P.pos (.inl (c, s)) 0, P.pos (.inl (c, s)) 1) =
      (P.pos (.inl (c, 0)) 0, P.pos (.inl (c, 0)) 1) := by
  rw [P.pos_slot c s]
  split_ifs
  exacts [rfl, P.shadow_eq c]

variable {P}

/-- A mark on a closed arc is one of its two ends. -/
lemma IsEmbedded.eq_zero_or_one (hP : P.IsEmbedded) {x : D.Place} {p : E}
    (hp : p ∈ dbl ∨ ∃ i, p = P.pos (.inr i)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : P.arc x s = p) : s = 0 ∨ s = 1 := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with h' | h' | h'
  exacts [.inl h', .inr h', hp.elim (fun hd => absurd (h ▸ hd) (P.arc_notMem x s h'))
    fun ⟨i, hi⟩ => absurd (h.trans hi) (hP.notMem_end x i s h')]

/-- A path inside an arc that starts at a mark starts at an end of the arc. -/
lemma IsEmbedded.exists_end (hP : P.IsEmbedded) {x : D.Place} {γ : ℝ → E}
    (hγ : ContinuousOn γ (Icc 0 1)) (hsub : γ '' Ioo (0 : ℝ) 1 ⊆ P.inside x)
    (hp : γ 0 ∈ dbl ∨ ∃ i, γ 0 = P.pos (.inr i)) : γ 0 = P.pos x ∨ γ 0 = P.pos (D.edge x) := by
  have h : γ 0 ∈ P.arc x '' Icc 0 1 := by
    have : γ 0 ∈ closure (γ '' Ioo (0 : ℝ) 1) :=
      (hγ.mono (closure_Ioo zero_ne_one).subset).image_closure
        (mem_image_of_mem γ (by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one))
    exact (P.isClosed_arc x).closure_subset_iff.2 (hsub.trans (image_mono Ioo_subset_Icc_self)) this
  obtain ⟨s, hs, e⟩ := h
  rcases hP.eq_zero_or_one hp hs e with rfl | rfl
  exacts [.inl (e.symm.trans (P.arc_zero x)), .inr (e.symm.trans (P.arc_one x))]

/-- A path inside an arc that starts at a crossing leaves in the direction of a slot at one end of
the arc. -/
lemma IsEmbedded.exists_slot (hP : P.IsEmbedded) {x : D.Place} {γ : ℝ → E}
    (hsub : γ '' Ioo (0 : ℝ) 1 ⊆ P.inside x) (hp : γ 0 ∈ dbl) {w : E}
    (hw : HasDerivWithinAt γ w (Ici 0) 0) (hw0 : w ≠ 0) :
    ∃ y, (x = .inl y ∨ D.edge x = .inl y) ∧ P.pos (.inl y) = γ 0 ∧
      ∃ a : ℝ, 0 < a ∧ w = a • P.vel y := by
  set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with ht
  have ht0 : ∀ n, t n ∈ Ioo (0 : ℝ) 1 := fun n =>
    ⟨by positivity, by rw [ht, div_lt_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]⟩
  have htz : Tendsto t atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp [ht, add_assoc]; norm_num
  choose s hs hγs using fun n => hsub (mem_image_of_mem γ (ht0 n))
  obtain ⟨s₀, hs₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n => Ioo_subset_Icc_self (hs n)
  have htφ : Tendsto (fun n => t (φ n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htz.comp hφ.tendsto_atTop, .of_forall fun n => (ht0 _).1⟩
  have hval : P.arc x s₀ = γ 0 := by
    have h1 : Tendsto (fun n => P.arc x (s (φ n))) atTop (𝓝 (P.arc x s₀)) :=
      ((P.continuousOn_arc x) s₀ hs₀).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, .of_forall fun n => Ioo_subset_Icc_self (hs _)⟩)
    have h2 : Tendsto (fun n => γ (t (φ n))) atTop (𝓝 (γ 0)) :=
      hw.continuousWithinAt.tendsto.comp (htφ.mono_right (nhdsWithin_mono _ Ioi_subset_Ici_self))
    exact tendsto_nhds_unique (h1.congr fun n => hγs _) h2
  -- measured from the end it converges to
  have key : ∀ (z : D.Place) (u : ℕ → ℝ), (∀ n, u n ∈ Ioo (0 : ℝ) 1) →
      Tendsto u atTop (𝓝 0) → (∀ n, P.arc z (u n) = γ (t (φ n))) → P.pos z = γ 0 →
      ∃ y, z = .inl y ∧ ∃ a : ℝ, 0 < a ∧ w = a • P.vel y := by
    intro z u hu hu0 he hz
    obtain ⟨y, rfl⟩ : ∃ y, z = .inl y := by
      rcases z with y | i
      exacts [⟨y, rfl⟩, absurd (hz ▸ hp) (P.end_notMem i)]
    refine ⟨y, rfl, ?_⟩
    obtain ⟨r, hr, hd⟩ := P.germ y
    have hv : P.vel y ≠ 0 := fun e => by
      have := P.cross_pos y.1 y.2
      simp [Prod.mk.eta, e, Link.planeCross] at this
    obtain ⟨a, ha, h⟩ := exists_pos_smul_of_meet hw hd hw0 (smul_ne_zero hr.ne' hv)
      ((P.arc_zero _).trans hz).symm (fun n => (ht0 _).1) (htz.comp hφ.tendsto_atTop)
      (fun n => (hu n).1) hu0 he
    exact ⟨a * r, mul_pos ha hr, by rw [h, smul_smul]⟩
  rcases hP.eq_zero_or_one (.inl hp) hs₀ hval with rfl | rfl
  · obtain ⟨y, rfl, hy⟩ := key x (fun n => s (φ n)) (fun n => hs _) hlim (fun n => hγs _)
      ((P.arc_zero x).symm.trans hval)
    exact ⟨y, .inl rfl, (P.arc_zero _).symm.trans hval, hy⟩
  · have hp1 : P.pos (D.edge x) = γ 0 := (P.arc_one x).symm.trans hval
    obtain ⟨y, hy, hy'⟩ := key (D.edge x) (fun n => 1 - s (φ n))
      (fun n => ⟨by linarith [(hs (φ n)).2], by linarith [(hs (φ n)).1]⟩)
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim)
      (fun n => by
        rw [P.arc_edge x _ ⟨by linarith [(hs (φ n)).2], by linarith [(hs (φ n)).1]⟩,
          sub_sub_cancel]
        exact hγs _) hp1
    exact ⟨y, .inr hy, hy ▸ hp1, hy'⟩

/-- The inside of an arc of another picture lies inside one arc. -/
lemma IsEmbedded.exists_inside_subset {P : D.Picture A dbl} {Q : U.Picture A dbl}
    (hP : P.IsEmbedded) (hQ : ∀ x i, ∀ t ∈ Ioo (0 : ℝ) 1, Q.arc x t ≠ P.pos (.inr i))
    (x : U.Place) : ∃ z, Q.inside x ⊆ P.inside z := by
  classical
  have hmark : ∀ q ∈ Q.inside x, ∀ z, q ∈ P.arc z '' Icc 0 1 → q ∈ P.inside z := by
    rintro _ ⟨t, ht, rfl⟩ z ⟨s, hs, e⟩
    have hm : ∀ z', P.pos z' ≠ Q.arc x t := by
      rintro (y | i) h
      exacts [Q.arc_notMem x t ht (h ▸ P.pos_mem y), hQ x i t ht h.symm]
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
    exacts [absurd ((P.arc_zero z).symm.trans e) (hm z),
      absurd ((P.arc_one z).symm.trans e) (hm _), ⟨s, h, e⟩]
  obtain ⟨q₀, hq₀⟩ := Q.inside_nonempty x
  have hA : ∀ q ∈ Q.inside x, ∃ z, q ∈ P.arc z '' Icc 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_iUnion.1 (P.carrier_eq.subset (Q.arc_mem (Ioo_subset_Icc_self ht)))
  obtain ⟨z, hz⟩ := hA q₀ hq₀
  refine ⟨z, fun q hq => hmark q hq z ?_⟩
  refine IsPreconnected.subset_of_closed_union
    (isPreconnected_Ioo.image _ ((Q.continuousOn_arc x).mono Ioo_subset_Icc_self))
    (P.isClosed_arc z) (isClosed_iUnion_of_finite
      fun w : {w : D.Place // w ≠ z ∧ w ≠ D.edge z} => P.isClosed_arc w.1)
    (fun q hq => ?_) ?_ ⟨q₀, hq₀, hz⟩ hq
  · obtain ⟨w, hw⟩ := hA q hq
    by_cases hwz : w = z ∨ w = D.edge z
    · refine .inl (image_mono Ioo_subset_Icc_self (?_ : q ∈ P.inside z))
      rcases hwz with rfl | rfl
      exacts [hmark q hq _ hw, P.inside_edge z ▸ hmark q hq _ hw]
    · exact .inr (mem_iUnion.2 ⟨⟨w, not_or.1 hwz⟩, hw⟩)
  · refine eq_empty_iff_forall_notMem.2 fun q ⟨hq, hqz, hqw⟩ => ?_
    obtain ⟨⟨w, hw1, hw2⟩, hw⟩ := mem_iUnion.1 hqw
    rcases hP.disjoint z w ⟨q, hmark q hq z hqz, hmark q hq w hw⟩ with h | h
    exacts [hw1 h, hw2 h]

/-- Points over which two branches lie, given crossing by crossing with the lower one first, are
those of the crossings of an embedded picture. -/
lemma IsEmbedded.exists_equiv_points {P : D.Picture A dbl} (hP : P.IsEmbedded) {N : ℕ}
    {p : Fin N × Fin 4 → E} (htwo : ∀ c s, p (c, s + 2) = p (c, s))
    (hmem : ∀ y, p y ∈ A ∧ p y ∈ dbl)
    (hshadow : ∀ c, (p (c, 1) 0, p (c, 1) 1) = (p (c, 0) 0, p (c, 0) 1))
    (hlt : ∀ c, p (c, 0) 2 < p (c, 1) 2) (hinj : ∀ x y, p x = p y → x.1 = y.1)
    (hcover : ∀ q ∈ A, q ∈ dbl → ∃ y, p y = q) :
    ∃ κ : Fin N ≃ Fin D.numCrossings, ∀ c s, P.pos (.inl (κ c, s)) = p (c, s) := by
  have h : ∀ c, ∃ d, P.pos (.inl (d, 0)) = p (c, 0) ∧ P.pos (.inl (d, 1)) = p (c, 1) := by
    intro c
    obtain ⟨⟨d, a⟩, ha⟩ := P.exists_pos_of_mem (hmem (c, 0)).1 (hmem (c, 0)).2
    obtain ⟨⟨d', a'⟩, ha'⟩ := P.exists_pos_of_mem (hmem (c, 1)).1 (hmem (c, 1)).2
    obtain rfl : d' = d := hP.shadow_injective _ _ (by
      rw [← P.shadow_slot d' a', ← P.shadow_slot d a, ha', ha, hshadow c])
    have hlt := hlt c
    rw [← ha, ← ha', P.pos_slot d' a, P.pos_slot d' a'] at hlt
    rw [P.pos_slot d' a] at ha
    rw [P.pos_slot d' a'] at ha'
    have := P.height_lt d'
    refine ⟨d', ?_⟩
    split_ifs at ha ha' hlt
    exacts [absurd hlt (lt_irrefl _), ⟨ha, ha'⟩, absurd hlt this.not_gt, absurd hlt (lt_irrefl _)]
  choose κ h0 h1 using h
  have hκ : ∀ c s, P.pos (.inl (κ c, s)) = p (c, s) := fun c s => by
    fin_cases s
    exacts [h0 c, h1 c, (P.pos_add_two _ 0).trans ((h0 c).trans (htwo c 0).symm),
      (P.pos_add_two _ 1).trans ((h1 c).trans (htwo c 1).symm)]
  refine ⟨Equiv.ofBijective κ ⟨fun c c' e => ?_, fun d => ?_⟩, hκ⟩
  · exact hinj (c, 0) (c', 0) (by rw [← h0, ← h0, e])
  · obtain ⟨⟨c, s⟩, hc⟩ := hcover _ (P.pos_mem_carrier (.inl (d, 0))) (P.pos_mem (d, 0))
    exact ⟨c, P.pos_inj (κ c, s) (d, 0) (by rw [hκ, hc])⟩

/-- The crossings of two pictures in one set correspond, the lower branches to the lower ones. -/
lemma IsEmbedded.exists_crossingEquiv {P : D.Picture A dbl} (hP : P.IsEmbedded)
    (Q : U.Picture A dbl) : ∃ κ : Fin U.numCrossings ≃ Fin D.numCrossings,
      ∀ c s, P.pos (.inl (κ c, s)) = Q.pos (.inl (c, s)) :=
  hP.exists_equiv_points (p := fun y => Q.pos (.inl y)) Q.pos_add_two
    (fun y => ⟨Q.pos_mem_carrier _, Q.pos_mem y⟩) Q.shadow_eq Q.height_lt Q.pos_inj
    fun _ hA hd => Q.exists_pos_of_mem hA hd

/-- **A set of space has one code.** Two pictures in one set with the same ends, one of them with
embedded arcs, are of isomorphic codes if these have the same number of free circles. -/
theorem IsEmbedded.isIso {P : D.Picture A dbl} {Q : U.Picture A dbl} (hP : P.IsEmbedded)
    (hend : ∀ i, Q.pos (.inr i) = P.pos (.inr i))
    (hQ : ∀ x i, ∀ t ∈ Ioo (0 : ℝ) 1, Q.arc x t ≠ P.pos (.inr i))
    (hfree : U.numFreeCircles = D.numFreeCircles) : U.IsIso D := by
  classical
  obtain ⟨κ, hκ⟩ := hP.exists_crossingEquiv Q
  have hQv : ∀ y, Q.vel y ≠ 0 := fun y e => by
    have := Q.cross_pos y.1 y.2
    simp [Prod.mk.eta, e, Link.planeCross] at this
  have hslot : ∀ c s, ∃ s', P.pos (.inl (κ c, s')) = Q.pos (.inl (c, s)) ∧
      (∃ a : ℝ, 0 < a ∧ Q.vel (c, s) = a • P.vel (κ c, s')) ∧
      Q.inside (.inl (c, s)) ⊆ P.inside (.inl (κ c, s')) := by
    intro c s
    obtain ⟨z, hz⟩ := hP.exists_inside_subset hQ (.inl (c, s))
    obtain ⟨r, hr, hd⟩ := Q.germ (c, s)
    obtain ⟨⟨d, s'⟩, hy, hpos, a, ha, hw⟩ := hP.exists_slot hz
      (by rw [Q.arc_zero]; exact Q.pos_mem _) hd (smul_ne_zero hr.ne' (hQv _))
    rw [Q.arc_zero] at hpos
    obtain rfl : d = κ c := P.pos_inj (d, s') (κ c, s) (hpos.trans (hκ c s).symm)
    refine ⟨s', hpos, ⟨a / r, div_pos ha hr, ?_⟩, ?_⟩
    · rw [eq_inv_smul_iff₀ hr.ne' |>.2 hw, smul_smul, div_eq_inv_mul]
    · rcases hy with rfl | hy
      exacts [hz, hy ▸ P.inside_edge z ▸ hz]
  choose σ hσpos hσvel hσsub using hslot
  have hpar : ∀ c s, (σ c s : ℕ) % 2 = (s : ℕ) % 2 := fun c s =>
    (P.pos_slot_eq_iff _ _ _).1 ((hσpos c s).trans (hκ c s).symm)
  choose rot hrot using fun c => exists_rotation (fun s => P.cross_pos (κ c) s)
    (fun s => Q.cross_pos c s) (hσvel c) (hpar c)
  set φ : U.Place → D.Place := Sum.map
    (fun x : Fin U.numCrossings × Fin 4 => (κ x.1, x.2 + if rot x.1 then 2 else 0))
    (id : Fin b → Fin b) with hφdef
  have hφ : ∀ x, Q.inside x ⊆ P.inside (φ x) := by
    rintro (⟨c, s⟩ | i)
    · show _ ⊆ P.inside (.inl (κ c, s + if rot c then 2 else 0))
      rw [← hrot]
      exact hσsub c s
    · obtain ⟨z, hz⟩ := hP.exists_inside_subset hQ (.inr i)
      have hp : Q.arc (.inr i) 0 = P.pos (.inr i) := (Q.arc_zero _).trans (hend i)
      have key : ∀ z, P.pos z = P.pos (.inr i) → z = .inr i := by
        rintro (y | j) h
        exacts [absurd (h ▸ P.pos_mem y) (P.end_notMem i), congrArg _ (hP.end_injective h)]
      rcases hP.exists_end (Q.continuousOn_arc _) hz (.inr ⟨i, hp⟩) with h | h
      · rw [key z (h.symm.trans hp)] at hz
        exact hz
      · rw [← P.inside_edge, key _ (h.symm.trans hp)] at hz
        exact hz
  have hinj : Function.Injective φ := by
    refine Sum.map_injective.2 ⟨fun x y h => ?_, Function.injective_id⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only at h1 h2
    have := κ.injective h1
    rw [this] at h2
    exact Prod.ext this (add_right_cancel h2)
  refine ⟨hfree, κ, rot, fun x => ?_⟩
  show φ (U.edge x) = D.edge (φ x)
  obtain ⟨q, hq⟩ := Q.inside_nonempty x
  rcases hP.disjoint (φ x) (φ (U.edge x))
    ⟨q, hφ x hq, hφ (U.edge x) (Q.inside_edge x ▸ hq)⟩ with h | h
  exacts [absurd (hinj h) (U.edge_ne x), h]

/-- Pictures with circles beside them have the same picture part if they fill the same set. -/
lemma carrier_subset {k : ℕ} {f : Fin k → Set E} (P : D.Picture A dbl) (Q : U.Picture A' dbl)
    (hf : IsLoopFamily A dbl f) (hend : ∀ i, Q.pos (.inr i) = P.pos (.inr i))
    (h : A' ⊆ A ∪ ⋃ i, f i) : A' ⊆ A := by
  intro q hq
  obtain ⟨x, t, ht, rfl⟩ := (Q.cover q).1 hq
  refine IsPreconnected.subset_of_closed_union
    (isPreconnected_Icc.image _ (Q.continuousOn_arc x)) P.isClosed_carrier
    (isClosed_iUnion_of_finite hf.isClosed)
    (fun r hr => h (by obtain ⟨u, hu, rfl⟩ := hr; exact Q.arc_mem hu)) ?_
    ⟨Q.pos x, ⟨0, left_mem_Icc.2 zero_le_one, Q.arc_zero x⟩, ?_⟩ (mem_image_of_mem _ ht)
  · refine eq_empty_iff_forall_notMem.2 fun r ⟨_, hrA, hrf⟩ => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hrf
    exact disjoint_left.1 (hf.disjoint_picture i) hi hrA
  · rcases x with y | i
    · refine (h (Q.pos_mem_carrier _)).resolve_right fun hU => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 hU
      exact disjoint_left.1 (hf.disjoint_dbl j) hj (Q.pos_mem y)
    · rw [hend]
      exact P.pos_mem_carrier _

end UnorientedVirtualTangleDiagram.Picture

namespace IsLoopFamily

variable {A dbl : Set E} {k l : ℕ} {f : Fin k → Set E} {g : Fin l → Set E}

/-- Families of circles that fill the same set have the same number of members. -/
theorem card_eq (hf : IsLoopFamily A dbl f) (hg : IsLoopFamily A dbl g)
    (h : A ∪ ⋃ i, f i = A ∪ ⋃ j, g j) : k = l := by
  have key : ∀ {k l : ℕ} {f : Fin k → Set E} {g : Fin l → Set E}, IsLoopFamily A dbl f →
      IsLoopFamily A dbl g → A ∪ ⋃ i, f i ⊆ A ∪ ⋃ j, g j → ∀ i, ∃ j, f i ⊆ g j := by
    intro k l f g hf hg h i
    obtain ⟨q, hq⟩ := (hf.isConnected i).nonempty
    have hcov : f i ⊆ ⋃ j, g j := fun r hr => (h (.inr (mem_iUnion.2 ⟨i, hr⟩))).resolve_left
      (disjoint_left.1 (hf.disjoint_picture i) hr)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hq)
    refine ⟨j, IsPreconnected.subset_of_closed_union (hf.isConnected i).isPreconnected
      (hg.isClosed j) (isClosed_iUnion_of_finite fun j' : {j' // j' ≠ j} => hg.isClosed j'.1)
      (fun r hr => ?_) ?_ ⟨q, hq, hj⟩⟩
    · obtain ⟨j', hj'⟩ := mem_iUnion.1 (hcov hr)
      by_cases e : j' = j
      exacts [.inl (e ▸ hj'), .inr (mem_iUnion.2 ⟨⟨j', e⟩, hj'⟩)]
    · refine eq_empty_iff_forall_notMem.2 fun r ⟨_, hrj, hr'⟩ => ?_
      obtain ⟨⟨j', e⟩, hj'⟩ := mem_iUnion.1 hr'
      exact disjoint_left.1 (hg.disjoint e) hj' hrj
  choose F hF using key hf hg h.subset
  choose G hG using key hg hf h.superset
  have uniq : ∀ {k : ℕ} {f : Fin k → Set E}, IsLoopFamily A dbl f → ∀ i i', f i ⊆ f i' →
      i = i' := fun hf i i' hs => by
    obtain ⟨q, hq⟩ := (hf.isConnected i).nonempty
    by_contra hne
    exact disjoint_left.1 (hf.disjoint hne) hq (hs hq)
  simpa using Fintype.card_congr (⟨F, G, fun i => (uniq hf _ _ ((hF i).trans (hG _))).symm,
    fun j => (uniq hg _ _ ((hG j).trans (hF _))).symm⟩ : Fin k ≃ Fin l)

end IsLoopFamily

namespace UnorientedVirtualTangleDiagram.Picture

variable {b : ℕ} {D U : UnorientedVirtualTangleDiagram b} {A A' dbl : Set E}

/-- **A set of space has one code**, the circles included. -/
theorem isIso_of_isEmbedded {P : D.Picture A dbl} {Q : U.Picture A' dbl} (hP : P.IsEmbedded)
    (hend : ∀ i, Q.pos (.inr i) = P.pos (.inr i))
    (hQ : ∀ x i, ∀ t ∈ Ioo (0 : ℝ) 1, Q.arc x t ≠ P.pos (.inr i))
    {f : Fin D.numFreeCircles → Set E} {g : Fin U.numFreeCircles → Set E}
    (hf : IsLoopFamily A dbl f) (hg : IsLoopFamily A' dbl g)
    (h : A ∪ ⋃ i, f i = A' ∪ ⋃ j, g j) : U.IsIso D := by
  obtain rfl : A = A' := Subset.antisymm
    (carrier_subset Q P hg (fun i => (hend i).symm) (subset_union_left.trans h.subset))
    (carrier_subset P Q hf hend (subset_union_left.trans h.superset))
  exact hP.isIso hend hQ (hg.card_eq hf h.symm)

end UnorientedVirtualTangleDiagram.Picture

end Canon

end
