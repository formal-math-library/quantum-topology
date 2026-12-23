/-
Pairs of two groups over `O(n)` with lifted plane rotations, twisted by elements over a reflection.
-/
import Canon.Lemmas.SymmetryType.SpinCover.TurnGroup

/-!
# The common cover of two systems of lifted rotations

Two systems of lifted plane rotations, on groups `H` and `P`, form one on their fibre product over
`O(n)`; `TurnSystem.coverGroup` is the group it generates, seen in `H × P`.  For a subgroup `E` of
`H` over `1` and the image of an involution `r` of `P` with determinant `-1`, the triples
`(h, x, e)` with `e` in `E` and `(h, x)` the product of an element of the common cover and
`(e, 1)` or `(e, r)` form the group `TurnSystem.twistedCover`, which projects onto `H` with a
kernel that the full turns describe.
-/

noncomputable section

open Matrix

namespace TurnSystem

variable {n : ℕ} {H P : Type*} [Group H] [Group P] (T : TurnSystem n H) (U : TurnSystem n P)
  (hn : 3 ≤ n)

/-- The group of all lifted rotations is normal. -/
theorem conj_mem_turnGroup_zero (g : H) {y : H} (hy : y ∈ T.turnGroup hn 0) :
    g * y * g⁻¹ ∈ T.turnGroup hn 0 := by
  suffices h : T.turnGroup hn 0 ≤ (T.turnGroup hn 0).comap (MulAut.conj g).toMonoidHom from h hy
  refine (Subgroup.closure_le _).2 (Set.union_subset ?_ ?_)
  · rintro _ rfl
    show g * _ * g⁻¹ ∈ T.turnGroup hn 0
    rw [(T.commute_fullTurn hn g).eq, mul_inv_cancel_right]
    exact T.fullTurn_mem_turnGroup hn 0
  · rintro _ ⟨u, -, v, -, t, h, rfl⟩
    show g * _ * g⁻¹ ∈ T.turnGroup hn 0
    rw [T.conj_turn g h]
    exact T.turn_mem_turnGroup_zero hn (h.mulVec (T.mat_mem g)) t

/-- The determinant of the inverse of an element. -/
theorem det_mat_inv (g : H) : (T.mat g⁻¹).det = (T.mat g).det := by
  rw [mat, map_inv]
  exact det_transpose _

/-- The fibre product of the two groups over `O(n)`. -/
def fibreProduct : Subgroup (H × P) :=
  MonoidHom.eqLocus (T.π.comp (MonoidHom.fst _ _)) (U.π.comp (MonoidHom.snd _ _))

theorem π_turn_eq {u v : Fin n → ℝ} (h : IsOrthoPair u v) (t : ℝ) :
    T.π (T.turn u v t) = U.π (U.turn u v t) :=
  Subtype.ext ((T.coe_π_turn h t).trans (U.coe_π_turn h t).symm)

open Classical in
/-- The lifted rotations of the fibre product. -/
def fibreSystem : TurnSystem n (T.fibreProduct U) where
  π := T.π.comp ((MonoidHom.fst _ _).comp (T.fibreProduct U).subtype)
  turn u v t := if h : IsOrthoPair u v then ⟨(T.turn u v t, U.turn u v t), T.π_turn_eq U h t⟩ else 1
  turn_add {u v} h s t := by
    simp only [dif_pos h]
    exact Subtype.ext (Prod.ext (T.turn_add h s t) (U.turn_add h s t))
  coe_π_turn {u v} h t := by
    simp only [dif_pos h]
    exact T.coe_π_turn h t
  conj_turn g {u v} h t := by
    simp only [dif_pos h, dif_pos (h.mulVec (T.π.comp ((MonoidHom.fst _ _).comp
      (T.fibreProduct U).subtype) g).2)]
    refine Subtype.ext (Prod.ext (T.conj_turn g.1.1 h t) ?_)
    have := U.conj_turn g.1.2 h t
    rw [show U.π g.1.2 = T.π g.1.1 from g.2.symm] at this
    exact this
  turn_neg_right {u v} h t := by
    simp only [dif_pos h, dif_pos h.neg_right]
    exact Subtype.ext (Prod.ext (T.turn_neg_right h t) (U.turn_neg_right h t))

/-- The group of the common lifts in the product. -/
def coverGroup : Subgroup (H × P) :=
  ((T.fibreSystem U).turnGroup hn 0).map (T.fibreProduct U).subtype

theorem π_eq_of_mem_coverGroup {d : H × P} (hd : d ∈ T.coverGroup U hn) : T.π d.1 = U.π d.2 := by
  obtain ⟨δ, -, rfl⟩ := hd
  exact δ.2

theorem det_eq_one_of_mem_coverGroup {d : H × P} (hd : d ∈ T.coverGroup U hn) :
    (T.mat d.1).det = 1 := by
  obtain ⟨δ, hδ, rfl⟩ := hd
  exact (T.fibreSystem U).det_mat_of_mem hn hδ

theorem conj_mem_coverGroup {g d : H × P} (hg : T.π g.1 = U.π g.2) (hd : d ∈ T.coverGroup U hn) :
    g * d * g⁻¹ ∈ T.coverGroup U hn := by
  obtain ⟨δ, hδ, rfl⟩ := hd
  exact ⟨⟨g, hg⟩ * δ * (⟨g, hg⟩ : T.fibreProduct U)⁻¹,
    (T.fibreSystem U).conj_mem_turnGroup_zero hn _ hδ, rfl⟩

include hn in
theorem coe_fullTurn_fibreSystem :
    ((T.fibreSystem U).fullTurn (by omega : 2 ≤ n) : H × P) =
      (T.fullTurn (by omega), U.fullTurn (by omega)) := by
  simp only [fullTurn, fibreSystem,
    dif_pos (isOrthoPair_single (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩) (by simp))]

theorem eq_or_eq_of_mem_coverGroup {d : H × P} (hd : d ∈ T.coverGroup U hn) (h : T.π d.1 = 1) :
    d = 1 ∨ d = (T.fullTurn (by omega), U.fullTurn (by omega)) := by
  obtain ⟨δ, hδ, rfl⟩ := hd
  rcases (T.fibreSystem U).eq_or_eq_of_π_eq_one hn hδ h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (T.coe_fullTurn_fibreSystem U hn)

theorem exists_mem_coverGroup_π_eq {A : orthogonalGroup (Fin n) ℝ}
    (hA : (A : Matrix (Fin n) (Fin n) ℝ).det = 1) : ∃ d ∈ T.coverGroup U hn, T.π d.1 = A := by
  obtain ⟨δ, hδ, h⟩ := (T.fibreSystem U).exists_π_eq hn hA
  exact ⟨δ, ⟨δ, hδ, rfl⟩, h⟩

/-- The common lifts project onto the group of lifts of the second system. -/
theorem map_snd_coverGroup :
    (T.coverGroup U hn).map (MonoidHom.snd H P) = U.turnGroup hn 0 := by
  rw [coverGroup, Subgroup.map_map, turnGroup, turnGroup, MonoidHom.map_closure, Set.image_union,
    Set.image_singleton]
  congr 2
  · exact congrArg (fun x => ({x} : Set P))
      (congrArg Prod.snd (T.coe_fullTurn_fibreSystem U hn))
  · ext g
    constructor
    · rintro ⟨y, ⟨u, hu, v, hv, t, h, rfl⟩, rfl⟩
      refine ⟨u, hu, v, hv, t, h, ?_⟩
      simp only [fibreSystem, dif_pos h]
      rfl
    · rintro ⟨u, hu, v, hv, t, h, rfl⟩
      refine ⟨(T.fibreSystem U).turn u v t, ⟨u, hu, v, hv, t, h, rfl⟩, ?_⟩
      simp only [fibreSystem, dif_pos h]
      rfl

variable (E : Subgroup H) (r : P)

/-- The part in `P` over an element of the subgroup: one, or the involution. -/
def twist (e : H) : P :=
  open Classical in if T.π e = 1 then 1 else r

/-- The hypotheses on the subgroup and the involution. -/
structure IsTwist : Prop where
  mem_iff : ∀ e, e ∈ E ↔ T.π e = 1 ∨ T.π e = U.π r
  mul_self : r * r = 1
  det_eq : (U.mat r).det = -1

variable {T U E r} (hr : IsTwist T U E r)
include hr

theorem IsTwist.π_ne_one : U.π r ≠ 1 := fun h => by
  have := hr.det_eq
  rw [mat, h, OneMemClass.coe_one, det_one] at this
  norm_num at this

theorem IsTwist.twist_mul {a b : H} (ha : a ∈ E) (hb : b ∈ E) :
    T.twist r (a * b) = T.twist r a * T.twist r b := by
  have h2 : U.π r * U.π r = 1 := by rw [← map_mul, hr.mul_self, map_one]
  rcases (hr.mem_iff a).1 ha with ha | ha <;> rcases (hr.mem_iff b).1 hb with hb | hb <;>
    simp [twist, ha, hb, hr.π_ne_one, hr.mul_self, h2]

theorem IsTwist.twist_inv {a : H} (ha : a ∈ E) : T.twist r a⁻¹ = (T.twist r a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← hr.twist_mul (inv_mem ha) ha, inv_mul_cancel]
  simp [twist]

theorem IsTwist.π_twist {e : H} (he : e ∈ E) : T.π e = U.π (T.twist r e) := by
  rcases (hr.mem_iff e).1 he with h | h <;> simp [twist, h, hr.π_ne_one]

/-- The triples of the twisted cover. -/
def twistedCover : Subgroup (H × P × H) where
  carrier := {q | q.2.2 ∈ E ∧
    (q.1, q.2.1) * (q.2.2, T.twist r q.2.2)⁻¹ ∈ T.coverGroup U hn}
  mul_mem' {a b} := by
    rintro ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    have e : ((a * b).1, (a * b).2.1) * ((a * b).2.2, T.twist r (a * b).2.2)⁻¹ =
        (a.1, a.2.1) * (a.2.2, T.twist r a.2.2)⁻¹ * ((a.2.2, T.twist r a.2.2) *
          ((b.1, b.2.1) * (b.2.2, T.twist r b.2.2)⁻¹) * (a.2.2, T.twist r a.2.2)⁻¹) := by
      rw [show ((a * b).1, (a * b).2.1) = (a.1, a.2.1) * (b.1, b.2.1) from rfl,
        show ((a * b).2.2, T.twist r (a * b).2.2) =
          (a.2.2, T.twist r a.2.2) * (b.2.2, T.twist r b.2.2) from
          Prod.ext rfl (hr.twist_mul ha hb)]
      group
    rw [e]
    exact mul_mem ha' (T.conj_mem_coverGroup U hn (hr.π_twist ha) hb')
  one_mem' := ⟨one_mem _, by
    simpa [twist] using (show ((1 : H), (1 : P)) ∈ T.coverGroup U hn from one_mem _)⟩
  inv_mem' {a} := by
    rintro ⟨ha, ha'⟩
    refine ⟨inv_mem ha, ?_⟩
    have e : (a⁻¹.1, a⁻¹.2.1) * (a⁻¹.2.2, T.twist r a⁻¹.2.2)⁻¹ =
        (a.2.2, T.twist r a.2.2)⁻¹ * ((a.1, a.2.1) * (a.2.2, T.twist r a.2.2)⁻¹)⁻¹ *
          ((a.2.2, T.twist r a.2.2)⁻¹)⁻¹ := by
      rw [show (a⁻¹.1, a⁻¹.2.1) = (a.1, a.2.1)⁻¹ from rfl,
        show (a⁻¹.2.2, T.twist r a⁻¹.2.2) = (a.2.2, T.twist r a.2.2)⁻¹ from
          Prod.ext rfl (hr.twist_inv ha)]
      group
    rw [e]
    refine T.conj_mem_coverGroup U hn ?_ (inv_mem ha')
    show T.π a.2.2⁻¹ = U.π (T.twist r a.2.2)⁻¹
    rw [map_inv, map_inv, hr.π_twist ha]

/-- A member of the twisted cover lies over one orthogonal matrix. -/
theorem IsTwist.π_eq {q : H × P × H} (hq : q ∈ twistedCover hn hr) : T.π q.1 = U.π q.2.1 := by
  have h := T.π_eq_of_mem_coverGroup U hn hq.2
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, map_mul, map_inv,
    hr.π_twist hq.1] at h
  exact mul_right_cancel h

/-- The determinants of a member of the twisted cover agree. -/
theorem IsTwist.det_eq_det {q : H × P × H} (hq : q ∈ twistedCover hn hr) :
    (U.mat q.2.1).det = (T.mat q.2.2).det := by
  have h := T.det_eq_one_of_mem_coverGroup U hn hq.2
  simp only [Prod.fst_mul, Prod.fst_inv, T.mat_mul, det_mul, T.det_mat_inv] at h
  have h2 : (T.mat q.2.2).det * (T.mat q.2.2).det = 1 := by
    have := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin n) ℝ).1 (T.mat_mem q.2.2))
    simpa [det_mul] using this
  rw [show U.mat q.2.1 = T.mat q.1 from congrArg Subtype.val (hr.π_eq hn hq).symm]
  linear_combination (T.mat q.2.2).det * h - (T.mat q.1).det * h2

/-- The second component of a member, untwisted, is a product of lifts. -/
theorem IsTwist.untwist_mem {q : H × P × H} (hq : q ∈ twistedCover hn hr) :
    q.2.1 * (T.twist r q.2.2)⁻¹ ∈ U.turnGroup hn 0 := by
  rw [← T.map_snd_coverGroup U hn]
  exact ⟨_, hq.2, rfl⟩

/-- A member over the identity differs from its sign element by full turns at most. -/
theorem IsTwist.cases_of_π_eq_one {q : H × P × H} (hq : q ∈ twistedCover hn hr)
    (h : T.π q.1 = 1) : (q.1 = q.2.2 ∧ q.2.1 = 1) ∨
      (q.1 = T.fullTurn (by omega) * q.2.2 ∧ q.2.1 = U.fullTurn (by omega)) := by
  have hπe : T.π q.2.2 = 1 := by
    rcases (hr.mem_iff _).1 hq.1 with he | he
    · exact he
    · exfalso
      have h1 := hr.det_eq_det hn hq
      rw [mat, ← hr.π_eq hn hq, h, mat, he, OneMemClass.coe_one, det_one] at h1
      have := hr.det_eq
      rw [mat, ← h1] at this
      norm_num at this
  have ht : T.twist r q.2.2 = 1 := if_pos hπe
  rcases T.eq_or_eq_of_mem_coverGroup U hn hq.2 (by
    simp only [Prod.fst_mul, Prod.fst_inv, map_mul, map_inv, h, hπe, inv_one, mul_one]) with hc | hc
  · rw [mul_inv_eq_one, Prod.mk.injEq, ht] at hc
    exact Or.inl hc
  · rw [mul_inv_eq_iff_eq_mul, Prod.mk_mul_mk, Prod.mk.injEq, ht, mul_one] at hc
    exact Or.inr hc

/-- Every element of `H` is the first component of a member. -/
theorem IsTwist.exists_mem_fst (h : H) : ∃ x e, (h, x, e) ∈ twistedCover hn hr := by
  have hd2 : (T.mat h).det * (T.mat h).det = 1 := by
    have := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin n) ℝ).1 (T.mat_mem h))
    simpa [det_mul] using this
  obtain ⟨e₀, he₀, he₀d⟩ : ∃ e ∈ E, (T.mat e).det = (T.mat h).det := by
    rcases mul_self_eq_one_iff.1 hd2 with hd | hd
    · exact ⟨1, one_mem _, by simp [mat, hd]⟩
    · obtain ⟨s, -, hs⟩ := T.exists_π_eq hn (A := U.π r * T.π h⁻¹) (by
        rw [Submonoid.coe_mul, det_mul]
        show (U.mat r).det * (T.mat h⁻¹).det = 1
        rw [hr.det_eq, T.det_mat_inv, hd]
        norm_num)
      refine ⟨s * h, (hr.mem_iff _).2 (Or.inr (by
        rw [map_mul, hs, map_inv, inv_mul_cancel_right])), ?_⟩
      rw [T.mat_mul, det_mul, mat, hs, Submonoid.coe_mul, det_mul]
      show (U.mat r).det * (T.mat h⁻¹).det * (T.mat h).det = _
      rw [hr.det_eq, T.det_mat_inv, hd]
      norm_num
  obtain ⟨d, hd, hdπ⟩ := T.exists_mem_coverGroup_π_eq U hn (A := T.π (h * e₀⁻¹)) (by
    show (T.mat (h * e₀⁻¹)).det = 1
    rw [T.mat_mul, det_mul, T.det_mat_inv, he₀d, hd2])
  set e := d.1⁻¹ * (h * e₀⁻¹) * e₀ with he_def
  have he : e ∈ E := mul_mem ((hr.mem_iff _).2 (Or.inl (by
    rw [map_mul, map_inv, hdπ, inv_mul_cancel]))) he₀
  refine ⟨d.2 * T.twist r e, e, he, ?_⟩
  have heq : (h, d.2 * T.twist r e) * (e, T.twist r e)⁻¹ = d := by
    refine Prod.ext ?_ (mul_inv_cancel_right _ _)
    show h * e⁻¹ = d.1
    rw [he_def]; group
  rw [heq]
  exact hd

/-- A pair whose untwisted second component is a product of lifts completes to a member. -/
theorem IsTwist.exists_mem_snd {x : P} {e : H} (he : e ∈ E)
    (hx : x * (T.twist r e)⁻¹ ∈ U.turnGroup hn 0) :
    ∃ h, (h, x, e) ∈ twistedCover hn hr := by
  rw [← T.map_snd_coverGroup U hn] at hx
  obtain ⟨d, hd, hdx⟩ := hx
  refine ⟨d.1 * e, he, ?_⟩
  have heq : (d.1 * e, x) * (e, T.twist r e)⁻¹ = d :=
    Prod.ext (mul_inv_cancel_right _ _) hdx.symm
  rw [heq]
  exact hd

omit hr
section Topology

variable [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TopologicalSpace P] [ContinuousMul P] [T2Space P]

omit [CompactSpace H] [T2Space H] [T2Space P] in
theorem isCompact_coverGroup
    (hT : Continuous fun p : {q : (Fin n → ℝ) × (Fin n → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
      T.turn p.1.1.1 p.1.1.2 p.2)
    (hU : Continuous fun p : {q : (Fin n → ℝ) × (Fin n → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
      U.turn p.1.1.1 p.1.1.2 p.2) :
    IsCompact (T.coverGroup U hn : Set (H × P)) := by
  have hcont : Continuous fun p : {q : (Fin n → ℝ) × (Fin n → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
      (T.fibreSystem U).turn p.1.1.1 p.1.1.2 p.2 := by
    refine continuous_induced_rng.2 ?_
    refine (hT.prodMk hU).congr fun p => ?_
    simp only [Function.comp_apply, fibreSystem, dif_pos p.1.2]
  have : ContinuousMul (T.fibreProduct U) :=
    ⟨continuous_induced_rng.2 ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))⟩
  exact ((T.fibreSystem U).isCompact_turnGroup_zero hn hcont).image continuous_subtype_val

omit [T2Space H] [T2Space P] in
include hr in
theorem IsTwist.isCompact_twistedCover [T2Space (orthogonalGroup (Fin n) ℝ)]
    (hπ : Continuous T.π)
    (hT : Continuous fun p : {q : (Fin n → ℝ) × (Fin n → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
      T.turn p.1.1.1 p.1.1.2 p.2)
    (hU : Continuous fun p : {q : (Fin n → ℝ) × (Fin n → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
      U.turn p.1.1.1 p.1.1.2 p.2) :
    IsCompact (twistedCover hn hr : Set (H × P × H)) := by
  classical
  have h0 : IsCompact {e : H | T.π e = 1} := (isClosed_eq hπ continuous_const).isCompact
  have h1 : IsCompact {e : H | T.π e = U.π r} := (isClosed_eq hπ continuous_const).isCompact
  have hc : ∀ c : P, Continuous fun q : (H × P) × H => (q.1.1 * q.2, q.1.2 * c, q.2) := fun c =>
    ((continuous_fst.comp continuous_fst).mul continuous_snd).prodMk
      (((continuous_snd.comp continuous_fst).mul continuous_const).prodMk continuous_snd)
  have hset : (twistedCover hn hr : Set (H × P × H)) =
      (fun q : (H × P) × H => (q.1.1 * q.2, q.1.2 * 1, q.2)) ''
          ((T.coverGroup U hn : Set (H × P)) ×ˢ {e | T.π e = 1}) ∪
        (fun q : (H × P) × H => (q.1.1 * q.2, q.1.2 * r, q.2)) ''
          ((T.coverGroup U hn : Set (H × P)) ×ˢ {e | T.π e = U.π r}) := by
    refine Set.Subset.antisymm ?_ (Set.union_subset ?_ ?_)
    · rintro ⟨h, x, e⟩ ⟨he, hd⟩
      rcases (hr.mem_iff e).1 he with hπe | hπe
      · refine Or.inl ⟨(_, e), ⟨hd, hπe⟩, ?_⟩
        simp [twist, hπe]
      · refine Or.inr ⟨(_, e), ⟨hd, hπe⟩, ?_⟩
        simp [twist, hπe, hr.π_ne_one]
    · rintro _ ⟨⟨d, e⟩, ⟨hd, hπe⟩, rfl⟩
      refine ⟨(hr.mem_iff e).2 (Or.inl hπe), ?_⟩
      simpa [twist, show T.π e = 1 from hπe] using hd
    · rintro _ ⟨⟨d, e⟩, ⟨hd, hπe⟩, rfl⟩
      refine ⟨(hr.mem_iff e).2 (Or.inr hπe), ?_⟩
      simpa [twist, show T.π e = U.π r from hπe, hr.π_ne_one] using hd
  rw [hset]
  exact (((T.isCompact_coverGroup hn hT hU).prod h0).image (hc 1)).union
    (((T.isCompact_coverGroup hn hT hU).prod h1).image (hc r))

end Topology

end TurnSystem

end
