/-
The product of two tangles in generic position is in generic position.
-/
import Canon.Lemmas.Tangle.MorseWordWindow
import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Tangle.IdentityLaw

/-!
# Products of tangles in generic position

General position of a tangle with respect to the projection to the `(x, z)`-plane is a property of
its oriented image (`TangleB.hasGenericProjection_iff_orientedCarrier`).  The oriented image of a
product is the union of the oriented images of its factors, the upper one raised; the two parts
meet only in the end points on the line where the factors are joined.  Hence a product of two
tangles in generic position is in generic position (`TangleB.IsProduct.hasGenericProjection`), and
so is each factor of a product in generic position
(`TangleB.IsProduct.hasGenericProjection_left`, `TangleB.IsProduct.hasGenericProjection_right`).
-/

open Set

namespace TangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- General position of a tangle, read on its oriented image: no direction of the oriented image
is parallel to the `y`-axis, two directions at distinct points over the same point of the plane
have linearly independent projections, and no three distinct points lie over the same point of
the plane. -/
theorem hasGenericProjection_iff_orientedCarrier (T : TangleB a c) :
    T.HasGenericProjection ↔
      (∀ q ∈ T.orientedCarrier, proj q.2 ≠ 0) ∧
      (∀ q ∈ T.orientedCarrier, ∀ q' ∈ T.orientedCarrier, q.1 ≠ q'.1 → proj q.1 = proj q'.1 →
        det2 (proj q.2) (proj q'.2) ≠ 0) ∧
      ∀ q ∈ T.orientedCarrier, ∀ q' ∈ T.orientedCarrier, ∀ q'' ∈ T.orientedCarrier,
        proj q.1 = proj q'.1 → proj q'.1 = proj q''.1 →
          q.1 = q'.1 ∨ q'.1 = q''.1 ∨ q.1 = q''.1 := by
  have hc : ∀ p, p ∈ T.carrier ↔ ∃ q ∈ T.orientedCarrier, q.1 = p := fun p => by
    rw [← T.image_fst_orientedCarrier]
    rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun q hq h0 => ?_, fun q hq q' hq' hne e h0 => ?_,
      fun q hq q' hq' q'' hq'' e e' => ?_⟩
    · obtain ⟨u, hu, k, hk, rfl⟩ :=
        T.exists_mem_jets_of_mem_orientedCarrier (p := q.1) (v := q.2) hq
      refine h1 _ hu ?_
      show proj (k • q.2) = 0
      rw [proj_smul, h0, smul_zero]
    · obtain ⟨u, hu, k, hk, rfl⟩ :=
        T.exists_mem_jets_of_mem_orientedCarrier (p := q.1) (v := q.2) hq
      obtain ⟨u', hu', k', hk', rfl⟩ :=
        T.exists_mem_jets_of_mem_orientedCarrier (p := q'.1) (v := q'.2) hq'
      refine h2 _ hu _ hu' hne e ?_
      show det2 (proj (k • q.2)) (proj (k' • q'.2)) = 0
      rw [proj_smul, proj_smul, det2_smul_smul, h0, mul_zero]
    · exact h3 _ ((hc _).2 ⟨q, hq, rfl⟩) _ ((hc _).2 ⟨q', hq', rfl⟩) _
        ((hc _).2 ⟨q'', hq'', rfl⟩) e e'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j hj => h1 j (T.jets_subset_orientedCarrier hj), fun j hj j' hj' =>
      h2 j (T.jets_subset_orientedCarrier hj) j' (T.jets_subset_orientedCarrier hj'),
      fun p hp q hq r hr e e' => ?_⟩
    obtain ⟨p', hp', rfl⟩ := (hc p).1 hp
    obtain ⟨q', hq', rfl⟩ := (hc q).1 hq
    obtain ⟨r', hr', rfl⟩ := (hc r).1 hr
    exact h3 p' hp' q' hq' r' hr' e e'

/-- A point of a tangle `T₂` and a point of a tangle `T₁` raised by the height of `T₂` that lie
over the same point of the plane coincide: both lie on the line in which the top face of the box
of `T₂` meets the plane `y = 0`. -/
theorem eq_of_proj_eq_of_mem_orientedCarrier_sub {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {p p' v v' : ℝ × ℝ × ℝ} (hp : (p, v) ∈ T₂.orientedCarrier)
    (hp' : (p' - (0, 0, T₂.height), v') ∈ T₁.orientedCarrier) (e : proj p = proj p') :
    p = p' := by
  obtain ⟨hx, hz⟩ : p.1 = p'.1 ∧ p.2.2 = p'.2.2 := Prod.ext_iff.1 e
  have h2 : p.2.2 ≤ T₂.height := (T₂.snd_snd_mem_Icc_of_mem_orientedCarrier hp).2
  have h1 : 0 ≤ p'.2.2 - T₂.height := (T₁.snd_snd_mem_Icc_of_mem_orientedCarrier hp').1
  have hz2 : p.2.2 = T₂.height := le_antisymm h2 (by linarith)
  have hz1 : (p' - (0, 0, T₂.height)).2.2 = 0 := by
    show p'.2.2 - T₂.height = 0
    linarith
  have hy : p.2.1 = 0 := T₂.snd_fst_eq_zero_of_mem_orientedCarrier hp (Or.inr hz2)
  have hy' : p'.2.1 - 0 = 0 := T₁.snd_fst_eq_zero_of_mem_orientedCarrier hp' (Or.inl hz1)
  exact Prod.ext hx (Prod.ext (by linarith) hz)

/-- A product of two tangles in generic position is in generic position: the plane diagram of the
product is the diagram of the upper factor put on top of the diagram of the lower factor. -/
theorem IsProduct.hasGenericProjection {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB a c} (h : IsProduct T₁ T₂ T) (h₁ : T₁.HasGenericProjection)
    (h₂ : T₂.HasGenericProjection) : T.HasGenericProjection := by
  rw [hasGenericProjection_iff_orientedCarrier] at h₁ h₂ ⊢
  obtain ⟨a1, a2, a3⟩ := h₁
  obtain ⟨b1, b2, b3⟩ := h₂
  have hm : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q ∈ T.orientedCarrier ↔
      q ∈ T₂.orientedCarrier ∨ (q.1 - (0, 0, T₂.height), q.2) ∈ T₁.orientedCarrier := fun q =>
    h.mem_orientedCarrier_iff (p := q.1) (v := q.2)
  have hpd : ∀ p p' : ℝ × ℝ × ℝ, proj p = proj p' →
      proj (p - (0, 0, T₂.height)) = proj (p' - (0, 0, T₂.height)) := by
    intro p p' e
    obtain ⟨hx, hz⟩ : p.1 = p'.1 ∧ p.2.2 = p'.2.2 := Prod.ext_iff.1 e
    exact Prod.ext (by show p.1 - 0 = p'.1 - 0; rw [hx])
      (by show p.2.2 - T₂.height = p'.2.2 - T₂.height; rw [hz])
  have hsub : ∀ p p' : ℝ × ℝ × ℝ, p - (0, 0, T₂.height) = p' - (0, 0, T₂.height) → p = p' :=
    fun p p' e => sub_left_injective e
  refine ⟨fun q hq => ?_, fun q hq q' hq' hne e => ?_, fun q hq q' hq' q'' hq'' e e' => ?_⟩
  · rcases (hm q).1 hq with hq | hq
    · exact b1 q hq
    · exact a1 (q.1 - (0, 0, T₂.height), q.2) hq
  · rcases (hm q).1 hq with hq | hq <;> rcases (hm q').1 hq' with hq' | hq'
    · exact b2 q hq q' hq' hne e
    · exact absurd (eq_of_proj_eq_of_mem_orientedCarrier_sub hq hq' e) hne
    · exact absurd (eq_of_proj_eq_of_mem_orientedCarrier_sub hq' hq e.symm).symm hne
    · exact a2 (q.1 - (0, 0, T₂.height), q.2) hq (q'.1 - (0, 0, T₂.height), q'.2) hq'
        (fun e' => hne (hsub _ _ e')) (hpd _ _ e)
  · rcases (hm q).1 hq with hq | hq <;> rcases (hm q').1 hq' with hq' | hq' <;>
      rcases (hm q'').1 hq'' with hq'' | hq''
    · exact b3 q hq q' hq' q'' hq'' e e'
    · exact Or.inr (Or.inl (eq_of_proj_eq_of_mem_orientedCarrier_sub hq' hq'' e'))
    · exact Or.inl (eq_of_proj_eq_of_mem_orientedCarrier_sub hq hq' e)
    · exact Or.inl (eq_of_proj_eq_of_mem_orientedCarrier_sub hq hq' e)
    · exact Or.inl (eq_of_proj_eq_of_mem_orientedCarrier_sub hq' hq e.symm).symm
    · exact Or.inl (eq_of_proj_eq_of_mem_orientedCarrier_sub hq' hq e.symm).symm
    · exact Or.inr (Or.inl (eq_of_proj_eq_of_mem_orientedCarrier_sub hq'' hq' e'.symm).symm)
    · rcases a3 (q.1 - (0, 0, T₂.height), q.2) hq (q'.1 - (0, 0, T₂.height), q'.2) hq'
        (q''.1 - (0, 0, T₂.height), q''.2) hq'' (hpd _ _ e) (hpd _ _ e') with h3 | h3 | h3
      · exact Or.inl (hsub _ _ h3)
      · exact Or.inr (Or.inl (hsub _ _ h3))
      · exact Or.inr (Or.inr (hsub _ _ h3))

/-- The lower factor of a product in generic position is in generic position. -/
theorem IsProduct.hasGenericProjection_right {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB a c} (h : IsProduct T₁ T₂ T) (hT : T.HasGenericProjection) :
    T₂.HasGenericProjection := by
  rw [hasGenericProjection_iff_orientedCarrier] at hT ⊢
  obtain ⟨t1, t2, t3⟩ := hT
  have hm : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q ∈ T₂.orientedCarrier → q ∈ T.orientedCarrier :=
    fun q hq => (h.mem_orientedCarrier_iff (p := q.1) (v := q.2)).2 (Or.inl hq)
  exact ⟨fun q hq => t1 q (hm q hq), fun q hq q' hq' => t2 q (hm q hq) q' (hm q' hq'),
    fun q hq q' hq' q'' hq'' => t3 q (hm q hq) q' (hm q' hq') q'' (hm q'' hq'')⟩

/-- The upper factor of a product in generic position is in generic position. -/
theorem IsProduct.hasGenericProjection_left {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB a c} (h : IsProduct T₁ T₂ T) (hT : T.HasGenericProjection) :
    T₁.HasGenericProjection := by
  rw [hasGenericProjection_iff_orientedCarrier] at hT ⊢
  obtain ⟨t1, t2, t3⟩ := hT
  have hm : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q ∈ T₁.orientedCarrier →
      (q.1 + (0, 0, T₂.height), q.2) ∈ T.orientedCarrier := fun q hq =>
    (h.mem_orientedCarrier_iff (p := q.1 + (0, 0, T₂.height)) (v := q.2)).2
      (Or.inr (by rw [add_sub_cancel_right]; exact hq))
  have hpd : ∀ p p' : ℝ × ℝ × ℝ, proj p = proj p' →
      proj (p + (0, 0, T₂.height)) = proj (p' + (0, 0, T₂.height)) := by
    intro p p' e
    obtain ⟨hx, hz⟩ : p.1 = p'.1 ∧ p.2.2 = p'.2.2 := Prod.ext_iff.1 e
    exact Prod.ext (by show p.1 + 0 = p'.1 + 0; rw [hx])
      (by show p.2.2 + T₂.height = p'.2.2 + T₂.height; rw [hz])
  have hadd : ∀ p p' : ℝ × ℝ × ℝ, p + (0, 0, T₂.height) = p' + (0, 0, T₂.height) → p = p' :=
    fun p p' e => add_right_cancel e
  refine ⟨fun q hq => t1 (q.1 + (0, 0, T₂.height), q.2) (hm q hq), fun q hq q' hq' hne e =>
    t2 (q.1 + (0, 0, T₂.height), q.2) (hm q hq) (q'.1 + (0, 0, T₂.height), q'.2) (hm q' hq')
      (fun e' => hne (hadd _ _ e')) (hpd _ _ e),
    fun q hq q' hq' q'' hq'' e e' => ?_⟩
  rcases t3 (q.1 + (0, 0, T₂.height), q.2) (hm q hq) (q'.1 + (0, 0, T₂.height), q'.2) (hm q' hq')
    (q''.1 + (0, 0, T₂.height), q''.2) (hm q'' hq'') (hpd _ _ e) (hpd _ _ e') with h3 | h3 | h3
  · exact Or.inl (hadd _ _ h3)
  · exact Or.inr (Or.inl (hadd _ _ h3))
  · exact Or.inr (Or.inr (hadd _ _ h3))

/-! ### The crossings of a product -/

/-- A point of a tangle `T₂` and a point of a tangle `T₁` raised by the height of `T₂` that lie
over the same point of the plane coincide. -/
theorem eq_add_of_proj_eq_of_mem_carrier {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {p p₁ : ℝ × ℝ × ℝ} (hp : p ∈ T₂.carrier) (hp₁ : p₁ ∈ T₁.carrier)
    (e : proj p = proj (p₁ + (0, 0, T₂.height))) : p = p₁ + (0, 0, T₂.height) := by
  rw [← image_fst_orientedCarrier] at hp hp₁
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨q₁, hq₁, rfl⟩ := hp₁
  have hq₁' : (q₁.1 + (0, 0, T₂.height) - (0, 0, T₂.height), q₁.2) ∈ T₁.orientedCarrier := by
    rw [add_sub_cancel_right]
    exact hq₁
  exact eq_of_proj_eq_of_mem_orientedCarrier_sub (v := q.2) hq hq₁' e

/-- The projection of a point raised by `h` is the projection of the point, raised by `h`. -/
theorem proj_add_height (p : ℝ × ℝ × ℝ) (h : ℝ) :
    proj (p + (0, 0, h)) = ((proj p).1, (proj p).2 + h) :=
  Prod.ext (add_zero p.1) rfl

/-- The crossings of the diagram of a product are the crossings of the lower factor together with
the crossings of the upper factor moved up by the height of the lower factor: the diagram of the
product is the diagram of the upper factor on top of the diagram of the lower factor, and no
crossing appears on the line where they are joined. -/
theorem IsProduct.crossings_eq {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}
    (h : IsProduct T₁ T₂ T) :
    T.crossings =
      T₂.crossings ∪ (fun x : ℝ × ℝ => (x.1, x.2 + T₂.height)) '' T₁.crossings := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hne, rfl, hq'⟩
    rw [h.carrier_eq] at hp hq
    rcases hp with hp | ⟨p₁, hp₁, rfl⟩ <;> rcases hq with hq | ⟨q₁, hq₁, rfl⟩
    · exact Or.inl ⟨p, hp, q, hq, hne, rfl, hq'⟩
    · exact absurd (eq_add_of_proj_eq_of_mem_carrier hp hq₁ hq'.symm) hne
    · exact absurd (eq_add_of_proj_eq_of_mem_carrier hq hp₁ hq').symm hne
    · refine Or.inr ⟨proj p₁, ⟨p₁, hp₁, q₁, hq₁, fun e => hne (by rw [e]), rfl, ?_⟩,
        (proj_add_height p₁ T₂.height).symm⟩
      rw [proj_add_height, proj_add_height] at hq'
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq'
      exact Prod.ext h1 (add_right_cancel h2)
  · rintro (⟨p, hp, q, hq, hne, rfl, hq'⟩ | ⟨y, ⟨p, hp, q, hq, hne, rfl, hq'⟩, rfl⟩)
    · exact ⟨p, h.carrier_eq ▸ Or.inl hp, q, h.carrier_eq ▸ Or.inl hq, hne, rfl, hq'⟩
    · refine ⟨p + (0, 0, T₂.height), h.carrier_eq ▸ Or.inr ⟨p, hp, rfl⟩,
        q + (0, 0, T₂.height), h.carrier_eq ▸ Or.inr ⟨q, hq, rfl⟩,
        fun e => hne (add_right_cancel e), proj_add_height p T₂.height, ?_⟩
      rw [proj_add_height, hq']

/-- The sign of a crossing, read on the oriented image of a tangle. -/
theorem isPositiveCrossing_iff_orientedCarrier (T : TangleB a c) (x : ℝ × ℝ) :
    T.IsPositiveCrossing x ↔ ∃ q ∈ T.orientedCarrier, ∃ q' ∈ T.orientedCarrier,
      proj q.1 = x ∧ InFront q.1 q'.1 ∧ 0 < det2 (proj q.2) (proj q'.2) := by
  constructor
  · rintro ⟨j, hj, j', hj', h1, h2, h3⟩
    exact ⟨j, T.jets_subset_orientedCarrier hj, j', T.jets_subset_orientedCarrier hj', h1, h2, h3⟩
  · rintro ⟨q, hq, q', hq', h1, h2, h3⟩
    obtain ⟨u, hu, k, hk, rfl⟩ :=
      T.exists_mem_jets_of_mem_orientedCarrier (p := q.1) (v := q.2) hq
    obtain ⟨u', hu', k', hk', rfl⟩ :=
      T.exists_mem_jets_of_mem_orientedCarrier (p := q'.1) (v := q'.2) hq'
    refine ⟨_, hu, _, hu', h1, h2, ?_⟩
    show 0 < det2 (proj (k • q.2)) (proj (k' • q'.2))
    rw [proj_smul, proj_smul, det2_smul_smul]
    exact mul_pos (mul_pos hk hk') h3

/-- The signs of the crossings of a product: a point of the plane is a positive crossing of the
product exactly when it is a positive crossing of the lower factor, or when the point lowered by
the height of the lower factor is a positive crossing of the upper factor. -/
theorem IsProduct.isPositiveCrossing_iff {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB a c} (h : IsProduct T₁ T₂ T) (x : ℝ × ℝ) :
    T.IsPositiveCrossing x ↔
      T₂.IsPositiveCrossing x ∨ T₁.IsPositiveCrossing (x.1, x.2 - T₂.height) := by
  simp only [isPositiveCrossing_iff_orientedCarrier]
  have hm : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q ∈ T.orientedCarrier ↔
      q ∈ T₂.orientedCarrier ∨ (q.1 - (0, 0, T₂.height), q.2) ∈ T₁.orientedCarrier := fun q =>
    h.mem_orientedCarrier_iff (p := q.1) (v := q.2)
  have hps : ∀ p : ℝ × ℝ × ℝ,
      proj (p - (0, 0, T₂.height)) = ((proj p).1, (proj p).2 - T₂.height) := fun p =>
    Prod.ext (sub_zero p.1) rfl
  constructor
  · rintro ⟨q, hq, q', hq', rfl, h2, h3⟩
    rcases (hm q).1 hq with hq | hq <;> rcases (hm q').1 hq' with hq' | hq'
    · exact Or.inl ⟨q, hq, q', hq', rfl, h2, h3⟩
    · have e := eq_of_proj_eq_of_mem_orientedCarrier_sub hq hq' h2.1
      exact absurd h2.2 (by rw [e]; exact lt_irrefl _)
    · have e := eq_of_proj_eq_of_mem_orientedCarrier_sub hq' hq h2.1.symm
      exact absurd h2.2 (by rw [e]; exact lt_irrefl _)
    · refine Or.inr ⟨(q.1 - (0, 0, T₂.height), q.2), hq, (q'.1 - (0, 0, T₂.height), q'.2), hq',
        hps q.1, ⟨?_, ?_⟩, h3⟩
      · show proj (q.1 - (0, 0, T₂.height)) = proj (q'.1 - (0, 0, T₂.height))
        rw [hps, hps, h2.1]
      · show q.1.2.1 - 0 < q'.1.2.1 - 0
        rw [sub_zero, sub_zero]
        exact h2.2
  · rintro (⟨q, hq, q', hq', h1, h2, h3⟩ | ⟨q, hq, q', hq', h1, h2, h3⟩)
    · exact ⟨q, (hm q).2 (Or.inl hq), q', (hm q').2 (Or.inl hq'), h1, h2, h3⟩
    · have hq₀ : (q.1 + (0, 0, T₂.height), q.2) ∈ T.orientedCarrier :=
        (hm _).2 (Or.inr (by rw [add_sub_cancel_right]; exact hq))
      have hq₀' : (q'.1 + (0, 0, T₂.height), q'.2) ∈ T.orientedCarrier :=
        (hm _).2 (Or.inr (by rw [add_sub_cancel_right]; exact hq'))
      refine ⟨_, hq₀, _, hq₀', ?_, ⟨?_, ?_⟩, h3⟩
      · show proj (q.1 + (0, 0, T₂.height)) = x
        rw [proj_add_height, h1]
        exact Prod.ext rfl (sub_add_cancel _ _)
      · show proj (q.1 + (0, 0, T₂.height)) = proj (q'.1 + (0, 0, T₂.height))
        rw [proj_add_height, proj_add_height, h2.1]
      · show q.1.2.1 + 0 < q'.1.2.1 + 0
        rw [add_zero, add_zero]
        exact h2.2

end TangleB
