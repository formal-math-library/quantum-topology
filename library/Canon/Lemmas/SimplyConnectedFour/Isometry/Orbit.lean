/-
The orbits of transvections along two orthogonal hyperbolic pairs.
-/
import Canon.Lemmas.SimplyConnectedFour.Isometry.Basic

/-!
# Orbits of transvections along two hyperbolic pairs

Let a group contain the transvections along the four vectors of two orthogonal hyperbolic pairs
in a submodule `L`.  The pairings of a vector with the four behave like the entries of a two by
two matrix under row and column operations, and a further transvection brings in its pairing with
the rest of `L`.  So one pairing becomes the divisor `d` of the vector on even vectors, and a
vector of divisor one is moved to `e + b f + l` for any `l` of the right parity.  This is
Eichler's criterion for lattices with two hyperbolic planes.

## Main results

* `IntegralForm.TwoPlanes.exists_reach_eq`: one pairing becomes the divisor.
* `IntegralForm.TwoPlanes.exists_reach_normal`: the normal form of a vector of divisor one.
* `IntegralForm.TwoPlanes.exists_map_pair`: all hyperbolic pairs form one orbit.
* `IntegralForm.TwoPlanes.reach_of_odd`: one orbit of odd vectors of divisor one and given square.
-/

namespace IntegralForm

variable {V : Type*} [AddCommGroup V] (B : LinearMap.BilinForm ℤ V)

/-- Two orthogonal hyperbolic pairs in `L` with their transvections in `G`. -/
structure TwoPlanes (G : Subgroup (V ≃ₗ[ℤ] V)) (L : Submodule ℤ V) (e f e₁ f₁ : V) : Prop where
  pair : IsPair B e f
  pair₁ : IsPair B e₁ f₁
  ee₁ : B e e₁ = 0
  ef₁ : B e f₁ = 0
  fe₁ : B f e₁ = 0
  ff₁ : B f f₁ = 0
  mem : e ∈ L ∧ f ∈ L
  mem₁ : e₁ ∈ L ∧ f₁ ∈ L
  trans : HasTransvections B G L e ∧ HasTransvections B G L f
  trans₁ : HasTransvections B G L e₁ ∧ HasTransvections B G L f₁

variable {B} {G : Subgroup (V ≃ₗ[ℤ] V)} {L : Submodule ℤ V} {e f e₁ f₁ v : V}

/-- The first pair reversed. -/
theorem TwoPlanes.rev (T : TwoPlanes B G L e f e₁ f₁) (hB : B.IsSymm) :
    TwoPlanes B G L f e e₁ f₁ :=
  ⟨T.pair.symm hB, T.pair₁, T.fe₁, T.ff₁, T.ee₁, T.ef₁, T.mem.symm, T.mem₁, T.trans.symm, T.trans₁⟩

/-- The second pair reversed. -/
theorem TwoPlanes.rev₁ (T : TwoPlanes B G L e f e₁ f₁) (hB : B.IsSymm) :
    TwoPlanes B G L e f f₁ e₁ :=
  ⟨T.pair, T.pair₁.symm hB, T.ef₁, T.ee₁, T.ff₁, T.fe₁, T.mem, T.mem₁.symm, T.trans,
    T.trans₁.symm⟩

/-- The pairs interchanged. -/
theorem TwoPlanes.flip (T : TwoPlanes B G L e f e₁ f₁) (hB : B.IsSymm) :
    TwoPlanes B G L e₁ f₁ e f :=
  ⟨T.pair₁, T.pair, (hB.eq e₁ e).trans T.ee₁, (hB.eq e₁ f).trans T.fe₁,
    (hB.eq f₁ e).trans T.ef₁, (hB.eq f₁ f).trans T.ff₁, T.mem₁, T.mem, T.trans₁, T.trans⟩

/-- The row operation: `t` times the first entry is added to the second. -/
theorem TwoPlanes.exists_reach_add (T : TwoPlanes B G L e f e₁ f₁) (hB : B.IsSymm) (v : V)
    (t : ℤ) : ∃ v', Reach B G L v v' ∧ B v' f = B v f ∧ B v' f₁ = B v f₁ + t * B v f ∧
      B v' e₁ = B v e₁ ∧ B v' e = B v e - t * B v e₁ := by
  refine ⟨_, reach_eichler hB T.trans.2 T.mem.2 T.pair.right (L.smul_mem t T.mem₁.1)
    (show B (t • e₁) f = 0 by simp [hB.eq e₁ f, T.fe₁]) (k := 0)
    (by simp [T.pair₁.left]) v, ?_, ?_, ?_, ?_⟩ <;>
  simp [T.pair.right, T.pair₁.pairing, T.pair₁.left, T.ff₁, T.fe₁, hB.eq e₁ f, hB.eq e₁ e, T.ee₁,
    hB.eq f e, T.pair.pairing, mul_comm]

/-- The divisor step: a vector `x` orthogonal to the second pair changes the second entry by the
pairing with it, when the fourth vanishes. -/
theorem TwoPlanes.exists_reach_sub (T : TwoPlanes B G L e f e₁ f₁) (hB : B.IsSymm) {x : V}
    (hxL : x ∈ L) (hxe : B x e₁ = 0) {k : ℤ}
    (hk : B x x = 2 * k) (hv : B v e₁ = 0) :
    ∃ v', Reach B G L v v' ∧ B v' f = B v f ∧ B v' f₁ = B v f₁ - B v x := by
  refine ⟨_, reach_eichler hB T.trans₁.1 T.mem₁.1 T.pair₁.left hxL hxe hk v, ?_, ?_⟩ <;>
  simp [hv, T.pair₁.pairing, hB.eq e₁ f, T.fe₁]

/-- An entry not dividing the one beside it gives a smaller one. -/
theorem TwoPlanes.exists_reach_lt (T : TwoPlanes B G L e f e₁ f₁) (hB : B.IsSymm)
    (ha : B v f ≠ 0) (hndvd : ¬ B v f ∣ B v f₁) :
    ∃ v', Reach B G L v v' ∧ B v' f₁ ≠ 0 ∧ (B v' f₁).natAbs < (B v f).natAbs := by
  obtain ⟨v', hv', -, h₁, -, -⟩ := T.exists_reach_add hB v (-(B v f₁ / B v f))
  have h : B v' f₁ = B v f₁ % B v f := by
    rw [h₁, Int.emod_def]
    ring
  refine ⟨v', hv', fun h0 => hndvd (Int.dvd_of_emod_eq_zero (h ▸ h0)), ?_⟩
  rw [h]
  have h₀ := Int.emod_nonneg (B v f₁) ha
  have h₁ := Int.emod_lt_abs (B v f₁) ha
  rw [Int.abs_eq_natAbs] at h₁
  omega

/-- Euclid's algorithm on the four entries and the rest of `L`: some entry becomes `± d`. -/
theorem TwoPlanes.exists_reach_natAbs (hB : B.IsSymm) (hG : G ≤ isometries B) {d : ℕ}
    (hd : 0 < d) (n : ℕ) :
    ∀ {e f e₁ f₁ : V}, TwoPlanes B G L e f e₁ f₁ → ∀ v,
      (∀ x ∈ L, Even (B x x) → (d : ℤ) ∣ B v x) →
      (∃ w ∈ L, Even (B w w) ∧ B v w = d) → (B v f).natAbs = n → n ≠ 0 →
      ∃ v', Reach B G L v v' ∧ ((B v' f).natAbs = d ∨ (B v' e).natAbs = d ∨
        (B v' f₁).natAbs = d ∨ (B v' e₁).natAbs = d) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e f e₁ f₁ T v hdiv hwit hn hn0
  have ha : B v f ≠ 0 := fun h => hn0 (by rw [← hn, h]; rfl)
  -- the hypotheses follow a moved vector
  have move : ∀ {v'}, Reach B G L v v' →
      (∀ x ∈ L, Even (B x x) → (d : ℤ) ∣ B v' x) ∧ ∃ w ∈ L, Even (B w w) ∧ B v' w = d := by
    rintro v' ⟨g, hg, hgL, rfl⟩
    have hgi := hG hg
    refine ⟨fun x hx hev => ?_, ?_⟩
    · have h := hdiv (g.symm x) (hgL.inv.apply_mem hx)
        (by rwa [← hgi, g.apply_symm_apply])
      rwa [← hgi, g.apply_symm_apply] at h
    · obtain ⟨w, hw, hwev, hvw⟩ := hwit
      exact ⟨g w, hgL.apply_mem hw, by rwa [hgi], by rwa [hgi]⟩
  rcases Nat.lt_or_ge d n with hdn | hdn
  swap
  · refine ⟨v, Reach.refl v, Or.inl ?_⟩
    have h := hdiv f T.mem.2 (by simp [T.pair.right])
    have := Int.natAbs_dvd_natAbs.2 h
    simp only [Int.natAbs_natCast, hn] at this
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) this
    omega
  -- an entry beside the first which it does not divide
  have stepA : ∀ {a b c₁ c₂ : V}, TwoPlanes B G L a b c₁ c₂ → ∀ v', Reach B G L v v' →
      B v' b = B v f → ¬ B v f ∣ B v' c₂ →
      ∃ v'', Reach B G L v v'' ∧ ((B v'' b).natAbs = d ∨ (B v'' a).natAbs = d ∨
        (B v'' c₂).natAbs = d ∨ (B v'' c₁).natAbs = d) := by
    intro a b c₁ c₂ T' v' hv' hb hnd
    obtain ⟨v₂, hv₂, h0, hlt⟩ :=
      T'.exists_reach_lt hB (by rw [hb]; exact ha) (by rw [hb]; exact hnd)
    obtain ⟨h₁, h₂⟩ := move (hv'.trans hv₂)
    obtain ⟨v₃, hv₃, hor⟩ := ih _ (by rw [hb, hn] at hlt; exact hlt) (T'.flip hB) v₂ h₁ h₂ rfl
      (Int.natAbs_ne_zero.2 h0)
    exact ⟨v₃, (hv'.trans hv₂).trans hv₃, by tauto⟩
  by_cases h₁ : B v f ∣ B v f₁
  swap
  · exact stepA T v (Reach.refl v) rfl h₁
  by_cases h₂ : B v f ∣ B v e₁
  swap
  · obtain ⟨v', hv', hor⟩ := stepA (T.rev₁ hB) v (Reach.refl v) rfl h₂
    exact ⟨v', hv', by tauto⟩
  -- clear both entries beside the first
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨c', hc'⟩ := h₂
  obtain ⟨v₁, hv₁, hf₁, h11, h12, -⟩ := T.exists_reach_add hB v (-c)
  obtain ⟨v₂, hv₂, hf₂, h21, h22, -⟩ := (T.rev₁ hB).exists_reach_add hB v₁ (-c')
  have hv₂' := hv₁.trans hv₂
  have hzf : B v₂ f = B v f := hf₂.trans hf₁
  have hzf₁ : B v₂ f₁ = 0 := by rw [h22, h11, hc]; ring
  have hze₁ : B v₂ e₁ = 0 := by rw [h21, h12, hf₁, hc']; ring
  by_cases h₃ : B v f ∣ B v₂ e
  swap
  · obtain ⟨v₃, hv₃, -, h31, -, hf₃⟩ := (T.rev hB).exists_reach_add hB v₂ 1
    obtain ⟨v₄, hv₄, hor⟩ := stepA T v₃ (hv₂'.trans hv₃)
      (by rw [hf₃, hze₁, hzf]; ring) (by rw [h31, hzf₁]; simpa using h₃)
    exact ⟨v₄, hv₄, hor⟩
  -- the rest of `L`
  obtain ⟨-, w, hw, hwev, hvw⟩ := move hv₂'
  let x := w - B w f • e - B w e • f - B w f₁ • e₁ - B w e₁ • f₁
  have hxL : x ∈ L := L.sub_mem (L.sub_mem (L.sub_mem (L.sub_mem hw (L.smul_mem _ T.mem.1))
    (L.smul_mem _ T.mem.2)) (L.smul_mem _ T.mem₁.1)) (L.smul_mem _ T.mem₁.2)
  have hx : B x e = 0 ∧ B x f = 0 ∧ B x e₁ = 0 ∧ B x f₁ = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [x, hB.eq f e, hB.eq e₁ e, hB.eq f₁ e, hB.eq e₁ f, hB.eq f₁ f, hB.eq f₁ e₁, T.pair.left,
      T.pair.right, T.pair.pairing, T.pair₁.left, T.pair₁.right, T.pair₁.pairing, T.ee₁, T.ef₁,
      T.fe₁, T.ff₁]
  obtain ⟨k, hk⟩ := hwev
  have hxx : B x x = 2 * (k - B w f * B w e - B w f₁ * B w e₁) := by
    have : B x x = B x w := by
      conv_lhs => arg 2; simp only [x]
      simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    rw [this]
    simp [x, hB.eq e w, hB.eq f w, hB.eq e₁ w, hB.eq f₁ w, hk]
    ring
  have hvx : B v₂ x = d - B w f * B v₂ e - B w e * B v f := by
    simp [x, hzf, hzf₁, hze₁, hvw]
  have hnd : ¬ B v f ∣ B v₂ x := fun h => by
    rw [hvx, dvd_sub_left (dvd_mul_left _ _), dvd_sub_left (dvd_mul_of_dvd_right h₃ _)] at h
    have := Int.natAbs_dvd_natAbs.2 h
    simp only [Int.natAbs_natCast, hn] at this
    have := Nat.le_of_dvd hd this
    omega
  obtain ⟨v₃, hv₃, hf₃, h31⟩ := T.exists_reach_sub hB hxL hx.2.2.1 hxx hze₁
  obtain ⟨v₄, hv₄, hor⟩ := stepA T v₃ (hv₂'.trans hv₃) (hf₃.trans hzf)
    (by rw [h31, hzf₁, zero_sub, dvd_neg]; exact hnd)
  exact ⟨v₄, hv₄, hor⟩

/-- An entry `± d` gives the value `d` to the entry beside it. -/
private theorem TwoPlanes.exists_reach_unit (T : TwoPlanes B G L e f e₁ f₁) (hB : B.IsSymm)
    {d : ℕ} (hv : (d : ℤ) ∣ B v f₁) (ha : (B v f).natAbs = d) :
    ∃ v', Reach B G L v v' ∧ B v' f₁ = d := by
  obtain ⟨c, hc⟩ := hv
  rcases Int.natAbs_eq (B v f) with h | h <;> rw [ha] at h
  · obtain ⟨v', hv', -, h₁, -, -⟩ := T.exists_reach_add hB v (1 - c)
    exact ⟨v', hv', by rw [h₁, h, hc]; ring⟩
  · obtain ⟨v', hv', -, h₁, -, -⟩ := T.exists_reach_add hB v (c - 1)
    exact ⟨v', hv', by rw [h₁, h, hc]; ring⟩

/-- **The pairing with `f` becomes the divisor.**  If `d` divides the pairings of `v` with the
even vectors of `L` and is one of them, `v` is carried to a vector pairing to `d` with `f`. -/
theorem TwoPlanes.exists_reach_eq (T : TwoPlanes B G L e f e₁ f₁) (hB : B.IsSymm)
    (hG : G ≤ isometries B) {d : ℕ} (hd : 0 < d)
    (hdiv : ∀ x ∈ L, Even (B x x) → (d : ℤ) ∣ B v x)
    (hwit : ∃ w ∈ L, Even (B w w) ∧ B v w = d) : ∃ v', Reach B G L v v' ∧ B v' f = d := by
  have move : ∀ {v'}, Reach B G L v v' → ∀ x ∈ L, Even (B x x) → (d : ℤ) ∣ B v' x := by
    rintro v' ⟨g, hg, hgL, rfl⟩ x hx hev
    have hgi := hG hg
    have h := hdiv (g.symm x) (hgL.inv.apply_mem hx) (by rwa [← hgi, g.apply_symm_apply])
    rwa [← hgi, g.apply_symm_apply] at h
  have iso : ∀ {z}, B z z = 0 → z ∈ L → ∀ {v'}, Reach B G L v v' → (d : ℤ) ∣ B v' z :=
    fun h hz v' hv' => move hv' _ hz (by simp [h])
  suffices ∃ v', Reach B G L v v' ∧ ((B v' f).natAbs = d ∨ (B v' e).natAbs = d ∨
      (B v' f₁).natAbs = d ∨ (B v' e₁).natAbs = d) by
    obtain ⟨v', hv', hor⟩ := this
    -- an entry beside the first
    obtain ⟨v₂, hv₂, h₂⟩ : ∃ v₂, Reach B G L v v₂ ∧ (B v₂ f₁).natAbs = d := by
      rcases hor with h | h | h | h
      · obtain ⟨v₂, hv₂, h₂⟩ := T.exists_reach_unit hB (iso T.pair₁.right T.mem₁.2 hv') h
        exact ⟨v₂, hv'.trans hv₂, by rw [h₂]; rfl⟩
      · obtain ⟨v₂, hv₂, h₂⟩ := (T.rev hB).exists_reach_unit hB
          (iso T.pair₁.right T.mem₁.2 hv') h
        exact ⟨v₂, hv'.trans hv₂, by rw [h₂]; rfl⟩
      · exact ⟨v', hv', h⟩
      · obtain ⟨v₂, hv₂, h₂⟩ := ((T.rev₁ hB).flip hB).exists_reach_unit hB
          (iso T.pair.right T.mem.2 hv') h
        obtain ⟨v₃, hv₃, h₃⟩ := T.exists_reach_unit hB
          (iso T.pair₁.right T.mem₁.2 (hv'.trans hv₂)) (by rw [h₂]; rfl)
        exact ⟨v₃, (hv'.trans hv₂).trans hv₃, by rw [h₃]; rfl⟩
    obtain ⟨v₃, hv₃, h₃⟩ := (T.flip hB).exists_reach_unit hB
      (iso T.pair.right T.mem.2 hv₂) h₂
    exact ⟨v₃, hv₂.trans hv₃, h₃⟩
  -- some entry may be used
  by_cases hf : B v f = 0
  swap
  · exact exists_reach_natAbs hB hG hd _ T v hdiv hwit rfl (by simpa using hf)
  by_cases he : B v e = 0
  swap
  · obtain ⟨v', hv', hor⟩ :=
      exists_reach_natAbs hB hG hd _ (T.rev hB) v hdiv hwit rfl (by simpa using he)
    exact ⟨v', hv', by tauto⟩
  by_cases hf₁ : B v f₁ = 0
  swap
  · obtain ⟨v', hv', hor⟩ :=
      exists_reach_natAbs hB hG hd _ (T.flip hB) v hdiv hwit rfl (by simpa using hf₁)
    exact ⟨v', hv', by tauto⟩
  by_cases he₁ : B v e₁ = 0
  swap
  · obtain ⟨v', hv', hor⟩ :=
      exists_reach_natAbs hB hG hd _ ((T.rev₁ hB).flip hB) v hdiv hwit rfl (by simpa using he₁)
    exact ⟨v', hv', by tauto⟩
  obtain ⟨w, hw, ⟨k, hk⟩, hvw⟩ := hwit
  let x := w - B w f₁ • e₁ - B w e₁ • f₁
  obtain ⟨v', hv', -, h₁⟩ := T.exists_reach_sub hB (x := x) (v := v)
    (L.sub_mem (L.sub_mem hw (L.smul_mem _ T.mem₁.1)) (L.smul_mem _ T.mem₁.2))
    (by simp [x, T.pair₁.left, hB.eq f₁ e₁, T.pair₁.pairing])
    (k := k - B w f₁ * B w e₁)
    (by
      simp [x, T.pair₁.left, T.pair₁.right, T.pair₁.pairing, hB.eq f₁ e₁, hB.eq e₁ w, hB.eq f₁ w,
        hk]
      ring) he₁
  exact ⟨v', hv', Or.inr (Or.inr (Or.inl (by rw [h₁]; simp [x, hf₁, he₁, hvw])))⟩

/-- **The normal form.**  A vector pairing to one with an even vector of `L` is carried to
`e + b f + l`, for any `l` of `L` orthogonal to the first pair and of the same parity. -/
theorem TwoPlanes.exists_reach_normal (T : TwoPlanes B G L e f e₁ f₁) (hB : B.IsSymm)
    (hG : G ≤ isometries B) (hv : v ∈ L) (hwit : ∃ w ∈ L, Even (B w w) ∧ B v w = 1)
    {l : V} (hl : l ∈ L) (hle : B l e = 0) (hlf : B l f = 0) (hpar : Even (B v v - B l l)) :
    ∃ b : ℤ, 2 * b = B v v - B l l ∧ Reach B G L v (e + b • f + l) := by
  obtain ⟨v', hr, hvf⟩ := T.exists_reach_eq hB hG one_pos (fun x _ _ => by simp) hwit
  have hsq := hr.sq_eq hG
  have hmem : v' ∈ L := by
    obtain ⟨g, -, hgL, rfl⟩ := hr
    exact hgL.apply_mem hv
  simp only [Nat.cast_one] at hvf
  set r := v' - e - B v' e • f with hrdef
  have hr' : B r e = 0 ∧ B r f = 0 ∧ B r r = B v v - 2 * B v' e := by
    refine ⟨?_, ?_, ?_⟩ <;>
    simp [hrdef, T.pair.left, T.pair.right, T.pair.pairing, hB.eq f e, hB.eq e v', hB.eq f v',
      hvf, hsq]
    ring
  obtain ⟨m, hm⟩ := hpar
  obtain ⟨k, hk⟩ : ∃ k, B (l - r) (l - r) = 2 * k :=
    ⟨B l l + m - B v' e - B l r, by simp [hr'.2.2, hB.eq r l]; linarith⟩
  have hxf : B (l - r) f = 0 := by simp [hlf, hr'.2.1]
  have hstep := reach_eichler hB T.trans.2 T.mem.2 T.pair.right
    (L.sub_mem hl (L.sub_mem (L.sub_mem hmem T.mem.1) (L.smul_mem _ T.mem.2))) hxf hk v'
  set b := B v' e - B v' (l - r) - k with hbdef
  have heq : v' + B v' f • (l - r) - B v' (l - r) • f - (k * B v' f) • f = e + b • f + l := by
    rw [hvf, hbdef, hrdef]
    module
  rw [heq] at hstep
  refine ⟨b, ?_, hr.trans hstep⟩
  have h := (hr.trans hstep).sq_eq hG
  rw [← h]
  simp [T.pair.left, T.pair.right, T.pair.pairing, hB.eq f e, hB.eq e l, hB.eq f l, hle, hlf]
  ring

/-- **All hyperbolic pairs in `L` form one orbit.** -/
theorem TwoPlanes.exists_map_pair (T : TwoPlanes B G L e f e₁ f₁) (hB : B.IsSymm)
    (hG : G ≤ isometries B) {u w : V} (hu : u ∈ L) (hw : w ∈ L) (h : IsPair B u w) :
    ∃ g ∈ G, Fixes B L g ∧ g u = e ∧ g w = f := by
  obtain ⟨b, hb, g, hg, hgL, hgu⟩ := T.exists_reach_normal hB hG hu
    ⟨w, hw, by simp [h.right], h.pairing⟩ L.zero_mem (by simp) (by simp) (by simp [h.left])
  obtain rfl : b = 0 := by simpa [h.left] using hb
  simp only [zero_smul, add_zero] at hgu
  have hp := h.map (hG hg)
  rw [hgu] at hp
  set w' := g w
  set z := w' - f - B w' f • e with hz
  have hze : B z e = 0 := by
    simp [hz, hB.eq w' e, hp.pairing, hB.eq f e, T.pair.pairing, T.pair.left]
  have hzL : z ∈ L :=
    L.sub_mem (L.sub_mem (hgL.apply_mem hw) T.mem.2) (L.smul_mem _ T.mem.1)
  have hk : B (-z) (-z) = 2 * (-B w' f) := by
    simp [hz, hp.right, hB.eq w' e, hp.pairing, hB.eq f w', hB.eq f e, T.pair.pairing,
      T.pair.left, T.pair.right]
    ring
  obtain ⟨g', hg', hgL', hgv⟩ := exists_eichler_mem hB T.trans.1 T.mem.1 T.pair.left
    (L.neg_mem hzL) (by simp [hze]) hk
  refine ⟨g' * g, G.mul_mem hg' hg, hgL'.mul hgL, ?_, ?_⟩
  · show g' (g u) = e
    rw [hgu, hgv]
    simp [T.pair.left, hB.eq e z, hze]
  · show g' w' = f
    rw [hgv, hB.eq w' e, hp.pairing]
    have hzz : B w' (-z) = 2 * B w' f := by
      simp [hz, hp.right, hB.eq w' e, hp.pairing]
      ring
    rw [hzz, hz]
    module

/-- **One orbit of odd vectors of divisor one and given square.** -/
theorem TwoPlanes.reach_of_odd (T : TwoPlanes B G L e f e₁ f₁) (hB : B.IsSymm)
    (hG : G ≤ isometries B) {v v' l : V} (hv : v ∈ L) (hv' : v' ∈ L) (hsq : B v v = B v' v')
    (hwit : ∃ w ∈ L, Even (B w w) ∧ B v w = 1) (hwit' : ∃ w ∈ L, Even (B w w) ∧ B v' w = 1)
    (hl : l ∈ L) (hle : B l e = 0) (hlf : B l f = 0) (hlo : Odd (B l l)) (hvo : Odd (B v v)) :
    Reach B G L v v' := by
  obtain ⟨b, hb, h⟩ := T.exists_reach_normal hB hG hv hwit hl hle hlf (hvo.sub_odd hlo)
  obtain ⟨b', hb', h'⟩ :=
    T.exists_reach_normal hB hG hv' hwit' hl hle hlf ((hsq ▸ hvo).sub_odd hlo)
  obtain rfl : b = b' := by linarith
  exact h.trans h'.symm

/-- **A vector of divisor two with odd square.**  If `c` has square `ε = ±1` and `L` splits off
the even orthogonal of `c`, a vector of square `ε` pairing evenly with all even vectors of `L`,
and to two with one, is carried to `c` or to `-c`. -/
theorem TwoPlanes.reach_characteristic (T : TwoPlanes B G L e f e₁ f₁) (hB : B.IsSymm)
    (hG : G ≤ isometries B) {c : V} (hc : c ∈ L) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hcc : B c c = ε) (hce : B c e = 0) (hcf : B c f = 0)
    (hsplit : ∀ r ∈ L, B r e = 0 → B r f = 0 →
      (∀ x ∈ L, B x e = 0 → B x f = 0 → Even (B x x) → (2 : ℤ) ∣ B r x) →
      ∃ (y : V) (t : ℤ), y ∈ L ∧ B y e = 0 ∧ B y f = 0 ∧ Even (B y y) ∧
        r = t • c + (2 : ℤ) • y)
    (hv : v ∈ L) (hvv : B v v = ε) (hdiv : ∀ x ∈ L, Even (B x x) → (2 : ℤ) ∣ B v x)
    (hwit : ∃ w ∈ L, Even (B w w) ∧ B v w = 2) : Reach B G L v c ∨ Reach B G L v (-c) := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  obtain ⟨v', hr, hvf⟩ := T.exists_reach_eq hB hG (d := 2) two_pos hdiv hwit
  have hsq := hr.sq_eq hG
  obtain ⟨g, hg, hgL, rfl⟩ := id hr
  set v' := g v
  have hgi := hG hg
  have hmem : v' ∈ L := hgL.apply_mem hv
  simp only [Nat.cast_ofNat] at hvf
  have hdiv' : ∀ x ∈ L, Even (B x x) → (2 : ℤ) ∣ B v' x := fun x hx hev => by
    have h := hdiv (g.symm x) (hgL.inv.apply_mem hx) (by rwa [← hgi, g.apply_symm_apply])
    rwa [← hgi, g.apply_symm_apply] at h
  obtain ⟨q, hq⟩ := hdiv' e T.mem.1 (by simp [T.pair.left])
  set r := v' - (2 : ℤ) • e - B v' e • f with hrdef
  have hrL : r ∈ L :=
    L.sub_mem (L.sub_mem hmem (L.smul_mem _ T.mem.1)) (L.smul_mem _ T.mem.2)
  have hre : B r e = 0 := by simp [hrdef, T.pair.left, hB.eq f e, T.pair.pairing]
  have hrf : B r f = 0 := by simp [hrdef, T.pair.pairing, T.pair.right, hvf]
  have hrr : B r r = ε - 8 * q := by
    simp [hrdef, T.pair.left, T.pair.right, T.pair.pairing, hB.eq f e, hB.eq e v', hB.eq f v',
      hvf, hsq, hvv, hq]
    ring
  obtain ⟨y, t, hy, hye, hyf, ⟨k, hyy⟩, hrty⟩ := hsplit r hrL hre hrf fun x hx hxe hxf hev => by
    simpa [hrdef, hB.eq e x, hB.eq f x, hxe, hxf] using hdiv' x hx hev
  have ht : Odd t := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨s, rfl⟩
    rw [hrty] at hrr
    simp [hcc, hyy, hB.eq y c] at hrr
    have hev : Even ε := ⟨2 * s * s * ε + 4 * q + 4 * k + 4 * s * B c y, by linarith⟩
    rcases hε with rfl | rfl <;> simp at hev
  -- the coefficient modulo four
  obtain ⟨m, τ, hτ, htm⟩ : ∃ m τ : ℤ, (τ = 1 ∨ τ = -1) ∧ t + 4 * m = τ := by
    obtain ⟨s, rfl⟩ := ht
    rcases Int.even_or_odd s with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨-j, 1, Or.inl rfl, by ring⟩
    · exact ⟨-(j + 1), -1, Or.inr rfl, by ring⟩
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> rfl
  have hk : B (-y + (2 * m) • c) (-y + (2 * m) • c) =
      2 * (k - 2 * m * B y c + 2 * m * m * ε) := by
    simp [hcc, hyy, hB.eq c y]
    ring
  have hstep := reach_eichler hB T.trans.2 T.mem.2 T.pair.right
    (L.add_mem (L.neg_mem hy) (L.smul_mem (2 * m) hc)) (by simp [hyf, hcf]) hk v'
  set b := B v' e - B v' (-y + (2 * m) • c) - 2 * (k - 2 * m * B y c + 2 * m * m * ε) with hbdef
  have heq : v' + B v' f • (-y + (2 * m) • c) - B v' (-y + (2 * m) • c) • f -
      ((k - 2 * m * B y c + 2 * m * m * ε) * B v' f) • f = (2 : ℤ) • e + b • f + τ • c := by
    have : v' = (2 : ℤ) • e + B v' e • f + (t • c + (2 : ℤ) • y) := by
      rw [← hrty, hrdef]
      abel
    rw [hvf, hbdef, ← htm]
    nth_rewrite 1 [this]
    module
  rw [heq] at hstep
  have hb : b = 0 := by
    have h := (hr.trans hstep).sq_eq hG
    simp [T.pair.left, T.pair.right, T.pair.pairing, hB.eq f e, hB.eq e c, hB.eq f c, hce, hcf,
      hcc, hvv] at h
    rcases hτ with rfl | rfl <;> linarith
  simp only [hb, zero_smul, add_zero] at hstep
  have hlast := reach_eichler hB T.trans.1 T.mem.1 T.pair.left (L.smul_mem (2 * τ * ε) hc)
    (by simp [hce]) (k := 2 * ε) (by simp [hcc]; linear_combination (4 * ε * (ε * ε)) * hττ +
      (4 * ε) * hεε) ((2 : ℤ) • e + τ • c)
  have heq' : (2 : ℤ) • e + τ • c + B ((2 : ℤ) • e + τ • c) e • ((2 * τ * ε) • c) -
      B ((2 : ℤ) • e + τ • c) ((2 * τ * ε) • c) • e -
      ((2 * ε) * B ((2 : ℤ) • e + τ • c) e) • e = τ • c := by
    have h2 : 2 * τ * ε * (τ * ε) = 2 := by
      linear_combination (2 * (ε * ε)) * hττ + 2 * hεε
    simp [T.pair.left, hce, hB.eq e c, hcc, h2]
  rw [heq'] at hlast
  rcases hτ with rfl | rfl
  · exact Or.inl (by simpa using hr.trans (hstep.trans hlast))
  · exact Or.inr (by simpa using hr.trans (hstep.trans hlast))

end IntegralForm
