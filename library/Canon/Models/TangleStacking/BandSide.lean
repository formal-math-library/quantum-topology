import Canon.Models.TangleStacking.SquareBoundary
import Canon.Topology.Knot.RibbonTangle.Core

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

/-- A homeomorphism of the square that fixes the two end edges `t = 0, 1` pointwise maps the side
`s = s₀` (`s₀ = 0` or `1`) into itself. -/
theorem side_of_ends (ρ : I × I ≃ₜ I × I) (h0 : ∀ s, ρ (0, s) = (0, s))
    (h1 : ∀ s, ρ (1, s) = (1, s)) {s₀ : I} (hs₀ : s₀ = 0 ∨ s₀ = 1) (t : I) :
    (ρ (t, s₀)).2 = s₀ := by
  have hb : ∀ t : I, t ≠ 0 → t ≠ 1 → (ρ (t, s₀)).2 = 0 ∨ (ρ (t, s₀)).2 = 1 := by
    intro t ht0 ht1
    have hon : OnSquareBoundary (ρ (t, s₀)) := (onSquareBoundary_apply_iff ρ _).2 (by
      rcases hs₀ with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
    rcases hon with h | h | h | h
    · exfalso
      have e : ρ (t, s₀) = ρ (0, (ρ (t, s₀)).2) := by rw [h0]; exact Prod.ext h rfl
      exact ht0 (congrArg Prod.fst (ρ.injective e))
    · exfalso
      have e : ρ (t, s₀) = ρ (1, (ρ (t, s₀)).2) := by rw [h1]; exact Prod.ext h rfl
      exact ht1 (congrArg Prod.fst (ρ.injective e))
    · exact Or.inl h
    · exact Or.inr h
  by_contra hne
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hne (by rw [h0])
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact hne (by rw [h1])
  set G : ℝ → ℝ := fun x => ((ρ (projIcc 0 1 zero_le_one x, s₀)).2 : ℝ) with hGdef
  have hG : Continuous G := continuous_subtype_val.comp (continuous_snd.comp
    (ρ.continuous.comp (continuous_projIcc.prodMk continuous_const)))
  have e0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
  have hG0 : G 0 = s₀ := by simp only [hGdef, e0, h0]
  have hGt : G t = (ρ (t, s₀)).2 := by simp only [hGdef, projIcc_val]
  have hs₀' : (s₀ : ℝ) = 0 ∨ (s₀ : ℝ) = 1 := by
    rcases hs₀ with h | h <;> rw [h] <;> simp
  have hρt : ((ρ (t, s₀)).2 : ℝ) = 0 ∨ ((ρ (t, s₀)).2 : ℝ) = 1 := by
    rcases hb t ht0 ht1 with h | h <;> rw [h] <;> simp
  have hne' : ((ρ (t, s₀)).2 : ℝ) ≠ s₀ := fun h => hne (Subtype.ext h)
  have hhalf : (1 / 2 : ℝ) ∈ uIcc (G 0) (G t) := by
    rw [hG0, hGt, mem_uIcc]
    rcases hs₀' with h | h <;> rcases hρt with h' | h'
    · exact absurd (h'.trans h.symm) hne'
    · rw [h, h']
      norm_num
    · rw [h, h']
      norm_num
    · exact absurd (h'.trans h.symm) hne'
  obtain ⟨x, hx, hGx⟩ := intermediate_value_uIcc hG.continuousOn hhalf
  have ht0' : (0 : ℝ) ≤ t := t.2.1
  rw [uIcc_of_le ht0'] at hx
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans t.2.2⟩
  set x' : I := projIcc 0 1 zero_le_one x
  have hx'v : (x' : ℝ) = x := by simp only [x', projIcc_of_mem _ hxI]
  have hx'0 : x' ≠ 0 := by
    intro h
    have : G x = s₀ := by simp only [hGdef, show projIcc (0 : ℝ) 1 zero_le_one x = 0 from h, h0]
    rw [hGx] at this
    rcases hs₀' with h' | h' <;> rw [h'] at this <;> norm_num at this
  have hx'1 : x' ≠ 1 := by
    intro h
    have hv : (x' : ℝ) = 1 := by rw [h]; simp
    have htv : (t : ℝ) ≠ 1 := fun h' => ht1 (Subtype.ext h')
    have : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 htv
    linarith [hx.2]
  have hGx' : G x = (ρ (x', s₀)).2 := rfl
  rcases hb x' hx'0 hx'1 with h | h <;> rw [hGx', h] at hGx <;> norm_num at hGx

/-- **The band-side lemma.** A homeomorphism of the square that fixes the two end edges `t = 0`
and `t = 1` pointwise keeps the two sides: `ρ (t, 0)` lies on `s = 0` and `ρ (t, 1)` on
`s = 1`. -/
theorem band_side_of_ends (ρ : I × I ≃ₜ I × I) (h0 : ∀ s, ρ (0, s) = (0, s))
    (h1 : ∀ s, ρ (1, s) = (1, s)) (t : I) : (ρ (t, 0)).2 = 0 ∧ (ρ (t, 1)).2 = 1 :=
  ⟨side_of_ends ρ h0 h1 (Or.inl rfl) t, side_of_ends ρ h0 h1 (Or.inr rfl) t⟩

/-- Two standard ends that are the same point lie at the same slot. -/
theorem slot_eq_of_ribbonEnd_eq {k k' : ℕ} {up up' : Bool} {a a' : ℝ} {s s' : I}
    (h : ribbonEnd k up a s = ribbonEnd k' up' a' s') : k = k' := by
  have h1 := congrArg Prod.fst h
  have hs := s.2
  have hs' := s'.2
  have hb : (k : ℝ) < k' + 1 ∧ (k' : ℝ) < k + 1 := by
    cases up <;> cases up' <;> simp [ribbonEnd] at h1 <;> constructor <;> linarith [hs.1, hs.2,
      hs'.1, hs'.2]
  have hb1 : k < k' + 1 := by exact_mod_cast hb.1
  have hb2 : k' < k + 1 := by exact_mod_cast hb.2
  omega

/-- Two standard ends at the same slot, in the same direction, that are the same point have the
same parameter. -/
theorem param_eq_of_ribbonEnd_eq {k : ℕ} {up : Bool} {a a' : ℝ} {s s' : I}
    (h : ribbonEnd k up a s = ribbonEnd k up a' s') : s = s' := by
  have h1 := congrArg Prod.fst h
  apply Subtype.ext
  cases up <;> simp [ribbonEnd] at h1 <;> linarith

variable {Lab : Type w}

/-- The two entries at one slot of two equal lists are equal. -/
theorem getElem_eq_of_eq {l l' : List (Lab × Bool)} (hl : l = l') (k : Fin l.length)
    (k' : Fin l'.length) (hk : (k : ℕ) = k') : l[k] = l'[k'] := by
  subst hl
  have : k = k' := Fin.ext hk
  subst this
  rfl

/-- The end `e` of a band at a slot of the source: its point and the slot's entry. -/
theorem end_source {T : RibbonTangle Lab} {b : Fin T.bands} {e : Bool} {k : Fin T.source.length}
    (hk : T.slot (b, e) = .inl k) :
    T.source[k] = (T.label (.inl b), !e) ∧
      ∀ s, T.toFun (.inl (b, if e then 1 else 0, s)) = ribbonEnd k (!e) 0 s := by
  have hsp := T.slot_spec b e
  rw [hk] at hsp
  exact hsp

/-- The end `e` of a band at a slot of the target: its point and the slot's entry. -/
theorem end_target {T : RibbonTangle Lab} {b : Fin T.bands} {e : Bool} {k : Fin T.target.length}
    (hk : T.slot (b, e) = .inr k) :
    T.target[k] = (T.label (.inl b), e) ∧
      ∀ s, T.toFun (.inl (b, if e then 1 else 0, s)) = ribbonEnd k e 1 s := by
  have hsp := T.slot_spec b e
  rw [hk] at hsp
  exact hsp

/-- A point of a tangle on one of the two planes is a point of an end edge of a band. -/
theorem exists_end_of_height {T : RibbonTangle Lab} {x} (hx : (T.toFun x).2.2 = 0 ∨
    (T.toFun x).2.2 = 1) : ∃ (b : Fin T.bands) (e : Bool) (s : I),
      x = .inl (b, if e then 1 else 0, s) := by
  rcases T.mem_Ioo x with h | h
  · exfalso
    rcases hx with hx | hx <;> rw [hx] at h <;> simp at h
  · exact h

/-- **The end edges are fixed.** If a map `F` that is the identity near the two planes carries
each band `b` of `T` onto the band `eb b` of `T'` (same ends, same labels) through `ρ b`, then
`ρ b` fixes every point of the two end edges `t = 0, 1`. -/
theorem reparam_end_fixed {T T' : RibbonTangle Lab} (hs : T.source = T'.source)
    (ht : T.target = T'.target) {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p)
    (eb : Fin T.bands → Fin T'.bands) (hl : ∀ b, T'.label (.inl (eb b)) = T.label (.inl b))
    (ρ : Fin T.bands → I × I → I × I)
    (hb : ∀ b p, F (T.toFun (.inl (b, p))) = T'.toFun (.inl (eb b, ρ b p)))
    (b : Fin T.bands) (e : Bool) (s : I) :
    ρ b ((if e then 1 else 0), s) = ((if e then 1 else 0), s) := by
  rcases hslot : T.slot (b, e) with k | k
  · obtain ⟨hk, hpt⟩ := end_source hslot
    have hF : T'.toFun (.inl (eb b, ρ b ((if e then 1 else 0), s))) = ribbonEnd k (!e) 0 s := by
      rw [← hb, hpt s]
      exact hfix _ (Or.inl (by simp only [ribbonEnd]; exact hε))
    obtain ⟨b', e', s', hx⟩ := exists_end_of_height (T := T')
      (x := .inl (eb b, ρ b ((if e then 1 else 0), s))) (Or.inl (by rw [hF]; rfl))
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, hρ⟩ := hx
    rw [hρ] at hF ⊢
    rcases hslot' : T'.slot (eb b, e') with k' | k'
    · obtain ⟨hk', hpt'⟩ := end_source hslot'
      rw [hpt' s'] at hF
      have hkk : (k : ℕ) = k' := (slot_eq_of_ribbonEnd_eq hF).symm
      have hget := getElem_eq_of_eq hs k k' hkk
      rw [hk, hk', hl] at hget
      have hee : e = e' := by
        have := congrArg Prod.snd hget
        simp only [Bool.not_inj_iff] at this
        exact this
      subst hee
      rw [show (k' : ℕ) = k from hkk.symm] at hF
      rw [param_eq_of_ribbonEnd_eq hF]
    · obtain ⟨-, hpt'⟩ := end_target hslot'
      rw [hpt' s'] at hF
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hF
      simp [ribbonEnd] at this
  · obtain ⟨hk, hpt⟩ := end_target hslot
    have hF : T'.toFun (.inl (eb b, ρ b ((if e then 1 else 0), s))) = ribbonEnd k e 1 s := by
      rw [← hb, hpt s]
      exact hfix _ (Or.inr (by simp only [ribbonEnd]; linarith))
    obtain ⟨b', e', s', hx⟩ := exists_end_of_height (T := T')
      (x := .inl (eb b, ρ b ((if e then 1 else 0), s))) (Or.inr (by rw [hF]; rfl))
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, hρ⟩ := hx
    rw [hρ] at hF ⊢
    rcases hslot' : T'.slot (eb b, e') with k' | k'
    · obtain ⟨-, hpt'⟩ := end_source hslot'
      rw [hpt' s'] at hF
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hF
      simp [ribbonEnd] at this
    · obtain ⟨hk', hpt'⟩ := end_target hslot'
      rw [hpt' s'] at hF
      have hkk : (k : ℕ) = k' := (slot_eq_of_ribbonEnd_eq hF).symm
      have hget := getElem_eq_of_eq ht k k' hkk
      rw [hk, hk', hl] at hget
      have hee : e = e' := by
        have := congrArg Prod.snd hget
        exact this
      subst hee
      rw [show (k' : ℕ) = k from hkk.symm] at hF
      rw [param_eq_of_ribbonEnd_eq hF]

/-- **The band-side lemma, in the form of an isotopy.** If a map `F` that is the identity near
the two planes carries each band `b` of `T` onto the band `eb b` of `T'` (same ends, same labels)
through a homeomorphism `ρ b` of the square, then `ρ b` fixes the two end edges and keeps the two
sides `s = 0` and `s = 1`. This applies to the time-one map and the band reparametrisations of
every isotopy `T.Isotopic T'`. -/
theorem reparam_band_sides {T T' : RibbonTangle Lab} (hs : T.source = T'.source)
    (ht : T.target = T'.target) {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p)
    (eb : Fin T.bands → Fin T'.bands) (hl : ∀ b, T'.label (.inl (eb b)) = T.label (.inl b))
    (ρ : Fin T.bands → (I × I ≃ₜ I × I))
    (hb : ∀ b p, F (T.toFun (.inl (b, p))) = T'.toFun (.inl (eb b, ρ b p)))
    (b : Fin T.bands) :
    (∀ s, ρ b (0, s) = (0, s)) ∧ (∀ s, ρ b (1, s) = (1, s)) ∧
      ∀ t, (ρ b (t, 0)).2 = 0 ∧ (ρ b (t, 1)).2 = 1 := by
  have hend := reparam_end_fixed hs ht hε hfix eb hl (fun b => ρ b) hb b
  have h0 : ∀ s, ρ b (0, s) = (0, s) := fun s => hend false s
  have h1 : ∀ s, ρ b (1, s) = (1, s) := fun s => hend true s
  exact ⟨h0, h1, band_side_of_ends (ρ b) h0 h1⟩

/-- Every isotopy of ribbon tangles can be given with band reparametrisations that fix the two
end edges and keep the two sides; indeed every one of its band reparametrisations does. -/
theorem Isotopic.band_sides {T T' : RibbonTangle Lab} (h : T.Isotopic T') :
    ∃ (φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) (eb : Fin T.bands ≃ Fin T'.bands)
      (ρb : Fin T.bands → (I × I ≃ₜ I × I)),
      (∃ ε : ℝ, 0 < ε ∧ ∀ (t : ℝ) (p : ℝ × ℝ × ℝ), p.2.2 < ε ∨ 1 - ε < p.2.2 → φ (t, p) = p) ∧
      (∀ b p, φ (1, T.toFun (.inl (b, p))) = T'.toFun (.inl (eb b, ρb b p))) ∧
      ∀ b, (∀ s, ρb b (0, s) = (0, s)) ∧ (∀ s, ρb b (1, s) = (1, s)) ∧
        ∀ t, (ρb b (t, 0)).2 = 0 ∧ (ρb b (t, 1)).2 = 1 := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, -, -, -, ⟨ε, hε, hfix⟩, hl, hb, -, -⟩ := h
  refine ⟨φ, eb, ρb, ⟨ε, hε, hfix⟩, hb, fun b => ?_⟩
  exact reparam_band_sides hs ht hε (fun p hp => hfix 1 p hp) eb (fun b => hl (.inl b)) ρb hb b

end TangleStacking
