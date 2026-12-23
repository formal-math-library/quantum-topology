import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Highest

/-!
# The component of the highest element in a tensor product of crystals

Let `B(λ)` be quotients of a crystal `B(∞)` that has a strict map to `B(λ) ⊗ B(∞)`, its generator
going to the pair of the generators, for each `λ`. Then the component of the pair of generators in
`B(λ) ⊗ B(μ)` is isomorphic to the quotient `B(λ + μ)`.

## Main results

* `Canon.Crystal.nonempty_iso_tensor_component`
-/

noncomputable section

namespace Canon.Crystal

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {B B₀ B₁ B₂ B₃ : Type*}

lemma e_of_fWord_cons (C : Crystal R B) {i : I} {l : List I} {b x : B}
    (h : C.fWord (i :: l) b = some x) : ∃ y, C.fWord l b = some y ∧ C.e i x = some y := by
  obtain ⟨y, hy, hyx⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨y, hy, (C.f_eq_some_iff i y x).1 hyx⟩

lemma ePow_succ_eq_none (C : Crystal R B) {i : I} {b : B} (h : C.e i b = none) (k : ℕ) :
    C.ePow i (k + 1) b = none := by
  induction k with
  | zero => simpa [ePow] using h
  | succ k ih =>
    change (C.ePow i (k + 1) b).bind _ = none
    rw [ih, Option.bind_none]

lemma fPow_succ_eq_none (C : Crystal R B) {i : I} {b : B} (h : C.f i b = none) (k : ℕ) :
    C.fPow i (k + 1) b = none := by
  rw [fPow_succ', h, Option.bind_none]

/-- `ẽ_i` vanishes exactly when no step can be taken. -/
lemma e_eq_none_iff (C : Crystal R B) {i : I} {b : B} {k : ℕ}
    (hk : IsGreatest {k | C.ePow i k b ≠ none} k) : C.e i b = none ↔ k = 0 := by
  refine ⟨fun h => ?_, fun h => by_contra fun hne => ?_⟩
  · cases k with
    | zero => rfl
    | succ k => exact absurd (C.ePow_succ_eq_none h k) hk.1
  · have := hk.2 (show 1 ∈ {k | C.ePow i k b ≠ none} by simpa [ePow] using hne)
    omega

lemma IsSeminormal.exists_eps {C : Crystal R B} (hC : C.IsSeminormal) (i : I) (b : B) :
    ∃ k : ℕ, C.eps i b = ((k : ℤ) : WithBot ℤ) ∧ (C.e i b = none ↔ k = 0) :=
  let ⟨k, hk, hmax⟩ := (hC i b).1
  ⟨k, hk, C.e_eq_none_iff hmax⟩

lemma IsSeminormal.exists_phi {C : Crystal R B} (hC : C.IsSeminormal) (i : I) (b : B) :
    ∃ k : ℕ, C.phi i b = ((k : ℤ) : WithBot ℤ) ∧ (C.f i b = none ↔ k = 0) := by
  obtain ⟨-, k, hk, hmem, hub⟩ := hC i b
  refine ⟨k, hk, fun h => ?_, fun h => by_contra fun hne => ?_⟩
  · cases k with
    | zero => rfl
    | succ k => exact absurd (C.fPow_succ_eq_none h k) hmem
  · have := hub (show 1 ∈ {k | C.fPow i k b ≠ none} by simpa [fPow] using hne)
    omega

/-- In a tensor product of seminormal crystals `f̃_i` vanishes where `φ_i` does. -/
lemma tensor_f_eq_none_iff {C₁ : Crystal R B₁} {C₂ : Crystal R B₂} (h₁ : C₁.IsSeminormal)
    (h₂ : C₂.IsSeminormal) (i : I) (x : B₁ × B₂) :
    (C₁.tensor C₂).f i x = none ↔ (C₁.tensor C₂).phi i x = ((0 : ℤ) : WithBot ℤ) := by
  obtain ⟨k, hk, hk0⟩ := h₁.exists_phi i x.1
  obtain ⟨a, ha, -⟩ := h₂.exists_eps i x.2
  obtain ⟨m, hm, hm0⟩ := h₂.exists_phi i x.2
  have hp := C₂.phi_eq i x.2
  rw [ha, hm, ← WithBot.coe_add, WithBot.coe_inj] at hp
  have hphi : (C₁.tensor C₂).phi i x = ((max (m : ℤ) (k + (m - a)) : ℤ) : WithBot ℤ) := by
    change max (C₂.phi i x.2) (C₁.phi i x.1 + _) = _
    rw [hk, hm, ← WithBot.coe_add, ← WithBot.coe_max,
      show R.coroot i (C₂.wt x.2) = (m : ℤ) - a by omega]
  rw [hphi, WithBot.coe_inj]
  change (if _ < _ then _ else _) = none ↔ _
  simp only [ha, hk, WithBot.coe_lt_coe]
  split_ifs with hc <;> rw [Option.map_eq_none_iff]
  · rw [hk0]; omega
  · rw [hm0]; omega

/-- `π` maps `C₀` onto `C`, zero adjoined, moving the weights by `a`. -/
structure IsProjection (C₀ : Crystal R B₀) (C : Crystal R B) (a : X) (b₀ : B₀) (u : B)
    (π : B₀ → Option B) : Prop where
  map_base : π b₀ = some u
  bind_f : ∀ i b, (π b).bind (C.f i) = (C₀.f i b).bind π
  wt_eq : ∀ ⦃b c⦄, π b = some c → C.wt c = a + C₀.wt b
  eps_eq : ∀ ⦃b c⦄, π b = some c → ∀ i, C.eps i c = C₀.eps i b
  inj : ∀ ⦃b b' c⦄, π b = some c → π b' = some c → b = b'

/-- `Ψ` is a strict map of `C₀` to `C ⊗ C₀` that moves the weights by `a` and sends `b₀` to
`u ⊗ b₀`. -/
structure IsTensorComparison (C₀ : Crystal R B₀) (C : Crystal R B) (a : X) (b₀ : B₀) (u : B)
    (Ψ : B₀ → B × B₀) : Prop where
  map_base : Ψ b₀ = (u, b₀)
  map_f : ∀ i b, (C.tensor C₀).f i (Ψ b) = (C₀.f i b).map Ψ
  map_e : ∀ i b, (C.tensor C₀).e i (Ψ b) = (C₀.e i b).map Ψ
  wt_eq : ∀ b, (C.tensor C₀).wt (Ψ b) = a + C₀.wt b

variable {C₀ : Crystal R B₀} {C : Crystal R B} {a : X} {b₀ : B₀} {u : B}

lemma IsProjection.bind_fWord {π : B₀ → Option B} (h : IsProjection C₀ C a b₀ u π) (l : List I) :
    (C₀.fWord l b₀).bind π = C.fWord l u := by
  induction l with
  | nil => exact h.map_base
  | cons i l ih =>
    rw [fWord_cons, fWord_cons, ← ih, Option.bind_assoc, Option.bind_assoc]
    exact congrArg _ (funext fun b => (h.bind_f i b).symm)

namespace IsTensorComparison

variable {Ψ : B₀ → B × B₀} (h : IsTensorComparison C₀ C a b₀ u Ψ)
include h

/-- The comparison preserves every `ε_i`. -/
lemma eps_eq (hC : C.IsSeminormal) (i : I)
    (h₀ : ∀ b, ∃ k : ℕ, C₀.eps i b = ((k : ℤ) : WithBot ℤ) ∧ (C₀.e i b = none ↔ k = 0))
    (b : B₀) : (C.tensor C₀).eps i (Ψ b) = C₀.eps i b := by
  obtain ⟨k, hk, -⟩ := h₀ b
  induction k generalizing b with
  | zero =>
    obtain ⟨k', hk', hk0⟩ := h₀ b
    obtain rfl : k' = 0 := by simpa [hk] using hk'.symm
    have he := h.map_e i b
    rw [hk0.2 rfl, Option.map_none] at he
    obtain ⟨m, hm, hm0⟩ := hC.exists_eps i (Ψ b).1
    obtain ⟨p, hp, -⟩ := hC.exists_phi i (Ψ b).1
    obtain ⟨n, hn, hn0⟩ := h₀ (Ψ b).2
    have hw := C.phi_eq i (Ψ b).1
    rw [hm, hp, ← WithBot.coe_add, WithBot.coe_inj] at hw
    have he' : (if C₀.eps i (Ψ b).2 ≤ C.phi i (Ψ b).1 then _ else _) = none := he
    simp only [hn, hp, WithBot.coe_le_coe] at he'
    rw [hk]
    change max (C.eps i (Ψ b).1) (C₀.eps i (Ψ b).2 + _) = _
    rw [hm, hn, ← WithBot.coe_add, ← WithBot.coe_max, WithBot.coe_inj]
    split_ifs at he' with hc <;> rw [Option.map_eq_none_iff] at he'
    · have := hm0.1 he'
      omega
    · have := hn0.1 he'
      omega
  | succ k ih =>
    obtain ⟨k', hk', hk0⟩ := h₀ b
    obtain rfl : k' = k + 1 := by
      rw [hk, WithBot.coe_inj] at hk'
      omega
    obtain ⟨b', hb'⟩ : ∃ b', C₀.e i b = some b' :=
      Option.ne_none_iff_exists'.1 fun e => by simpa using hk0.1 e
    have he := h.map_e i b
    rw [hb', Option.map_some] at he
    have h1 := (C.tensor C₀).eps_e he
    have h2 := C₀.eps_e hb'
    rw [hk, ← WithBot.coe_add, show ((k + 1 : ℕ) : ℤ) + -1 = k by omega] at h2
    rw [ih b' h2, h2] at h1
    obtain ⟨c, hc, -, -, -⟩ := (C.tensor C₀).exists_int_of_e_eq_some he
    rw [hc, ← WithBot.coe_add, WithBot.coe_inj] at h1
    rw [hc, hk, WithBot.coe_inj]
    omega

lemma injective (hgen : C₀.IsGeneratedBy b₀) (htop : ∀ i, C₀.e i b₀ = none) :
    Function.Injective Ψ := by
  intro b b' hb
  obtain ⟨l, hl⟩ := hgen b
  induction l generalizing b b' with
  | nil =>
    obtain rfl : b₀ = b := Option.some.inj hl
    obtain ⟨l', hl'⟩ := hgen b'
    cases l' with
    | nil => exact Option.some.inj hl'
    | cons j l' =>
      obtain ⟨y, -, hy⟩ := C₀.e_of_fWord_cons hl'
      have h1 := h.map_e j b'
      rw [← hb, h.map_e, htop, hy] at h1
      simp at h1
  | cons i l ih =>
    obtain ⟨y, hy, hye⟩ := C₀.e_of_fWord_cons hl
    have h1 := h.map_e i b'
    rw [← hb, h.map_e, hye, Option.map_some, eq_comm, Option.map_eq_some_iff] at h1
    obtain ⟨y', hy', hyy⟩ := h1
    obtain rfl := ih hyy.symm hy
    have e1 := (C₀.f_eq_some_iff i y b).2 hye
    rw [(C₀.f_eq_some_iff i y b').2 hy'] at e1
    exact (Option.some.inj e1).symm

end IsTensorComparison

/-- The component of the pair of generators in a tensor product of two quotients of `C₀` is
isomorphic to the quotient with the sum of the highest weights. -/
theorem nonempty_iso_tensor_component {C₁ : Crystal R B₁} {C₂ : Crystal R B₂}
    {C₃ : Crystal R B₃} {a₁ a₂ : X} {u₁ : B₁} {u₂ : B₂} {u₃ : B₃} {Ψ : B₀ → B₁ × B₀}
    {π₂ : B₀ → Option B₂} {π₃ : B₀ → Option B₃} (hgen : C₀.IsGeneratedBy b₀)
    (htop : ∀ i, C₀.e i b₀ = none)
    (h₀ : ∀ i b, ∃ k : ℕ, C₀.eps i b = ((k : ℤ) : WithBot ℤ) ∧ (C₀.e i b = none ↔ k = 0))
    (hn₁ : C₁.IsSeminormal) (hn₂ : C₂.IsSeminormal) (hn₃ : C₃.IsSeminormal)
    (hgen₃ : C₃.IsGeneratedBy u₃)
    (hΨ : IsTensorComparison C₀ C₁ a₁ b₀ u₁ Ψ) (hπ₂ : IsProjection C₀ C₂ a₂ b₀ u₂ π₂)
    (hπ₃ : IsProjection C₀ C₃ (a₁ + a₂) b₀ u₃ π₃) :
    Nonempty (Iso ((C₁.tensor C₂).restrict
      {x | ∃ l, (C₁.tensor C₂).fWord l (u₁, u₂) = some x}) C₃) := by
  classical
  let G : B₀ → Option (B₁ × B₂) := fun b => (π₂ (Ψ b).2).map fun c => ((Ψ b).1, c)
  have hG₀ : G b₀ = some (u₁, u₂) := by simp [G, hΨ.map_base, hπ₂.map_base]
  have hGf : ∀ i b, (G b).bind ((C₁.tensor C₂).f i) = (C₀.f i b).bind G := by
    intro i b
    have hf := hΨ.map_f i b
    have hf' : (if C₀.eps i (Ψ b).2 < C₁.phi i (Ψ b).1
        then (C₁.f i (Ψ b).1).map fun x => (x, (Ψ b).2)
        else (C₀.f i (Ψ b).2).map fun y => ((Ψ b).1, y)) = (C₀.f i b).map Ψ := hf
    have hrhs : (C₀.f i b).bind G = ((C₀.f i b).map Ψ).bind fun p =>
        (π₂ p.2).map fun c => (p.1, c) := by
      rw [Option.bind_map]
      rfl
    rw [hrhs, ← hf']
    rcases hc : π₂ (Ψ b).2 with _ | c
    · have hnext : (C₀.f i (Ψ b).2).bind π₂ = none := by
        rw [← hπ₂.bind_f, hc, Option.bind_none]
      simp only [G, hc, Option.map_none, Option.bind_none]
      split_ifs
      · cases C₁.f i (Ψ b).1 <;> simp [hc]
      · cases he : C₀.f i (Ψ b).2 <;> simp_all
    · have hnext : C₂.f i c = (C₀.f i (Ψ b).2).bind π₂ := by
        rw [← hπ₂.bind_f, hc, Option.bind_some]
      simp only [G, hc, Option.map_some, Option.bind_some]
      change (if C₂.eps i c < C₁.phi i (Ψ b).1 then _ else _) = _
      rw [hπ₂.eps_eq hc]
      split_ifs
      · cases C₁.f i (Ψ b).1 <;> simp [hc]
      · rw [hnext]
        cases C₀.f i (Ψ b).2 <;> simp
  have hGword : ∀ l, (C₀.fWord l b₀).bind G = (C₁.tensor C₂).fWord l (u₁, u₂) := by
    intro l
    induction l with
    | nil => exact hG₀
    | cons i l ih =>
      rw [fWord_cons, fWord_cons, ← ih, Option.bind_assoc, Option.bind_assoc]
      exact congrArg _ (funext fun b => (hGf i b).symm)
  have hdata : ∀ b x y, G b = some x → π₃ b = some y →
      (C₁.tensor C₂).wt x = C₃.wt y ∧ ∀ i, (C₁.tensor C₂).eps i x = C₃.eps i y := by
    intro b x y hx hy
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
    refine ⟨?_, fun i => ?_⟩
    · have hw : C₁.wt (Ψ b).1 + C₀.wt (Ψ b).2 = a₁ + C₀.wt b := hΨ.wt_eq b
      change C₁.wt (Ψ b).1 + C₂.wt c = _
      rw [hπ₂.wt_eq hc, hπ₃.wt_eq hy, add_left_comm, hw]
      abel
    · rw [hπ₃.eps_eq hy, ← hΨ.eps_eq hn₁ i (h₀ i) b]
      change max (C₁.eps i (Ψ b).1) (C₂.eps i c + _) = max _ _
      rw [hπ₂.eps_eq hc]
  have hdom : ∀ b, G b = none ↔ π₃ b = none := by
    intro b
    obtain ⟨l, hl⟩ := hgen b
    induction l generalizing b with
    | nil =>
      obtain rfl : b₀ = b := Option.some.inj hl
      simp [hG₀, hπ₃.map_base]
    | cons i l ih =>
      obtain ⟨b', hb', hbb⟩ := Option.bind_eq_some_iff.1 hl
      have e₁ := hGf i b'
      have e₂ := hπ₃.bind_f i b'
      rw [hbb, Option.bind_some] at e₁ e₂
      rw [← e₁, ← e₂]
      rcases hx : G b' with _ | x
      · simp [(ih b' hb').1 hx]
      obtain ⟨y, hy⟩ : ∃ y, π₃ b' = some y :=
        Option.ne_none_iff_exists'.1 fun e => by simp [(ih b' hb').2 e] at hx
      obtain ⟨hw, he⟩ := hdata b' x y hx hy
      rw [hy, Option.bind_some, Option.bind_some, tensor_f_eq_none_iff hn₁ hn₂]
      obtain ⟨k, hk, hk0⟩ := hn₃.exists_phi i y
      rw [hk0, (C₁.tensor C₂).phi_eq, hw, he i, ← C₃.phi_eq, hk, WithBot.coe_inj,
        Nat.cast_eq_zero]
  have hGinj : ∀ ⦃b b' x⦄, G b = some x → G b' = some x → b = b' := by
    intro b b' x hx hx'
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨c', hc', he⟩ := Option.map_eq_some_iff.1 hx'
    obtain ⟨he₁, rfl⟩ := Prod.mk.inj he
    exact hΨ.injective hgen htop (Prod.ext he₁.symm (hπ₂.inj hc hc'))
  set S : Set (B₁ × B₂) := {x | ∃ l, (C₁.tensor C₂).fWord l (u₁, u₂) = some x}
  have hpre : ∀ x : S, ∃ b y, G b = some (x : B₁ × B₂) ∧ π₃ b = some y := by
    rintro ⟨x, l, hl⟩
    rw [← hGword, Option.bind_eq_some_iff] at hl
    obtain ⟨b, -, hb⟩ := hl
    obtain ⟨y, hy⟩ : ∃ y, π₃ b = some y :=
      Option.ne_none_iff_exists'.1 fun e => by simp [(hdom b).2 e] at hb
    exact ⟨b, y, hb, hy⟩
  choose β φ hβ hφ using hpre
  have hφinj : Function.Injective φ := fun x x' h => by
    have e := hπ₃.inj (hφ x) (h ▸ hφ x')
    exact Subtype.ext (Option.some.inj ((hβ x).symm.trans (e ▸ hβ x')))
  have hφsurj : Function.Surjective φ := fun y => by
    obtain ⟨l, hl⟩ := hgen₃ y
    rw [← hπ₃.bind_fWord, Option.bind_eq_some_iff] at hl
    obtain ⟨b, hb, hby⟩ := hl
    obtain ⟨x, hx⟩ : ∃ x, G b = some x :=
      Option.ne_none_iff_exists'.1 fun e => by simp [(hdom b).1 e] at hby
    have hxS : x ∈ S := ⟨l, by rw [← hGword, hb, Option.bind_some, hx]⟩
    have e := hGinj (hβ ⟨x, hxS⟩) hx
    exact ⟨⟨x, hxS⟩, Option.some.inj ((hφ _).symm.trans (e.symm ▸ hby))⟩
  refine ⟨Iso.ofEquiv (Equiv.ofBijective φ ⟨hφinj, hφsurj⟩) (fun x => ?_) (fun i x => ?_)
    fun i x => ?_⟩
  · exact ((hdata _ _ _ (hβ x) (hφ x)).1).symm
  · exact ((hdata _ _ _ (hβ x) (hφ x)).2 i).symm
  · have e₁ := hGf i (β x)
    have e₂ := hπ₃.bind_f i (β x)
    rw [hβ, Option.bind_some] at e₁
    rw [hφ, Option.bind_some] at e₂
    change C₃.f i (φ x) = (((C₁.tensor C₂).restrict S).f i x).map φ
    rw [e₂]
    change _ = (((C₁.tensor C₂).f i x).bind fun z =>
      if h : z ∈ S then some (⟨z, h⟩ : S) else none).map φ
    rcases hb : C₀.f i (β x) with _ | b
    · rw [hb, Option.bind_none] at e₁
      simp [e₁]
    rw [hb, Option.bind_some] at e₁
    rw [Option.bind_some, e₁]
    rcases hg : G b with _ | z
    · simp [(hdom b).1 hg]
    obtain ⟨l, hl⟩ := x.2
    have hz : z ∈ S := ⟨i :: l, by rw [fWord_cons, hl, Option.bind_some, e₁, hg]⟩
    have e := hGinj (hβ ⟨z, hz⟩) hg
    simp [hz, ← hφ ⟨z, hz⟩, e]

end Canon.Crystal

end
