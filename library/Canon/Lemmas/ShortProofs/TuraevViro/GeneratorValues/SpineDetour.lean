/-
A spine with one cycle to spare without a path.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutClosure
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutSphere

/-!
# Removing a path from a spine

A connected full spine has one cycle more than a spine of the sphere.  A path whose inner points
have no other edges of the spine, and whose ends keep two edges and stay joined, is taken out.
What is left is a full spine of the sphere.

## Main results

* `natCard_notMem_range_inl`: the discs of a closure, counted as its outside cells.
* `IsFullSpine.sdiff`: the rest is full.
* `isSphereSpine_sdiff`: the rest is a spine of the sphere.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CombinatorialMapB

/-- The cells outside the range of the first summand are those of the second. -/
theorem natCard_notMem_range_inl (α β : Type*) :
    Nat.card {f : α ⊕ β // f ∉ Set.range Sum.inl} = Nat.card β := by
  refine Nat.card_congr (Equiv.ofBijective (fun i => ⟨Sum.inr i, by simp⟩ : β → _)
    ⟨fun i i' e => Sum.inr_injective (congrArg Subtype.val e), ?_⟩).symm
  rintro ⟨a | i, h⟩
  exacts [absurd (Set.mem_range_self a) h, ⟨i, rfl⟩]

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {A : Set F} {Γ Δ : Set E}
  {R : Set V}

/-- A vertex is on the rest when it is on the spine and no inner point of the path. -/
theorem onSpine_sdiff (hin : ∀ d, M.vert d ∈ R → M.edge d ∈ Γ → M.edge d ∈ Δ)
    (hends : ∀ d, M.edge d ∈ Δ → M.vert d ∉ R → ∃ d₁ d₂, d₁ ≠ d₂ ∧ M.vert d₁ = M.vert d ∧
      M.vert d₂ = M.vert d ∧ M.edge d₁ ∈ Γ \ Δ ∧ M.edge d₂ ∈ Γ \ Δ) {v : V} :
    OnSpine M (Γ \ Δ) v ↔ OnSpine M Γ v ∧ v ∉ R := by
  refine ⟨fun ⟨d, hv, hd⟩ => ⟨⟨d, hv, hd.1⟩, fun h => hd.2 (hin d (hv ▸ h) hd.1)⟩, ?_⟩
  rintro ⟨⟨d, rfl, hd⟩, hR⟩
  by_cases hΔ : M.edge d ∈ Δ
  · obtain ⟨d₁, -, -, h₁, -, h, -⟩ := hends d hΔ hR
    exact ⟨d₁, h₁, h⟩
  · exact ⟨d, rfl, hd, hΔ⟩

/-- **The rest is full.** -/
theorem IsFullSpine.sdiff (hf : IsFullSpine M A Γ)
    (hstep : ∀ d, M.edge d ∈ Δ → M.vert d ∈ R ∨ M.vert (M.flip d) ∈ R)
    (hin : ∀ d, M.vert d ∈ R → M.edge d ∈ Γ → M.edge d ∈ Δ)
    (hends : ∀ d, M.edge d ∈ Δ → M.vert d ∉ R → ∃ d₁ d₂, d₁ ≠ d₂ ∧ M.vert d₁ = M.vert d ∧
      M.vert d₂ = M.vert d ∧ M.edge d₁ ∈ Γ \ Δ ∧ M.edge d₂ ∈ Γ \ Δ) :
    IsFullSpine M A (Γ \ Δ) where
  vert_flip_ne := hf.vert_flip_ne
  eq_of_ends := hf.eq_of_ends
  next_three := hf.next_three
  eq_of_corners := hf.eq_of_corners
  mem_of_onSpine d h h' := by
    rw [onSpine_sdiff hin hends] at h h'
    refine ⟨hf.mem_of_onSpine d h.1 h'.1, fun hΔ => ?_⟩
    exact (hstep d hΔ).elim h.2 h'.2
  exists_off d hd := (hf.exists_off d hd).imp fun v hv =>
    ⟨hv.1, fun h => hv.2 ((onSpine_sdiff hin hends).1 h).1⟩
  exists_ne d hd := by
    obtain ⟨d', hne, hv, hd'⟩ := hf.exists_ne d hd.1
    by_cases hΔ : M.edge d' ∈ Δ
    · have hR : M.vert d' ∉ R := by
        rw [hv]
        exact fun h => hd.2 (hin d h hd.1)
      obtain ⟨d₁, d₂, h12, h₁, h₂, he₁, he₂⟩ := hends d' hΔ hR
      by_cases e : d₁ = d
      · exact ⟨d₂, fun e' => h12 (e.trans e'.symm), h₂.trans hv, he₂⟩
      · exact ⟨d₁, e, h₁.trans hv, he₁⟩
    · exact ⟨d', hne, hv, hd', hΔ⟩
  face_or d hd := hf.face_or d hd.1

/-- **The rest is a spine of the sphere.** -/
theorem isSphereSpine_sdiff (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2)
    (hA : ∀ d, M.edge d ∉ Γ → M.face d ∈ A) (hΔA : ∀ d, M.edge d ∈ Δ → M.face d ∈ A)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hin : ∀ d, M.vert d ∈ R → M.edge d ∈ Γ → M.edge d ∈ Δ)
    (hends : ∀ d, M.edge d ∈ Δ → M.vert d ∉ R → ∃ d₁ d₂, d₁ ≠ d₂ ∧ M.vert d₁ = M.vert d ∧
      M.vert d₂ = M.vert d ∧ M.edge d₁ ∈ Γ \ Δ ∧ M.edge d₂ ∈ Γ \ Δ)
    (hdetour : ∀ d d', M.edge d ∈ Δ → M.edge d' ∈ Δ → M.vert d ∉ R → M.vert d' ∉ R →
      Relation.ReflTransGen
        (fun a b => ∃ d, M.edge d ∈ Γ \ Δ ∧ M.vert d = a ∧ M.vert (M.flip d) = b)
        (M.vert d) (M.vert d'))
    (hsub : Δ ⊆ Γ) (hR : ∀ v ∈ R, OnSpine M Γ v) (hne : ∃ d, M.edge d ∈ Δ ∧ M.vert d ∉ R)
    (hΓ : {v | OnSpine M Γ v}.ncard + Nat.card {f // f ∉ A} = Γ.ncard)
    (hΔ : R.ncard + 1 = Δ.ncard) : IsSphereSpine M A (Γ \ Δ) where
  component_eq := hconn
  eulerChar := hχ
  face_mem d hd := by
    by_cases h : M.edge d ∈ Γ
    · exact hΔA d (by by_contra h'; exact hd ⟨h, h'⟩)
    · exact hA d h
  nonempty := by
    obtain ⟨d, hd, hdR⟩ := hne
    obtain ⟨d₁, -, -, -, -, h, -⟩ := hends d hd hdR
    exact ⟨_, h⟩
  joined v w hv hw := by
    classical
    obtain ⟨d₀, hd₀, hd₀R⟩ := hne
    rw [onSpine_sdiff hin hends] at hv hw
    set r := fun a b => ∃ d, M.edge d ∈ Γ \ Δ ∧ M.vert d = a ∧ M.vert (M.flip d) = b
    have hrep : ∀ d, M.edge d ∈ Δ → ∃ d', M.edge d' ∈ Δ ∧ M.vert d' ∉ R ∧
        (if M.vert d ∈ R then M.vert d₀ else M.vert d) = M.vert d' := fun d hd => by
      split_ifs with h
      exacts [⟨d₀, hd₀, hd₀R, rfl⟩, ⟨d, hd, h, rfl⟩]
    have key : ∀ a b, (∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) →
        Relation.ReflTransGen r (if a ∈ R then M.vert d₀ else a)
          (if b ∈ R then M.vert d₀ else b) := by
      rintro _ _ ⟨d, hd, rfl, rfl⟩
      by_cases hΔ' : M.edge d ∈ Δ
      · obtain ⟨d₁, h₁, h₁R, e₁⟩ := hrep d hΔ'
        obtain ⟨d₂, h₂, h₂R, e₂⟩ := hrep (M.flip d) (by rwa [M.edge_flip_eq])
        rw [e₁, e₂]
        exact hdetour d₁ d₂ h₁ h₂ h₁R h₂R
      · rw [if_neg fun h => hΔ' (hin d h hd), if_neg fun h => hΔ' ?_]
        · exact .single ⟨d, ⟨hd, hΔ'⟩, rfl, rfl⟩
        · have := hin (M.flip d) h (by rwa [M.edge_flip_eq])
          rwa [M.edge_flip_eq] at this
    have := Relation.ReflTransGen.lift' (fun a => if a ∈ R then M.vert d₀ else a) key
      v w (hjoin v w hv.1 hw.1)
    simpa only [Function.onFun, if_neg hv.2, if_neg hw.2] using this
  card_eq := by
    have : Finite V := Finite.of_surjective _ M.vert_surjective
    have : Finite E := Finite.of_surjective _ M.edge_surjective
    have e : {v | OnSpine M (Γ \ Δ) v} = {v | OnSpine M Γ v} \ R :=
      Set.ext fun v => onSpine_sdiff hin hends
    show Nat.card {v | OnSpine M (Γ \ Δ) v} + _ = Nat.card (Γ \ Δ : Set E) + 1
    have hR' : R ⊆ {v | OnSpine M Γ v} := hR
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, e, Set.ncard_sdiff hR', Set.ncard_sdiff hsub]
    have h₁ := Set.ncard_le_ncard hR'
    have h₂ := Set.ncard_le_ncard hsub
    omega

end ShortProofs.TuraevViroExtended
