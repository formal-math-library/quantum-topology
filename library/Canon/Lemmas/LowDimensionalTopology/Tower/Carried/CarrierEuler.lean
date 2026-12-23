/-
The Euler characteristic of a connected surface with an abelian group cocompact on a lifted class.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.CoverCount
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.FiniteLift

/-!
# Abelian carriers

A class of the exact lift of a connected surface may lie in finitely many cosets of an abelian
group of translations that keep it, with `r` generators.  Dividing it by them gives a finite
surface under an abelian cover, of Euler characteristic at least `2 - r`, that covers the surface
below with equally many sheets everywhere.

## Main results

* `LowDimensionalTopology.Tower.exists_sheets_two_sub_le_eulerChar`.

This file contains auxiliary lemmas only.
-/

open Equiv StateCircles FlagSurface

namespace LowDimensionalTopology.Tower

variable {G : Type} [Group G]

/-- An injective hom from an additive group has coordinates that grow by the exponents. -/
theorem exists_cosetCoordinate {A : Type} [AddCommGroup A] {ι : A → G}
    (hadd : ∀ k l, ι (k + l) = ι k * ι l) (hinj : Function.Injective ι) :
    ∃ coord : G → A, ∀ k u, coord (ι k * u) = k + coord u := by
  have h0 : ι 0 = 1 := by
    have e := hadd 0 0
    rw [add_zero] at e
    exact mul_eq_left.1 e.symm
  let r : Setoid G :=
    { r := fun u v => ∃ k, ι k * u = v
      iseqv :=
        ⟨fun u => ⟨0, by rw [h0, one_mul]⟩,
          fun {u v} ⟨k, hk⟩ => ⟨-k, by
            rw [← hk, ← mul_assoc, ← hadd, neg_add_cancel, h0, one_mul]⟩,
          fun {u v w} ⟨k, hk⟩ ⟨l, hl⟩ => ⟨l + k, by rw [← hl, ← hk, hadd, mul_assoc]⟩⟩ }
  have hout : ∀ u, ∃ k, ι k * (Quotient.mk r u).out = u := Quotient.mk_out (s := r)
  choose coord hcoord using hout
  refine ⟨coord, fun k u => hinj (mul_right_cancel (b := (Quotient.mk r u).out) ?_)⟩
  have hrel : r u (ι k * u) := ⟨k, rfl⟩
  have e : Quotient.mk r (ι k * u) = Quotient.mk r u := (Quotient.sound hrel).symm
  rw [hadd, mul_assoc (ι k), hcoord]
  conv_lhs => rw [← e]
  exact hcoord _

variable {Φ Ψ : Type} {r₀ r₁ r₂ : Perm Φ} {s₀ s₁ s₂ : Perm Ψ} {shift U : Φ → G}

/-- **An abelian group with `r` generators that keeps and is cocompact on a class of the exact
lift of a connected surface bounds a multiple of its Euler characteristic below by `2 - r`.** -/
theorem exists_sheets_two_sub_le_eulerChar [Finite Φ] (h : IsFlagSurface r₀ r₁ r₂)
    (hconn : IsConnected r₀ r₁ r₂) (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹)
    (hUτ : ∀ φ, U (r₁ φ) = U φ) (hshift : ∀ φ, shift (r₀ φ) = shift φ) (π : Ψ ≃ Φ × G)
    (h₀ : ∀ ψ, π (s₀ ψ) = (r₀ (π ψ).1, (π ψ).2))
    (h₁ : ∀ ψ, π (s₁ ψ) = (r₁ (π ψ).1, (π ψ).2))
    (h₂ : ∀ ψ, π (s₂ ψ) = (r₂ (π ψ).1, (π ψ).2 * shift (π ψ).1))
    (hex : NormalSurfaces.Haken.IsExactSurface s₀ s₁ s₂) {ψ₀ : Ψ}
    {A : Type} [AddCommGroup A] {ι : A → G} (hιadd : ∀ k l, ι (k + l) = ι k * ι l)
    (hinj : Function.Injective ι)
    (hkeep : ∀ k, flagSetoid s₀ s₁ s₂ ψ₀ (π.symm ((π ψ₀).1, ι k * (π ψ₀).2)))
    {F : Set G} (hF : F.Finite)
    (hcover : ∀ x, flagSetoid s₀ s₁ s₂ ψ₀ x → ∃ k, ∃ f ∈ F, (π x).2 = ι k * f)
    {r : ℕ} (gen : Fin r → A) (hgen : AddSubgroup.closure (Set.range gen) = ⊤) :
    ∃ d : ℕ, 0 < d ∧ 2 - (r : ℤ) ≤ d * eulerChar r₀ r₁ r₂ := by
  classical
  obtain ⟨coord, hcι⟩ := exists_cosetCoordinate hιadd hinj
  set S := flagSetoid s₀ s₁ s₂
  have hι0 : ι 0 = 1 := by
    have e := hιadd 0 0
    rw [add_zero] at e
    exact mul_eq_left.1 e.symm
  let T : G → Ψ → Ψ := fun c x => π.symm ((π x).1, c * (π x).2)
  have hT₁ : ∀ x, T 1 x = x := fun x => by simp [T]
  have hTT : ∀ c d x, T c (T d x) = T (c * d) x := fun c d x => by simp [T, mul_assoc]
  have hTs₀ : ∀ c x, T c (s₀ x) = s₀ (T c x) := fun c x => π.injective (by simp [T, h₀])
  have hTs₁ : ∀ c x, T c (s₁ x) = s₁ (T c x) := fun c x => π.injective (by simp [T, h₁])
  have hTs₂ : ∀ c x, T c (s₂ x) = s₂ (T c x) := fun c x => π.injective (by
    simp [T, h₂, mul_assoc])
  have hTS : ∀ c {x y}, S x y → S (T c x) (T c y) := fun c x y e => by
    have hle : S ≤ S.comap (T c) := flagSetoid_le
      (fun z => by rw [Setoid.comap_rel, hTs₀]; exact flagSetoid_apply₀ _ _ _ _)
      (fun z => by rw [Setoid.comap_rel, hTs₁]; exact flagSetoid_apply₁ _ _ _ _)
      fun z => by rw [Setoid.comap_rel, hTs₂]; exact flagSetoid_apply₂ _ _ _ _
    exact hle e
  let K : Subgroup G :=
    { carrier := {c | S ψ₀ (T c ψ₀)}
      one_mem' := by rw [Set.mem_ofPred_eq, hT₁]
      mul_mem' := fun {c d} hc hd => by
        rw [Set.mem_ofPred_eq, ← hTT]
        exact Setoid.trans' S hc (hTS c hd)
      inv_mem' := fun {c} hc => by
        have e := hTS c⁻¹ hc
        rw [hTT, inv_mul_cancel, hT₁] at e
        exact Setoid.symm' S e }
  have hιK : ∀ k, ι k ∈ K := hkeep
  have hclosed : ∀ {c x}, c ∈ K → S ψ₀ x → S ψ₀ (T c x) := fun hc hx =>
    Setoid.trans' S hc (hTS _ hx)
  -- the point of a flag and its coordinates
  let m : Ψ → A := fun x => coord ((π x).2 * U (π x).1)
  have hmT : ∀ k x, m (T (ι k) x) = k + m x := fun k x => by simp [m, T, mul_assoc, hcι]
  have hm₁ : ∀ x, m (s₁ x) = m x := fun x => by simp [m, h₁, hUτ]
  have hm₂ : ∀ x, m (s₂ x) = m x := fun x => by simp [m, h₂, hU, mul_assoc]
  let nrm : Ψ → Ψ := fun x => T (ι (-m x)) x
  have hnrm : ∀ x, m (nrm x) = 0 := fun x => by rw [hmT, neg_add_cancel]
  have hnrmT : ∀ k x, nrm (T (ι k) x) = nrm x := fun k x => by
    simp only [nrm, hmT, hTT, ← hιadd]
    congr 2
    abel
  have hnrm0 : ∀ {x}, m x = 0 → nrm x = x := fun {x} e => by simp [nrm, e, hι0, hT₁]
  let Θ := {x : Ψ // S ψ₀ x ∧ m x = 0}
  let red : ∀ x, S ψ₀ x → Θ := fun x hx => ⟨nrm x, hclosed (hιK _) hx, hnrm x⟩
  have hS₀ : ∀ {x}, S ψ₀ x → S ψ₀ (s₀ x) := fun hx =>
    Setoid.trans' S hx (flagSetoid_apply₀ _ _ _ _)
  have hS₁ : ∀ {x}, S ψ₀ x → S ψ₀ (s₁ x) := fun hx =>
    Setoid.trans' S hx (flagSetoid_apply₁ _ _ _ _)
  have hS₂ : ∀ {x}, S ψ₀ x → S ψ₀ (s₂ x) := fun hx =>
    Setoid.trans' S hx (flagSetoid_apply₂ _ _ _ _)
  have hinvol₀ : ∀ x, s₀ (s₀ x) = x := fun x => π.injective (by simp [h₀, h.invol₀])
  have hinvol₁ : ∀ x, s₁ (s₁ x) = x := fun x => π.injective (by simp [h₁, h.invol₁])
  have hinvol₂ : ∀ x, s₂ (s₂ x) = x := fun x => π.injective (by
    simp [h₂, hU, h.invol₂, mul_assoc])
  have hcomm : ∀ x, s₀ (s₂ x) = s₂ (s₀ x) := fun x => π.injective (by
    simp [h₀, h₂, h.comm, hshift])
  let t₀ : Perm Θ := Function.Involutive.toPerm (fun θ => red (s₀ θ.1) (hS₀ θ.2.1)) fun θ =>
    Subtype.ext (show nrm (s₀ (T (ι (-m (s₀ θ.1))) (s₀ θ.1))) = θ.1 by
      rw [← hTs₀, hinvol₀, hnrmT, hnrm0 θ.2.2])
  let t₁ : Perm Θ := s₁.subtypePerm fun x =>
    ⟨fun e => ⟨hinvol₁ x ▸ hS₁ e.1, hm₁ x ▸ e.2⟩, fun e => ⟨hS₁ e.1, (hm₁ x).trans e.2⟩⟩
  let t₂ : Perm Θ := s₂.subtypePerm fun x =>
    ⟨fun e => ⟨hinvol₂ x ▸ hS₂ e.1, hm₂ x ▸ e.2⟩, fun e => ⟨hS₂ e.1, (hm₂ x).trans e.2⟩⟩
  let p : Θ → Φ := fun θ => (π θ.1).1
  have hp₀ : ∀ θ, p (t₀ θ) = r₀ (p θ) := fun θ => by
    show (π (nrm (s₀ θ.1))).1 = _
    simp [nrm, T, h₀, p]
  have hp₁ : ∀ θ, p (t₁ θ) = r₁ (p θ) := fun θ => congrArg Prod.fst (h₁ θ.1)
  have hp₂ : ∀ θ, p (t₂ θ) = r₂ (p θ) := fun θ => congrArg Prod.fst (h₂ θ.1)
  have htcomm : ∀ θ, t₀ (t₂ θ) = t₂ (t₀ θ) := fun θ => Subtype.ext (by
    show nrm (s₀ (s₂ θ.1)) = s₂ (nrm (s₀ θ.1))
    simp only [nrm]
    rw [hcomm, hTs₂, hm₂])
  have hΘ : IsFlagSurface t₀ t₁ t₂ :=
    { invol₀ := Function.Involutive.toPerm_involutive _
      invol₁ := fun θ => Subtype.ext (hinvol₁ θ.1)
      invol₂ := fun θ => Subtype.ext (hinvol₂ θ.1)
      ne₀ := fun θ e => h.ne₀ (p θ) ((hp₀ θ).symm.trans (congrArg p e))
      ne₁ := fun θ e => h.ne₁ (p θ) ((hp₁ θ).symm.trans (congrArg p e))
      ne₂ := fun θ e => h.ne₂ (p θ) ((hp₂ θ).symm.trans (congrArg p e))
      comm := htcomm
      ne₀₂ := fun θ e => h.ne₀₂ (p θ) ((hp₀ θ).symm.trans ((congrArg p e).trans (hp₂ θ))) }
  -- the class covers the surface so divided
  let L₀ := liftPerm t₀ fun θ => m (s₀ θ.1)
  let L₁ := liftPerm t₁ (0 : Θ → A)
  let L₂ := liftPerm t₂ (0 : Θ → A)
  let e : Θ × A → Ψ := fun z => T (ι z.2) z.1.1
  let inv : ∀ x, S ψ₀ x → Θ × A := fun x hx => (red x hx, m x)
  have heS : ∀ z, S ψ₀ (e z) := fun z => hclosed (hιK _) z.1.2.1
  have he_inv : ∀ x hx, e (inv x hx) = x := fun x hx => by
    show T (ι (m x)) (nrm x) = x
    rw [hTT, ← hιadd, add_neg_cancel, hι0, hT₁]
  have hinv_e : ∀ z hz, inv (e z) hz = z := fun z hz => by
    refine Prod.ext (Subtype.ext ?_) ?_
    · show nrm (T (ι z.2) z.1.1) = z.1.1
      rw [hnrmT, hnrm0 z.1.2.2]
    · show m (T (ι z.2) z.1.1) = z.2
      rw [hmT, z.1.2.2, add_zero]
  have he₀ : ∀ z, e (L₀ z) = s₀ (e z) := fun z => by
    show T (ι (z.2 + m (s₀ z.1.1))) (nrm (s₀ z.1.1)) = _
    rw [hTT, ← hιadd, ← hTs₀, add_neg_cancel_right]
  have he₁ : ∀ z, e (L₁ z) = s₁ (e z) := fun z => by
    show T (ι (z.2 + 0)) (s₁ z.1.1) = _
    rw [add_zero, hTs₁]
  have he₂ : ∀ z, e (L₂ z) = s₂ (e z) := fun z => by
    show T (ι (z.2 + 0)) (s₂ z.1.1) = _
    rw [add_zero, hTs₂]
  have hexΘ : NormalSurfaces.Haken.IsExactSurface L₀ L₁ L₂ := by
    intro H _ F hF₁ hF₂
    let F' : Ψ → H := fun x => if hx : S ψ₀ x then F (inv x hx) else 1
    have hin : ∀ z, F' (e z) = F z := fun z => by simp [F', heS z, hinv_e]
    have hout : ∀ x, ¬ S ψ₀ x → F' x = 1 := fun x hx => dif_neg hx
    obtain ⟨P, hP₁, hP₂, hP⟩ := hex H F' (fun x => by
        by_cases hx : S ψ₀ x
        · obtain ⟨z, rfl⟩ : ∃ z, e z = x := ⟨inv x hx, he_inv x hx⟩
          rw [← he₁, hin, hin, hF₁]
        · rw [hout x hx, hout _ fun k => hx (hinvol₁ x ▸ hS₁ k)]) (fun x => by
        by_cases hx : S ψ₀ x
        · obtain ⟨z, rfl⟩ : ∃ z, e z = x := ⟨inv x hx, he_inv x hx⟩
          rw [← he₂, ← he₀, ← he₀, hin, hin, hin, hin, hF₂]
        · rw [hout x hx, hout _ fun k => hx (hinvol₂ x ▸ hS₂ k),
            hout (s₀ x) fun k => hx (hinvol₀ x ▸ hS₀ k),
            hout _ fun k => hx (hinvol₂ x ▸ hS₂ (hinvol₀ (s₂ x) ▸ hS₀ k))])
    refine ⟨fun z => P (e z), fun z => ?_, fun z => ?_, fun z => ?_⟩ <;> beta_reduce
    · rw [he₁, hP₁]
    · rw [he₂, hP₂]
    · rw [he₀, hP, ← he₀, hin, hin]
  have hconnΘ : IsConnected L₀ L₁ L₂ := fun z z' => by
    let R : Setoid Ψ :=
      { r := fun x y => (S ψ₀ x ↔ S ψ₀ y) ∧
          ∀ hx hy, flagSetoid L₀ L₁ L₂ (inv x hx) (inv y hy)
        iseqv :=
          ⟨fun x => ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩,
            fun k => ⟨k.1.symm, fun hx hy => Setoid.symm' _ (k.2 hy hx)⟩,
            fun k k' => ⟨k.1.trans k'.1, fun hx hy =>
              Setoid.trans' _ (k.2 hx (k.1.1 hx)) (k'.2 (k.1.1 hx) hy)⟩⟩ }
    have hstep : ∀ (s : Perm Ψ) (L : Perm (Θ × A)), (∀ z, e (L z) = s (e z)) →
        (∀ x, S x (s x)) → (∀ z, flagSetoid L₀ L₁ L₂ z (L z)) → ∀ x, R x (s x) := by
      intro s L hes hS hL x
      refine ⟨⟨fun k => Setoid.trans' S k (hS x),
        fun k => Setoid.trans' S k (Setoid.symm' S (hS x))⟩, fun hx hy => ?_⟩
      have e₁ : inv (s x) hy = L (inv x hx) := by
        have k : s x = e (L (inv x hx)) := by rw [hes, he_inv x hx]
        simp only [k, hinv_e]
      rw [e₁]
      exact hL _
    have hle : S ≤ R := flagSetoid_le
      (hstep s₀ L₀ he₀ (flagSetoid_apply₀ s₀ s₁ s₂) (flagSetoid_apply₀ L₀ L₁ L₂))
      (hstep s₁ L₁ he₁ (flagSetoid_apply₁ s₀ s₁ s₂) (flagSetoid_apply₁ L₀ L₁ L₂))
      (hstep s₂ L₂ he₂ (flagSetoid_apply₂ s₀ s₁ s₂) (flagSetoid_apply₂ L₀ L₁ L₂))
    have k := (hle (Setoid.trans' S (Setoid.symm' S (heS z)) (heS z'))).2 (heS z) (heS z')
    rwa [hinv_e z (heS z), hinv_e z' (heS z')] at k
  have hfin : Finite Θ := by
    let tag : Θ → Φ × G := fun θ => ((π θ.1).1, (π θ.1).2)
    have hsub : Set.range tag ⊆ (fun q : Φ × G =>
        (q.1, ι (-coord (q.2 * U q.1)) * q.2)) '' (Set.univ ×ˢ F) := by
      rintro _ ⟨θ, rfl⟩
      obtain ⟨k, f, hf, e⟩ := hcover θ.1 θ.2.1
      refine ⟨((π θ.1).1, f), ⟨trivial, hf⟩, Prod.ext rfl ?_⟩
      have h0 : k + coord (f * U (π θ.1).1) = 0 := by
        rw [← hcι, ← mul_assoc, ← e]
        exact θ.2.2
      show ι (-coord (f * U (π θ.1).1)) * f = (π θ.1).2
      rw [e, eq_neg_of_add_eq_zero_left h0]
    have htag : Function.Injective tag := fun x y e => Subtype.ext (π.injective e)
    have := ((Set.finite_univ.prod hF).image _).subset hsub |>.to_subtype
    exact Finite.of_injective (fun θ => (⟨tag θ, θ, rfl⟩ : Set.range tag))
      fun x y e => htag (congrArg Subtype.val e)
  have hχ := two_sub_le_eulerChar_of_cover hΘ _ hexΘ hconnΘ
    (red ψ₀ (Setoid.refl' S ψ₀)) gen hgen
  -- equally many sheets everywhere
  let d := Nat.card {c : G // c ∈ K ∧ coord c = 0}
  have hover : ∀ φ, ∃ θ : Θ, p θ = φ := fun φ => by
    let R : Setoid Φ := Setoid.ker fun φ' => ∃ θ : Θ, p θ = φ'
    have hstep : ∀ (r : Perm Φ) (t : Perm Θ), (∀ x, r (r x) = x) →
        (∀ θ, p (t θ) = r (p θ)) → ∀ x, R x (r x) := fun r t hr hrt x =>
      propext ⟨fun ⟨θ, hθ⟩ => ⟨t θ, by rw [hrt, hθ]⟩,
        fun ⟨θ, hθ⟩ => ⟨t θ, by rw [hrt, hθ, hr]⟩⟩
    have hle : flagSetoid r₀ r₁ r₂ ≤ R := flagSetoid_le (hstep r₀ t₀ h.invol₀ hp₀)
      (hstep r₁ t₁ h.invol₁ hp₁) (hstep r₂ t₂ h.invol₂ hp₂)
    let θ₀ := red ψ₀ (Setoid.refl' S ψ₀)
    exact (hle (hconn (p θ₀) φ)).mp ⟨θ₀, rfl⟩
  have hfib : ∀ φ, Nat.card {θ // p θ = φ} = d := fun φ => by
    obtain ⟨⟨x, hx, hx0⟩, hxφ⟩ := hover φ
    change (π x).1 = φ at hxφ
    have hTK : ∀ {c}, S ψ₀ (T c x) → c ∈ K := fun {c} k => by
      have := Setoid.trans' S k (hTS c (Setoid.symm' S hx))
      exact this
    have hcong : ∀ {c y}, (π y).1 = φ → c = (π y).2 * (π x).2⁻¹ → T c x = y := by
      rintro c y hy rfl
      exact π.injective (Prod.ext (by simp [T, hxφ, hy]) (by simp [T]))
    let red' : G → G := fun c => ι (-coord c) * c
    have hred' : ∀ c, coord (red' c) = 0 := fun c => by simp [red', hcι]
    refine Nat.card_congr
      { toFun := fun θ => ⟨red' ((π θ.1.1).2 * (π x).2⁻¹),
          mul_mem (hιK _) (hTK ((hcong θ.2 rfl).symm ▸ θ.1.2.1)), hred' _⟩
        invFun := fun c => ⟨red (T c.1 x) (hclosed c.2.1 hx), by
          show (π (nrm (T c.1 x))).1 = φ
          simp [nrm, T, hxφ]⟩
        left_inv := fun θ => Subtype.ext (Subtype.ext (by
          show nrm (T (red' _) x) = θ.1.1
          rw [← hTT, hnrmT, hcong θ.2 rfl, hnrm0 θ.1.2.2]))
        right_inv := fun c => Subtype.ext (by
          show red' ((π (nrm (T c.1 x))).2 * (π x).2⁻¹) = c.1
          simp only [nrm, T, red', Equiv.apply_symm_apply, mul_assoc, mul_inv_cancel, mul_one, hcι,
            c.2.2, add_zero]
          rw [← mul_assoc, ← hιadd, neg_add_cancel, hι0, one_mul]) }
  have hne : ∀ x y : Θ, p x = p y → (π x.1).2 = (π y.1).2 → x = y := fun x y k k' =>
    Subtype.ext (π.injective (Prod.ext k k'))
  have hV := numCircles_eq_mul p (A := t₁) (B := t₂) (a := r₁) (b := r₂) hp₁ hp₂
    (fun x y k kp => hne x y kp (mul_right_cancel (b := U (p y)) (by
      have hle : circleSetoid t₁ t₂ ≤ Setoid.ker fun θ : Θ => (π θ.1).2 * U (p θ) :=
        circleSetoid_le (fun θ => by
          show _ = (π (s₁ θ.1)).2 * U (π (s₁ θ.1)).1
          rw [h₁, hUτ]) fun θ => by
          show _ = (π (s₂ θ.1)).2 * U (π (s₂ θ.1)).1
          rw [h₂, hU]
          simp [p, mul_assoc]
      calc _ = (π x.1).2 * U (p x) := by rw [kp]
        _ = _ := hle k))) hfib
  have hF' := numCircles_eq_mul p (A := t₀) (B := t₁) (a := r₀) (b := r₁) hp₀ hp₁
    (fun x y k kp => hne x y kp (by
      have hle : circleSetoid t₀ t₁ ≤
          Setoid.ker fun θ : Θ => ι (-coord (π θ.1).2) * (π θ.1).2 :=
        circleSetoid_le (fun θ => by
          show _ = ι (-coord (π (nrm (s₀ θ.1))).2) * (π (nrm (s₀ θ.1))).2
          simp only [nrm, T, Equiv.apply_symm_apply, h₀, hcι]
          rw [← mul_assoc, ← hιadd]
          congr 2
          abel) fun θ => by
          show _ = ι (-coord (π (s₁ θ.1)).2) * (π (s₁ θ.1)).2
          rw [h₁]
      have hxy : ι (-coord (π x.1).2) * (π x.1).2 = ι (-coord (π y.1).2) * (π y.1).2 := hle k
      have hk : (π x.1).2 = ι (coord (π x.1).2 - coord (π y.1).2) * (π y.1).2 := by
        rw [sub_eq_add_neg, hιadd, mul_assoc, ← hxy, ← mul_assoc, ← hιadd, add_neg_cancel, hι0,
          one_mul]
      have hzero := y.2.2
      have hzero' := x.2.2
      simp only [m] at hzero hzero'
      rw [hk, show (π x.1).1 = (π y.1).1 from kp, mul_assoc, hcι] at hzero'
      rw [hzero, add_zero] at hzero'
      rw [hk, hzero', hι0, one_mul])) hfib
  have hE := numCircles_eq_mul p (A := t₀) (B := t₂) (a := r₀) (b := r₂) hp₀ hp₂
    (fun x y k kp => by
      rcases (hΘ.circleSetoid₀₂_iff x y).1 k with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (kp.trans (hp₀ x)).symm (h.ne₀ _)
      · exact absurd (kp.trans (hp₂ x)).symm (h.ne₂ _)
      · exact absurd ((congrArg r₀ (kp.trans ((hp₀ _).trans (congrArg r₀ (hp₂ x))))).trans
          (h.invol₀ _)) (h.ne₀₂ _)) hfib
  have hd : 0 < d := by
    rw [← hfib (π ψ₀).1]
    obtain ⟨θ, hθ⟩ := hover (π ψ₀).1
    exact Nat.card_pos_iff.2 ⟨⟨⟨θ, hθ⟩⟩, inferInstance⟩
  refine ⟨d, hd, ?_⟩
  rw [eulerChar, hV, hE, hF'] at hχ
  rw [eulerChar]
  push_cast at hχ
  linarith

end LowDimensionalTopology.Tower
