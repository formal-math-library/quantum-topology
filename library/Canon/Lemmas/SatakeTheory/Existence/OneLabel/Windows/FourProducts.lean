import Canon.Lemmas.SatakeTheory.Existence.Eigen.StepProduct
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.PowerArrows

/-!
# Products of four arrows

Let a category over the operators of the factorisation operad have tuples over steps, and let an
object over one step have a product with itself that is associative up to an automorphism, with
which multiplication commutes.  The two ways to change the brackets of a product of four arrows to
the object show that the automorphism is the identity.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Stacks Project, Tag 0FFJ; Etingof, Semenyakin, A brief introduction to quantum groups,
arXiv:2106.05252, Remark 2.6; Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503
(arXiv v4).

## Main definition and results

* `SatakeTheory.StepPair.IsProduct`: the product of two arrows to an object with a product.
* `SatakeTheory.StepPair.Associates.mul_eq`: associativity for arrows from any object.
* `SatakeTheory.StepPair.eq_id_of_associates`: the automorphism is the identity.
-/

universe w v u

open CategoryTheory Functor InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

noncomputable section

namespace SatakeTheory

open Powers

/-- The second of three steps is the last of the first two and the first of the last two. -/
theorem firstSteps_lastSteps : firstSteps.{w} 2 ≫ lastSteps 1 = lastSteps 2 ≫ firstSteps 1 := by
  rw [lastSteps_one, firstSteps_one, selectSteps_singleStep, selectSteps_singleStep]
  rfl

/-- **Four steps bracketed to the left** are brought to the other end in two ways, over the same
maps of steps. -/
theorem exists_four_steps : ∃ τ τ' σ σ' ρ : steps.{w} (3 + 1) ⟶ steps 3,
    (τ ≫ stepsMap joinFirst surjective_joinFirst = cutSteps (n := 2) (by decide) ∧
      τ ≫ firstSteps 2 = cutSteps (n := 1) (by decide)) ∧
    (τ' ≫ stepsMap joinFirst surjective_joinFirst = τ ≫ stepsMap joinLast surjective_joinLast ∧
      τ' ≫ firstSteps 2 = cutSteps (n := 0) (by decide)) ∧
    (σ ≫ stepsMap joinFirst surjective_joinFirst = cutSteps (n := 1) (by decide) ∧
      σ ≫ firstSteps 2 = cutSteps (n := 0) (by decide)) ∧
    (σ' ≫ stepsMap joinFirst surjective_joinFirst = cutSteps (n := 2) (by decide) ∧
      σ' ≫ firstSteps 2 = σ ≫ stepsMap joinLast surjective_joinLast) ∧
    (ρ ≫ stepsMap joinFirst surjective_joinFirst = σ' ≫ lastSteps 2 ∧
      ρ ≫ firstSteps 2 = σ ≫ lastSteps 2) ∧
    τ ≫ lastSteps 2 = ρ ≫ lastSteps 2 ∧
    τ' ≫ lastSteps 2 = ρ ≫ stepsMap joinLast surjective_joinLast ∧
    τ' ≫ stepsMap joinLast surjective_joinLast = σ' ≫ stepsMap joinLast surjective_joinLast := by
  have hc : ∀ {θ θ' : steps.{w} (3 + 1) ⟶ steps 2}, θ ≫ firstSteps 1 = θ' ≫ convolveSteps 1 →
      ∃ τ : steps.{w} (3 + 1) ⟶ steps 3, τ ≫ stepsMap joinFirst surjective_joinFirst = θ ∧
        τ ≫ firstSteps 2 = θ' := fun h => exists_three_steps (firstSteps_one ▸ h)
  have he : ∀ {θ θ' : steps.{w} (3 + 1) ⟶ steps 2} {i i' : Fin 4}, θ ≫ firstSteps 1 = singleStep i →
      θ' ≫ firstSteps 1 = singleStep i' → θ ≫ convolveSteps 1 = θ' ≫ convolveSteps 1 → θ = θ' :=
    fun h h' e => eq_of_first_step (firstSteps_one ▸ h) (firstSteps_one ▸ h') e
  obtain ⟨τ, a₁, a₂⟩ := hc (cutSteps_succ.{w} (N := 3) (n := 1) (by decide))
  obtain ⟨σ, b₁, b₂⟩ := hc (cutSteps_succ.{w} (N := 3) (n := 0) (by decide))
  obtain ⟨τ', c₁, c₂⟩ := hc (θ := τ ≫ stepsMap joinLast surjective_joinLast)
    (θ' := cutSteps (n := 0) (by decide)) (by
      rw [Category.assoc, joinLast_firstSteps, ← Category.assoc, a₂, cutSteps_succ])
  obtain ⟨σ', d₁, d₂⟩ := hc (θ := cutSteps (n := 2) (by decide))
    (θ' := σ ≫ stepsMap joinLast surjective_joinLast) (by
      rw [cutSteps_succ, Category.assoc, ← joinFirst_convolveSteps, ← Category.assoc, b₁])
  obtain ⟨ρ, e₁, e₂⟩ := hc (θ := σ' ≫ lastSteps 2) (θ' := σ ≫ lastSteps 2) (by
    rw [Category.assoc, ← firstSteps_lastSteps, ← Category.assoc, d₂, Category.assoc,
      joinLast_lastSteps, Category.assoc])
  have k₃ : τ' ≫ stepsMap joinLast surjective_joinLast =
      σ' ≫ stepsMap joinLast surjective_joinLast := he
    (by rw [Category.assoc, joinLast_firstSteps, ← Category.assoc, c₂, cutSteps_zero])
    (by rw [Category.assoc, joinLast_firstSteps, ← Category.assoc, d₂, Category.assoc,
      joinLast_firstSteps, ← Category.assoc, b₂, cutSteps_zero])
    (by simp only [Category.assoc, ← joinFirst_convolveSteps]
        rw [← Category.assoc, c₁, Category.assoc, ← joinFirst_convolveSteps, ← Category.assoc, a₁,
          ← Category.assoc, d₁])
  have k₂ : τ' ≫ lastSteps 2 = ρ ≫ stepsMap joinLast surjective_joinLast := he
    (by rw [Category.assoc, ← firstSteps_lastSteps, ← Category.assoc, c₂, cutSteps_last])
    (by rw [Category.assoc, joinLast_firstSteps, ← Category.assoc, e₂, Category.assoc,
      ← firstSteps_lastSteps, ← Category.assoc, b₂, cutSteps_last])
    (by rw [Category.assoc, ← joinLast_lastSteps, ← Category.assoc, k₃, Category.assoc,
      joinLast_lastSteps, ← Category.assoc, ← e₁, Category.assoc, joinFirst_convolveSteps,
      Category.assoc])
  have k₁ : τ ≫ lastSteps 2 = ρ ≫ lastSteps 2 := he
    (by rw [Category.assoc, ← firstSteps_lastSteps, ← Category.assoc, a₂, cutSteps_last])
    (by rw [Category.assoc, ← firstSteps_lastSteps, ← Category.assoc, e₂, Category.assoc,
      ← joinFirst_lastSteps, ← Category.assoc, b₁, cutSteps_last])
    (by rw [Category.assoc, ← joinLast_lastSteps, ← Category.assoc, ← c₁, Category.assoc,
      joinFirst_lastSteps, ← Category.assoc, k₂, Category.assoc, joinLast_lastSteps,
      Category.assoc])
  exact ⟨τ, τ', σ, σ', ρ, ⟨a₁, a₂⟩, ⟨c₁, c₂⟩, ⟨b₁, b₂⟩, ⟨d₁, d₂⟩, ⟨e₁, e₂⟩, k₁, k₂, k₃⟩

namespace StepPair

attribute [local instance] isStronglyCocartesian_fst isStronglyCocartesian_snd isHomLift_mul
  IsUniversal.isStronglyCocartesian_mul

variable {ℳ : Type u} [Category.{v} ℳ] {M : ℳ ⥤ FactorisationOperad.{w}} (hM : HasStepTuples M)
  {R : FactorisationOperad.{w}} {T : ℳ}

include hM in
/-- **The two products of three arrows** from an object over any operators. -/
theorem Associates.mul_eq {x y z u v s s' : ℳ} {p : StepPair M x y u} {q : StepPair M u z s}
    {p' : StepPair M y z v} {q' : StepPair M x v s'} {e : s ⟶ s'} (he : p.Associates q p' q' e)
    (τ : R ⟶ steps 3) {a : T ⟶ p.pair} {b : T ⟶ p'.pair} {l : T ⟶ q.pair} {r : T ⟶ q'.pair}
    (ha : M.IsHomLift (τ ≫ firstSteps 2) a) (hb : M.IsHomLift (τ ≫ lastSteps 2) b)
    (hl : M.IsHomLift (τ ≫ stepsMap joinFirst surjective_joinFirst) l)
    (hr : M.IsHomLift (τ ≫ stepsMap joinLast surjective_joinLast) r) (hab : a ≫ p.snd = b ≫ p'.fst)
    (l₁ : l ≫ q.fst = a ≫ p.mul) (l₂ : l ≫ q.snd = b ≫ p'.snd) (r₁ : r ≫ q'.fst = a ≫ p.fst)
    (r₂ : r ≫ q'.snd = b ≫ p'.mul) : l ≫ q.mul ≫ e = r ≫ q'.mul := by
  obtain ⟨Z, σ, hσ⟩ := hM.exists_lift τ (IsHomLift.domain_eq M (τ ≫ firstSteps 2) a)
  obtain ⟨a, ha', rfl⟩ := exists_fac hσ ha rfl
  obtain ⟨b, hb', rfl⟩ := exists_fac hσ hb rfl
  obtain ⟨l, hl', rfl⟩ := exists_fac hσ hl rfl
  obtain ⟨r, hr', rfl⟩ := exists_fac hσ hr rfl
  simp only [Category.assoc] at hab l₁ l₂ r₁ r₂ ⊢
  rw [he a b l r ha' hb' hl' hr'
    (eq_of_fac hσ (isHomLift_comp ha' p.isStronglyCocartesian_snd.toIsHomLift rfl)
      (isHomLift_comp hb' p'.isStronglyCocartesian_fst.toIsHomLift firstSteps_lastSteps) hab)
    (eq_of_fac hσ (isHomLift_comp hl' q.isStronglyCocartesian_fst.toIsHomLift rfl)
      (isHomLift_comp ha' p.isHomLift_mul joinFirst_firstSteps) l₁)
    (eq_of_fac hσ (isHomLift_comp hl' q.isStronglyCocartesian_snd.toIsHomLift rfl)
      (isHomLift_comp hb' p'.isStronglyCocartesian_snd.toIsHomLift joinFirst_lastSteps) l₂)
    (eq_of_fac hσ (isHomLift_comp hr' q'.isStronglyCocartesian_fst.toIsHomLift rfl)
      (isHomLift_comp ha' p.isStronglyCocartesian_fst.toIsHomLift joinLast_firstSteps) r₁)
    (eq_of_fac hσ (isHomLift_comp hr' q'.isStronglyCocartesian_snd.toIsHomLift rfl)
      (isHomLift_comp hb' p'.isHomLift_mul joinLast_lastSteps) r₂)]

variable {x : ℳ} (p : StepPair M x x x)

/-- The product of two arrows to an object with a product. -/
def IsProduct (g : R ⟶ steps 2) (φ ψ θ : T ⟶ x) : Prop :=
  ∃ h : T ⟶ p.pair, M.IsHomLift g h ∧ h ≫ p.fst = φ ∧ h ≫ p.snd = ψ ∧ h ≫ p.mul = θ

variable {p} {g g' : R ⟶ steps 2} {φ φ' φ'' ψ θ θ' : T ⟶ x} {s : x ⟶ x}

/-- Factors that are multiplied by maps. -/
theorem IsProduct.comp {f f' f'' : x ⟶ x} (h : p.IsProduct g φ ψ θ) (hf : p.Induces p f f' f'') :
    p.IsProduct g (φ ≫ f) (ψ ≫ f') (θ ≫ f'') := by
  obtain ⟨h, hh, rfl, rfl, rfl⟩ := h
  obtain ⟨i, hi, h₁, h₂, h₃⟩ := hf
  exact ⟨h ≫ i, isHomLift_comp hh hi (Category.comp_id _).symm, by simp [h₁], by simp [h₂],
    by simp [h₃]⟩

include hM

/-- Products are unique. -/
theorem IsProduct.unique (h : p.IsProduct g φ ψ θ) (h' : p.IsProduct g' φ ψ θ') (hg : g' = g) :
    θ = θ' := by
  subst hg
  obtain ⟨h, hh, h₁, h₂, rfl⟩ := h
  obtain ⟨h', hh', h₁', h₂', rfl⟩ := h'
  rw [hM.pair_ext p.fst p.snd g' (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)]

/-- Products exist. -/
theorem exists_isProduct (hφ : M.IsHomLift (g ≫ firstSteps 1) φ)
    (hψ : M.IsHomLift (g ≫ lastSteps 1) ψ) : ∃ θ, p.IsProduct g φ ψ θ := by
  obtain ⟨h, ⟨hh, h₁, h₂⟩, -⟩ := hM.existsUnique_pair p.fst p.snd g φ ψ
  exact ⟨_, h, hh, h₁, h₂, rfl⟩

/-- The product of universal arrows is universal. -/
theorem IsProduct.isStronglyCocartesian [p.IsUniversal] (h : p.IsProduct g φ ψ θ)
    (hφ : M.IsStronglyCocartesian (g ≫ firstSteps 1) φ)
    (hψ : M.IsStronglyCocartesian (g ≫ lastSteps 1) ψ) :
    M.IsStronglyCocartesian (g ≫ convolveSteps 1) θ := by
  obtain ⟨h, hh, rfl, rfl, rfl⟩ := h
  have := hM.isStronglyCocartesian_pair p.fst p.snd g h
  infer_instance

/-- **The brackets of a product of three arrows changed.** -/
theorem Associates.exists_isProduct (hs : p.Associates p p p s) {τ : R ⟶ steps 3}
    (hτ : τ ≫ stepsMap joinFirst surjective_joinFirst = g') (hτ' : τ ≫ firstSteps 2 = g)
    {β : T ⟶ x} (h : p.IsProduct g φ φ' β) (h' : p.IsProduct g' β φ'' θ) :
    ∃ γ, p.IsProduct (τ ≫ lastSteps 2) φ' φ'' γ ∧
      p.IsProduct (τ ≫ stepsMap joinLast surjective_joinLast) φ γ (θ ≫ s) := by
  subst hτ hτ'
  obtain ⟨a, ha, rfl, rfl, ha₀⟩ := h
  obtain ⟨l, hl, hl₁, rfl, rfl⟩ := h'
  obtain ⟨γ, b, hb, hb₁, hb₂, rfl⟩ := StepPair.exists_isProduct (p := p) (g := τ ≫ lastSteps 2) hM
    (isHomLift_comp ha p.isStronglyCocartesian_snd.toIsHomLift
      (by rw [Category.assoc, Category.assoc, firstSteps_lastSteps]))
    (isHomLift_comp hl p.isStronglyCocartesian_snd.toIsHomLift
      (by rw [Category.assoc, Category.assoc, joinFirst_lastSteps]))
  obtain ⟨θ', r, hr, hr₁, hr₂, rfl⟩ := StepPair.exists_isProduct (p := p)
    (g := τ ≫ stepsMap joinLast surjective_joinLast) hM
    (isHomLift_comp ha p.isStronglyCocartesian_fst.toIsHomLift
      (by rw [Category.assoc, Category.assoc, joinLast_firstSteps]))
    (isHomLift_comp hb p.isHomLift_mul
      (by rw [Category.assoc, Category.assoc, joinLast_lastSteps]))
  exact ⟨_, ⟨b, hb, hb₁, hb₂, rfl⟩, r, hr, hr₁, hr₂, by
    rw [Category.assoc, hs.mul_eq hM τ ha hb hl hr hb₁.symm (hl₁.trans ha₀.symm) hb₂.symm hr₁ hr₂]⟩

/-- **A product that is associative up to an automorphism** with which it commutes is
associative. -/
theorem eq_id_of_associates [p.IsUniversal] [IsIso s] (hs₀ : M.IsHomLift (𝟙 (steps 1)) s)
    (hs : p.Associates p p p s) (hl : p.Induces p s (𝟙 x) s) (hr : p.Induces p (𝟙 x) s s) :
    s = 𝟙 x := by
  obtain ⟨T, i, -, hi⟩ := hM.exists_tuple (fun _ : Fin 4 => x) fun _ =>
    IsHomLift.codomain_eq M (firstSteps 1) p.fst
  obtain ⟨τ, τ', σ, σ', ρ, ⟨a₁, a₂⟩, ⟨c₁, c₂⟩, ⟨b₁, b₂⟩, ⟨d₁, d₂⟩, ⟨e₁, e₂⟩, k₁, k₂, k₃⟩ :=
    exists_four_steps.{w}
  have hi' : ∀ (n : ℕ) (h : n < 3), M.IsStronglyCocartesian (cutSteps h ≫ lastSteps 1)
    (i ⟨n + 1, Nat.succ_lt_succ h⟩) := fun n h => cutSteps_last h ▸ hi _
  have hi₀ : M.IsStronglyCocartesian (cutSteps (Nat.succ_pos 2) ≫ firstSteps 1) (i 0) :=
    cutSteps_zero (Nat.succ_pos 2) ▸ hi 0
  obtain ⟨u, hu⟩ := StepPair.exists_isProduct (p := p) hM hi₀.toIsHomLift (hi' 0 _).toIsHomLift
  have hu' := hu.isStronglyCocartesian hM hi₀ (hi' 0 _)
  rw [← cutSteps_succ (N := 3) (by decide)] at hu'
  obtain ⟨v, hv⟩ := StepPair.exists_isProduct (p := p) hM hu'.toIsHomLift (hi' 1 _).toIsHomLift
  have hv' := hv.isStronglyCocartesian hM hu' (hi' 1 _)
  rw [← cutSteps_succ (N := 3) (by decide)] at hv'
  obtain ⟨z, hz⟩ := StepPair.exists_isProduct (p := p) hM hv'.toIsHomLift (hi' 2 _).toIsHomLift
  obtain ⟨γ, g₁, g₂⟩ := hs.exists_isProduct hM a₁ a₂ hv hz
  obtain ⟨δ, g₃, g₄⟩ := hs.exists_isProduct hM c₁ c₂ hu g₂
  obtain ⟨ε, q₁, q₂⟩ := hs.exists_isProduct hM b₁ b₂ hu hv
  obtain ⟨ζ, q₃, q₄⟩ := hs.exists_isProduct hM d₁ d₂ q₂ (Category.comp_id (i 3) ▸ hz.comp hl)
  obtain ⟨η, q₅, q₆⟩ := hs.exists_isProduct hM e₁ e₂ q₁ q₃
  obtain rfl := g₁.unique hM q₅ k₁.symm
  obtain rfl := g₃.unique hM q₆ k₂.symm
  have key := g₄.unique hM (Category.comp_id (i 0) ▸ q₄.comp hr) k₃.symm
  simp only [Category.assoc] at key
  have hss : M.IsHomLift (𝟙 (steps 1)) (s ≫ s) := isHomLift_comp hs₀ hs₀ (Category.comp_id _).symm
  have := eq_of_fac (hz.isStronglyCocartesian hM hv' (hi' 2 _)) hss
    (isHomLift_comp hs₀ hss (Category.comp_id _).symm) key
  rwa [← cancel_epi s, ← cancel_epi s, Category.comp_id, eq_comm]

end StepPair

end SatakeTheory
