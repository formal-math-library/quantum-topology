/-
Monic twisted Alexander polynomials of a group cut along a free group.
-/
import Canon.Lemmas.GroupTheory.SchreierRank
import Canon.Lemmas.TwistedAlexander.Detection.MonicConditions
import Canon.Lemmas.TwistedAlexander.Detection.Retraction
import Canon.Lemmas.TwistedAlexander.Detection.Splitting
import Canon.Lemmas.TwistedAlexander.IndexCount

/-!
# Splittings with monic polynomials of full breadth

A group cut along a group `A` acts on the graph with vertices the cosets of the base and edges
those of the image of `A`; the universal property gives every function on the edges a potential.
Let the abelianised kernels of `A` onto finite groups `Q` be free of rank `|Q| x + k`, as for
surface groups, and `(x, k) = (N - 1, 1)` for a free group of rank `N`.  So if for every
surjection `α` onto a finite group some order of the twisted module has both extreme coefficients
units and breadth `|G| x + k div φ_α`, the two push-offs
satisfy the conditions of `TwistedAlexanderB.bijective_comp_of_isSolvable` at every homomorphism
of the base to a finite group that extends to the whole group.

* `TwistedAlexanderB.Detection.IsSplitting.exists_potential`: the potentials.
* `TwistedAlexanderB.Detection.IsSplitting.conditions`: the conditions.
* `TwistedAlexanderB.Detection.exists_rank_of_freeGroup`: the ranks for a free group.
-/

open scoped LaurentPolynomial

namespace TwistedAlexanderB.Detection

/-- The conditions for an isomorphic base and edge group. -/
private theorem conditions_of_comm {A A' B B' : Type} [Group A] [Group A'] [Group B] [Group B']
    (f' : A' →* B') (f : A →* B) (eA : A ≃* A') (eB : B ≃* B') (hf : ∀ a, f' (eA a) = eB (f a))
    (L' : Subgroup B')
    (h : f'.range ⊔ ⁅L', L'⁆ = ⊤ ∧ ⁅L', L'⁆.comap f' ≤ ⁅L'.comap f', L'.comap f'⁆) :
    f.range ⊔ ⁅L'.comap eB.toMonoidHom, L'.comap eB.toMonoidHom⁆ = ⊤ ∧
      ⁅L'.comap eB.toMonoidHom, L'.comap eB.toMonoidHom⁆.comap f ≤
        ⁅(L'.comap eB.toMonoidHom).comap f, (L'.comap eB.toMonoidHom).comap f⁆ := by
  obtain ⟨htop, hle⟩ := f'.sup_commutator_comp_mulEquiv eA L' h
  have hcomp : f'.comp eA.toMonoidHom = eB.toMonoidHom.comp f := MonoidHom.ext hf
  rw [hcomp] at htop hle
  have hL : (L'.comap eB.toMonoidHom).map eB.toMonoidHom = L' :=
    Subgroup.map_comap_eq_self_of_surjective eB.surjective L'
  have hC : ⁅L'.comap eB.toMonoidHom, L'.comap eB.toMonoidHom⁆ =
      ⁅L', L'⁆.comap eB.toMonoidHom := by
    conv_rhs => rw [← hL, ← Subgroup.map_commutator]
    exact (Subgroup.comap_map_eq_self_of_injective eB.injective _).symm
  refine ⟨Subgroup.map_injective (f := eB.toMonoidHom) eB.injective ?_, ?_⟩
  · rw [Subgroup.map_sup, Subgroup.map_commutator, hL, MonoidHom.map_range, htop,
      Subgroup.map_top_of_surjective eB.toMonoidHom eB.surjective]
  · rw [hC, Subgroup.comap_comap, Subgroup.comap_comap]
    exact hle

variable {π A B : Type} [Group π] [Group A] [Group B] {φ : π →* Multiplicative ℤ}
  {p m : A →* B} {j : B →* π} {t : π}

/-- **Potentials from the universal property.**  Every function on the cosets of `j (m A)` is the
difference of a function on the cosets of the base along `g ↦ g t`. -/
theorem IsSplitting.exists_potential (h : IsSplitting φ p m j t) (C : Type) [AddCommGroup C]
    (F : π ⧸ (j.comp m).range → C) :
    ∃ P : π ⧸ j.range → C, ∀ g : π,
      P ((g * t : π) : π ⧸ j.range) - P (g : π ⧸ j.range) = F g := by
  let β : B →* Equiv.Perm (π × C) :=
    MonoidHom.mk' (fun b => (Equiv.mulRight (j b)⁻¹).prodCongr (Equiv.refl C)) fun a b =>
      Equiv.ext fun x => Prod.ext (by simp [mul_assoc]) rfl
  let T : Equiv.Perm (π × C) :=
    { toFun := fun x => (x.1 * t⁻¹, x.2 - F (x.1 * t⁻¹ : π))
      invFun := fun x => (x.1 * t, x.2 + F (x.1 : π))
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  obtain ⟨Ψ, ⟨hj, ht⟩, -⟩ := h.lift β T fun a => Equiv.ext fun ⟨x, c⟩ => by
    have hF : F ((x * t * (j (p a))⁻¹ * t⁻¹ : π) : π ⧸ (j.comp m).range) = F (x : π) := by
      refine congrArg F (QuotientGroup.eq.2 ⟨a, ?_⟩)
      rw [MonoidHom.comp_apply, ← h.conj]
      simp [mul_assoc]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, β, T, MonoidHom.mk'_apply,
      Equiv.prodCongr_apply, Equiv.coe_mulRight, Equiv.coe_refl, Prod.map_apply, id_eq,
      Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hF, add_sub_cancel_right]
    rw [← h.conj]
    simp [mul_assoc]
  let S : Subgroup π :=
    { carrier := {x | ∀ y : π × C, (Ψ x y).1 = y.1 * x⁻¹}
      mul_mem' := fun {a b} ha hb y => by
        rw [map_mul, Equiv.Perm.mul_apply, ha, hb, mul_inv_rev, mul_assoc]
      one_mem' := fun y => by simp
      inv_mem' := fun {a} ha y => by
        have h1 := ha (Ψ a⁻¹ y)
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h1
        rw [inv_inv, h1, inv_mul_cancel_right] }
  have hS : ∀ x, x ∈ S := fun x => by
    have hle : j.range ⊔ Subgroup.zpowers t ≤ S := by
      refine sup_le ?_ (Subgroup.zpowers_le.2 fun y => by rw [ht]; rfl)
      rintro _ ⟨b, rfl⟩ y
      rw [show Ψ (j b) = β b from DFunLike.congr_fun hj b]
      rfl
    exact hle (h.range_sup_zpowers.ge (Subgroup.mem_top x))
  let P : π → C := fun g => (Ψ g⁻¹ (1, 0)).2
  have hP : ∀ g, Ψ g⁻¹ (1, 0) = (g, P g) := fun g =>
    Prod.ext (by rw [hS g⁻¹ (1, 0), inv_inv, one_mul]) rfl
  have hb : ∀ g b, P (g * j b) = P g := fun g b => by
    show (Ψ (g * j b)⁻¹ (1, 0)).2 = _
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, hP, ← map_inv j,
      show Ψ (j b⁻¹) = β b⁻¹ from DFunLike.congr_fun hj b⁻¹]
    rfl
  refine ⟨Quotient.lift P fun a b hab => ?_, fun g => ?_⟩
  · obtain ⟨c, hc⟩ := (QuotientGroup.leftRel_apply (s := j.range)).1 hab
    rw [← hb a c, hc, mul_inv_cancel_left]
  · show (Ψ (g * t)⁻¹ (1, 0)).2 - P g = F g
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, hP, map_inv, ht]
    exact add_sub_cancel_left _ _

/-- The class of a splitting is primitive. -/
private theorem divisibility_eq_one (h : IsSplitting φ p m j t) : φ.divisibility = 1 := by
  have hφ : φ ≠ 1 := fun h1 => by
    have h2 := h.map_t
    rw [h1, MonoidHom.one_apply] at h2
    exact absurd (congrArg Multiplicative.toAdd h2) (by simp)
  unfold MonoidHom.divisibility
  rw [if_neg hφ]
  refine (sSup_rootSet_eq_iff hφ 1).2 ⟨fun x => one_dvd _, fun k hk => ?_⟩
  have h1 : intVal φ t = 1 := by rw [intVal, h.map_t]; rfl
  have h2 := hk t
  rw [h1] at h2
  exact Int.natCast_dvd_natCast.1 h2

/-- **The conditions from monic polynomials of full breadth** (Friedl–Vidussi, Proposition
3.2).  The numbers `x` and `k` are those of the rank `|Q| x + k` of the abelianised kernels of
the edge group, as for a surface group, and of the breadth `|G| x + k div φ_α`. -/
theorem IsSplitting.conditions (h : IsSplitting φ p m j t) [Group.FG B]
    (hp : Function.Injective p) (hm : Function.Injective m) (x k : ℤ)
    (hA : ∀ (Q : Type) [Group Q] [Finite Q] (γ : A →* Q), Function.Surjective γ →
      ∃ r : ℕ, (r : ℤ) = Nat.card Q * x + k ∧
        Nonempty (Additive (Abelianization γ.ker) ≃+ (Fin r → ℤ)))
    (hΔ : ∀ (G : Type) [Group G] [Finite G] (α : π →* G), Function.Surjective α →
      ∃ Δ : ℤ[T;T⁻¹],
        Module.IsOrderB ℤ[T;T⁻¹] (groupHomology (Rep.of (regularRep ℤ φ α)) 1) Δ ∧
        Δ.IsMonic ∧ (LaurentPolynomial.invert Δ).IsMonic ∧
        WithBot.map (Nat.cast : ℕ → ℤ) Δ.breadth =
          ((Nat.card G * x + k * (φ.comp α.ker.subtype).divisibility : ℤ) : WithBot ℤ))
    (H : Type) [Group H] [Finite H] (β : B →* H) (g : H)
    (hg : ∀ a, g * β (p a) * g⁻¹ = β (m a)) :
    (p.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
      ⁅β.ker, β.ker⁆.comap p ≤ ⁅β.ker.comap p, β.ker.comap p⁆) ∧
    (m.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
      ⁅β.ker, β.ker⁆.comap m ≤ ⁅β.ker.comap m, β.ker.comap m⁆) := by
  classical
  obtain ⟨Ψ, ⟨hΨj, -⟩, -⟩ := h.lift β g hg
  let α := Ψ.rangeRestrict
  have hα : Function.Surjective α := Ψ.rangeRestrict_surjective
  have hj := h.injective hp hm
  have hjm : Function.Injective (j.comp m) := hj.comp hm
  -- the graph
  set A' := (j.comp m).range
  set B' := j.range
  have hconj : ∀ a ∈ A', t⁻¹ * a * t ∈ B' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨p a, by rw [MonoidHom.comp_apply, ← h.conj]; simp [mul_assoc]⟩
  have hle : A' ≤ B' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨m a, rfl⟩
  let D : EdgeData A' B' := ⟨t, hle, hconj⟩
  let s : π ⧸ A' → π ⧸ B' := Quotient.lift (fun g => (g : π ⧸ B')) fun a b hab =>
    QuotientGroup.eq.2 (hle (QuotientGroup.leftRel_apply.1 hab))
  let e' : π ⧸ A' → π ⧸ B' := Quotient.lift (fun g => ((g * t : π) : π ⧸ B')) fun a b hab =>
    QuotientGroup.eq.2 (by
      simpa [mul_assoc] using hconj _ (QuotientGroup.leftRel_apply.1 hab))
  have hs : ∀ (x : π) e, s (x • e) = x • s e := fun x e => Quotient.inductionOn e fun _ => rfl
  have ht : ∀ (x : π) e, e' (x • e) = x • e' e := fun x e =>
    Quotient.inductionOn e fun y => congrArg QuotientGroup.mk (mul_assoc x y t)
  have hpot : ∀ (C : Type) [AddCommGroup C] (F : π ⧸ A' → C),
      ∃ P : π ⧸ B' → C, ∀ e, P (e' e) - P (s e) = F e := fun C _ F => by
    obtain ⟨P, hP⟩ := h.exists_potential C F
    exact ⟨P, fun e => Quotient.inductionOn e hP⟩
  have hconn : ∀ U : Set (π ⧸ B'), (∀ e, s e ∈ U ↔ e' e ∈ U) → ∀ v ∈ U, ∀ w, w ∈ U := by
    intro U hU v
    let S : Subgroup π :=
      { carrier := {x | ∀ y : π, ((y : π ⧸ B') ∈ U ↔ ((y * x : π) : π ⧸ B') ∈ U)}
        mul_mem' := fun {a b} ha hb y => by rw [← mul_assoc]; exact (ha y).trans (hb _)
        one_mem' := fun y => by rw [mul_one]
        inv_mem' := fun {a} ha y => by simpa using (ha (y * a⁻¹)).symm }
    have hS : ∀ x, x ∈ S := fun x => by
      have hle' : j.range ⊔ Subgroup.zpowers t ≤ S := by
        refine sup_le (fun b hb y => ?_) (Subgroup.zpowers_le.2 fun y => hU (y : π ⧸ A'))
        rw [QuotientGroup.mk_mul_of_mem y hb]
      exact hle' (h.range_sup_zpowers.ge (Subgroup.mem_top x))
    refine Quotient.inductionOn v fun a ha w => Quotient.inductionOn w fun b => ?_
    have h1 := (hS (a⁻¹ * b) a).1 ha
    rwa [mul_inv_cancel_left] at h1
  have hV : ∀ v w : π ⧸ B', ∃ x : π, x • v = w := MulAction.exists_smul_eq π
  have hE : ∀ v w : π ⧸ A', ∃ x : π, x • v = w := MulAction.exists_smul_eq π
  let e₀ : π ⧸ A' := ((1 : π) : π ⧸ A')
  have hA₀ : A' = MulAction.stabilizer π e₀ := (MulAction.stabilizer_quotient A').symm
  have hB : B' = MulAction.stabilizer π (s e₀) := (MulAction.stabilizer_quotient B').symm
  have hτ : D.τ • s e₀ = e' e₀ := by
    show ((t * 1 : π) : π ⧸ B') = ((1 * t : π) : π ⧸ B')
    rw [one_mul, mul_one]
  have hφB : B' ≤ φ.ker := by
    rintro _ ⟨b, rfl⟩
    exact h.map_base b
  -- the polynomial
  obtain ⟨Δ, hord, hmon, hinv, hbr⟩ := hΔ _ α hα
  have hΔ0 : Δ ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk, -⟩ := hmon
    rw [LaurentPolynomial.degree_zero] at hk
    exact WithBot.bot_ne_coe hk
  have hR := map_eq_map_of_isOrderB φ α s e' hs ht hpot hconn hV hE e₀ hA₀ hB hφB hord hΔ0
  have hkerφ := map_ker_eq_map_stabilizer φ α s e' D hs ht hconn hE e₀ hB hτ h.map_t hφB hα hR
  let eB : B ≃* B' := MonoidHom.ofInjective hj
  have : Group.FG B' := Group.fg_range j
  -- the rank of the edge covers
  let eA : A ≃* A' := MonoidHom.ofInjective hjm
  let γ := (α.comp A'.subtype).rangeRestrict.comp eA.toMonoidHom
  obtain ⟨r, hr, ⟨a⟩⟩ := hA _ γ ((α.comp A'.subtype).rangeRestrict_surjective.comp eA.surjective)
  have hγ : γ.ker.map eA.toMonoidHom = (α.comp A'.subtype).ker := by
    rw [← (α.comp A'.subtype).ker_rangeRestrict, ← MonoidHom.comap_ker]
    exact Subgroup.map_comap_eq_self_of_surjective (f := eA.toMonoidHom) eA.surjective _
  let c : Additive (Abelianization (α.comp A'.subtype).ker) ≃+ (Fin r → ℤ) :=
    (MulEquiv.toAdditive ((eA.subgroupMap γ.ker).trans
      (MulEquiv.subgroupCongr hγ)).abelianizationCongr).symm.trans a
  have hcard : Nat.card (α.comp A'.subtype).range = Nat.card (B'.map α) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, hR]
  rw [hcard] at hr
  have hφ : φ ≠ 1 := fun h1 => by
    have h2 := h.map_t
    rw [h1, MonoidHom.one_apply] at h2
    exact absurd (congrArg Multiplicative.toAdd h2) (by simp)
  have hcount := card_map_ker_mul_divisibility φ hφ α hα
  rw [hkerφ, divisibility_eq_one h, mul_one] at hcount
  have hidx := Subgroup.card_mul_index (B'.map α)
  have hb : Δ.breadth = (((B'.map α).index * r : ℕ) : WithBot ℕ) := by
    have hdiv : (φ.comp α.ker.subtype).divisibility = (B'.map α).index :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos (hcount.trans hidx.symm)
    refine WithBot.map_injective Nat.cast_injective (hbr.trans ?_)
    show _ = (((((B'.map α).index * r : ℕ)) : ℤ) : WithBot ℤ)
    refine congrArg _ ?_
    rw [hdiv, ← hidx]
    push_cast
    linear_combination -((B'.map α).index : ℤ) * hr
  obtain ⟨htop, hbot⟩ := conditions_of_isMonic φ α s e' D hs ht hpot hconn hV hE e₀ hA₀ hB hτ
    h.map_t hφB hα hord c hb
  have hL : (α.comp B'.subtype).ker.comap eB.toMonoidHom = β.ker := by
    ext b
    have hcoe : ((α (eB b : π)) : H) = β b := DFunLike.congr_fun hΨj b
    show α (eB b : π) = 1 ↔ β b = 1
    rw [← hcoe, OneMemClass.coe_eq_one]
  rw [← hL]
  refine ⟨conditions_of_comm D.conjHom p eA eB (fun a => Subtype.ext ?_) _ (hbot hinv),
    conditions_of_comm (Subgroup.inclusion D.le) m eA eB (fun a => Subtype.ext rfl) _
      (htop hmon)⟩
  show t⁻¹ * j (m a) * t = j (p a)
  rw [← h.conj]
  simp [mul_assoc]

/-- The abelianised kernels of a free group have the rank that the conditions need. -/
theorem exists_rank_of_freeGroup {N : ℕ} (e : FreeGroup (Fin N) ≃* A) (Q : Type) [Group Q]
    [Finite Q] (γ : A →* Q) (hγ : Function.Surjective γ) :
    ∃ r : ℕ, (r : ℤ) = Nat.card Q * ((N : ℤ) - 1) + 1 ∧
      Nonempty (Additive (Abelianization γ.ker) ≃+ (Fin r → ℤ)) := by
  obtain ⟨r, hr, ⟨a⟩⟩ :=
    exists_addEquiv_abelianization_ker_freeGroup (γ.comp e.toMonoidHom) (hγ.comp e.surjective)
  have hmap : (γ.comp e.toMonoidHom).ker.map e.toMonoidHom = γ.ker := by
    rw [← MonoidHom.comap_ker, Subgroup.map_comap_eq_self_of_surjective e.surjective]
  refine ⟨r, ?_, ⟨(MulEquiv.toAdditive ((e.subgroupMap _).trans
    (MulEquiv.subgroupCongr hmap)).abelianizationCongr).symm.trans a⟩⟩
  zify at hr
  linear_combination hr

end TwistedAlexanderB.Detection
