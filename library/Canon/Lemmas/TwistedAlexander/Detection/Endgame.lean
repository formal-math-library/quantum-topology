/-
Residual finiteness turns isomorphisms on finite solvable quotients into isomorphisms.
-/
import Canon.Lemmas.TwistedAlexander.Detection.Retraction
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# The endgame

Let `p m : A → B` have `A` residually `2`, let `B` lie in a residually finite group in which `p`
and `m` are conjugate, and let the two conditions hold at the kernel of every homomorphism of `B`
to a finite group in which `p` and `m` are conjugate.  Let `p` have a retraction `r : B → A` and,
for every such homomorphism `b₀`, let its restriction to the preimage of the kernel have one,
`r'`.  They agree, as maps to a residually `2` group are determined by `p`.  So an element of the
kernel of `r` dies under `b₀`, and `p` is bijective.  For free `A` the retractions exist.

* `TwistedAlexanderB.Detection.bijective_of_leftInverse`, `bijective_of_residuallyFinite`
-/

namespace TwistedAlexanderB.Detection

variable {A B π : Type} [Group A] [Group B] [Group π] [Group.FG B] [Group.ResiduallyFinite π]

/-- **The endgame.**  If the two conditions hold at all homomorphisms to finite groups in which
`p` and `m` are conjugate, these are conjugate in a residually finite group, and `p` has
retractions on all these covers, then `p` is bijective. -/
theorem bijective_of_leftInverse (p m : A →* B)
    (hA : ∀ a : A, a ≠ 1 → ∃ (P : Type) (_ : Group P) (_ : Finite P) (σ : A →* P),
      IsPGroup 2 P ∧ σ a ≠ 1)
    (h : ∀ (H : Type) [Group H] [Finite H] (β : B →* H) (g : H),
      (∀ a, g * β (p a) * g⁻¹ = β (m a)) →
        (p.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap p ≤ ⁅β.ker.comap p, β.ker.comap p⁆) ∧
        (m.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap m ≤ ⁅β.ker.comap m, β.ker.comap m⁆))
    (ι : B →* π) (hι : Function.Injective ι) (t : π)
    (hconj : ∀ a, t * ι (p a) * t⁻¹ = ι (m a))
    {r : B →* A} (hr : r.comp p = MonoidHom.id A)
    (hret : ∀ (Q : Type) [Group Q] [Finite Q] (b₀ : B →* Q) (g₀ : Q),
      (∀ a, g₀ * b₀ (p a) * g₀⁻¹ = b₀ (m a)) →
        ∃ r' : b₀.ker →* b₀.ker.comap p, r'.comp (p.subgroupComap b₀.ker) = MonoidHom.id _) :
    Function.Bijective p := by
  have hrp : ∀ a, r (p a) = a := DFunLike.congr_fun hr
  refine ⟨Function.LeftInverse.injective hrp, fun b => ⟨r b, ?_⟩⟩
  refine (mul_inv_eq_one.1 (hι (?_ : ι (b * (p (r b))⁻¹) = ι 1))).symm
  rw [map_one]
  set x := b * (p (r b))⁻¹
  have hx : r x = 1 := by simp [x, hrp]
  refine Group.eq_one_iff_forall_finiteIndexNormalSubroup _ fun H => ?_
  -- the finite quotient seen on `B`
  let N := H.toSubgroup
  let b₀ : B →* π ⧸ N := (QuotientGroup.mk' N).comp ι
  have h₀ : ∀ a, (t : π ⧸ N) * b₀ (p a) * (t : π ⧸ N)⁻¹ = b₀ (m a) := fun a => by
    show _ = QuotientGroup.mk' N (ι (m a))
    rw [← hconj]
    simp [b₀]
  have hm : ∀ a : b₀.ker.comap p, m a ∈ b₀.ker := fun a => by
    rw [MonoidHom.mem_ker, ← h₀, show b₀ (p a) = 1 from a.2, mul_one, mul_inv_cancel]
  let p' := p.subgroupComap b₀.ker
  let m' : b₀.ker.comap p →* b₀.ker := (m.comp (b₀.ker.comap p).subtype).codRestrict _ hm
  have h' := fun (S : Type) (_ : Group S) (_ : Finite S) (β : b₀.ker →* S) (g : S) =>
    TwistedAlexanderB.conditions_restrict_ker p m h b₀ (t : π ⧸ N) h₀ m' (fun _ => rfl) β g
  have hbij' : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S],
      Function.Bijective fun β : b₀.ker →* S => β.comp p' := fun S _ _ _ =>
    (TwistedAlexanderB.bijective_comp_of_isSolvable p' m' h' S).1
  obtain ⟨r', hr'⟩ := hret _ b₀ (t : π ⧸ N) h₀
  have hrr' : r.comp b₀.ker.subtype = (b₀.ker.comap p).subtype.comp r' :=
    eq_of_comp_eq p' hbij' hA (MonoidHom.ext fun a =>
      (hrp a.1).trans (congrArg Subtype.val (DFunLike.congr_fun hr' a)).symm)
  -- the image of `A` and the kernel generate
  have hgen : x ∈ p.range ⊔ ⁅b₀.ker, b₀.ker⁆ := (h _ b₀ (t : π ⧸ N) h₀).1.1 ▸ Subgroup.mem_top x
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at hgen
  obtain ⟨_, ⟨a, rfl⟩, c, hc, hac⟩ := hgen
  have hc' : c ∈ b₀.ker := Subgroup.commutator_le_self _ hc
  have hrc : r c ∈ b₀.ker.comap p := by
    have h1 := DFunLike.congr_fun hrr' ⟨c, hc'⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at h1
    exact h1 ▸ (r' ⟨c, hc'⟩).2
  have ha : a ∈ b₀.ker.comap p := by
    rw [← hac, map_mul, hrp] at hx
    rw [mul_eq_one_iff_eq_inv.1 hx]
    exact inv_mem hrc
  show ι x ∈ N
  rw [← QuotientGroup.eq_one_iff, ← hac]
  exact b₀.ker.mul_mem ha hc'

variable [IsFreeGroup A] [Group.FG A]

/-- One of the two inclusions is bijective. -/
private theorem bijective_left (p m : A →* B)
    (h : ∀ (H : Type) [Group H] [Finite H] (β : B →* H) (g : H),
      (∀ a, g * β (p a) * g⁻¹ = β (m a)) →
        (p.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap p ≤ ⁅β.ker.comap p, β.ker.comap p⁆) ∧
        (m.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap m ≤ ⁅β.ker.comap m, β.ker.comap m⁆))
    (ι : B →* π) (hι : Function.Injective ι) (t : π)
    (hconj : ∀ a, t * ι (p a) * t⁻¹ = ι (m a)) : Function.Bijective p := by
  obtain ⟨k, ⟨e⟩⟩ := exists_mulEquiv_freeGroup_fin A
  have hbij : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S],
      Function.Bijective fun β : B →* S => β.comp p := fun S _ _ _ =>
    (TwistedAlexanderB.bijective_comp_of_isSolvable p m h S).1
  obtain ⟨r, hr⟩ := exists_leftInverse_of_isSolvable p hbij (fun S _ _ _ β =>
    (TwistedAlexanderB.sup_commutator_eq_top_of_isSolvable p m h β).1) e
  refine bijective_of_leftInverse p m (fun a ha => exists_isPGroup_apply_ne_one 2 ha) h ι hι t
    hconj hr fun Q _ _ b₀ g₀ h₀ => ?_
  have hm : ∀ a : b₀.ker.comap p, m a ∈ b₀.ker := fun a => by
    rw [MonoidHom.mem_ker, ← h₀, show b₀ (p a) = 1 from a.2, mul_one, mul_inv_cancel]
  let p' := p.subgroupComap b₀.ker
  let m' : b₀.ker.comap p →* b₀.ker := (m.comp (b₀.ker.comap p).subtype).codRestrict _ hm
  have h' := fun (S : Type) (_ : Group S) (_ : Finite S) (β : b₀.ker →* S) (g : S) =>
    TwistedAlexanderB.conditions_restrict_ker p m h b₀ g₀ h₀ m' (fun _ => rfl) β g
  have : (b₀.ker.comap p).FiniteIndex := by rw [MonoidHom.comap_ker]; infer_instance
  obtain ⟨k', ⟨e'⟩⟩ := exists_mulEquiv_freeGroup_fin (b₀.ker.comap p)
  exact exists_leftInverse_of_isSolvable p' (fun S _ _ _ =>
    (TwistedAlexanderB.bijective_comp_of_isSolvable p' m' h' S).1) (fun S _ _ _ β =>
    (TwistedAlexanderB.sup_commutator_eq_top_of_isSolvable p' m' h' β).1) e'

/-- **The endgame for a free group.**  If the two conditions hold at all homomorphisms to finite groups in which
`p` and `m` are conjugate, and these are conjugate in a residually finite group, then `p` and `m`
are bijective. -/
theorem bijective_of_residuallyFinite (p m : A →* B)
    (h : ∀ (H : Type) [Group H] [Finite H] (β : B →* H) (g : H),
      (∀ a, g * β (p a) * g⁻¹ = β (m a)) →
        (p.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap p ≤ ⁅β.ker.comap p, β.ker.comap p⁆) ∧
        (m.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧
          ⁅β.ker, β.ker⁆.comap m ≤ ⁅β.ker.comap m, β.ker.comap m⁆))
    (ι : B →* π) (hι : Function.Injective ι) (t : π)
    (hconj : ∀ a, t * ι (p a) * t⁻¹ = ι (m a)) : Function.Bijective p ∧ Function.Bijective m :=
  ⟨bijective_left p m h ι hι t hconj,
    bijective_left m p (fun H _ _ β g hg => (h H β g⁻¹ fun a => by rw [← hg a]; group).symm)
      ι hι t⁻¹ fun a => by rw [← hconj a]; group⟩

end TwistedAlexanderB.Detection
