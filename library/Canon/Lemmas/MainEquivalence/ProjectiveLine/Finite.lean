import Canon.Lemmas.MainEquivalence.ProjectiveLine.Flip
import Canon.Lemmas.MainEquivalence.ProjectiveLine.PowerSpan
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Cohomology of coherent sheaves on the projective line

A sheaf on the projective line over a Noetherian ring, given by its sections over the charts with
coordinates `t` and `1 / t`, has finitely generated cohomology if the sections over the two charts
are finitely generated over the polynomials in `t` and in `1 / t`.

## Main results

* `LineSheaf.finite_ker`
* `LineSheaf.finite_coker`
-/

noncomputable section

open Submodule

namespace LineSheaf

variable {S N₀ N₁ N : Type*} [CommRing S] [AddCommGroup N₀] [Module S N₀]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N] (L : LineSheaf S N₀ N₁ N)

variable {E₀ : Submodule S N₀} {E₁ : Submodule S N₁}

/-- Sections over the second chart have poles of bounded order along the first one. -/
theorem exists_pow_coord_mem (h₀ : ⨆ k, E₀.map (L.coord₀ ^ k) = ⊤) (hE₁ : E₁.FG)
    (h₁ : ⨆ k, E₁.map (L.coord₁ ^ k) = ⊤) :
    ∃ M, ∀ b, ∃ m, ∀ k, m ≤ k →
      (L.coord ^ k) (L.res₁ b) ∈ (powerSpan L.coord₀ E₀ (k + M)).map L.res₀ := by
  let V : ℕ → Submodule S N₁ := fun M =>
    { carrier := {b | ∃ m, ∀ k, m ≤ k →
        (L.coord ^ k) (L.res₁ b) ∈ (powerSpan L.coord₀ E₀ (k + M)).map L.res₀}
      zero_mem' := ⟨0, fun k _ => by rw [map_zero, map_zero]; exact zero_mem _⟩
      add_mem' := fun ⟨m, hm⟩ ⟨m', hm'⟩ => ⟨max m m', fun k hk => by
        rw [map_add L.res₁, map_add (L.coord ^ k)]
        exact add_mem (hm k (by omega)) (hm' k (by omega))⟩
      smul_mem' := fun c _ ⟨m, hm⟩ => ⟨m, fun k hk => by
        rw [map_smul, map_smul]
        exact Submodule.smul_mem _ c (hm k hk)⟩ }
  have hV : Monotone V := fun M M' h b ⟨m, hm⟩ => ⟨m, fun k hk =>
    Submodule.map_mono ((powerSpan L.coord₀ E₀).monotone (by omega)) (hm k hk)⟩
  have hV' : ∀ b, ∃ M, b ∈ V M := fun b => by
    obtain ⟨i, x, hx⟩ := L.exists_res₀ (L.res₁ b)
    obtain ⟨M, hM⟩ := exists_mem_powerSpan h₀ x
    refine ⟨M, i, fun k hk => ⟨(L.coord₀ ^ (k - i)) x,
      (powerSpan L.coord₀ E₀).monotone (by omega) (pow_apply_mem_powerSpan hM (k - i)), ?_⟩⟩
    rw [L.res₀_pow_coord₀, hx, ← LinearEquiv.mul_apply, ← pow_add, Nat.sub_add_cancel hk]
  obtain ⟨s, hs⟩ := hE₁
  choose M hM using hV'
  have h2 : E₁ ≤ V (s.sup M) := by
    rw [← hs, Submodule.span_le]
    exact fun b hb => hV (Finset.le_sup hb) (hM b)
  have h3 : ∀ b ∈ V (s.sup M), L.coord₁ b ∈ V (s.sup M) := by
    rintro b ⟨m, hm⟩
    refine ⟨m + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    rw [pow_succ, LinearEquiv.mul_apply, L.coord_res₁]
    exact Submodule.map_mono ((powerSpan L.coord₀ E₀).monotone (by omega)) (hm k (by omega))
  refine ⟨s.sup M, fun b => ?_⟩
  have h4 : ⨆ k, E₁.map (L.coord₁ ^ k) ≤ V (s.sup M) := by
    refine iSup_le fun k => ?_
    rintro _ ⟨b, hb, rfl⟩
    induction k with
    | zero => exact h2 hb
    | succ k ih =>
      rw [pow_succ']
      exact h3 _ ih
  exact h4 (h₁ ▸ trivial)

variable [IsNoetherianRing S]

/-- Sections over the first chart that extend to the second one have bounded degree. -/
theorem exists_comap_le_powerSpan (hE₀ : E₀.FG) (h₀ : ⨆ k, E₀.map (L.coord₀ ^ k) = ⊤) (hE₁ : E₁.FG)
    (h₁ : ⨆ k, E₁.map (L.coord₁ ^ k) = ⊤) :
    ∃ k, (LinearMap.range L.res₁).comap L.res₀ ≤ powerSpan L.coord₀ E₀ k := by
  obtain ⟨m, hm⟩ := exists_forall_mem_powerSpan (τ := L.coord₀) hE₀
  obtain ⟨M, hM⟩ := L.exists_pow_coord_mem h₀ hE₁ h₁
  refine ⟨m + M, fun a ha => ?_⟩
  obtain ⟨b, hb⟩ := ha
  obtain ⟨p, hp⟩ := hM b
  obtain ⟨a', ha', hba⟩ := hp p le_rfl
  rw [hb, ← L.res₀_pow_coord₀, ← sub_eq_zero, ← map_sub] at hba
  obtain ⟨i, hi⟩ := L.exists_coord₀ _ hba
  rw [map_sub, sub_eq_zero] at hi
  obtain ⟨k, hk⟩ := exists_mem_powerSpan h₀ a
  induction k with
  | zero => exact (powerSpan L.coord₀ E₀).monotone (Nat.zero_le _) hk
  | succ k ih =>
    rcases le_or_gt (k + 1) (m + M) with h | h
    · exact (powerSpan L.coord₀ E₀).monotone h hk
    · refine ih (hm k (by omega) a hk (i + p) ?_)
      rw [pow_add, Module.End.mul_apply, ← hi]
      exact (powerSpan L.coord₀ E₀).monotone (by omega) (pow_apply_mem_powerSpan ha' i)

/-- **Global sections** of a coherent sheaf on the projective line are finitely generated. -/
theorem finite_ker (hE₀ : E₀.FG) (h₀ : ⨆ k, E₀.map (L.coord₀ ^ k) = ⊤) (hE₁ : E₁.FG)
    (h₁ : ⨆ k, E₁.map (L.coord₁ ^ k) = ⊤) :
    Module.Finite S (LinearMap.ker (L.res₀ ∘ₗ .fst S N₀ N₁ - L.res₁ ∘ₗ .snd S N₀ N₁)) := by
  obtain ⟨k, hk⟩ := L.exists_comap_le_powerSpan hE₀ h₀ hE₁ h₁
  obtain ⟨l, hl⟩ := L.flip.exists_comap_le_powerSpan hE₁ h₁ hE₀ h₀
  have := Module.Finite.iff_fg.2 ((fg_powerSpan (τ := L.coord₀) hE₀ k).prod
    (fg_powerSpan (τ := L.coord₁) hE₁ l))
  refine Module.Finite.of_injective (Submodule.inclusion (fun x hx => ?_ :
    LinearMap.ker (L.res₀ ∘ₗ .fst S N₀ N₁ - L.res₁ ∘ₗ .snd S N₀ N₁) ≤
      (powerSpan L.coord₀ E₀ k).prod (powerSpan L.coord₁ E₁ l))) (Submodule.inclusion_injective _)
  have hx' : L.res₀ x.1 = L.res₁ x.2 := sub_eq_zero.1 hx
  exact ⟨hk ⟨x.2, hx'.symm⟩, hl ⟨x.1, hx'⟩⟩

omit [IsNoetherianRing S] in
/-- **The first cohomology** of a coherent sheaf on the projective line is finitely generated. -/
theorem finite_coker (hE₀ : E₀.FG) (h₀ : ⨆ k, E₀.map (L.coord₀ ^ k) = ⊤) :
    Module.Finite S (N ⧸ (LinearMap.range L.res₀ ⊔ LinearMap.range L.res₁)) := by
  let U := LinearMap.range L.res₀ ⊔ LinearMap.range L.res₁
  -- the classes of `t ^ (- k) e`, with `e` in `E₀`
  let f : ℕ → N₀ →ₗ[S] N ⧸ U := fun k => U.mkQ ∘ₗ ((L.coord ^ k).symm.toLinearMap ∘ₗ L.res₀)
  have hf : ∀ x, ∃ m, ∀ k, m ≤ k → f k x = 0 := fun x => by
    obtain ⟨i, y, hy⟩ := L.exists_res₁ (L.res₀ x)
    refine ⟨i, fun k hk => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right
      ⟨(L.coord₁ ^ (k - i)) y, (L.coord ^ k).injective ?_⟩)⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, ← hy,
      ← L.pow_coord_res₁ (k - i) y, ← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hk]
  obtain ⟨s, hs⟩ := hE₀
  choose m hm using hf
  have h2 : ∀ k, s.sup m ≤ k → ∀ e ∈ E₀, f k e = 0 := fun k hk => by
    have : E₀ ≤ LinearMap.ker (f k) := by
      rw [← hs, Submodule.span_le]
      exact fun x hx => hm x k ((Finset.le_sup hx).trans hk)
    exact fun e he => this he
  have h3 : (⨆ k : Fin (s.sup m), E₀.map (f k)).FG :=
    Submodule.fg_iSup _ fun k => Submodule.FG.map _ ⟨s, hs⟩
  refine ⟨?_⟩
  convert h3
  rw [eq_comm, eq_top_iff]
  rintro y -
  obtain ⟨y, rfl⟩ := U.mkQ_surjective y
  obtain ⟨i, x, hx⟩ := L.exists_res₀ y
  have h4 : (⨆ k, E₀.map (L.coord₀ ^ k)).map (f i) ≤ ⨆ k : Fin (s.sup m), E₀.map (f k) := by
    rw [Submodule.map_iSup]
    refine iSup_le fun k => ?_
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    rcases le_or_gt i k with h | h
    · have h0 : f i ((L.coord₀ ^ k) e) = 0 := by
        refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left
          ⟨(L.coord₀ ^ (k - i)) e, (L.coord ^ i).injective ?_⟩)
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
          ← L.res₀_pow_coord₀, ← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' h]
      rw [h0]
      exact zero_mem _
    · have h0 : f i ((L.coord₀ ^ k) e) = f (i - k) e := by
        refine congrArg U.mkQ ((L.coord ^ i).injective ?_)
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, L.res₀_pow_coord₀]
        rw [show L.coord ^ i = L.coord ^ k * L.coord ^ (i - k) by
          rw [← pow_add, Nat.add_sub_cancel' h.le]]
        exact congrArg (L.coord ^ k) ((L.coord ^ (i - k)).apply_symm_apply _).symm
      rw [h0]
      rcases lt_or_ge (i - k) (s.sup m) with h | h
      · exact Submodule.mem_iSup_of_mem (⟨i - k, h⟩ : Fin (s.sup m)) ⟨e, he, rfl⟩
      · rw [h2 _ h e he]
        exact zero_mem _
  refine h4 ⟨x, h₀ ▸ trivial, congrArg U.mkQ ((L.coord ^ i).injective ?_)⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hx]

end LineSheaf
