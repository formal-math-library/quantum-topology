import Canon.Lemmas.MainEquivalence.ProjectiveLine.Symbol
import Mathlib.RingTheory.FiniteType

/-!
# Cohomology of a symbol on the projective line

The complex of a coherent sheaf on the cotangent bundle of the projective line over a Noetherian
ring has finitely generated homology.

## Main results

* `LineSheaf.FormMap.finite_homology`
* `LineSheaf.FormMap.finite_coker`
-/

noncomputable section

open Submodule

/-- Generators of a module over a ring with two generators `t` and `x`, up to multiples of `x`. -/
theorem Submodule.exists_fg_iSup_map_pow {S T Q : Type*} [CommRing S] [CommRing T] [Algebra S T]
    [AddCommGroup Q] [Module S Q] [Module T Q] [IsScalarTower S T Q] {t x : T}
    (h : Algebra.adjoin S {t, x} = ⊤) {τ : Module.End S Q} (hτ : ∀ y, τ y = t • y)
    {P : Submodule T Q} (hP : P.FG) :
    ∃ E : Submodule S Q, E.FG ∧ E ≤ P.restrictScalars S ∧
      ∀ y ∈ P, ∃ z ∈ P, y - x • z ∈ ⨆ k, E.map (τ ^ k) := by
  obtain ⟨s, hs⟩ := hP
  set E := span S (s : Set Q)
  have hE : E ≤ P.restrictScalars S := span_le.2 fun y hy => hs ▸ subset_span hy
  have hV : ∀ y ∈ ⨆ k, E.map (τ ^ k), t • y ∈ ⨆ k, E.map (τ ^ k) := fun y hy => by
    have h1 : (⨆ k, E.map (τ ^ k)).map τ ≤ ⨆ k, E.map (τ ^ k) := by
      rw [map_iSup]
      refine iSup_le fun k => ?_
      rw [← map_comp]
      exact (le_of_eq (by rw [pow_succ']; rfl)).trans (le_iSup (fun k => E.map (τ ^ k)) (k + 1))
    rw [← hτ]
    exact h1 ⟨y, hy, rfl⟩
  refine ⟨E, ⟨s, rfl⟩, hE, fun y hy => ?_⟩
  have key : ∀ a ∈ Algebra.adjoin S {t, x}, ∀ y ∈ P, (∃ z ∈ P, y - x • z ∈ ⨆ k, E.map (τ ^ k)) →
      ∃ z ∈ P, a • y - x • z ∈ ⨆ k, E.map (τ ^ k) := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rintro y hy ⟨z, hz, hyz⟩
      rcases ha with rfl | rfl
      · refine ⟨a • z, P.smul_mem _ hz, ?_⟩
        rw [smul_comm x a, ← smul_sub]
        exact hV _ hyz
      · exact ⟨y, hy, by rw [sub_self]; exact zero_mem _⟩
    | algebraMap c =>
      rintro y hy ⟨z, hz, hyz⟩
      refine ⟨algebraMap S T c • z, P.smul_mem _ hz, ?_⟩
      rw [smul_comm x, ← smul_sub, algebraMap_smul]
      exact Submodule.smul_mem _ _ hyz
    | add a b _ _ ha hb =>
      intro y hy h
      obtain ⟨z, hz, hyz⟩ := ha y hy h
      obtain ⟨w, hw, hyw⟩ := hb y hy h
      refine ⟨z + w, add_mem hz hw, ?_⟩
      rw [add_smul, smul_add, add_sub_add_comm]
      exact add_mem hyz hyw
    | mul a b _ _ ha hb =>
      intro y hy h
      rw [mul_smul]
      exact ha _ (P.smul_mem _ hy) (hb y hy h)
  rw [← hs] at hy
  induction hy using span_induction with
  | mem y hy =>
    exact ⟨0, zero_mem _, by
      rw [smul_zero, sub_zero]
      exact mem_iSup_of_mem 0 ⟨y, subset_span hy, rfl⟩⟩
  | zero => exact ⟨0, zero_mem _, by rw [smul_zero, sub_zero]; exact zero_mem _⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨z, hz, hyz⟩ := hy
    obtain ⟨w, hw, hyw⟩ := hy'
    refine ⟨z + w, add_mem hz hw, ?_⟩
    rw [smul_add, add_sub_add_comm]
    exact add_mem hyz hyw
  | smul a y hy hy' => exact key a (h ▸ Algebra.mem_top) y (hs ▸ hy) hy'

section Generators

variable {S T Q : Type*} [CommRing S] [IsNoetherianRing S] [CommRing T] [Algebra S T]
  [AddCommGroup Q] [Module S Q] [Module T Q] [IsScalarTower S T Q] [Module.Finite T Q] {t x : T}
  (h : Algebra.adjoin S {t, x} = ⊤) {τ σ : Module.End S Q} (hτ : ∀ y, τ y = t • y)
  (hσ : ∀ y, σ y = x • y)

include h hτ hσ

/-- The kernel of one of two generators is finitely generated under the other one. -/
theorem Submodule.exists_fg_ker (hK : ∀ y ∈ LinearMap.ker σ, τ y ∈ LinearMap.ker σ) :
    ∃ E : Submodule S (LinearMap.ker σ), E.FG ∧ ⨆ k, E.map ((τ.restrict hK) ^ k) = ⊤ := by
  classical
  have : Algebra.FiniteType S T := ⟨⟨{t, x}, by rw [Finset.coe_pair, h]⟩⟩
  have := Algebra.FiniteType.isNoetherianRing S T
  obtain ⟨E, hE, hEP, hP⟩ := exists_fg_iSup_map_pow h hτ
    (IsNoetherian.noetherian (LinearMap.ker (LinearMap.lsmul T Q x)))
  have hEσ : E ≤ LinearMap.ker σ := fun y hy => (hσ y).trans (hEP hy)
  have := Module.Finite.iff_fg.2 hE
  refine ⟨E.submoduleOf (LinearMap.ker σ), Module.Finite.iff_fg.1
    (Module.Finite.equiv (submoduleOfEquivOfLe hEσ).symm), ?_⟩
  refine map_injective_of_injective (LinearMap.ker σ).injective_subtype ?_
  rw [map_subtype_top, map_iSup]
  refine le_antisymm (iSup_le fun k => ?_) fun y hy => ?_
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · obtain ⟨z, hz, hyz⟩ := hP y ((hσ y).symm.trans hy)
    rw [show x • z = 0 from hz, sub_zero] at hyz
    refine (iSup_mono fun k => ?_ : ⨆ k, E.map (τ ^ k) ≤ _) hyz
    rintro _ ⟨e, he, rfl⟩
    exact ⟨_, ⟨⟨e, hEσ he⟩, he, rfl⟩, LinearMap.apply_end_pow (f := Submodule.subtype _) (b := τ)
      (fun _ => rfl) k _⟩

omit [IsNoetherianRing S] in
/-- The cokernel of one of two generators is finitely generated under the other one. -/
theorem Submodule.exists_fg_coker (hC : LinearMap.range σ ≤ (LinearMap.range σ).comap τ) :
    ∃ E : Submodule S (Q ⧸ LinearMap.range σ), E.FG ∧
      ⨆ k, E.map ((mapQ _ _ τ hC : Module.End S (Q ⧸ LinearMap.range σ)) ^ k) = ⊤ := by
  obtain ⟨E, hE, -, hP⟩ := exists_fg_iSup_map_pow h hτ (P := (⊤ : Submodule T Q))
    Module.Finite.fg_top
  refine ⟨E.map (mkQ _), hE.map _, eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨y, rfl⟩ := mkQ_surjective _ y
  obtain ⟨z, -, hyz⟩ := hP y trivial
  have h1 : mkQ (LinearMap.range σ) y = mkQ _ (y - x • z) := by
    rw [map_sub, eq_comm, sub_eq_self]
    exact (Quotient.mk_eq_zero _).2 ⟨z, hσ z⟩
  have h2 : (⨆ k, E.map (τ ^ k)).map (mkQ (LinearMap.range σ)) ≤ ⨆ k, (E.map (mkQ _)).map
      ((mapQ _ _ τ hC : Module.End S (Q ⧸ LinearMap.range σ)) ^ k) := by
    rw [map_iSup]
    refine iSup_mono fun k => ?_
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, (LinearMap.apply_end_pow (f := mkQ _) (fun _ => rfl) k e).symm⟩
  rw [h1]
  exact h2 ⟨_, hyz, rfl⟩

end Generators

namespace LineSheaf.FormMap

variable {S N₀ N₁ N : Type*} [CommRing S] [IsNoetherianRing S] [AddCommGroup N₀] [Module S N₀]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N] {L : LineSheaf S N₀ N₁ N}
  (ξ : L.FormMap) (hξ : ∀ y, ξ.op (L.coord y) = L.coord (ξ.op y))
  {T₀ T₁ : Type*} [CommRing T₀] [Algebra S T₀] [Module T₀ N₀] [IsScalarTower S T₀ N₀]
  [CommRing T₁] [Algebra S T₁] [Module T₁ N₁] [IsScalarTower S T₁ N₁]
  [Module.Finite T₀ N₀] [Module.Finite T₁ N₁] {t₀ x₀ : T₀} {t₁ x₁ : T₁}
  (h₀ : Algebra.adjoin S {t₀, x₀} = ⊤) (ht₀ : ∀ y, L.coord₀ y = t₀ • y)
  (hx₀ : ∀ y, ξ.op₀ y = x₀ • y)
  (h₁ : Algebra.adjoin S {t₁, x₁} = ⊤) (ht₁ : ∀ y, L.coord₁ y = t₁ • y)
  (hx₁ : ∀ y, ξ.op₁ y = x₁ • y)

include hξ ht₀ hx₀ ht₁ hx₁

omit [IsNoetherianRing S] [Module.Finite T₀ N₀] [Module.Finite T₁ N₁] [Algebra S T₀]
  [IsScalarTower S T₀ N₀] [Algebra S T₁] [IsScalarTower S T₁ N₁] in
theorem isSymbol : ξ.IsSymbol where
  op₀_coord₀ y := by rw [ht₀, hx₀, hx₀, ht₀, smul_comm]
  op₁_coord₁ y := by rw [ht₁, hx₁, hx₁, ht₁, smul_comm]
  op_coord := hξ

include h₀

omit [IsNoetherianRing S] [Module.Finite T₁ N₁] [Algebra S T₁] [IsScalarTower S T₁ N₁] in
/-- **Cohomology in the top degree** is finitely generated. -/
theorem finite_coker : Module.Finite S (N ⧸ LinearMap.range ξ.e) := by
  have h := ξ.isSymbol hξ ht₀ hx₀ ht₁ hx₁
  obtain ⟨F₀, hF₀, hF₀'⟩ := exists_fg_coker h₀ ht₀ hx₀ (by
    rintro _ ⟨x, rfl⟩
    exact ⟨L.coord₀ x, h.op₀_coord₀ x⟩)
  have hC := h.cokernel.finite_coker hF₀ hF₀'
  have h1 : LinearMap.range ξ.op ≤ LinearMap.range ξ.e := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(0, 0, -y), by simp⟩
  refine Module.Finite.of_surjective (liftQ (LinearMap.range h.cokernel.res₀ ⊔
    LinearMap.range h.cokernel.res₁) (factor h1) (sup_le ?_ ?_)) fun y => ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := mkQ_surjective _ x
    exact (Quotient.mk_eq_zero _).2 ⟨(x, 0, 0), by simp⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := mkQ_surjective _ x
    exact (Quotient.mk_eq_zero _).2 ⟨(0, -x, 0), by simp⟩
  · obtain ⟨y, rfl⟩ := mkQ_surjective _ y
    exact ⟨mkQ _ (mkQ _ y), rfl⟩

include h₁

/-- **Cohomology in the middle degree** is finitely generated. -/
theorem finite_homology : Module.Finite S (ξ.d.Homology ξ.e) := by
  have h := ξ.isSymbol hξ ht₀ hx₀ ht₁ hx₁
  obtain ⟨E₀, hE₀, hE₀'⟩ := exists_fg_ker h₀ ht₀ hx₀ fun y hy => by
    rw [LinearMap.mem_ker, h.op₀_coord₀, LinearMap.mem_ker.1 hy, map_zero]
  have hK := h.kernel.finite_coker hE₀ hE₀'
  obtain ⟨F₀, hF₀, hF₀'⟩ := exists_fg_coker h₀ ht₀ hx₀ (by
    rintro _ ⟨x, rfl⟩
    exact ⟨L.coord₀ x, h.op₀_coord₀ x⟩)
  obtain ⟨F₁, hF₁, hF₁'⟩ := exists_fg_coker h₁ ht₁ hx₁ (by
    rintro _ ⟨x, rfl⟩
    exact ⟨L.coord₁ x, h.op₁_coord₁ x⟩)
  have hC := h.cokernel.finite_ker hF₀ hF₀' hF₁ hF₁'
  -- the classes of kernel elements on the intersection
  let α : LinearMap.ker ξ.op →ₗ[S] ξ.d.Homology ξ.e :=
    (mkQ _).comp (((LinearMap.inr S N₀ (N₁ × N) ∘ₗ LinearMap.inr S N₁ N) ∘ₗ
      (LinearMap.ker ξ.op).subtype).codRestrict _ fun c => by
        rw [LinearMap.mem_ker, e_apply]
        simp)
  have hα : LinearMap.range h.kernel.res₀ ⊔ LinearMap.range h.kernel.res₁ ≤ LinearMap.ker α := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine (Quotient.mk_eq_zero _).2 ⟨(x.1, 0), ?_⟩
      show ξ.d (x.1, 0) = (0, 0, L.res₀ x.1)
      rw [d_apply, LinearMap.mem_ker.1 x.2, map_zero, map_zero, sub_zero]
    · rintro _ ⟨x, rfl⟩
      refine (Quotient.mk_eq_zero _).2 ⟨(0, -x.1), ?_⟩
      show ξ.d (0, -x.1) = (0, 0, L.res₁ x.1)
      rw [d_apply, map_neg, map_neg, LinearMap.mem_ker.1 x.2, map_zero, map_zero, neg_zero,
        zero_sub, neg_neg]
  -- the classes of the forms over the charts
  let β : ξ.d.Homology ξ.e →ₗ[S] LinearMap.ker (h.cokernel.res₀ ∘ₗ .fst S _ _ -
      h.cokernel.res₁ ∘ₗ .snd S _ _) :=
    liftQ _ (((mkQ _).prodMap ((mkQ _) ∘ₗ .fst S N₁ N) ∘ₗ (LinearMap.ker ξ.e).subtype).codRestrict _
      fun z => by
        have hz := LinearMap.mem_ker.1 z.2
        rw [e_apply] at hz
        refine (Quotient.mk_eq_zero _).2 ⟨z.1.2.2, ?_⟩
        rw [← sub_eq_zero, ← neg_eq_zero, ← hz]
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
        abel) (by
      rintro z ⟨x, hx⟩
      refine Subtype.ext (Prod.ext ((Quotient.mk_eq_zero _).2 ⟨x.1, ?_⟩)
        ((Quotient.mk_eq_zero _).2 ⟨x.2, ?_⟩))
      · exact congrArg Prod.fst hx
      · exact congrArg (fun z => z.2.1) hx)
  have := isNoetherian_of_range_eq_ker (liftQ _ α hα) β (by
    rw [range_liftQ]
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨c, rfl⟩
      exact Subtype.ext (Prod.ext (map_zero (mkQ _)) (map_zero (mkQ _)))
    · obtain ⟨z, rfl⟩ := mkQ_surjective _ y
      obtain ⟨a, ha⟩ : z.1.1 ∈ LinearMap.range ξ.op₀ := (Quotient.mk_eq_zero _).1
        (congrArg (fun w => w.1.1) (LinearMap.mem_ker.1 hy))
      obtain ⟨b, hb⟩ : z.1.2.1 ∈ LinearMap.range ξ.op₁ := (Quotient.mk_eq_zero _).1
        (congrArg (fun w => w.1.2) (LinearMap.mem_ker.1 hy))
      have hd : z.1 - ξ.d (a, b) = (0, 0, z.1.2.2 - (L.res₀ a - L.res₁ b)) :=
        Prod.ext (sub_eq_zero.2 ha.symm) (Prod.ext (sub_eq_zero.2 hb.symm) rfl)
      have hc : ξ.op (z.1.2.2 - (L.res₀ a - L.res₁ b)) = 0 := by
        have h1 := congrArg ξ.e hd
        rw [map_sub, LinearMap.mem_ker.1 z.2, ← LinearMap.comp_apply, ξ.e_comp_d,
          LinearMap.zero_apply, sub_zero, e_apply, map_zero, map_zero, map_zero, map_zero, zero_add,
          zero_sub, eq_comm, neg_eq_zero] at h1
        exact h1
      refine ⟨⟨_, hc⟩, (Submodule.Quotient.eq _).2 ⟨-(a, b), ?_⟩⟩
      rw [map_neg]
      show -ξ.d (a, b) = (0, 0, z.1.2.2 - (L.res₀ a - L.res₁ b)) - z.1
      rw [← hd, sub_sub_cancel_left])
  infer_instance

end LineSheaf.FormMap
