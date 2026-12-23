/-
Centred families from polarised centred blocks.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Duality
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Lefschetz
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Refine
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Weights

/-!
# Centred families from polarised blocks

A space with weights and a non-degenerate form pairing opposite weights is cut by idempotents
into blocks, each centred at some weight and polarised.  Then every complete family of self-adjoint
idempotents commuting with the operators is refined by a centred family, and beneath each of them
the centres are symmetric.

## Main definitions and results

* `QuantumGroup.PositivityRoute.IsSelfDual`, `QuantumGroup.PositivityRoute.IsPolarizedBlock`
* `QuantumGroup.PositivityRoute.exists_blockRefinement`
* `QuantumGroup.PositivityRoute.exists_symmetric_family`
-/

open Finset Module

namespace QuantumGroup.PositivityRoute

variable {V S : Type*} [AddCommGroup V] [Module ℝ V]

/-- The weights span and are bounded, and the form is symmetric, non-degenerate, pairs opposite
weights only and makes the operators self-adjoint. -/
structure IsSelfDual (T : S → End ℝ V) (G : ℤ → Submodule ℝ V)
    (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  iSup_eq_top : ⨆ y, G y = ⊤
  bounded : ∃ N : ℕ, ∀ y : ℤ, (N : ℤ) < |y| → G y = ⊥
  symm : ∀ x y, P x y = P y x
  nondegenerate : ∀ x, (∀ y, P x y = 0) → x = 0
  self_adjoint : ∀ s x y, P (T s x) y = P x (T s y)
  orthogonal : ∀ a b, a + b ≠ 0 → ∀ x ∈ G a, ∀ y ∈ G b, P x y = 0

/-- The block cut out by `π` is centred at `z` for the operator `T s₀` and polarised by `B`. -/
structure IsPolarizedBlock (T : S → End ℝ V) (s₀ : S) (G : ℤ → Submodule ℝ V) (π : End ℝ V)
    (z : ℤ) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  map_mem : ∀ y, ∀ x ∈ G y, T s₀ x ∈ G (y + 2)
  injective_pow : ∀ k : ℕ, ∀ x ∈ G (z - k), π x = x → (T s₀ ^ k) x = 0 → x = 0
  surjective_pow : ∀ k : ℕ, ∀ y ∈ G (z + k), π y = y →
    ∃ x ∈ G (z - k), π x = x ∧ (T s₀ ^ k) x = y
  symm : ∀ x y, π x = x → π y = y → B x y = B y x
  self_adjoint : ∀ s x y, π x = x → π y = y → B (T s x) y = B x (T s y)
  orthogonal : ∀ a b, a + b ≠ 2 * z → ∀ x ∈ G a, ∀ y ∈ G b, π x = x → π y = y → B x y = 0
  anisotropic : ∀ k : ℕ, ∀ x ∈ G (z - k), π x = x → (T s₀ ^ (k + 1)) x = 0 →
    B x ((T s₀ ^ k) x) = 0 → x = 0

/-- A form that is anisotropic on the primitive vectors of a centred space is non-degenerate. -/
theorem IsCentred.nondegenerate_of_anisotropic {c : End ℝ V} {G : ℤ → Submodule ℝ V}
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (h : IsCentred c G) (hsa : ∀ x y, B (c x) y = B x (c y))
    (horth : ∀ a b, a + b ≠ 0 → ∀ x ∈ G a, ∀ y ∈ G b, B x y = 0)
    (haniso : ∀ k : ℕ, ∀ x ∈ G (-k), (c ^ (k + 1)) x = 0 → B x ((c ^ k) x) = 0 → x = 0)
    (hsymm : ∀ x y, B x y = B y x) (x : V) (hx : ∀ y, B x y = 0) : x = 0 := by
  classical
  obtain ⟨N, hN⟩ := h.bounded
  have htop : ∀ k : ℕ, N < k → ∀ x ∈ G k, x = 0 := fun k hk x hx => by
    obtain ⟨w, hw, rfl⟩ := h.surjective_pow k x hx
    rw [hN k hk, Submodule.mem_bot] at hw
    rw [hw, map_zero]
  have hhom : ∀ (n : ℕ) (a : ℤ), (N : ℤ) < a + 2 * n → ∀ x ∈ G a, (∀ y, B x y = 0) → x = 0 := by
    intro n
    induction n with
    | zero =>
      intro a ha x hx _
      exact htop a.toNat (by omega) x (by rwa [Int.toNat_of_nonneg (by omega)])
    | succ n ih =>
      intro a ha x hx hrad
      have hcx : c x = 0 :=
        ih (a + 2) (by omega) _ (h.map_mem a x hx) fun y => by rw [hsa]; exact hrad _
      obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg a
      · obtain ⟨w, hw, hwx⟩ := h.surjective_pow k x hx
        have hw0 : w = 0 := haniso k w hw (by rw [pow_succ', Module.End.mul_apply, hwx, hcx])
          (by rw [hwx, hsymm]; exact hrad w)
        rw [← hwx, hw0, map_zero]
      · rcases k with _ | k
        · refine haniso 0 x hx (by simpa using hcx) (hrad _)
        · refine h.injective_pow (k + 1) x hx ?_
          rw [pow_succ, Module.End.mul_apply, hcx, map_zero]
  obtain ⟨w, hw⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' G x).1
    (h.iSup_eq_top.symm ▸ Submodule.mem_top)
  have hcomp : ∀ a, (w a : V) = 0 := by
    intro a
    refine hhom ((N : ℤ) + 1 - a).toNat a (by omega) _ (w a).2 fun y => ?_
    have hy : y ∈ ⨆ b, G b := h.iSup_eq_top.symm ▸ Submodule.mem_top
    induction hy using Submodule.iSup_induction' with
    | zero => exact map_zero _
    | add y y' _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    | mem b y hy =>
      by_cases hab : a + b = 0
      · have hxy := hx y
        rw [← hw, DFinsupp.sum, map_sum, LinearMap.sum_apply] at hxy
        rwa [Finset.sum_eq_single a (fun t _ hta => horth t b (by omega) _ (w t).2 y hy)
          (fun ha => by rw [DFinsupp.notMem_support_iff.1 ha]; simp)] at hxy
      · exact horth a b hab _ (w a).2 y hy
  rw [← hw]
  exact Finset.sum_eq_zero fun a _ => hcomp a

variable {T : S → End ℝ V} {s₀ : S} {G : ℤ → Submodule ℝ V} {P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
  {π : End ℝ V} {z : ℤ} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- The weights of a block, counted from its centre. -/
def blockWeights (G : ℤ → Submodule ℝ V) (π : End ℝ V) (z : ℤ) (y : ℤ) :
    Submodule ℝ (LinearMap.range π) :=
  (G (z + y)).comap (LinearMap.range π).subtype

/-- The restriction of an operator commuting with `π` to the block. -/
noncomputable def blockMap (π f : End ℝ V) : End ℝ (LinearMap.range π) :=
  (π ∘ₗ f ∘ₗ (LinearMap.range π).subtype).codRestrict _ fun _ => LinearMap.mem_range_self π _

theorem apply_of_mem_range (hπ : IsIdempotentElem π) (x : LinearMap.range π) :
    π (x : V) = x := by
  obtain ⟨y, hy⟩ := x.2
  rw [← hy]
  exact LinearMap.congr_fun hπ.eq y

theorem coe_blockMap (hπ : IsIdempotentElem π) (hπ0 : π ∈ degreeMaps T G 0) (s : S)
    (x : LinearMap.range π) : (blockMap π (T s) x : V) = T s x := by
  change π (T s x) = T s x
  rw [hπ0.1, apply_of_mem_range hπ]

theorem coe_blockMap_pow (hπ : IsIdempotentElem π) (hπ0 : π ∈ degreeMaps T G 0) (s : S) (k : ℕ)
    (x : LinearMap.range π) : ((blockMap π (T s) ^ k) x : V) = (T s ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, coe_blockMap hπ hπ0, ih]

theorem IsPolarizedBlock.isCentred (hB : IsPolarizedBlock T s₀ G π z B) (hsup : ⨆ y, G y = ⊤)
    (hbdd : ∃ N : ℕ, ∀ y : ℤ, (N : ℤ) < |y| → G y = ⊥) (hπ : IsIdempotentElem π)
    (hπ0 : π ∈ degreeMaps T G 0) :
    IsCentred (blockMap π (T s₀)) (blockWeights G π z) where
  iSup_eq_top := by
    have key : ∀ v : V, ∃ w : LinearMap.range π, w ∈ ⨆ y, blockWeights G π z y ∧ (w : V) = π v := by
      intro v
      have hv : v ∈ ⨆ y, G y := hsup.symm ▸ Submodule.mem_top
      induction hv using Submodule.iSup_induction' with
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ h₁ h₂ =>
        obtain ⟨w, hw, hwa⟩ := h₁
        obtain ⟨w', hw', hwb⟩ := h₂
        exact ⟨w + w', add_mem hw hw', by simp [hwa, hwb]⟩
      | mem y x hx =>
        refine ⟨⟨π x, LinearMap.mem_range_self π x⟩, Submodule.mem_iSup_of_mem (y - z) ?_, rfl⟩
        simpa [blockWeights] using hπ0.2 y x hx
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨w, hw, hwx⟩ := key x
    rwa [Subtype.ext (hwx.trans (apply_of_mem_range hπ x))] at hw
  map_mem y x hx := by
    change (blockMap π (T s₀) x : V) ∈ G (z + (y + 2))
    rw [coe_blockMap hπ hπ0, ← add_assoc]
    exact hB.map_mem _ _ hx
  injective_pow k x hx h0 := Subtype.ext (hB.injective_pow k _
    (by simpa [blockWeights, sub_eq_add_neg] using hx)
    (apply_of_mem_range hπ x) (by rw [← coe_blockMap_pow hπ hπ0, h0]; rfl))
  surjective_pow k y hy := by
    obtain ⟨x, hx, hπx, hxy⟩ := hB.surjective_pow k _ hy (apply_of_mem_range hπ y)
    refine ⟨⟨x, x, hπx⟩, by simpa [blockWeights, sub_eq_add_neg] using hx, Subtype.ext ?_⟩
    rw [coe_blockMap_pow hπ hπ0]
    exact hxy
  bounded := by
    obtain ⟨N, hN⟩ := hbdd
    refine ⟨N + z.natAbs, fun k hk => ?_⟩
    rw [blockWeights, hN _ (by have := neg_le_abs (z + -(k : ℤ)); omega), Submodule.comap_bot,
      Submodule.ker_subtype]

theorem IsPolarizedBlock.isPolarization (hB : IsPolarizedBlock T s₀ G π z B)
    (hsup : ⨆ y, G y = ⊤) (hbdd : ∃ N : ℕ, ∀ y : ℤ, (N : ℤ) < |y| → G y = ⊥)
    (hπ : IsIdempotentElem π) (hπ0 : π ∈ degreeMaps T G 0) :
    IsPolarization (blockMap π (T s₀)) (blockWeights G π z)
      (B.compl₁₂ (LinearMap.range π).subtype (LinearMap.range π).subtype) := by
  have hsa : ∀ x y : LinearMap.range π, B (blockMap π (T s₀) x : V) y =
      B (x : V) (blockMap π (T s₀) y : V) := fun x y => by
    rw [coe_blockMap hπ hπ0, coe_blockMap hπ hπ0]
    exact hB.self_adjoint s₀ _ _ (apply_of_mem_range hπ x) (apply_of_mem_range hπ y)
  have horth : ∀ a b, a + b ≠ 0 → ∀ x ∈ blockWeights G π z a, ∀ y ∈ blockWeights G π z b,
      B (x : V) y = 0 := fun a b hab x hx y hy =>
    hB.orthogonal _ _ (by omega) _ hx _ hy (apply_of_mem_range hπ x) (apply_of_mem_range hπ y)
  have haniso : ∀ k : ℕ, ∀ x ∈ blockWeights G π z (-k), (blockMap π (T s₀) ^ (k + 1)) x = 0 →
      B (x : V) ((blockMap π (T s₀) ^ k) x : V) = 0 → x = 0 := fun k x hx h1 h2 => by
    refine Subtype.ext (hB.anisotropic k _ (by simpa [blockWeights, sub_eq_add_neg] using hx)
      (apply_of_mem_range hπ x) (by rw [← coe_blockMap_pow hπ hπ0, h1]; rfl) ?_)
    rwa [← coe_blockMap_pow hπ hπ0]
  have hsymm : ∀ x y : LinearMap.range π, B (x : V) y = B (y : V) x := fun x y =>
    hB.symm _ _ (apply_of_mem_range hπ x) (apply_of_mem_range hπ y)
  exact ⟨hsymm, hsa, horth,
    (hB.isCentred hsup hbdd hπ hπ0).nondegenerate_of_anisotropic hsa horth haniso hsymm, haniso⟩

variable [FiniteDimensional ℝ V]

/-- Polarised centred blocks are refined by a centred family. -/
theorem exists_blockRefinement {J : Type} [Fintype J] [DecidableEq J]
    (π : J → End ℝ V) (z : J → ℤ)
    (B : J → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hπ : CompleteOrthogonalIdempotents π)
    (hπ0 : ∀ a, π a ∈ degreeMaps T G 0) (hB : ∀ a, IsPolarizedBlock T s₀ G (π a) (z a) (B a))
    (hsup : ⨆ y, G y = ⊤) (hbdd : ∃ N : ℕ, ∀ y : ℤ, (N : ℤ) < |y| → G y = ⊥) :
    ∃ (κ : Type) (_ : Fintype κ) (q : κ → J) (e : κ → End ℝ V),
      IsCentredFamily (degreeMaps T G) e (z ∘ q) ∧ CompleteOrthogonalIdempotents e ∧
        (∀ i, e i ≠ 0) ∧ ∀ a, ∑ i with q i = a, e i = π a := by
  classical
  have hfix : ∀ a x, π a (π a x) = π a x := fun a x => LinearMap.congr_fun (hπ.idem a).eq x
  have hcen := fun a => (hB a).isCentred hsup hbdd (hπ.idem a) (hπ0 a)
  have hpol := fun a => (hB a).isPolarization hsup hbdd (hπ.idem a) (hπ0 a)
  have hT : ∀ a (s : S) (x y : LinearMap.range (π a)),
      B a (blockMap (π a) (T s) x : V) y = B a (x : V) (blockMap (π a) (T s) y : V) :=
    fun a s x y => by
      rw [coe_blockMap (hπ.idem a) (hπ0 a), coe_blockMap (hπ.idem a) (hπ0 a)]
      exact (hB a).self_adjoint s _ _ (apply_of_mem_range (hπ.idem a) x)
        (apply_of_mem_range (hπ.idem a) y)
  let φ : ∀ (a b : J), End ℝ V → (LinearMap.range (π b) →ₗ[ℝ] LinearMap.range (π a)) := fun a b x =>
    (π a ∘ₗ x ∘ₗ (LinearMap.range (π b)).subtype).codRestrict _ fun _ =>
      LinearMap.mem_range_self (π a) _
  have hφapp : ∀ a b x v, (φ a b x v : V) = π a (x v) := fun _ _ _ _ => rfl
  have hφT : ∀ a b δ, ∀ x ∈ degreeMaps T G δ, ∀ s v,
      φ a b x (blockMap (π b) (T s) v) = blockMap (π a) (T s) (φ a b x v) :=
    fun a b δ x hx s v => Subtype.ext (by
      rw [coe_blockMap (hπ.idem a) (hπ0 a), hφapp, hφapp, coe_blockMap (hπ.idem b) (hπ0 b), hx.1,
        (hπ0 a).1])
  have hφdeg : ∀ a b δ, ∀ x ∈ degreeMaps T G δ, ∀ y, ∀ v ∈ blockWeights G (π b) (z b) y,
      φ a b x v ∈ blockWeights G (π a) (z a) (y + (δ + z b - z a)) := fun a b δ x hx y v hv => by
    change π a (x (v : V)) ∈ G (z a + (y + (δ + z b - z a)))
    have := (hπ0 a).2 _ _ (hx.2 _ _ hv)
    rw [show z a + (y + (δ + z b - z a)) = z b + y + δ + 0 by ring]
    exact this
  have hvan : ∀ a b δ, δ < z a - z b → ∀ x ∈ degreeMaps T G δ, π a * x * π b = 0 := by
    intro a b δ hδ x hx
    have h0 := (hcen b).eq_zero_of_lowering (hcen a) (φ a b x) (hφT a b δ x hx s₀)
      (m := z a - z b - δ) (by omega) fun y v hv => by
        convert hφdeg a b δ x hx y v hv using 2
        ring
    refine LinearMap.ext fun v => ?_
    have := congrArg Subtype.val (LinearMap.congr_fun h0 ⟨π b v, LinearMap.mem_range_self _ v⟩)
    simpa [φ] using this
  have hquasi : ∀ a b, ∀ x ∈ degreeMaps T G (z a - z b), π a * x * π b = x →
      ∃ y ∈ degreeMaps T G (z b - z a), x * y * x = x := by
    intro a b x hx hfx
    obtain ⟨χ, -, hχT, hχG, hχ⟩ := exists_quasiInverse (hcen b) (hpol b) (hpol a)
      (fun s => blockMap (π b) (T s)) (fun s => blockMap (π a) (T s)) (hT b) (hT a) (φ a b x)
      (hφT a b _ x hx s₀) (hφT a b _ x hx) fun y v hv => by
        convert hφdeg a b _ x hx y v hv using 2
        ring
    let y : End ℝ V := (LinearMap.range (π b)).subtype ∘ₗ χ ∘ₗ (π a).rangeRestrict
    refine ⟨y, ⟨fun s v => ?_, fun t v hv => ?_⟩, LinearMap.ext fun v => ?_⟩
    · have hr : (π a).rangeRestrict (T s v) = blockMap (π a) (T s) ((π a).rangeRestrict v) :=
        Subtype.ext (by
          rw [coe_blockMap (hπ.idem a) (hπ0 a)]
          exact (hπ0 a).1 s v)
      change ((χ ((π a).rangeRestrict (T s v))) : V) = T s (χ ((π a).rangeRestrict v))
      rw [hr, hχT, coe_blockMap (hπ.idem b) (hπ0 b)]
    · have hmem : (π a).rangeRestrict v ∈ blockWeights G (π a) (z a) (t - z a) := by
        simpa [blockWeights] using (hπ0 a).2 t v hv
      have := hχG _ _ hmem
      change ((χ ((π a).rangeRestrict v)) : V) ∈ G (t + (z b - z a))
      rw [show t + (z b - z a) = z b + (t - z a) by ring]
      exact this
    · have hxa : ∀ v, π a (x v) = x v := fun v => by
        rw [← hfx]
        exact hfix a _
      have hxb : ∀ v, x (π b v) = x v := fun v => by
        conv_lhs => rw [← hfx]
        conv_rhs => rw [← hfx]
        exact congrArg (fun t => π a (x t)) (hfix b v)
      have := congrArg Subtype.val (hχ ((π b).rangeRestrict v))
      rw [hφapp, hφapp, LinearMap.codRestrict_apply, hxa, hxa, hxb] at this
      rw [← this]
      simp only [Module.End.mul_apply, y, LinearMap.comp_apply, Submodule.subtype_apply]
      congr 3
      refine Subtype.ext ?_
      change π a (x v) = π a (x (π b v))
      rw [hxb]
  exact exists_refinement π z hπ hπ0 hvan hquasi

/-- Complete self-adjoint idempotents are refined by centred families with symmetric centres
beneath each of them. -/
theorem exists_symmetric_family {J : Type} [Fintype J] (π : J → End ℝ V) (z : J → ℤ)
    (B : J → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hπ : CompleteOrthogonalIdempotents π)
    (hπ0 : ∀ a, π a ∈ degreeMaps T G 0) (hB : ∀ a, IsPolarizedBlock T s₀ G (π a) (z a) (B a))
    (hd : IsSelfDual T G P) {W : Type} [Fintype W] [DecidableEq W] (ω : W → End ℝ V)
    (hω : CompleteOrthogonalIdempotents ω) (hω0 : ∀ w, ω w ∈ degreeMaps T G 0)
    (hωP : ∀ w x y, P (ω w x) y = P x (ω w y)) :
    ∃ (κ : Type) (_ : Fintype κ) (p : κ → W) (zg : κ → ℤ) (g : κ → End ℝ V),
      IsCentredFamily (degreeMaps T G) g zg ∧ CompleteOrthogonalIdempotents g ∧ (∀ k, g k ≠ 0) ∧
        (∀ w, ∑ k with p k = w, g k = ω w) ∧ HasSymmetricCentres (degreeMaps T G) g zg p := by
  classical
  have hfix : ∀ a x, π a (π a x) = π a x := fun a x => LinearMap.congr_fun (hπ.idem a).eq x
  have hcen := fun a => (hB a).isCentred hd.iSup_eq_top hd.bounded (hπ.idem a) (hπ0 a)
  have hpol := fun a => (hB a).isPolarization hd.iSup_eq_top hd.bounded (hπ.idem a) (hπ0 a)
  have hT : ∀ a (s : S) (x y : LinearMap.range (π a)),
      B a (blockMap (π a) (T s) x : V) y = B a (x : V) (blockMap (π a) (T s) y : V) :=
    fun a s x y => by
      rw [coe_blockMap (hπ.idem a) (hπ0 a), coe_blockMap (hπ.idem a) (hπ0 a)]
      exact (hB a).self_adjoint s _ _ (apply_of_mem_range (hπ.idem a) x)
        (apply_of_mem_range (hπ.idem a) y)
  obtain ⟨ι, _, q, e, he, hec, hne, hes⟩ :=
    exists_blockRefinement π z B hπ hπ0 hB hd.iSup_eq_top hd.bounded
  obtain ⟨κ, _, p, r, g, hg, hgc, hgne, hgs, hgcopy⟩ := he.exists_corners hec hω hω0
  have hadj : ∀ f : End ℝ V, ∃ f' : End ℝ V, ∀ x y, P (f' x) y = P x (f y) :=
    fun f => exists_adjoint hd.nondegenerate P f
  choose θ₀ hθ₀ using hadj
  have hext : ∀ f f' : End ℝ V, (∀ x y, P (f x) y = P (f' x) y) → f = f' := fun f f' hff =>
    LinearMap.ext fun x => sub_eq_zero.1 (hd.nondegenerate _ fun y => by simp [hff])
  let θ : End ℝ V →ₗ[ℝ] End ℝ V :=
    { toFun := θ₀
      map_add' := fun f f' => hext _ _ fun x y => by simp [hθ₀]
      map_smul' := fun t f => hext _ _ fun x y => by simp [hθ₀] }
  have hθ : ∀ f x y, P (θ f x) y = P x (f y) := hθ₀
  have hθmul : ∀ f f', θ (f * f') = θ f' * θ f := fun f f' => hext _ _ fun x y => by
    simp [hθ]
  have hθinv : ∀ f, θ (θ f) = f := fun f => hext _ _ fun x y => by
    rw [hθ, hd.symm, hθ, hd.symm]
  have hθmem : ∀ δ, ∀ f ∈ degreeMaps T G δ, θ f ∈ degreeMaps T G δ := fun δ f hf => by
    refine ⟨fun s x => sub_eq_zero.1 (hd.nondegenerate _ fun y => ?_), fun a x hx => ?_⟩
    · rw [map_sub, LinearMap.sub_apply, hθ, hd.self_adjoint, ← hf.1, ← hθ, ← hd.self_adjoint,
        sub_self]
    · refine mem_weight_of_orthogonal hd.iSup_eq_top hd.nondegenerate hd.orthogonal
        fun b hab y hy => ?_
      rw [hθ]
      exact hd.orthogonal a _ (by omega) x hx _ (hf.2 b y hy)
  refine ⟨κ, inferInstance, p, (z ∘ q) ∘ r, g, hg, hgc, hgne, hgs,
    he.hasSymmetricCentres_of_dual hne hθmul hθinv hθmem (fun a => ?_) p r g ω hg hgc.ortho hgs
      (fun w => hext _ _ fun x y => by rw [hθ, hωP]) hgne hgcopy⟩
  set j := q a with hj
  have hπe : π j * e a = e a := by
    rw [← hes j, sum_mul, sum_eq_single a (fun b _ hba => hec.ortho hba)
      (fun ha => absurd (by simp [hj]) ha), (hec.idem a).eq]
  have heπ : e a * π j = e a := by
    rw [← hes j, mul_sum, sum_eq_single a (fun b _ hba => hec.ortho (Ne.symm hba))
      (fun ha => absurd (by simp [hj]) ha), (hec.idem a).eq]
  have heπv : ∀ v, π j (e a v) = e a v := fun v => LinearMap.congr_fun hπe v
  have hsplit : π j * (∑ b with z (q b) = z j, e b) = π j := by
    rw [← hes j, sum_mul]
    refine sum_congr rfl fun c hc => ?_
    rw [mul_sum, sum_eq_single c (fun b _ hbc => hec.ortho (Ne.symm hbc))
      (fun hc' => absurd (by simp [(mem_filter.1 hc).2]) hc'), (hec.idem c).eq]
  obtain ⟨u, hu⟩ := exists_adjoint hd.nondegenerate ((B j).compl₁₂ (π j) (π j)) LinearMap.id
  have hu' : ∀ x y, P (u x) y = B j (π j x) (π j y) := hu
  obtain ⟨ψ, hψ⟩ := exists_adjoint (hpol j).nondegenerate P (LinearMap.range (π j)).subtype
  have hψ' : ∀ x (y : LinearMap.range (π j)), B j (ψ x : V) y = P x y := hψ
  refine ⟨u, ⟨fun s x => sub_eq_zero.1 (hd.nondegenerate _ fun y => ?_), fun t x hx => ?_⟩,
    (LinearMap.range (π j)).subtype ∘ₗ ψ, ⟨fun s x => ?_, fun t x hx => ?_⟩, fun h0 => ?_, ?_, ?_⟩
  · rw [map_sub, LinearMap.sub_apply, hd.self_adjoint, hu', hu', (hπ0 j).1, (hπ0 j).1,
      (hB j).self_adjoint s _ _ (hfix j x) (hfix j y), sub_self]
  · refine mem_weight_of_orthogonal hd.iSup_eq_top hd.nondegenerate hd.orthogonal
      fun b hb y hy => ?_
    rw [hu']
    refine (hB j).orthogonal t b ?_ _ (by simpa using (hπ0 j).2 t x hx) _
      (by simpa using (hπ0 j).2 b y hy) (hfix j x) (hfix j y)
    simp only [Function.comp_apply, ← hj] at hb
    omega
  · have : ψ (T s x) = blockMap (π j) (T s) (ψ x) := by
      refine sub_eq_zero.1 ((hpol j).nondegenerate _ fun y => ?_)
      change B j ((ψ (T s x) - blockMap (π j) (T s) (ψ x) : LinearMap.range (π j)) : V) y = 0
      rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, hψ', hT, hψ', hd.self_adjoint,
        coe_blockMap (hπ.idem j) (hπ0 j), sub_self]
    simp [this, coe_blockMap (hπ.idem j) (hπ0 j)]
  · have h := mem_weight_of_orthogonal (hcen j).iSup_eq_top (hpol j).nondegenerate
      (hpol j).orthogonal (a := t + z j) (v := ψ x) fun b hb y hy => by
        change B j (ψ x : V) y = 0
        rw [hψ']
        exact hd.orthogonal t _ (by omega) x hx _ hy
    convert h using 1
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, blockWeights, Submodule.mem_comap,
      Function.comp_apply, ← hj]
    rw [show z j + (t + z j) = t + (z j + z j) by ring]
  · refine hne a (LinearMap.ext fun v => ?_)
    have hzero : ∀ x y, B j (e a x) (e a y) = 0 := fun x y => by
      rw [← heπv x, ← heπv y, ← hu', ← hθ]
      have := LinearMap.congr_fun h0 x
      simp only [Module.End.mul_apply, LinearMap.zero_apply] at this
      rw [this, map_zero, LinearMap.zero_apply]
    have htop : LinearMap.ker (e a ∘ₗ (LinearMap.range (π j)).subtype) = ⊤ := by
      refine (hcen j).eq_top_of_primitive _ (fun x hx => ?_) fun k x hx hk => ?_
      · simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply] at hx ⊢
        rw [coe_blockMap (hπ.idem j) (hπ0 j), (he.mem_zero a).1, hx, map_zero]
      · have hcomm : ∀ (m : ℕ) (w : V), e a ((T s₀ ^ m) w) = (T s₀ ^ m) (e a w) := fun m w => by
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, (he.mem_zero a).1, ih]
        refine (hB j).anisotropic k _ ?_ (heπv x) ?_ ?_
        · simpa [blockWeights, sub_eq_add_neg] using (he.mem_zero a).2 _ _ hx
        · change (T s₀ ^ (k + 1)) (e a (x : V)) = 0
          rw [← hcomm, ← coe_blockMap_pow (hπ.idem j) (hπ0 j), hk]
          simp
        · change B j (e a (x : V)) ((T s₀ ^ k) (e a (x : V))) = 0
          rw [← hcomm]
          exact hzero _ _
    have := LinearMap.congr_fun (LinearMap.ker_eq_top.1 htop) ((π j).rangeRestrict v)
    simpa [← Module.End.mul_apply, heπ] using this
  · refine hext _ _ fun x y => ?_
    simp only [Module.End.mul_apply, ← map_sum, Function.comp_apply, ← hj]
    rw [hθ, hu', hu', ← Module.End.mul_apply (π j) _ y]
    rw [hsplit]
  · refine LinearMap.ext fun x => ?_
    have : ψ (u (e a x)) = (π j).rangeRestrict (e a x) := by
      refine sub_eq_zero.1 ((hpol j).nondegenerate _ fun y => ?_)
      change B j ((ψ (u (e a x)) - (π j).rangeRestrict (e a x) : LinearMap.range (π j)) : V) y = 0
      rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, hψ', hu', apply_of_mem_range (hπ.idem j),
        LinearMap.codRestrict_apply, sub_self]
    simp [this, heπv]

end QuantumGroup.PositivityRoute
