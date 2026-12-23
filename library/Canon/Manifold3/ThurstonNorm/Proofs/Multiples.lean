/-
The Thurston norm of the multiples of a class.
-/
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.CirclePower
import Canon.Lemmas.Topology.CirclePower.Core
import Canon.Manifold3.ThurstonNormOfHom

/-!
# The norm of the multiples of a class

For a subadditive Thurston norm on a path-connected and locally path-connected space the norm of
`nφ` is `|n|` times the norm of `φ`: the norm of `nφ` is at most `n` times it by subadditivity,
and a surface dual to `nφ` falls into `n` surfaces dual to `φ`, one over each root.

## Main results

* `Manifold3.natCast_mul_norm_le_norm_pow`: `n x(φ) ≤ x(nφ)`.
* `Manifold3.norm_zpow_of_subadditive`: `x(nφ) = |n| x(φ)`.
-/

open Set

namespace Manifold3

variable {N : Type} [TopologicalSpace N] {x₀ : N}

/-- The norm of the trivial class vanishes: the empty surface is dual to it. -/
theorem norm_trivialClass :
    thurstonNormOfHom (1 : FundamentalGroup N x₀ →* Multiplicative ℤ) = 0 := by
  have hne : (Circle.exp Real.pi : Circle) ≠ 1 := Circle.exp_pi_ne_one
  let k : C(N, Circle) := ContinuousMap.const N 1
  have hS : k ⁻¹' {Circle.exp Real.pi} = ∅ := eq_empty_of_forall_notMem fun x hx => hne hx.symm
  have h₁ : IsEmpty ↥(k ⁻¹' {z | z ≠ 1}) := ⟨fun x => x.2 rfl⟩
  have h₂ : IsEmpty (↥{z : Circle | z ≠ 1} × ↥(∅ : Set N)) := ⟨fun x => x.2.2⟩
  have hd : IsDualSurface (1 : FundamentalGroup N x₀ →* Multiplicative ℤ) ∅ :=
    ⟨k, _, {z | z ≠ 1}, Homeomorph.empty, isOpen_ne, hne, hS, fun x => (h₁.false x).elim,
      fun γ => by rw [Circle.map_eq_one_of_forall_eq _ 1 (fun _ => rfl), map_one]; rfl⟩
  have hc : Surface.HasChiMinus (∅ : Set N) 0 :=
    ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun i => i.elim0,
      Set.ext fun x => x.2.elim, fun j => j.elim0, by simp⟩
  exact le_antisymm (iInf_le_of_le _ (iInf_le_of_le 0 (iInf_le_of_le hd (iInf_le _ hc)))) bot_le

/-- The opposite class has no larger norm: conjugation reverses a dual surface. -/
theorem norm_inv_le (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    thurstonNormOfHom φ⁻¹ ≤ thurstonNormOfHom φ := by
  refine le_iInf₂ fun S c => le_iInf₂ fun hS hc => ?_
  obtain ⟨f, p, U, e, hU, hp, hfib, he, hφ⟩ := hS
  set V : Set Circle := Homeomorph.inv Circle ⁻¹' U
  have hpre : f⁻¹ ⁻¹' V = f ⁻¹' U := Set.ext fun x => by simp [V]
  have hUV : ∀ z, z ∈ U ↔ Homeomorph.inv Circle z ∈ V := fun z => by simp [V]
  refine iInf_le_of_le S (iInf_le_of_le c (iInf_le_of_le ?_ (iInf_le _ hc)))
  refine ⟨f⁻¹, p⁻¹, V, (Homeomorph.setCongr hpre).trans
    (e.trans (((Homeomorph.inv Circle).subtype hUV).prodCongr (Homeomorph.refl S))),
    hU.preimage (Homeomorph.inv Circle).continuous, by simpa [V] using hp, ?_, fun x => ?_,
    fun γ => ?_⟩
  · rw [← hfib]
    ext x
    simp
  · show ((e ⟨x, hpre.subset x.2⟩).1 : Circle)⁻¹ = (f x)⁻¹
    rw [he]
  · refine (Circle.ofAdd_round_monodromy_exp _ _).trans
      ((Circle.fundamentalGroupEquiv_map_inv' f x₀ γ).trans ?_)
    rw [MonoidHom.inv_apply, ← hφ γ]
    exact congrArg _ (Circle.ofAdd_round_monodromy_exp _ _).symm

/-- A surface dual to `nφ` falls into `n` surfaces dual to `φ`, so `n x(φ) ≤ x(nφ)`. -/
theorem natCast_mul_norm_le_norm_pow [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (n : ℕ) :
    n * thurstonNormOfHom φ ≤ thurstonNormOfHom (φ ^ n) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  refine le_iInf₂ fun S c => le_iInf₂ fun hS hc => ?_
  obtain ⟨f, p, U, e, hU, hp, rfl, he, hφ⟩ := hS
  obtain ⟨g, hg, hgφ, hloc⟩ := Circle.exists_zpow_eq_and_homeomorph f x₀ hn' φ
    (fun γ => (Circle.ofAdd_round_monodromy_exp _ _).symm.trans (hφ γ)) hU e he
  set R : Set Circle := (fun z : Circle => z ^ (n : ℤ)) ⁻¹' {p}
  have hR : ∀ {z}, z ∈ R ↔ z ^ n = p := by simp [R]
  have : Finite R := Circle.finite_zpow_preimage hn' p
  have := Fintype.ofFinite R
  obtain ⟨k, C, γ, ν, hopen, hdisj, hcover, htype, rfl⟩ := hc
  have hroot : ∀ s : ↥(f ⁻¹' {p}), g s ∈ R := fun s => hR.2 ((hg s).trans s.2)
  let κ : ↥(f ⁻¹' {p}) → R := fun s => ⟨g s, hroot s⟩
  have hκ : Continuous κ := (g.continuous.comp continuous_subtype_val).subtype_mk _
  -- the root is constant on each piece
  let pt : ∀ j, ↥(C j) := fun j => (htype j).connectedSpace.toNonempty.some
  have hconst : ∀ j, ∀ x ∈ C j, κ x = κ (pt j) := fun j x hx =>
    have := (htype j).connectedSpace
    PreconnectedSpace.constant (α := ↥(C j)) inferInstance (f := fun y => κ y)
      (hκ.comp continuous_subtype_val) (x := ⟨x, hx⟩) (y := pt j)
  have hle : ∀ i : R, thurstonNormOfHom φ ≤
      ((∑ j : {j // κ (pt j) = i}, Surface.chiMinusOfType (γ j) (ν j) : ℕ) : ℕ∞) := fun i => by
    obtain ⟨V, e', hV, hiV, he'⟩ := hloc i ((hR.1 i.2).symm ▸ hp)
    have hd : IsDualSurface φ (g ⁻¹' {(i : Circle)}) :=
      ⟨g, i, V, e', hV, hiV, rfl, he', fun δ =>
        (Circle.ofAdd_round_monodromy_exp _ _).trans (hgφ δ)⟩
    have hy : ∀ y : ↥(g ⁻¹' {(i : Circle)}), (y : N) ∈ f ⁻¹' {p} := fun y => by
      show f y = p
      rw [← hg, show g y = i from y.2, hR.1 i.2]
    refine iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le hd (iInf_le _ ?_)))
    let lift : ↥(g ⁻¹' {(i : Circle)}) → ↥(f ⁻¹' {p}) := fun y => ⟨y, hy y⟩
    have hval : Continuous lift := continuous_subtype_val.subtype_mk hy
    refine Surface.hasChiMinus_of_fintype (fun j : {j // κ (pt j) = i} => lift ⁻¹' C j)
      (fun j => γ j) (fun j => ν j) (fun j => (hopen j).preimage hval)
      (fun a b hab => (hdisj fun hc => hab (Subtype.ext hc)).preimage _)
      (eq_univ_of_forall fun y => ?_) fun j => ?_
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.superset (mem_univ (lift y)))
      exact mem_iUnion.2 ⟨⟨j, (hconst j _ hj).symm.trans (Subtype.ext y.2)⟩, hj⟩
    · refine (htype j).of_homeomorph
        { toFun := fun s => ⟨⟨s.1, congrArg Subtype.val ((hconst j _ s.2).trans j.2)⟩, s.2⟩
          invFun := fun x => ⟨⟨x.1.1, hy x.1⟩, x.2⟩
          left_inv := fun s => rfl
          right_inv := fun x => rfl
          continuous_toFun :=
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
          continuous_invFun := (hval.comp continuous_subtype_val).subtype_mk _ }
  calc (n : ℕ∞) * thurstonNormOfHom φ
      = ∑ _i : R, thurstonNormOfHom φ := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
        exact congrArg (fun m : ℕ => (m : ℕ∞) * _) (Circle.card_zpow_preimage hn' p).symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => hle i
    _ = _ := by
        rw [← Nat.cast_sum, ← Finset.sum_fiberwise Finset.univ (fun j => κ (pt j))]
        exact congrArg Nat.cast (Finset.sum_congr rfl fun i _ =>
          (Finset.sum_subtype _ (fun j => by simp) fun j => Surface.chiMinusOfType (γ j) (ν j)).symm)

/-- **Homogeneity.**  A subadditive norm takes the value `|n| x(φ)` on `nφ`. -/
theorem norm_zpow_of_subadditive [PathConnectedSpace N] [LocallyPathConnectedSpace N]
    (hadd : ∀ φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ,
      thurstonNormOfHom (φ * ψ) ≤ thurstonNormOfHom φ + thurstonNormOfHom ψ)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (n : ℤ) :
    thurstonNormOfHom (φ ^ n) = n.natAbs * thurstonNormOfHom φ := by
  have hpow : ∀ m : ℕ, thurstonNormOfHom (φ ^ m) = m * thurstonNormOfHom φ := fun m => by
    refine le_antisymm ?_ (natCast_mul_norm_le_norm_pow φ m)
    induction m with
    | zero => rw [pow_zero, norm_trivialClass]; exact bot_le
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ, add_one_mul]
      exact (hadd _ _).trans (add_le_add_left ih _)
  rcases Int.natAbs_eq n with h | h <;> conv_lhs => rw [h]
  · rw [zpow_natCast, hpow]
  · rw [zpow_neg, zpow_natCast, ← hpow]
    exact le_antisymm (norm_inv_le _) (by simpa using norm_inv_le (φ ^ n.natAbs)⁻¹)

end Manifold3
