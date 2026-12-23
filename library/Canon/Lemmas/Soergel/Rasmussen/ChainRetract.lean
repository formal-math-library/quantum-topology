import Canon.Lemmas.Soergel.Rasmussen.PageCriterion
import Canon.Lemmas.Soergel.LastVariable

/-!
# Retracts of Koszul chains and the removal of the last variable

Chain versions of the retract criterion and of the two lemmas that remove the last variable
from a Koszul complex: the conclusions are about the strict chain maps themselves, on
representatives of the triply graded homology (`ChainHom.IsTripleIso`), because the strict maps
also commute with the exterior multiplication by the operators `π_i`.

* `Soergel.BimoduleComplex.ChainHom.isTripleIso_of_retract`: a pair of chain maps of opposite
  degrees that are inverse to each other up to Koszul boundaries and up to a homotopy for the
  differentials of the complexes.
* `Soergel.BimoduleComplex.lastInclHom`, `lastInclHom_isTripleIso`: the inclusion at the sets
  with the last variable.
* `Soergel.BimoduleComplex.lastRestrictHom`, `lastRestrictHom_isTripleIso`: the restriction to
  the sets without the last variable.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n n' : ℕ}

section Split

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The Koszul differential of a family given by its values on the sets without the last index
and on the sets with the last index. -/
theorem koszulDiff_join (θ : Fin (n + 1) → V →ₗ[k] V) (f₀ f₁ : Finset (Fin n) → V) :
    koszulDiff θ (join f₀ f₁) =
      join (fun J => koszulDiff (fun i => θ i.castSucc) f₀ J +
          ((-1 : ℤ) ^ J.card) • θ (Fin.last n) (f₁ J))
        (koszulDiff (fun i => θ i.castSucc) f₁) := by
  refine funext_split (fun J => ?_) (fun J => ?_)
  · rw [koszulDiff_up, join_up]
    simp only [join_up, join_upLast]
  · rw [koszulDiff_upLast, join_upLast]
    simp only [join_upLast]

/-- The Koszul differential of the zero family. -/
theorem koszulDiff_fun_zero (θ : Fin n → V →ₗ[k] V) (J : Finset (Fin n)) :
    koszulDiff θ (fun _ => 0) J = 0 :=
  congrFun (map_zero (koszulDiff θ)) J

/-- For a Koszul cycle `f` over `n + 1` variables and a linear map `g` that intertwines the
operators of the first `n` variables, the Koszul differential of the family
`J ↦ (-1) ^ |J| g (f J)` of the values at the sets without the last variable is `g` of the
operator of the last variable applied to the values at the sets with the last variable. -/
theorem koszulDiff_sign_comp_up (θ : Fin (n + 1) → V →ₗ[k] V) (θ' : Fin n → W →ₗ[k] W)
    (g : V →ₗ[k] W) (hg : ∀ i x, g (θ i.castSucc x) = θ' i (g x))
    {f : Finset (Fin (n + 1)) → V} (hf : koszulDiff θ f = 0) (J : Finset (Fin n)) :
    koszulDiff θ' (fun J' => ((-1 : ℤ) ^ J'.card) • g (f (up J'))) J =
      g (θ (Fin.last n) (f (upLast J))) := by
  have h1 : koszulDiff (fun i => θ i.castSucc) (fun J' => f (up J')) J =
      -(((-1 : ℤ) ^ J.card) • θ (Fin.last n) (f (upLast J))) := by
    have h := koszulDiff_up θ f J
    rw [hf] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hs : ((-1 : ℤ) ^ (J.card + 1)) * ((-1) ^ J.card) = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨J.card, by ring⟩
  rw [koszulDiff_sign, BimoduleComplex.koszulDiff_comp (fun i => θ i.castSucc) θ' g hg, h1, map_neg,
    map_zsmul, smul_neg, smul_smul, hs, neg_smul, one_smul, neg_neg]

/-- The family with the values `ι (χ J)` at the sets `J ∪ {last}` and zero elsewhere. -/
theorem pi_last_comp_down_apply (ι : W →ₗ[k] V) (χ : Finset (Fin n) → W) :
    (LinearMap.pi fun S : Finset (Fin (n + 1)) =>
        if Fin.last n ∈ S then ι ∘ₗ LinearMap.proj (down S) else 0) χ =
      join (fun _ => 0) fun J => ι (χ J) := by
  funext S
  rw [LinearMap.pi_apply, join]
  split_ifs <;> rfl

/-- The family with the values `ι (χ J)` at the sets `J` without the last index and zero
elsewhere. -/
theorem pi_rest_comp_down_apply (ι : W →ₗ[k] V) (χ : Finset (Fin n) → W) :
    (LinearMap.pi fun S : Finset (Fin (n + 1)) =>
        if Fin.last n ∈ S then 0 else ι ∘ₗ LinearMap.proj (down S)) χ =
      join (fun J => ι (χ J)) fun _ => 0 := by
  funext S
  rw [LinearMap.pi_apply, join]
  split_ifs <;> rfl

/-- A linear map applied to the values at the sets without the last index, zero elsewhere. -/
theorem pi_rest_comp_apply (h : V →ₗ[k] W) (ψ : Finset (Fin (n + 1)) → V) :
    (LinearMap.pi fun S : Finset (Fin (n + 1)) =>
        if Fin.last n ∈ S then 0 else h ∘ₗ LinearMap.proj S) ψ =
      join (fun J => h (ψ (up J))) fun _ => 0 := by
  refine funext_split (fun J => ?_) (fun J => ?_)
  · rw [LinearMap.pi_apply, if_neg (last_notMem_up J), join_up]
    rfl
  · rw [LinearMap.pi_apply, if_pos (show Fin.last n ∈ upLast J from Finset.mem_insert_self _ _),
      join_upLast]
    rfl

/-- A linear map applied to the values at the sets with the last index, zero elsewhere. -/
theorem pi_last_comp_apply (η : V →ₗ[k] W) (ψ : Finset (Fin (n + 1)) → V) :
    (LinearMap.pi fun S : Finset (Fin (n + 1)) =>
        if Fin.last n ∈ S then η ∘ₗ LinearMap.proj S else 0) ψ =
      join (fun _ => 0) fun J => η (ψ (upLast J)) := by
  refine funext_split (fun J => ?_) (fun J => ?_)
  · rw [LinearMap.pi_apply, if_neg (last_notMem_up J), join_up]
    rfl
  · rw [LinearMap.pi_apply, if_pos (show Fin.last n ∈ upLast J from Finset.mem_insert_self _ _),
      join_upLast]
    rfl

end Split

namespace BimoduleComplex

/-! ### The retract criterion on chains -/

/-- G3. **Retracts of Koszul chains.** Let `Ψ : C → P` and `Φ : P → C` be homogeneous chain
maps of opposite degrees that commute with the differentials of the complexes up to a unit and
up to Koszul boundaries, on Koszul cycles; let `Φ Ψ = 1` up to boundaries on cycles, and let `H`
be an endomorphism of the chains of `P` that maps cycles to cycles and boundaries to boundaries,
lowering the homological degree by one, such that `1 - Ψ Φ - (d H + H d)` maps cycles to
boundaries. Then `Ψ` and `Φ` induce isomorphisms on triply graded homology. -/
theorem ChainHom.isTripleIso_of_retract {C : BimoduleComplex k n'} {P : BimoduleComplex k n}
    {i₀ p₀ b₀ : ℤ} (Ψ : ChainHom C P i₀ p₀ b₀) (Φ : ChainHom P C (-i₀) (-p₀) (-b₀)) (u : kˣ)
    (hΨv : ∀ (i p b : ℤ) (f : Finset (Fin n') → C.carrier), f ∈ C.hochschildCycles i p b →
      Ψ.toFun (C.vert f) - (u : k) • P.vert (Ψ.toFun f) ∈
        P.hochschildBoundaries (i + i₀) (p + p₀) (b + 1 + b₀))
    (hΦv : ∀ (i p b : ℤ) (f : Finset (Fin n) → P.carrier), f ∈ P.hochschildCycles i p b →
      (u : k) • Φ.toFun (P.vert f) - C.vert (Φ.toFun f) ∈
        C.hochschildBoundaries (i - i₀) (p - p₀) (b + 1 - b₀))
    (hΦΨ : ∀ (i p b : ℤ) (f : Finset (Fin n') → C.carrier), f ∈ C.hochschildCycles i p b →
      Φ.toFun (Ψ.toFun f) - f ∈ C.hochschildBoundaries i p b)
    (H : (Finset (Fin n) → P.carrier) →ₗ[k] (Finset (Fin n) → P.carrier))
    (hH : ∀ (i p b : ℤ) (f : Finset (Fin n) → P.carrier), f ∈ P.hochschildCycles i p b →
      H f ∈ P.hochschildCycles i p (b - 1))
    (hH' : ∀ (i p b : ℤ) (f : Finset (Fin n) → P.carrier), f ∈ P.hochschildBoundaries i p b →
      H f ∈ P.hochschildBoundaries i p (b - 1))
    (hΨΦ : ∀ (i p b : ℤ) (f : Finset (Fin n) → P.carrier), f ∈ P.hochschildCycles i p b →
      f - Ψ.toFun (Φ.toFun f) - (P.vert (H f) + H (P.vert f)) ∈ P.hochschildBoundaries i p b) :
    Ψ.IsTripleIso ∧ Φ.IsTripleIso := by
  have hu : ∀ {V : Type} [AddCommGroup V] [Module k V] (S : Submodule k V) {v : V},
      (u : k) • v ∈ S → v ∈ S := by
    intro V _ _ S v hv
    have := S.smul_mem ((u⁻¹ : kˣ) : k) hv
    rwa [smul_smul, Units.inv_mul, one_smul] at this
  -- `Ψ` maps representatives to representatives
  have hΨZ : ∀ {i p b i' p' b' : ℤ} (_ : i + i₀ = i') (_ : p + p₀ = p') (_ : b + b₀ = b')
      {f : Finset (Fin n') → C.carrier}, f ∈ C.tripleCycles i p b →
      Ψ.toFun f ∈ P.tripleCycles i' p' b' := by
    intro i p b i' p' b' hi hp hb f hf
    obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.mp hf
    refine Submodule.mem_inf.mpr ⟨Ψ.mem_cycles hi hp hb hf1, Submodule.mem_comap.mpr ?_⟩
    have h1 : Ψ.toFun (C.vert f) ∈ P.hochschildBoundaries i' p' (b' + 1) :=
      Ψ.mem_boundaries hi hp (by omega) (Submodule.mem_comap.mp hf2)
    have h2 := hΨv i p b f hf1
    rw [hi, hp, show b + 1 + b₀ = b' + 1 by omega] at h2
    have h3 := sub_mem h1 h2
    rw [sub_sub_cancel] at h3
    exact hu _ h3
  have hΨB : ∀ {i p b i' p' b' : ℤ} (_ : i + i₀ = i') (_ : p + p₀ = p') (_ : b + b₀ = b')
      {f : Finset (Fin n') → C.carrier}, f ∈ C.tripleBoundaries i p b →
      Ψ.toFun f ∈ P.tripleBoundaries i' p' b' := by
    intro i p b i' p' b' hi hp hb f hf
    obtain ⟨β, hβ, _, ⟨g, hg, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add]
    refine add_mem (Submodule.mem_sup_left (Ψ.mem_boundaries hi hp hb hβ)) ?_
    have h2 := hΨv i p (b - 1) g hg
    rw [hi, hp, show b - 1 + 1 + b₀ = b' by omega] at h2
    have e : Ψ.toFun (C.vert g) = (Ψ.toFun (C.vert g) - (u : k) • P.vert (Ψ.toFun g)) +
        P.vert ((u : k) • Ψ.toFun g) := by
      rw [map_smul]
      abel
    rw [e]
    exact add_mem (Submodule.mem_sup_left h2) (Submodule.mem_sup_right
      ⟨_, Submodule.smul_mem _ _ (Ψ.mem_cycles hi hp (by omega) hg), rfl⟩)
  -- `Φ` maps representatives to representatives
  have hΦZ : ∀ {i p b i' p' b' : ℤ} (_ : i - i₀ = i') (_ : p - p₀ = p') (_ : b - b₀ = b')
      {f : Finset (Fin n) → P.carrier}, f ∈ P.tripleCycles i p b →
      Φ.toFun f ∈ C.tripleCycles i' p' b' := by
    intro i p b i' p' b' hi hp hb f hf
    obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.mp hf
    refine Submodule.mem_inf.mpr ⟨Φ.mem_cycles (by omega) (by omega) (by omega) hf1,
      Submodule.mem_comap.mpr ?_⟩
    have h1 : Φ.toFun (P.vert f) ∈ C.hochschildBoundaries i' p' (b' + 1) :=
      Φ.mem_boundaries (by omega) (by omega) (by omega) (Submodule.mem_comap.mp hf2)
    have h2 := hΦv i p b f hf1
    rw [hi, hp, show b + 1 - b₀ = b' + 1 by omega] at h2
    have h3 := sub_mem (Submodule.smul_mem _ (u : k) h1) h2
    rwa [sub_sub_cancel] at h3
  have hΦB : ∀ {i p b i' p' b' : ℤ} (_ : i - i₀ = i') (_ : p - p₀ = p') (_ : b - b₀ = b')
      {f : Finset (Fin n) → P.carrier}, f ∈ P.tripleBoundaries i p b →
      Φ.toFun f ∈ C.tripleBoundaries i' p' b' := by
    intro i p b i' p' b' hi hp hb f hf
    obtain ⟨β, hβ, _, ⟨g, hg, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add]
    refine add_mem (Submodule.mem_sup_left
      (Φ.mem_boundaries (by omega) (by omega) (by omega) hβ)) ?_
    have h2 := hΦv i p (b - 1) g hg
    rw [hi, hp, show b - 1 + 1 - b₀ = b' by omega] at h2
    have e : Φ.toFun (P.vert g) =
        ((u⁻¹ : kˣ) : k) • ((u : k) • Φ.toFun (P.vert g) - C.vert (Φ.toFun g)) +
          C.vert (((u⁻¹ : kˣ) : k) • Φ.toFun g) := by
      rw [map_smul, smul_sub, smul_smul, Units.inv_mul, one_smul]
      abel
    rw [e]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ h2)) (Submodule.mem_sup_right
      ⟨_, Submodule.smul_mem _ _ (Φ.mem_cycles (by omega) (by omega) (by omega) hg), rfl⟩)
  -- the homotopy on representatives
  have hhom : ∀ (i p b : ℤ) (f : Finset (Fin n) → P.carrier), f ∈ P.tripleCycles i p b →
      f - Ψ.toFun (Φ.toFun f) ∈ P.tripleBoundaries i p b := by
    intro i p b f hf
    obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.mp hf
    have h1 := hΨΦ i p b f hf1
    have h2 : P.vert (H f) ∈ P.tripleBoundaries i p b :=
      Submodule.mem_sup_right ⟨_, hH i p b f hf1, rfl⟩
    have h3 : H (P.vert f) ∈ P.tripleBoundaries i p b := by
      have := hH' i p (b + 1) _ (Submodule.mem_comap.mp hf2)
      rw [add_sub_cancel_right] at this
      exact Submodule.mem_sup_left this
    have e : f - Ψ.toFun (Φ.toFun f) =
        (f - Ψ.toFun (Φ.toFun f) - (P.vert (H f) + H (P.vert f))) +
          (P.vert (H f) + H (P.vert f)) := by
      abel
    rw [e]
    exact add_mem (Submodule.mem_sup_left h1) (add_mem h2 h3)
  refine ⟨⟨fun i p b f hf hΨf => ?_, fun i p b g hg => ?_⟩,
    ⟨fun i p b f hf hΦf => ?_, fun i p b g hg => ?_⟩⟩
  · have h1 := hΦB (i' := i) (p' := p) (b' := b) (by ring) (by ring) (by ring) hΨf
    have h2 : Φ.toFun (Ψ.toFun f) - f ∈ C.tripleBoundaries i p b :=
      Submodule.mem_sup_left (hΦΨ i p b f (Submodule.mem_inf.mp hf).1)
    have h3 := sub_mem h1 h2
    rwa [sub_sub_cancel] at h3
  · exact ⟨Φ.toFun g, hΦZ (by ring) (by ring) (by ring) hg, hhom _ _ _ g hg⟩
  · have h1 := hΨB (i' := i) (p' := p) (b' := b) (by ring) (by ring) (by ring) hΦf
    have h3 := add_mem (hhom i p b f hf) h1
    rwa [sub_add_cancel] at h3
  · refine ⟨Ψ.toFun g, hΨZ (by ring) (by ring) (by ring) hg, ?_⟩
    have h3 := neg_mem (hΦΨ _ _ _ g (Submodule.mem_inf.mp hg).1)
    rw [neg_sub] at h3
    exact Submodule.mem_sup_left h3

/-! ### Chains over `n + 1` variables, split by the last variable -/

section Last

variable (P : BimoduleComplex k (n + 1)) (C : BimoduleComplex k n)

/-- The values of a Koszul chain at the sets without the last variable. -/
theorem apply_up_of_mem_koszulChains {i p b : ℤ} {f : Finset (Fin (n + 1)) → P.carrier}
    (hf : f ∈ P.koszulChains i p b) (J : Finset (Fin n)) :
    ((J.card : ℤ) = i → f (up J) ∈ P.piece p b) ∧ ((J.card : ℤ) ≠ i → f (up J) = 0) := by
  have h := (P.mem_koszulChains.mp hf) (up J)
  rwa [card_up] at h

/-- The values of a Koszul chain at the sets with the last variable. -/
theorem apply_upLast_of_mem_koszulChains {i p b : ℤ} {f : Finset (Fin (n + 1)) → P.carrier}
    (hf : f ∈ P.koszulChains i p b) (J : Finset (Fin n)) :
    ((J.card : ℤ) + 1 = i → f (upLast J) ∈ P.piece p b) ∧
      ((J.card : ℤ) + 1 ≠ i → f (upLast J) = 0) := by
  have h := (P.mem_koszulChains.mp hf) (upLast J)
  rwa [card_upLast, Nat.cast_add, Nat.cast_one] at h

/-- A family given by its values on the sets without and with the last variable is a Koszul
chain when both families of values are homogeneous of the right degrees. -/
theorem join_mem_koszulChains {i p b : ℤ} {f₀ f₁ : Finset (Fin n) → P.carrier}
    (h₀ : ∀ J : Finset (Fin n),
      ((J.card : ℤ) = i → f₀ J ∈ P.piece p b) ∧ ((J.card : ℤ) ≠ i → f₀ J = 0))
    (h₁ : ∀ J : Finset (Fin n),
      ((J.card : ℤ) + 1 = i → f₁ J ∈ P.piece p b) ∧ ((J.card : ℤ) + 1 ≠ i → f₁ J = 0)) :
    join f₀ f₁ ∈ P.koszulChains i p b := by
  rw [mem_koszulChains]
  intro S
  by_cases hS : Fin.last n ∈ S
  · rw [← upLast_down hS, join_upLast, card_upLast, Nat.cast_add, Nat.cast_one]
    exact h₁ _
  · rw [← up_down hS, join_up, card_up]
    exact h₀ _

variable {P C}

/-- A map to a complex over the first `n` variables that commutes with their operators. -/
theorem IsThetaHom.apply_theta_castSucc {p q : ℤ} {g : P.carrier →ₗ[k] C.carrier}
    (hg : IsThetaHom (P.restrictVariables (Fin.last n).succAbove) C p q g) (i : Fin n)
    (x : P.carrier) : g (P.theta i.castSucc x) = C.theta i (g x) := by
  have h := hg.theta i x
  have e : (P.restrictVariables (Fin.last n).succAbove).theta i = P.theta i.castSucc := by
    change P.theta ((Fin.last n).succAbove i) = P.theta i.castSucc
    rw [Fin.succAbove_last]
  rwa [e] at h

/-- A map from a complex over the first `n` variables that commutes with their operators. -/
theorem IsThetaHom.apply_theta_of_last {p q : ℤ} {g : C.carrier →ₗ[k] P.carrier}
    (hg : IsThetaHom C (P.restrictVariables (Fin.last n).succAbove) p q g) (i : Fin n)
    (c : C.carrier) : g (C.theta i c) = P.theta i.castSucc (g c) := by
  have h := hg.theta i c
  have e : (P.restrictVariables (Fin.last n).succAbove).theta i = P.theta i.castSucc := by
    change P.theta ((Fin.last n).succAbove i) = P.theta i.castSucc
    rw [Fin.succAbove_last]
  rwa [e] at h

/-- An endomorphism that commutes with the operators of the first `n` variables. -/
theorem IsThetaHom.apply_theta_castSucc_self {p q : ℤ} {g : P.carrier →ₗ[k] P.carrier}
    (hg : IsThetaHom (P.restrictVariables (Fin.last n).succAbove)
      (P.restrictVariables (Fin.last n).succAbove) p q g) (i : Fin n) (x : P.carrier) :
    g (P.theta i.castSucc x) = P.theta i.castSucc (g x) := by
  have h := hg.theta i x
  have e : (P.restrictVariables (Fin.last n).succAbove).theta i = P.theta i.castSucc := by
    change P.theta ((Fin.last n).succAbove i) = P.theta i.castSucc
    rw [Fin.succAbove_last]
  rwa [e] at h

variable (P C)

/-- For a Koszul cycle `φ` and an endomorphism `β` that commutes with the operators of the first
variables, the Koszul differential of the chain with the values `(-1) ^ |J| β (φ J)` at the sets
`J ∪ {last}` and zero at the sets without the last variable: it is `θ β φ` at the sets without
the last variable and `β θ φ` at the sets with it, `θ` the operator of the last variable. -/
theorem hochschildDiff_join_sign_comp {p q : ℤ} {β : P.carrier →ₗ[k] P.carrier}
    (hβ : IsThetaHom (P.restrictVariables (Fin.last n).succAbove)
      (P.restrictVariables (Fin.last n).succAbove) p q β)
    {φ : Finset (Fin (n + 1)) → P.carrier} (hφ : P.hochschildDiff φ = 0) :
    P.hochschildDiff (join (fun _ => 0) fun J => ((-1 : ℤ) ^ J.card) • β (φ (up J))) =
      join (fun J => P.theta (Fin.last n) (β (φ (up J))))
        (fun J => β (P.theta (Fin.last n) (φ (upLast J)))) := by
  rw [hochschildDiff_eq, koszulDiff_join]
  congr 1
  · funext J
    rw [koszulDiff_fun_zero, zero_add, map_zsmul, smul_smul, ← mul_pow]
    simp
  · funext J
    exact koszulDiff_sign_comp_up P.theta (fun i => P.theta i.castSucc) β
      hβ.apply_theta_castSucc_self hφ J

/-- The chain of `hochschildDiff_join_sign_comp` is a Koszul chain of the right degree. -/
theorem join_sign_comp_mem_koszulChains {β : P.carrier →ₗ[k] P.carrier}
    (hβ : IsThetaHom (P.restrictVariables (Fin.last n).succAbove)
      (P.restrictVariables (Fin.last n).succAbove) (-2) 0 β) {i p b : ℤ}
    {φ : Finset (Fin (n + 1)) → P.carrier} (hφ : φ ∈ P.koszulChains i p b) :
    (join (fun _ => 0) fun J => ((-1 : ℤ) ^ J.card) • β (φ (up J))) ∈
      P.koszulChains (i + 1) (p - 2) b := by
  refine P.join_mem_koszulChains (fun J => ⟨fun _ => zero_mem _, fun _ => rfl⟩) fun J => ?_
  have h := P.apply_up_of_mem_koszulChains hφ J
  refine ⟨fun hJ => zsmul_mem ?_ _, fun hJ => ?_⟩
  · have h1 := hβ.mem p b _ (h.1 (by omega))
    rwa [add_zero, ← sub_eq_add_neg] at h1
  · rw [h.2 (by omega), map_zero, smul_zero]

/-- The differential of the complex on a family given by its values on the sets without and
with the last variable. -/
theorem vert_join (f₀ f₁ : Finset (Fin n) → P.carrier) :
    P.vert (join f₀ f₁) = join (fun J => P.d (f₀ J)) fun J => P.d (f₁ J) :=
  funext_split (fun J => by rw [vert_apply, join_up, join_up])
    fun J => by rw [vert_apply, join_upLast, join_upLast]

/-! ### The chain maps -/

/-- G4-1. The chain map `χ ↦ (ι χ on the sets with the last variable, 0 on the others)`, for a
map `ι` that commutes with the operators `theta` of the first variables and is killed by the
operator `theta` of the last one. -/
def lastInclHom (P : BimoduleComplex k (n + 1)) (C : BimoduleComplex k n)
    (ι : C.carrier →ₗ[k] P.carrier)
    (hι : IsThetaHom C (P.restrictVariables (Fin.last n).succAbove) 0 0 ι)
    (hθι : ∀ c, P.theta (Fin.last n) (ι c) = 0) : ChainHom C P 1 0 0 where
  toFun := LinearMap.pi fun S =>
    if Fin.last n ∈ S then ι ∘ₗ LinearMap.proj (down S) else 0
  mem i p b χ hχ := by
    rw [pi_last_comp_down_apply]
    rw [mem_koszulChains] at hχ
    refine P.join_mem_koszulChains (fun J => ⟨fun _ => zero_mem _, fun _ => rfl⟩)
      fun J => ⟨fun hJ => hι.mem p b _ ((hχ J).1 (by omega)), fun hJ => ?_⟩
    rw [(hχ J).2 (by omega), map_zero]
  comm χ := by
    rw [pi_last_comp_down_apply, pi_last_comp_down_apply, hochschildDiff_eq, koszulDiff_join]
    congr 1
    · funext J
      rw [koszulDiff_fun_zero, hθι, smul_zero, add_zero]
    · funext J
      exact koszulDiff_comp C.theta (fun i => P.theta i.castSucc) ι hι.apply_theta_of_last χ J

/-- The inclusion at the sets with the last variable, as a family split by the last
variable. -/
theorem lastInclHom_toFun (ι : C.carrier →ₗ[k] P.carrier)
    (hι : IsThetaHom C (P.restrictVariables (Fin.last n).succAbove) 0 0 ι)
    (hθι : ∀ c, P.theta (Fin.last n) (ι c) = 0) (χ : Finset (Fin n) → C.carrier) :
    (lastInclHom P C ι hι hθι).toFun χ = join (fun _ => 0) fun J => ι (χ J) :=
  pi_last_comp_down_apply ι χ

/-- G4-2. The chain map `φ ↦ (J ↦ π (φ (up J)))`: the values on the sets without the last
variable, for a map `π` that commutes with the operators `theta` of the first variables and
kills the image of the operator `theta` of the last one. -/
def lastRestrictHom (P : BimoduleComplex k (n + 1)) (C : BimoduleComplex k n)
    (π : P.carrier →ₗ[k] C.carrier)
    (hπ : IsThetaHom (P.restrictVariables (Fin.last n).succAbove) C 0 0 π)
    (hπθ : ∀ x, π (P.theta (Fin.last n) x) = 0) : ChainHom P C 0 0 0 where
  toFun := LinearMap.pi fun J => π ∘ₗ LinearMap.proj (up J)
  mem i p b φ hφ := by
    rw [mem_koszulChains]
    intro J
    have h := P.apply_up_of_mem_koszulChains hφ J
    refine ⟨fun hJ => hπ.mem p b _ (h.1 (by omega)), fun hJ => ?_⟩
    change π (φ (up J)) = 0
    rw [h.2 (by omega), map_zero]
  comm φ := by
    funext J
    change koszulDiff C.theta (fun J' => π (φ (up J'))) J = π (koszulDiff P.theta φ (up J))
    rw [koszulDiff_up, map_add, map_zsmul, hπθ, smul_zero, add_zero]
    exact koszulDiff_comp (fun i => P.theta i.castSucc) C.theta π hπ.apply_theta_castSucc _ J

/-- The values of the restriction to the sets without the last variable. -/
theorem lastRestrictHom_toFun_apply (π : P.carrier →ₗ[k] C.carrier)
    (hπ : IsThetaHom (P.restrictVariables (Fin.last n).succAbove) C 0 0 π)
    (hπθ : ∀ x, π (P.theta (Fin.last n) x) = 0) (φ : Finset (Fin (n + 1)) → P.carrier)
    (J : Finset (Fin n)) : (lastRestrictHom P C π hπ hπθ).toFun φ J = π (φ (up J)) :=
  rfl

/-- The chain map `φ ↦ (J ↦ π (φ (upLast J)))`: the values on the sets with the last variable,
for a map `π` that commutes with the operators `theta` of the first variables. -/
def lastProjHom (P : BimoduleComplex k (n + 1)) (C : BimoduleComplex k n)
    (π : P.carrier →ₗ[k] C.carrier)
    (hπ : IsThetaHom (P.restrictVariables (Fin.last n).succAbove) C 0 0 π) :
    ChainHom P C (-1) 0 0 where
  toFun := LinearMap.pi fun J => π ∘ₗ LinearMap.proj (upLast J)
  mem i p b φ hφ := by
    rw [mem_koszulChains]
    intro J
    have h := P.apply_upLast_of_mem_koszulChains hφ J
    refine ⟨fun hJ => hπ.mem p b _ (h.1 (by omega)), fun hJ => ?_⟩
    change π (φ (upLast J)) = 0
    rw [h.2 (by omega), map_zero]
  comm φ := by
    funext J
    change koszulDiff C.theta (fun J' => π (φ (upLast J'))) J =
      π (koszulDiff P.theta φ (upLast J))
    rw [koszulDiff_upLast]
    exact koszulDiff_comp (fun i => P.theta i.castSucc) C.theta π hπ.apply_theta_castSucc _ J

/-- The values of the projection from the sets with the last variable. -/
theorem lastProjHom_toFun_apply (π : P.carrier →ₗ[k] C.carrier)
    (hπ : IsThetaHom (P.restrictVariables (Fin.last n).succAbove) C 0 0 π)
    (φ : Finset (Fin (n + 1)) → P.carrier) (J : Finset (Fin n)) :
    (lastProjHom P C π hπ).toFun φ J = π (φ (upLast J)) :=
  rfl

/-- The chain map `χ ↦ (ι χ on the sets without the last variable, 0 on the others)`, for a map
`ι` that commutes with the operators `theta` of the first variables. -/
def restInclHom (P : BimoduleComplex k (n + 1)) (C : BimoduleComplex k n)
    (ι : C.carrier →ₗ[k] P.carrier)
    (hι : IsThetaHom C (P.restrictVariables (Fin.last n).succAbove) 0 0 ι) :
    ChainHom C P 0 0 0 where
  toFun := LinearMap.pi fun S =>
    if Fin.last n ∈ S then 0 else ι ∘ₗ LinearMap.proj (down S)
  mem i p b χ hχ := by
    rw [pi_rest_comp_down_apply]
    rw [mem_koszulChains] at hχ
    refine P.join_mem_koszulChains
      (fun J => ⟨fun hJ => hι.mem p b _ ((hχ J).1 (by omega)), fun hJ => ?_⟩)
      fun J => ⟨fun _ => zero_mem _, fun _ => rfl⟩
    rw [(hχ J).2 (by omega), map_zero]
  comm χ := by
    rw [pi_rest_comp_down_apply, pi_rest_comp_down_apply, hochschildDiff_eq, koszulDiff_join]
    congr 1
    · funext J
      rw [map_zero, smul_zero, add_zero]
      exact koszulDiff_comp C.theta (fun i => P.theta i.castSucc) ι hι.apply_theta_of_last χ J
    · funext J
      exact koszulDiff_fun_zero _ J

/-- The inclusion at the sets without the last variable, as a family split by the last
variable. -/
theorem restInclHom_toFun (ι : C.carrier →ₗ[k] P.carrier)
    (hι : IsThetaHom C (P.restrictVariables (Fin.last n).succAbove) 0 0 ι)
    (χ : Finset (Fin n) → C.carrier) :
    (restInclHom P C ι hι).toFun χ = join (fun J => ι (χ J)) fun _ => 0 :=
  pi_rest_comp_down_apply ι χ

/-- The chain map that applies `h` to the values on the sets without the last variable and
kills the values on the other sets, for an endomorphism `h` that lowers the homological degree
by one, commutes with the operators `theta` of the first variables and kills the image of the
operator `theta` of the last one. -/
def restHomotopyHom (P : BimoduleComplex k (n + 1)) (h : P.carrier →ₗ[k] P.carrier)
    (hh : IsThetaHom (P.restrictVariables (Fin.last n).succAbove)
      (P.restrictVariables (Fin.last n).succAbove) 0 (-1) h)
    (hhθ : ∀ x, h (P.theta (Fin.last n) x) = 0) : ChainHom P P 0 0 (-1) where
  toFun := LinearMap.pi fun S => if Fin.last n ∈ S then 0 else h ∘ₗ LinearMap.proj S
  mem i p b φ hφ := by
    rw [pi_rest_comp_apply]
    refine P.join_mem_koszulChains (fun J => ?_) fun J => ⟨fun _ => zero_mem _, fun _ => rfl⟩
    have h0 := P.apply_up_of_mem_koszulChains hφ J
    refine ⟨fun hJ => hh.mem p b _ (h0.1 (by omega)), fun hJ => ?_⟩
    rw [h0.2 (by omega), map_zero]
  comm φ := by
    rw [pi_rest_comp_apply, pi_rest_comp_apply, hochschildDiff_eq, koszulDiff_join]
    congr 1
    · funext J
      rw [map_zero, smul_zero, add_zero, koszulDiff_up, map_add, map_zsmul, hhθ, smul_zero,
        add_zero]
      exact koszulDiff_comp (fun i => P.theta i.castSucc) (fun i => P.theta i.castSucc) h
        hh.apply_theta_castSucc_self _ J
    · funext J
      exact koszulDiff_fun_zero _ J

/-- The homotopy on the sets without the last variable, as a family split by the last
variable. -/
theorem restHomotopyHom_toFun (h : P.carrier →ₗ[k] P.carrier)
    (hh : IsThetaHom (P.restrictVariables (Fin.last n).succAbove)
      (P.restrictVariables (Fin.last n).succAbove) 0 (-1) h)
    (hhθ : ∀ x, h (P.theta (Fin.last n) x) = 0) (φ : Finset (Fin (n + 1)) → P.carrier) :
    (restHomotopyHom P h hh hhθ).toFun φ = join (fun J => h (φ (up J))) fun _ => 0 :=
  pi_rest_comp_apply h φ

/-- The chain map that applies `η` to the values on the sets with the last variable and kills
the values on the other sets, for an endomorphism `η` that lowers the homological degree by one,
commutes with the operators `theta` of the first variables and is killed by the operator `theta`
of the last one. -/
def lastHomotopyHom (P : BimoduleComplex k (n + 1)) (η : P.carrier →ₗ[k] P.carrier)
    (hη : IsThetaHom (P.restrictVariables (Fin.last n).succAbove)
      (P.restrictVariables (Fin.last n).succAbove) 0 (-1) η)
    (hθη : ∀ x, P.theta (Fin.last n) (η x) = 0) : ChainHom P P 0 0 (-1) where
  toFun := LinearMap.pi fun S => if Fin.last n ∈ S then η ∘ₗ LinearMap.proj S else 0
  mem i p b φ hφ := by
    rw [pi_last_comp_apply]
    refine P.join_mem_koszulChains (fun J => ⟨fun _ => zero_mem _, fun _ => rfl⟩) fun J => ?_
    have h0 := P.apply_upLast_of_mem_koszulChains hφ J
    refine ⟨fun hJ => hη.mem p b _ (h0.1 (by omega)), fun hJ => ?_⟩
    rw [h0.2 (by omega), map_zero]
  comm φ := by
    rw [pi_last_comp_apply, pi_last_comp_apply, hochschildDiff_eq, koszulDiff_join]
    congr 1
    · funext J
      rw [koszulDiff_fun_zero, zero_add, hθη, smul_zero]
    · funext J
      rw [koszulDiff_upLast]
      exact koszulDiff_comp (fun i => P.theta i.castSucc) (fun i => P.theta i.castSucc) η
        hη.apply_theta_castSucc_self _ J

/-- The homotopy on the sets with the last variable, as a family split by the last
variable. -/
theorem lastHomotopyHom_toFun (η : P.carrier →ₗ[k] P.carrier)
    (hη : IsThetaHom (P.restrictVariables (Fin.last n).succAbove)
      (P.restrictVariables (Fin.last n).succAbove) 0 (-1) η)
    (hθη : ∀ x, P.theta (Fin.last n) (η x) = 0) (φ : Finset (Fin (n + 1)) → P.carrier) :
    (lastHomotopyHom P η hη hθη).toFun φ = join (fun _ => 0) fun J => η (φ (upLast J)) :=
  pi_last_comp_apply η φ

/-! ### Removing the last variable, on chains -/

/-- G4-3. **Removing the last variable, first case, on chains** (the hypotheses are those of
`HHH.nonempty_linearEquiv_of_rest`): the strict map is the inclusion at the sets WITH the last
variable. -/
theorem lastInclHom_isTripleIso (P : BimoduleComplex k (n + 1)) (C : BimoduleComplex k n)
    (π γ : P.carrier →ₗ[k] C.carrier) (ι : C.carrier →ₗ[k] P.carrier)
    (β h : P.carrier →ₗ[k] P.carrier)
    (hπ : IsThetaHom (P.restrictVariables (Fin.last n).succAbove) C 0 0 π)
    (hι : IsThetaHom C (P.restrictVariables (Fin.last n).succAbove) 0 0 ι)
    (hγ : IsThetaHom (P.restrictVariables (Fin.last n).succAbove) C (-2) 1 γ)
    (hβ : IsThetaHom (P.restrictVariables (Fin.last n).succAbove)
      (P.restrictVariables (Fin.last n).succAbove) (-2) 0 β)
    (hh : IsThetaHom (P.restrictVariables (Fin.last n).succAbove)
      (P.restrictVariables (Fin.last n).succAbove) 0 (-1) h)
    (hθι : ∀ c, P.theta (Fin.last n) (ι c) = 0)
    (hhθ : ∀ x, h (P.theta (Fin.last n) x) = 0)
    (hπι : ∀ c, π (ι c) = c)
    (hιd : ∀ c, P.d (ι c) = ι (C.d c))
    (hπd : ∀ x, π (P.d x) - C.d (π x) = γ (P.theta (Fin.last n) x))
    (hιπ : ∀ x, x - ι (π x) = β (P.theta (Fin.last n) x))
    (hdh : ∀ x, x - (P.d (h x) + h (P.d x)) = P.theta (Fin.last n) (β x)) :
    (lastInclHom P C ι hι hθι).IsTripleIso := by
  refine (ChainHom.isTripleIso_of_retract (lastInclHom P C ι hι hθι) (lastProjHom P C π hπ) 1
    ?_ ?_ ?_ (restHomotopyHom P h hh hhθ).toFun ?_ ?_ ?_).1
  · intro i p b χ _
    have e : (lastInclHom P C ι hι hθι).toFun (C.vert χ) -
        ((1 : kˣ) : k) • P.vert ((lastInclHom P C ι hι hθι).toFun χ) = 0 := by
      rw [Units.val_one, one_smul, sub_eq_zero, lastInclHom_toFun, lastInclHom_toFun, vert_join]
      simp only [vert_apply, map_zero, hιd]
    rw [e]
    exact zero_mem _
  · intro i p b φ hφ
    obtain ⟨hφ1, hφ2⟩ := Submodule.mem_inf.mp hφ
    refine ⟨fun J => ((-1 : ℤ) ^ J.card) • γ (φ (up J)), ?_, ?_⟩
    · refine C.mem_koszulChains.mpr fun J => ?_
      have h0 := P.apply_up_of_mem_koszulChains hφ1 J
      refine ⟨fun hJ => zsmul_mem ?_ _, fun hJ => ?_⟩
      · have h1 := hγ.mem p b _ (h0.1 (by omega))
        rwa [show p - 0 - 2 = p + -2 by ring, show b + 1 - 0 = b + 1 by ring]
      · rw [h0.2 (by omega), map_zero, smul_zero]
    · funext J
      rw [hochschildDiff_eq, koszulDiff_sign_comp_up P.theta C.theta γ hγ.apply_theta_castSucc
        (LinearMap.mem_ker.mp hφ2) J, Units.val_one, one_smul]
      exact (hπd _).symm
  · intro i p b χ _
    have e : (lastProjHom P C π hπ).toFun ((lastInclHom P C ι hι hθι).toFun χ) - χ = 0 := by
      rw [sub_eq_zero]
      funext J
      rw [lastProjHom_toFun_apply, lastInclHom_toFun, join_upLast, hπι]
    rw [e]
    exact zero_mem _
  · intro i p b f hf
    exact (restHomotopyHom P h hh hhθ).mem_cycles (add_zero i) (add_zero p) (by ring) hf
  · intro i p b f hf
    exact (restHomotopyHom P h hh hhθ).mem_boundaries (add_zero i) (add_zero p) (by ring) hf
  · intro i p b φ hφ
    obtain ⟨hφ1, hφ2⟩ := Submodule.mem_inf.mp hφ
    refine ⟨_, P.join_sign_comp_mem_koszulChains hβ hφ1, ?_⟩
    rw [P.hochschildDiff_join_sign_comp hβ (LinearMap.mem_ker.mp hφ2)]
    refine funext_split (fun J => ?_) (fun J => ?_)
    · rw [join_up]
      simp only [Pi.sub_apply, Pi.add_apply, lastInclHom_toFun, restHomotopyHom_toFun, join_up,
        vert_apply, sub_zero]
      exact (hdh _).symm
    · rw [join_upLast]
      simp only [Pi.sub_apply, Pi.add_apply, lastInclHom_toFun, restHomotopyHom_toFun,
        join_upLast, vert_apply, map_zero, add_zero, sub_zero, lastProjHom_toFun_apply]
      exact (hιπ _).symm

/-- G4-4. **Removing the last variable, second case, on chains** (the hypotheses are those of
`HHH.nonempty_linearEquiv_of_last`): the strict map is the restriction to the sets WITHOUT the
last variable. -/
theorem lastRestrictHom_isTripleIso (P : BimoduleComplex k (n + 1)) (C : BimoduleComplex k n)
    (π : P.carrier →ₗ[k] C.carrier) (ι κ : C.carrier →ₗ[k] P.carrier)
    (β η : P.carrier →ₗ[k] P.carrier)
    (hπ : IsThetaHom (P.restrictVariables (Fin.last n).succAbove) C 0 0 π)
    (hι : IsThetaHom C (P.restrictVariables (Fin.last n).succAbove) 0 0 ι)
    (hκ : IsThetaHom C (P.restrictVariables (Fin.last n).succAbove) (-2) 1 κ)
    (hβ : IsThetaHom (P.restrictVariables (Fin.last n).succAbove)
      (P.restrictVariables (Fin.last n).succAbove) (-2) 0 β)
    (hη : IsThetaHom (P.restrictVariables (Fin.last n).succAbove)
      (P.restrictVariables (Fin.last n).succAbove) 0 (-1) η)
    (hπθ : ∀ x, π (P.theta (Fin.last n) x) = 0)
    (hθη : ∀ x, P.theta (Fin.last n) (η x) = 0)
    (hπι : ∀ c, π (ι c) = c)
    (hπd : ∀ x, π (P.d x) = C.d (π x))
    (hιd : ∀ c, P.d (ι c) - ι (C.d c) = P.theta (Fin.last n) (κ c))
    (hιπ : ∀ x, x - ι (π x) = P.theta (Fin.last n) (β x))
    (hdη : ∀ x, x - (P.d (η x) + η (P.d x)) = β (P.theta (Fin.last n) x)) :
    (lastRestrictHom P C π hπ hπθ).IsTripleIso := by
  refine (ChainHom.isTripleIso_of_retract (restInclHom P C ι hι) (lastRestrictHom P C π hπ hπθ)
    1 ?_ ?_ ?_ (lastHomotopyHom P η hη hθη).toFun ?_ ?_ ?_).2
  · intro i p b χ hχ
    obtain ⟨hχ1, hχ2⟩ := Submodule.mem_inf.mp hχ
    have hχ0 : ∀ J, koszulDiff C.theta χ J = 0 := fun J =>
      congrFun (LinearMap.mem_ker.mp hχ2) J
    refine ⟨-(join (fun _ => 0) fun J => ((-1 : ℤ) ^ J.card) • κ (χ J)),
      neg_mem (P.join_mem_koszulChains (fun J => ⟨fun _ => zero_mem _, fun _ => rfl⟩)
        fun J => ?_), ?_⟩
    · have h0 := (C.mem_koszulChains.mp hχ1) J
      refine ⟨fun hJ => zsmul_mem ?_ _, fun hJ => ?_⟩
      · have h1 := hκ.mem p b _ (h0.1 (by omega))
        rwa [show p + 0 - 2 = p + -2 by ring, show b + 1 + 0 = b + 1 by ring]
      · rw [h0.2 (by omega), map_zero, smul_zero]
    · rw [map_neg, hochschildDiff_eq, koszulDiff_join, Units.val_one, one_smul,
        restInclHom_toFun, restInclHom_toFun, vert_join]
      refine funext_split (fun J => ?_) (fun J => ?_)
      · simp only [Pi.neg_apply, Pi.sub_apply, join_up, vert_apply]
        rw [koszulDiff_fun_zero, zero_add, map_zsmul, smul_smul, ← mul_pow, ← hιd]
        simp
      · simp only [Pi.neg_apply, Pi.sub_apply, join_upLast, map_zero, sub_zero]
        rw [koszulDiff_sign, koszulDiff_comp C.theta (fun i => P.theta i.castSucc) κ
          hκ.apply_theta_of_last χ J, hχ0, map_zero, smul_zero, neg_zero]
  · intro i p b φ _
    have e : ((1 : kˣ) : k) • (lastRestrictHom P C π hπ hπθ).toFun (P.vert φ) -
        C.vert ((lastRestrictHom P C π hπ hπθ).toFun φ) = 0 := by
      rw [Units.val_one, one_smul, sub_eq_zero]
      funext J
      exact hπd _
    rw [e]
    exact zero_mem _
  · intro i p b χ _
    have e : (lastRestrictHom P C π hπ hπθ).toFun ((restInclHom P C ι hι).toFun χ) - χ = 0 := by
      rw [sub_eq_zero]
      funext J
      rw [lastRestrictHom_toFun_apply, restInclHom_toFun, join_up, hπι]
    rw [e]
    exact zero_mem _
  · intro i p b f hf
    exact (lastHomotopyHom P η hη hθη).mem_cycles (add_zero i) (add_zero p) (by ring) hf
  · intro i p b f hf
    exact (lastHomotopyHom P η hη hθη).mem_boundaries (add_zero i) (add_zero p) (by ring) hf
  · intro i p b φ hφ
    obtain ⟨hφ1, hφ2⟩ := Submodule.mem_inf.mp hφ
    refine ⟨_, P.join_sign_comp_mem_koszulChains hβ hφ1, ?_⟩
    rw [P.hochschildDiff_join_sign_comp hβ (LinearMap.mem_ker.mp hφ2)]
    refine funext_split (fun J => ?_) (fun J => ?_)
    · rw [join_up]
      simp only [Pi.sub_apply, Pi.add_apply, restInclHom_toFun, lastHomotopyHom_toFun, join_up,
        vert_apply, map_zero, add_zero, sub_zero, lastRestrictHom_toFun_apply]
      exact (hιπ _).symm
    · rw [join_upLast]
      simp only [Pi.sub_apply, Pi.add_apply, restInclHom_toFun, lastHomotopyHom_toFun,
        join_upLast, vert_apply, sub_zero]
      exact (hdη _).symm

end Last

end BimoduleComplex

end Soergel
