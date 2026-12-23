import Canon.Lemmas.StableMappingClass.Recon.Transfer.Integral

/-!
# The cap of chains by a cochain

A cochain of degree `q` caps a chain of degree `q + m` to one of degree `m`: its value on the
front face times the back face. Evaluation turns the cap into the cup product, so the cap by a
cocycle commutes with boundaries up to the sign `(-1) ^ q`.

## Main definitions

* `StableMappingClass.FibreTransfer.cap`: the cap by a cochain.

## Main results

* `StableMappingClass.FibreTransfer.chainBoundary_cap`: the boundary of a cap by a cocycle.
* `StableMappingClass.FibreTransfer.IsTransfer.value_topCochain`: the top cochain of a simplex
  times the class of the fibre has the starting value on a transfer.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AlgebraicTopology (frontFace backFace cochainCupAux cochainCupAux_apply)

noncomputable section

namespace StableMappingClass.FibreTransfer

variable {k : Type u} [CommRing k] {X Y : SSet.{u}}

/-- The cup product of scalar cochains of degrees `q` and `m`, in any degree. -/
abbrev cup {X : SSet.{u}} (q m N : ℕ) (φ : X _⦋q⦌ → k) (ψ : X _⦋m⦌ → k) : X _⦋N⦌ → k :=
  cochainCupAux (LinearMap.mul k k) q m N φ ψ

/-- The cup product is natural. -/
theorem pullCochain_cup (f : X ⟶ Y) (q m N : ℕ) (φ : Y _⦋q⦌ → k) (ψ : Y _⦋m⦌ → k) :
    SSet.pullCochain f (cup q m N φ ψ) =
      cup q m N (SSet.pullCochain f φ) (SSet.pullCochain f ψ) := by
  funext s
  simp only [SSet.pullCochain_apply, cup, cochainCupAux_apply, NatTrans.naturality_apply]

/-- The Leibniz rule. -/
theorem coboundary_cup (q m : ℕ) (φ : X _⦋q⦌ → k) (ψ : X _⦋m⦌ → k) :
    SSet.coboundary (cup q m (q + m) φ ψ) =
      cup (q + 1) m (q + m + 1) (SSet.coboundary φ) ψ +
        (-1 : ℤ) ^ q • cup q (m + 1) (q + m + 1) φ (SSet.coboundary ψ) :=
  funext fun s => AlgebraicTopology.cochainCupAux_leibniz (LinearMap.mul k k) q m φ ψ s

/-- The coboundary of a product with a cocycle on the left. -/
theorem coboundary_cup_of_cocycle {q : ℕ} {φ : X _⦋q⦌ → k} (hφ : SSet.coboundary φ = 0) (m : ℕ)
    (ψ : X _⦋m⦌ → k) : SSet.coboundary (cup q m (q + m) φ ψ) =
      (-1 : ℤ) ^ q • cup q (m + 1) (q + m + 1) φ (SSet.coboundary ψ) := by
  rw [coboundary_cup, hφ, cup, map_zero, LinearMap.zero_apply, zero_add]

/-- The **cap** of chains by a cochain: the value on the front face times the back face. -/
def cap {q : ℕ} (φ : X _⦋q⦌ → k) (m : ℕ) : Chains k X (q + m) →ₗ[k] Chains k X m :=
  Finsupp.linearCombination k fun s =>
    Finsupp.single (X.map (backFace m (q + m)).op s) (φ (X.map (frontFace q (q + m)).op s))

/-- The value on a cap is the value of the cup product. -/
theorem value_cap {q : ℕ} (φ : X _⦋q⦌ → k) {m : ℕ} (ψ : X _⦋m⦌ → k) (c : Chains k X (q + m)) :
    Finsupp.linearCombination k ψ (cap φ m c) =
      Finsupp.linearCombination k (cup q m (q + m) φ ψ) c := by
  rw [← LinearMap.comp_apply]
  refine LinearMap.congr_fun ?_ c
  refine Finsupp.lhom_ext fun s r => ?_
  simp [cap, cup, cochainCupAux_apply, mul_assoc]

/-- Chains with the same values are equal. -/
theorem chains_ext {m : ℕ} {c c' : Chains k X m}
    (h : ∀ ψ : X _⦋m⦌ → k, Finsupp.linearCombination k ψ c = Finsupp.linearCombination k ψ c') :
    c = c' := by
  classical
  refine Finsupp.ext fun t => ?_
  have e : Finsupp.linearCombination k (Pi.single t (1 : k)) = Finsupp.lapply t :=
    Finsupp.lhom_ext fun s r => by simp [Pi.single_apply, Finsupp.single_apply]
  have := h (Pi.single t 1)
  rwa [e] at this

/-- The boundary of a cap by a cocycle. -/
theorem chainBoundary_cap {q : ℕ} {φ : X _⦋q⦌ → k} (hφ : SSet.coboundary φ = 0) (m : ℕ)
    (c : Chains k X (q + m + 1)) :
    chainBoundary m (cap φ (m + 1) c) = (-1 : ℤ) ^ q • cap φ m (chainBoundary (q + m) c) := by
  refine chains_ext fun ψ => ?_
  rw [← linearCombination_coboundary, value_cap, map_zsmul, value_cap,
    ← linearCombination_coboundary, coboundary_cup_of_cocycle hφ]
  change Finsupp.linearCombination k (cup q (m + 1) (q + m + 1) φ _) c = _
  rw [← Finsupp.bilinearCombination_apply (R := k) (S := k),
    ← Finsupp.bilinearCombination_apply (R := k) (S := k), map_zsmul, LinearMap.smul_apply,
    smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The cap is natural. -/
theorem cap_chainMap (f : X ⟶ Y) {q : ℕ} (φ : Y _⦋q⦌ → k) (m : ℕ) (c : Chains k X (q + m)) :
    cap φ m (chainMap f (q + m) c) = chainMap f m (cap (SSet.pullCochain f φ) m c) := by
  refine chains_ext fun ψ => ?_
  rw [value_cap, ← linearCombination_pullCochain, ← linearCombination_pullCochain, value_cap,
    pullCochain_cup]

/-- The cap keeps chains in a subcomplex. -/
theorem cap_mem_supp {q : ℕ} (φ : X _⦋q⦌ → k) {m : ℕ} {A : X.Subcomplex}
    {c : Chains k X (q + m)} (hc : c ∈ supp A (q + m)) : cap φ m c ∈ supp A m := by
  rw [cap, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (A.map _ (hc hs))

/-- A cochain that vanishes on a subcomplex caps its chains to zero. -/
theorem cap_eq_zero {q : ℕ} {φ : X _⦋q⦌ → k} {m : ℕ} {A : X.Subcomplex}
    (hφ : ∀ s ∈ A.obj (op ⦋q⦌), φ s = 0) {c : Chains k X (q + m)} (hc : c ∈ supp A (q + m)) :
    cap φ m c = 0 := by
  rw [cap, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  change c s • Finsupp.single _ (φ _) = 0
  rw [hφ _ (A.map _ (hc hs)), Finsupp.single_zero, smul_zero]

variable {E B B' : SSet.{u}}

/-- The cap by a cochain of the total space commutes with sums over faces. -/
theorem cap_faces {q : ℕ} (φ : E _⦋q⦌ → k) {n m : ℕ}
    (T : B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) (q + m)) (σ : B' _⦋n + 1⦌) :
    cap (lift φ) m (faces T σ) = faces (fun τ => cap (lift φ) m (T τ)) σ := by
  simp only [faces_apply, map_sum, map_zsmul, cap_chainMap]
  rfl

variable (k) in
/-- The cochain of a simplex dual to its top dimensional simplex. -/
def topCochain (q : ℕ) : (Δ[q] : SSet.{u}) _⦋q⦌ → k := fun θ =>
  if SSet.stdSimplex.objEquiv θ = 𝟙 ⦋q⦌ then 1 else 0

variable (k) in
/-- The cochain of a simplex dual to its zeroth face. -/
def faceCochain (q : ℕ) : (Δ[q + 1] : SSet.{u}) _⦋q⦌ → k := fun θ =>
  if SSet.stdSimplex.objEquiv θ = SimplexCategory.δ (0 : Fin (q + 2)) then 1 else 0

/-- The dual of the zeroth face bounds the top cochain. -/
theorem coboundary_faceCochain (q : ℕ) :
    SSet.coboundary (faceCochain k q) = topCochain.{u} k (q + 1) := by
  classical
  funext x
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
  change ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
      (if SimplexCategory.δ i ≫ θ = SimplexCategory.δ (0 : Fin (q + 2)) then (1 : k) else 0) =
    if θ = 𝟙 ⦋q + 1⦌ then 1 else 0
  by_cases hθ : Mono θ
  · obtain rfl : θ = 𝟙 _ := SimplexCategory.eq_id_of_mono θ
    simp only [Category.comp_id, if_pos]
    rw [Finset.sum_eq_single (0 : Fin (q + 2))]
    · simp
    · intro i _ hi
      rw [if_neg fun h => hi (SimplexCategory.δ_injective h), smul_zero]
    · simp
  · rw [if_neg fun h => hθ (by rw [h]; infer_instance)]
    rw [SimplexCategory.mono_iff_injective] at hθ
    obtain ⟨j, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hθ
    rw [Finset.sum_eq_add j.castSucc j.succ Fin.castSucc_lt_succ.ne]
    · have h₁ : SimplexCategory.δ j.castSucc ≫ SimplexCategory.σ j ≫ θ' = θ' := by
        rw [← Category.assoc, SimplexCategory.δ_comp_σ_self, Category.id_comp]
      have h₂ : SimplexCategory.δ j.succ ≫ SimplexCategory.σ j ≫ θ' = θ' := by
        rw [← Category.assoc, SimplexCategory.δ_comp_σ_succ, Category.id_comp]
      rw [h₁, h₂, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
        add_neg_cancel]
    · intro i _ hi
      rw [if_neg, smul_zero]
      intro h
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi.1.symm
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hi.2.symm
      have hab : (0 : Fin (q + 2)).succAbove a = (0 : Fin (q + 2)).succAbove b := by
        refine ((congrArg (fun g => g.toOrderHom a) h).symm.trans ?_).trans
          (congrArg (fun g => g.toOrderHom b) h)
        change θ'.toOrderHom (j.predAbove (i.succAbove a)) =
          θ'.toOrderHom (j.predAbove (i.succAbove b))
        rw [ha, hb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
      rw [Fin.succAbove_right_injective hab, hb] at ha
      exact Fin.castSucc_lt_succ.ne ha.symm
    · simp
    · simp

variable {p : E ⟶ B} {e : E _⦋2⦌ → k} {r : k} {f : B' ⟶ B}
  {T : ∀ n, B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) (n + 2)}

/-- The top cochain of a simplex times the class of the fibre has the starting value. -/
theorem IsTransfer.value_topCochain (hT : IsTransfer p e r f T) (he : SSet.coboundary e = 0) :
    ∀ (q : ℕ) (σ : B' _⦋q⦌), Finsupp.linearCombination k
      (cup q 2 (q + 2) (SSet.pullCochain (snd E Δ[q]) (topCochain k q)) (lift e)) (T q σ) = r := by
  classical
  intro q
  induction q with
  | zero =>
    intro σ
    refine Eq.trans ?_ (hT.value σ)
    congr 2
    funext s
    rw [cup, cochainCupAux_apply, SSet.pullCochain_apply, topCochain,
      if_pos (Subsingleton.elim _ _),
      AlgebraicTopology.map_backFace_self _ 2 2 rfl]
    exact one_mul _
  | succ q ih =>
    intro σ
    have hde : SSet.coboundary (lift (n := q + 1) e) = 0 := by
      rw [lift, SSet.coboundary_pullCochain, he, SSet.pullCochain_zero]
    have h : cup (q + 1) 2 (q + 2 + 1)
        (SSet.pullCochain (snd E Δ[q + 1]) (topCochain k (q + 1))) (lift e) =
        SSet.coboundary (cup q 2 (q + 2)
          (SSet.pullCochain (snd E Δ[q + 1]) (faceCochain k q)) (lift e)) := by
      rw [coboundary_cup, hde, SSet.coboundary_pullCochain, coboundary_faceCochain, cup, cup,
        map_zero, smul_zero, add_zero]
    change Finsupp.linearCombination k (cup (q + 1) 2 (q + 2 + 1) _ _) (T (q + 1) σ) = r
    rw [h, linearCombination_coboundary, hT.boundary, faces_apply, map_sum,
      Finset.sum_eq_single (0 : Fin (q + 2))]
    · rw [map_zsmul, ← linearCombination_pullCochain, pullCochain_cup, Fin.val_zero, pow_zero,
        one_smul]
      refine Eq.trans ?_ (ih (B'.δ 0 σ))
      congr 3
      funext s
      change (if SSet.stdSimplex.objEquiv s.2 ≫ SimplexCategory.δ (0 : Fin (q + 2)) =
        SimplexCategory.δ (0 : Fin (q + 2)) then (1 : k) else 0) = _
      exact if_congr ⟨fun hs => (cancel_mono (SimplexCategory.δ (0 : Fin (q + 2)))).1
        (hs.trans (Category.id_comp _).symm), fun hs =>
        (congrArg (· ≫ SimplexCategory.δ (0 : Fin (q + 2))) hs).trans (Category.id_comp _)⟩ rfl rfl
    · intro i _ hi
      have hzero : SSet.pullCochain (push E (SimplexCategory.δ i))
          (SSet.pullCochain (snd E Δ[q + 1]) (faceCochain k q)) = 0 := by
        funext s
        refine if_neg fun hs => ?_
        obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 hi
        exact Fin.succAbove_ne a.succ _ ((congrArg (fun g => g.toOrderHom a) hs).trans
          (Fin.succAbove_zero_apply a))
      rw [map_zsmul, ← linearCombination_pullCochain, pullCochain_cup, hzero, cup, map_zero,
        LinearMap.zero_apply, Finsupp.linearCombination_zero, LinearMap.zero_apply, smul_zero]
    · simp

end StableMappingClass.FibreTransfer
