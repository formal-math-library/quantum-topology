import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Blocks
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Cocycle
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightMonomials

/-!
# The blocks of the exchange on a sum of simples

Let `Z` be a sum of simples with given highest weight vectors. The exchange of `Z` with itself
respects the summands, so after projection of the factor that moves to the left on a summand and
one of its two top weights it is one of the four blocks.

## Main definitions

* `Canon.WeightRepresentation.Summands`: simples with highest weight vectors, split off in `Z`.

## Main results

* `Canon.WeightRepresentation.Summands.exists_pass`, `exists_raise`, `exists_lower`, `exists_swap`
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

open QuantumGroup

/-- A morphism commutes with the monomials in the `E i` and in the `F i`. -/
theorem map_monomial {V W : WeightRepresentation D.weightLattice q} (f : V ⟶ W) (s : List I)
    (x : V.space) :
    f.toLinearMap (V.monomialE s x) = W.monomialE s (f.toLinearMap x) ∧
      f.toLinearMap (V.monomialF s x) = W.monomialF s (f.toLinearMap x) := by
  induction s generalizing x with
  | nil => simp [monomialE, monomialF]
  | cons i s ih =>
    simp only [monomialE, monomialF, List.map_cons, List.prod_cons, Module.End.mul_apply,
      f.comm_E, f.comm_F] at ih ⊢
    exact ⟨congrArg _ (ih x).1, congrArg _ (ih x).2⟩

/-- A subrepresentation needs no more depth. -/
theorem IsFusible.of_injective {U U' W W' : WeightRepresentation D.weightLattice q} {l : I → ℤ}
    (hl : IsFusible W W' l) (f : U ⟶ W) (hf : Function.Injective f.toLinearMap) (g : U' ⟶ W')
    (hg : Function.Injective g.toLinearMap) : IsFusible U U' l := by
  have key : ∀ {V V' : WeightRepresentation D.weightLattice q} (h : V ⟶ V'),
      Function.Injective h.toLinearMap → ∀ μ, V.weightSpace μ ≠ ⊥ → V'.weightSpace μ ≠ ⊥ := by
    intro V V' h hh μ hμ
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
    exact (Submodule.ne_bot_iff _).2
      ⟨_, h.map_mem μ x hx, fun e => hx0 (hh (e.trans (map_zero _).symm))⟩
  exact ⟨fun η μ h₁ h₂ => hl.isBig_fst η μ (key f hf μ h₁) (key f hf _ h₂),
    fun μ hμ => hl.isDominant μ (key f hf μ hμ),
    fun μ hμ η ν h₁ h₂ => hl.isBig_snd μ (key f hf μ hμ) η ν (key g hg ν h₁) (key g hg _ h₂)⟩

/-- Simples with highest weight vectors, split off in `Z`. -/
structure Summands (Z : WeightRepresentation D.weightLattice q) (R : Type) where
  /-- The summands. -/
  rep : R → WeightRepresentation D.weightLattice q
  /-- The highest weights. -/
  wt : R → I → ℤ
  /-- The highest weight vectors. -/
  top : ∀ r, (rep r).space
  /-- The coefficients of the highest weight vectors. -/
  coeff : ∀ r, (rep r).space →ₗ[k] k
  isHighest : ∀ r, IsHighest (rep r) (wt r) (top r) (coeff r)
  /-- The inclusions. -/
  incl : ∀ r, rep r ⟶ Z
  /-- The projections. -/
  proj : ∀ r, Z ⟶ rep r
  proj_incl : ∀ r x, (proj r).toLinearMap ((incl r).toLinearMap x) = x

namespace Summands

variable {Z : WeightRepresentation D.weightLattice q} {R : Type} (S : Summands Z R)

/-- The inclusions of the summands are injective. -/
theorem incl_injective (r : R) : Function.Injective (S.incl r).toLinearMap :=
  Function.LeftInverse.injective (S.proj_incl r)

/-- The highest weight vector of the summand `r` in `Z`. -/
def topVec (r : R) : Z.space := (S.incl r).toLinearMap (S.top r)

/-- Its image under `F i`. -/
def lowVec (r : R) (i : I) : Z.space := Z.F i (S.topVec r)

/-- The projection of `Z` on the weight `ρ` of the summand `r`. -/
def line (r : R) (ρ : I → ℤ) : Module.End k Z.space :=
  Z.weightProj ρ ∘ₗ (S.incl r).toLinearMap ∘ₗ (S.proj r).toLinearMap

variable (hD : D.IsFiniteType) {r s : R}

include hD

omit hD in
/-- On its own summand the projection of a line is the projection on the weight. -/
theorem line_incl (ρ : I → ℤ) (x : (S.rep s).space) :
    S.line s ρ ((S.incl s).toLinearMap x) = (S.incl s).toLinearMap ((S.rep s).weightProj ρ x) := by
  simp [line, S.proj_incl, map_weightProj (S.incl s).toLinearMap (S.incl s).map_mem]

/-- The projection on the highest line, tensored, is the contraction with the coefficient. -/
theorem line_top (t : (S.rep s).space ⊗[k] (S.rep r).space) :
    (S.line s (S.wt s)).rTensor Z.space
        (TensorProduct.map (S.incl s).toLinearMap (S.incl r).toLinearMap t) =
      S.topVec s ⊗ₜ[k] (S.incl r).toLinearMap (slice (S.rep r) (S.coeff s) t) := by
  have h := S.isHighest s
  refine LinearMap.congr_fun (f := (S.line s (S.wt s)).rTensor Z.space ∘ₗ
      TensorProduct.map (S.incl s).toLinearMap (S.incl r).toLinearMap)
    (g := TensorProduct.mk k Z.space Z.space (S.topVec s) ∘ₗ (S.incl r).toLinearMap ∘ₗ
      slice (S.rep r) (S.coeff s)) (TensorProduct.ext' fun b x => ?_) t
  have e : (S.rep s).weightProj (S.wt s) b = S.coeff s b • S.top s := by
    rw [h.eq_smul_top hD ((S.rep s).weightProj_mem (S.wt s) b)]
    congr 1
    refine LinearMap.congr_fun (f := S.coeff s ∘ₗ (S.rep s).weightProj (S.wt s)) (g := S.coeff s)
      ((S.rep s).ext_weight fun ν y hy => ?_) b
    rcases eq_or_ne ν (S.wt s) with rfl | hne
    · simp [(S.rep s).weightProj_self hy]
    · simp [(S.rep s).weightProj_ne hne hy, h.apply_of_ne ν hne y hy]
  simp [line_incl, e, topVec, TensorProduct.smul_tmul]

/-- The projection on the line below the highest one, tensored. -/
theorem line_low {i : I} (hw : S.wt s i = 1) (t : (S.rep s).space ⊗[k] (S.rep r).space) :
    (S.line s (S.wt s - D.weightLattice.root i)).rTensor Z.space
        (TensorProduct.map (S.incl s).toLinearMap (S.incl r).toLinearMap t) =
      S.lowVec s i ⊗ₜ[k]
        (S.incl r).toLinearMap (slice (S.rep r) (S.coeff s ∘ₗ (S.rep s).E i) t) := by
  have h := S.isHighest s
  refine LinearMap.congr_fun
    (f := (S.line s (S.wt s - D.weightLattice.root i)).rTensor Z.space ∘ₗ
      TensorProduct.map (S.incl s).toLinearMap (S.incl r).toLinearMap)
    (g := TensorProduct.mk k Z.space Z.space (S.lowVec s i) ∘ₗ (S.incl r).toLinearMap ∘ₗ
      slice (S.rep r) (S.coeff s ∘ₗ (S.rep s).E i)) (TensorProduct.ext' fun b x => ?_) t
  have e : (S.rep s).weightProj (S.wt s - D.weightLattice.root i) b =
      S.coeff s ((S.rep s).E i b) • (S.rep s).F i (S.top s) := by
    have := h.smul_eq_smul_F_top hD
      ((S.rep s).weightProj_mem (S.wt s - D.weightLattice.root i) b)
    rw [hw, show qInt (q ^ D.d i) 1 = (1 : k) by simp [qInt, qNat], one_smul] at this
    rw [this]
    congr 1
    refine LinearMap.congr_fun
      (f := S.coeff s ∘ₗ (S.rep s).E i ∘ₗ (S.rep s).weightProj (S.wt s - D.weightLattice.root i))
      (g := S.coeff s ∘ₗ (S.rep s).E i) ((S.rep s).ext_weight fun ν y hy => ?_) b
    rcases eq_or_ne ν (S.wt s - D.weightLattice.root i) with rfl | hne
    · simp [(S.rep s).weightProj_self hy]
    · simp [(S.rep s).weightProj_ne hne hy, h.apply_of_ne _
        (fun e => hne (eq_sub_of_add_eq e)) _ ((S.rep s).E_mem i ν y hy)]
  simp [line_incl, e, lowVec, topVec, (S.incl s).comm_F, TensorProduct.smul_tmul]

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {L : WeightRepresentation D.weightLattice q}
  {l : I → ℤ} {v : L.space} {φ : L.space →ₗ[k] k} (h : IsHighest L l v φ)
  (hl : IsFusible Z Z l) {κ : (I → ℤ) → (I → ℤ) → kˣ} {c : Z.tensor Z ⟶ Z.tensor Z}
  (hc : IsRMatrixBraiding κ c) {J : Module.End k (Z.space ⊗[k] Z.space)}
  (hJ : IsFusion L Z Z l φ J)

include hq h hl hc hJ

/-- The exchange of two summands is the exchange of `Z` on them. -/
theorem exists_exchange (r s : R) :
    ∃ (c' : (S.rep r).tensor (S.rep s) ⟶ (S.rep s).tensor (S.rep r))
      (Jrs : Module.End k ((S.rep r).space ⊗[k] (S.rep s).space))
      (Jsr : Module.End k ((S.rep s).space ⊗[k] (S.rep r).space))
      (T : (S.rep r).space ⊗[k] (S.rep s).space →ₗ[k] (S.rep s).space ⊗[k] (S.rep r).space),
      IsRMatrixBraiding κ c' ∧ IsFusible (S.rep r) (S.rep s) l ∧
        IsFusible (S.rep s) (S.rep r) l ∧ IsFusion L (S.rep r) (S.rep s) l φ Jrs ∧
        IsFusion L (S.rep s) (S.rep r) l φ Jsr ∧ (∀ t, Jsr (T t) = c'.toLinearMap (Jrs t)) ∧
        ∀ t, J (TensorProduct.map (S.incl s).toLinearMap (S.incl r).toLinearMap (T t)) =
          c.toLinearMap
            (J (TensorProduct.map (S.incl r).toLinearMap (S.incl s).toLinearMap t)) := by
  have hid : Function.Injective (𝟙 Z : Z ⟶ Z).toLinearMap := fun a b e => e
  have hlr : ∀ r s, IsFusible (S.rep r) (S.rep s) l := fun r s =>
    hl.of_injective _ (S.incl_injective r) _ (S.incl_injective s)
  have hlZ : ∀ r, IsFusible (S.rep r) Z l := fun r =>
    hl.of_injective _ (S.incl_injective r) (𝟙 Z) hid
  obtain ⟨Jrs, hJrs⟩ := h.exists_isFusion hD hq (hlr r s)
  obtain ⟨Jsr, hJsr⟩ := h.exists_isFusion hD hq (hlr s r)
  have nat : ∀ {r s} {J₁ : Module.End k ((S.rep r).space ⊗[k] (S.rep s).space)},
      IsFusion L (S.rep r) (S.rep s) l φ J₁ → ∀ t,
      J (TensorProduct.map (S.incl r).toLinearMap (S.incl s).toLinearMap t) =
        TensorProduct.map (S.incl r).toLinearMap (S.incl s).toLinearMap (J₁ t) := by
    intro r s J₁ hJ₁ t
    obtain ⟨J₂, hJ₂⟩ := h.exists_isFusion hD hq (hlZ r)
    rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, LinearMap.comp_apply,
      IsFusion.map_rTensor hD hq h (hlZ r) hJ₂ (S.incl r) hl hJ,
      IsFusion.map_lTensor hD hq h (hlr r s) hJ₁ (S.incl s) hJ₂]
  let e := LinearEquiv.ofBijective Jsr (IsHighest.IsFusion.bijective h hD hq (hlr s r) hJsr)
  let c' : (S.rep r).tensor (S.rep s) ⟶ (S.rep s).tensor (S.rep r) :=
    tensorHom (S.incl r) (S.incl s) ≫ c ≫ tensorHom (S.proj s) (S.proj r)
  obtain ⟨θ₀, -, hser₀⟩ := hc.exists_series
  obtain ⟨hadd, hsymm, hroot, hstd, hall⟩ := hc
  have hsum : ∀ θ, IsSeriesMap κ θ c → ∀ μ ν, ∀ u ∈ (S.rep r).weightSpace μ, ∀ b ∈ (S.rep s).weightSpace ν,
      ∃ σ : Finset (List I), (∀ a ∉ σ, (S.rep r).monomialE a u = 0) ∧
        c.toLinearMap ((S.incl r).toLinearMap u ⊗ₜ (S.incl s).toLinearMap b) =
          TensorProduct.map (S.incl s).toLinearMap (S.incl r).toLinearMap
            (∑ a ∈ σ, (θ a).sum fun t x =>
              (x * (κ (μ + (a.map D.weightLattice.root).sum)
                (ν - (a.map D.weightLattice.root).sum) : k)) •
                  ((S.rep s).monomialF t b ⊗ₜ[k] (S.rep r).monomialE a u)) := by
    intro θ hser μ ν u hu b hb
    obtain ⟨σ, hσ, e⟩ := hser μ ν _ ((S.incl r).map_mem μ u hu) _ ((S.incl s).map_mem ν b hb)
    refine ⟨σ, fun a ha => S.incl_injective r ?_, ?_⟩
    · rw [(map_monomial _ a u).1, hσ a ha, map_zero]
    · rw [e, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun t _ => ?_
      rw [map_smul, TensorProduct.map_tmul, (map_monomial (S.incl s) t b).2,
        (map_monomial (S.incl r) a u).1]
  have hc' : ∀ θ, IsSeriesMap κ θ c → IsSeriesMap κ θ c' := fun θ hser μ ν u hu b hb => by
    obtain ⟨σ, hσ, e⟩ := hsum θ hser μ ν u hu b hb
    refine ⟨σ, hσ, ?_⟩
    change TensorProduct.map (S.proj s).toLinearMap (S.proj r).toLinearMap
      (c.toLinearMap ((S.incl r).toLinearMap u ⊗ₜ (S.incl s).toLinearMap b)) = _
    rw [e, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      show (S.proj s).toLinearMap ∘ₗ (S.incl s).toLinearMap = LinearMap.id from
        LinearMap.ext (S.proj_incl s),
      show (S.proj r).toLinearMap ∘ₗ (S.incl r).toLinearMap = LinearMap.id from
        LinearMap.ext (S.proj_incl r), TensorProduct.map_id, LinearMap.id_apply]
  refine ⟨c', Jrs, Jsr, e.symm.toLinearMap ∘ₗ c'.toLinearMap ∘ₗ Jrs,
    ⟨hadd, hsymm, hroot, hstd, fun θ hθ => hc' θ (hall θ hθ)⟩, hlr r s, hlr s r, hJrs, hJsr,
    fun t => e.apply_symm_apply _, fun t => ?_⟩
  rw [nat hJrs, nat hJsr]
  change TensorProduct.map (S.incl s).toLinearMap (S.incl r).toLinearMap
    (e (e.symm (c'.toLinearMap (Jrs t)))) = _
  rw [LinearEquiv.apply_symm_apply]
  refine LinearMap.congr_fun (f := TensorProduct.map (S.incl s).toLinearMap (S.incl r).toLinearMap
      ∘ₗ c'.toLinearMap)
    (g := c.toLinearMap ∘ₗ TensorProduct.map (S.incl r).toLinearMap (S.incl s).toLinearMap)
    ((S.rep r).ext_tensor (S.rep s) fun μ ν u hu b hb => ?_) (Jrs t)
  obtain ⟨σ, -, hσ⟩ := hsum θ₀ hser₀ μ ν u hu b hb
  change TensorProduct.map (S.incl s).toLinearMap (S.incl r).toLinearMap
      (TensorProduct.map (S.proj s).toLinearMap (S.proj r).toLinearMap
        (c.toLinearMap ((S.incl r).toLinearMap u ⊗ₜ (S.incl s).toLinearMap b))) =
    c.toLinearMap ((S.incl r).toLinearMap u ⊗ₜ (S.incl s).toLinearMap b)
  simp only [hσ, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    show (S.proj s).toLinearMap ∘ₗ (S.incl s).toLinearMap = LinearMap.id from
      LinearMap.ext (S.proj_incl s),
    show (S.proj r).toLinearMap ∘ₗ (S.incl r).toLinearMap = LinearMap.id from
      LinearMap.ext (S.proj_incl r), LinearMap.comp_id]

variable {μ : I → ℤ}

/-- A highest line moves left past any weight vector. -/
theorem exists_pass :
    ∃ e : k, e ≠ 0 ∧ ∀ u ∈ (S.rep r).weightSpace μ,
      ∃ w, J w = c.toLinearMap (J ((S.incl r).toLinearMap u ⊗ₜ S.topVec s)) ∧
        (S.line s (S.wt s)).rTensor Z.space w =
          e • (S.topVec s ⊗ₜ[k] (S.incl r).toLinearMap u) := by
  obtain ⟨c', J₁, J₂, T, hc', hl₁, hl₂, hJ₁, hJ₂, hT, hTZ⟩ := S.exists_exchange hD hq h hl hc hJ r s
  refine ⟨(κ μ (S.wt s) : k), Units.ne_zero _, fun u hu => ⟨_, hTZ (u ⊗ₜ S.top s), ?_⟩⟩
  rw [S.line_top hD, IsHighest.exchange_top hD hq h (S.isHighest s) hc' hl₁ hl₂ hJ₁ hJ₂ hT hu,
    map_smul, TensorProduct.tmul_smul]

variable {i : I} (hw : S.wt s i = 1) (hli : 0 < l i)

include hw hli

/-- A highest line moving left becomes the line below and raises. -/
theorem exists_raise :
    ∃ e : k, e ≠ 0 ∧ ∀ u ∈ (S.rep r).weightSpace μ,
      ∃ w, J w = c.toLinearMap (J ((S.incl r).toLinearMap u ⊗ₜ S.topVec s)) ∧
        (S.line s (S.wt s - D.weightLattice.root i)).rTensor Z.space w =
          e • (S.lowVec s i ⊗ₜ[k] (S.incl r).toLinearMap ((S.rep r).E i u)) := by
  obtain ⟨c', J₁, J₂, T, hc', hl₁, hl₂, hJ₁, hJ₂, hT, hTZ⟩ := S.exists_exchange hD hq h hl hc hJ r s
  refine ⟨(κ μ (S.wt s) : k) * (((q ^ D.d i) ^ (l i - μ i) : kˣ) : k) *
    (qInt (q ^ D.d i) (l i + 1))⁻¹, ?_,
    fun u hu => ⟨_, hTZ (u ⊗ₜ S.top s), ?_⟩⟩
  · exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
      (inv_ne_zero (qInt_qi_ne_zero hq i (by omega)))
  rw [S.line_low hD hw,
    IsHighest.exchange_raise hD hq h (S.isHighest s) hc' hl₁ hl₂ hJ₁ hJ₂ hT hu hw hli,
    map_smul, TensorProduct.tmul_smul]

variable (hμi : 0 < l i + μ i)

include hμi

omit hli in
/-- The line below moving left becomes highest and lowers. -/
theorem exists_lower :
    ∃ e : k, e ≠ 0 ∧ ∀ u ∈ (S.rep r).weightSpace μ,
      ∃ w, J w = c.toLinearMap (J ((S.incl r).toLinearMap u ⊗ₜ S.lowVec s i)) ∧
        (S.line s (S.wt s)).rTensor Z.space w =
          e • (S.topVec s ⊗ₜ[k] (S.incl r).toLinearMap ((S.rep r).F i u)) := by
  obtain ⟨c', J₁, J₂, T, hc', hl₁, hl₂, hJ₁, hJ₂, hT, hTZ⟩ := S.exists_exchange hD hq h hl hc hJ r s
  refine ⟨-((((q ^ D.d i) ^ (-(l i + 1)) : kˣ) : k) * (qInt (q ^ D.d i) (l i + μ i))⁻¹ *
      (κ (μ - D.weightLattice.root i) (S.wt s) : k)), ?_,
    fun u hu => ⟨_, (hTZ (u ⊗ₜ (S.rep s).F i (S.top s))).trans ?_, ?_⟩⟩
  · exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (Units.ne_zero _)
      (inv_ne_zero (qInt_qi_ne_zero hq i (by omega)))) (Units.ne_zero _))
  · rw [TensorProduct.map_tmul, (S.incl s).comm_F]
    rfl
  rw [S.line_top hD,
    IsHighest.exchange_lower hD hq h (S.isHighest s) hc' hl₁ hl₂ hJ₁ hJ₂ hT hu hw hμi,
    map_smul, TensorProduct.tmul_smul]

/-- The line below moves left past a vector killed by `E i`. -/
theorem exists_swap :
    ∃ e : k, e ≠ 0 ∧ ∀ u ∈ (S.rep r).weightSpace μ, (S.rep r).E i u = 0 →
      ∃ w, J w = c.toLinearMap (J ((S.incl r).toLinearMap u ⊗ₜ S.lowVec s i)) ∧
        (S.line s (S.wt s - D.weightLattice.root i)).rTensor Z.space w =
          e • (S.lowVec s i ⊗ₜ[k] (S.incl r).toLinearMap u) := by
  obtain ⟨c', J₁, J₂, T, hc', hl₁, hl₂, hJ₁, hJ₂, hT, hTZ⟩ := S.exists_exchange hD hq h hl hc hJ r s
  refine ⟨(κ μ (S.wt s - D.weightLattice.root i) : k) * (qInt (q ^ D.d i) (l i) *
      qInt (q ^ D.d i) (l i + μ i + 1) *
        (qInt (q ^ D.d i) (l i + μ i) * qInt (q ^ D.d i) (l i + 1))⁻¹), ?_,
    fun u hu hE => ⟨_, (hTZ (u ⊗ₜ (S.rep s).F i (S.top s))).trans ?_, ?_⟩⟩
  · exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero
      (mul_ne_zero (qInt_qi_ne_zero hq i (by omega)) (qInt_qi_ne_zero hq i (by omega)))
      (inv_ne_zero (mul_ne_zero (qInt_qi_ne_zero hq i (by omega))
        (qInt_qi_ne_zero hq i (by omega)))))
  · rw [TensorProduct.map_tmul, (S.incl s).comm_F]
    rfl
  rw [S.line_low hD hw,
    IsHighest.exchange_swap hD hq h (S.isHighest s) hc' hl₁ hl₂ hJ₁ hJ₂ hT hu hw hli hμi hE,
    map_smul, TensorProduct.tmul_smul]

end Summands

end WeightRepresentation

end Canon
