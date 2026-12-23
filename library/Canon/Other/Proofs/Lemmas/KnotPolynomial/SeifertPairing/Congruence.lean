import Canon.Other.Proofs.KnotPolynomial.SeifertMatrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertPairing.Carrier
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertPairing.Winding
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# All Seifert matrices of one surface are congruent

The linking of loops on a Seifert surface with push-offs is bilinear in their homology classes,
so a change of basis of the first homology changes a Seifert matrix by a congruence, and so do
loops of a smaller surface with the same normals.

## Main results

* `Canon.SeifertSurface.HasLinkingMatrix.eq_congr`
* `Canon.SeifertSurface.IsSeifertMatrix.exists_congr`
-/

noncomputable section

open Matrix Filter Topology

namespace Canon

open GaussIntegral

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- The inclusion of the surface in space. -/
def inclusion : C(F.carrier, EuclideanSpace ℝ (Fin 3)) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The push-off of the whole surface. -/
def pushOffMap (ε : ℝ) : C(F.carrier, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun p => F.pushOff ε p, (continuous_subtype_val.add
    ((continuousOn_iff_continuous_domRestrict.1 F.continuousOn_normal).const_smul ε))⟩

/-- A linking value on a combination of classes of loops. -/
lemma linkingWith_sum {n : ℕ} {x y : F.carrier} {δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hδ : ContDiff ℝ 1 δ) (hδp : Function.Periodic δ 1)
    (f : C(F.carrier, EuclideanSpace ℝ (Fin 3))) (hf : ∀ z s, δ s ≠ f z) (a : Path x y)
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ∀ i, ContDiff ℝ 1 (γ i))
    (hp : ∀ i, Function.Periodic (γ i) 1) (hm : ∀ i t, γ i t ∈ F.carrier) (h0 : ∀ i, γ i 0 = x)
    {φ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ i t, φ i t = f ⟨γ i t, hm i t⟩) (hd : ∀ i, AreDisjointLoops δ (φ i))
    (c : Fin n → ℤ) (g : FundamentalGroup F.carrier x)
    (hg : abelianizedClass g =
      ∑ i, c i • F.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i)) :
    linkingWith hδ hδp f hf y
        (abelianizedClass (FundamentalGroup.fundamentalGroupMulEquivOfPath a g)) =
      ∑ i, c i * linkingNumber (hd i) := by
  rw [linkingWith_conj, hg, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, smul_eq_mul]
  congr 1
  exact linkingWith_eq_linkingNumber hδ hδp f hf _ (fun t => (hφ i t).symm) (hd i)

/-- Loops on a surface whose classes are combinations, given by the columns of `P`, of those of
other loops have the linking matrix `Pᵀ * S * P`. -/
theorem HasLinkingMatrix.eq_congr {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    {S' : Matrix (Fin m) (Fin m) ℤ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ' : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} (hS : F.HasLinkingMatrix γ S)
    (hS' : F.HasLinkingMatrix γ' S') {x y : F.carrier} (a : Path x y)
    (hc : ∀ i, ContDiff ℝ 1 (γ i)) (hp : ∀ i, Function.Periodic (γ i) 1)
    (hm : ∀ i t, γ i t ∈ F.carrier) (h0 : ∀ i, γ i 0 = x)
    (hc' : ∀ i, Continuous (γ' i)) (hp' : ∀ i, Function.Periodic (γ' i) 1)
    (hm' : ∀ i t, γ' i t ∈ F.carrier) (h0' : ∀ i, γ' i 0 = y) (P : Matrix (Fin n) (Fin m) ℤ)
    (hclass : ∀ i, ∃ g : FundamentalGroup F.carrier x,
      abelianizedClass g = ∑ k, P k i • F.loopClass (γ k) (hc k).continuous (hp k) (hm k) (h0 k) ∧
        abelianizedClass (FundamentalGroup.fundamentalGroupMulEquivOfPath a g) =
          F.loopClass (γ' i) (hc' i) (hp' i) (hm' i) (h0' i)) :
    S' = Pᵀ * S * P := by
  refine Matrix.ext fun i j => ?_
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ F.carrier, F.pushOff ε p ∉ F.carrier :=
    F.eventually_pushOff_notMem
  obtain ⟨ε, hε, hSε, hS'ε⟩ := (hev.and ((eventually_all.2 fun k => eventually_all.2 (hS k)).and
    (eventually_all.2 fun k => eventually_all.2 (hS' k)))).exists
  have hmiss : ∀ {p q : EuclideanSpace ℝ (Fin 3)}, p ∈ F.carrier → q ∈ F.carrier →
      p ≠ F.pushOff ε q := fun hp hq e => hε _ hq (e ▸ hp)
  have hd : ∀ k j, AreDisjointLoops (γ k) fun t => F.pushOff ε (γ' j t) := fun k j =>
    ⟨hc k, (hS'ε j j).choose.contDiff_right, hp k, (hS'ε j j).choose.periodic_right,
      fun s t => hmiss (hm k s) (hm' j t)⟩
  -- linearity in the first loop
  have h₁ : ∀ i j, S' i j = ∑ k, P k i * linkingNumber (hd k j) := fun i j => by
    obtain ⟨g, hg, hg'⟩ := hclass i
    obtain ⟨hij, hval⟩ := hS'ε i j
    rw [← hval]
    have hsum := F.linkingWith_sum hij.contDiff_right hij.periodic_right F.inclusion
      (fun z s e => hmiss z.2 (hm' j s) e.symm) a hc hp hm h0 (φ := γ) (fun k t => rfl)
      (fun k => (hd k j).symm) _ g hg
    rw [hg'] at hsum
    have hloop := (linkingWith_eq_linkingNumber hij.contDiff_right hij.periodic_right F.inclusion
      (fun z s e => hmiss z.2 (hm' j s) e.symm) (x := y) _ (δ := γ' i) (fun t => rfl)
      hij.symm).symm.trans hsum
    rw [linkingNumber_comm hij] at hloop
    rw [hloop]
    exact Finset.sum_congr rfl fun k _ => by rw [linkingNumber_comm]
  -- linearity in the push-off
  have h₂ : ∀ k j, linkingNumber (hd k j) = ∑ l, P l j * S k l := fun k j => by
    obtain ⟨g, hg, hg'⟩ := hclass j
    have hkl : ∀ l, AreDisjointLoops (γ k) fun t => F.pushOff ε (γ l t) := fun l =>
      (hSε k l).choose
    have hsum := F.linkingWith_sum (hc k) (hp k) (F.pushOffMap ε)
      (fun z s => hmiss (hm k s) z.2) a hc hp hm h0
      (φ := fun l t => F.pushOff ε (γ l t)) (fun l t => rfl) hkl _ g hg
    rw [hg'] at hsum
    rw [(linkingWith_eq_linkingNumber (hc k) (hp k) (F.pushOffMap ε)
      (fun z s => hmiss (hm k s) z.2) (x := y) _ (δ := fun t => F.pushOff ε (γ' j t))
      (fun t => rfl) (hd k j)).symm.trans hsum]
    exact Finset.sum_congr rfl fun l _ => by rw [(hSε k l).choose_spec]
  rw [h₁ i j]
  simp only [h₂, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- Any two Seifert matrices of one surface are congruent by a unimodular matrix. -/
theorem IsSeifertMatrix.exists_congr {n m : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}
    {S' : Matrix (Fin m) (Fin m) ℤ} (h : F.IsSeifertMatrix S) (h' : F.IsSeifertMatrix S') :
    ∃ (P : Matrix (Fin n) (Fin m) ℤ) (Q : Matrix (Fin m) (Fin n) ℤ),
      P * Q = 1 ∧ Q * P = 1 ∧ S' = Pᵀ * S * P := by
  obtain ⟨x, γ, hc, hp, hm, h0, hb, hS⟩ := h
  obtain ⟨y, γ', hc', hp', hm', h0', hb', hS'⟩ := h'
  have := F.pathConnectedSpace_carrier
  let a : Path x y := PathConnectedSpace.somePath x y
  let ψ := (MulEquiv.abelianizationCongr
    (FundamentalGroup.fundamentalGroupMulEquivOfPath a)).toAdditive
  let comb : (Fin n → ℤ) →+ AbelianizedFundamentalGroup F.carrier x :=
    { toFun := fun c => ∑ i, c i • F.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i)
      map_zero' := by simp
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib] }
  let comb' : (Fin m → ℤ) →+ AbelianizedFundamentalGroup F.carrier y :=
    { toFun := fun c => ∑ i, c i • F.loopClass (γ' i) (hc' i).continuous (hp' i) (hm' i) (h0' i)
      map_zero' := by simp
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib] }
  let E : (Fin m → ℤ) ≃+ (Fin n → ℤ) :=
    (AddEquiv.ofBijective comb' hb').trans (ψ.symm.trans (AddEquiv.ofBijective comb hb).symm)
  let P := LinearMap.toMatrix' E.toIntLinearEquiv.toLinearMap
  let Q := LinearMap.toMatrix' E.toIntLinearEquiv.symm.toLinearMap
  refine ⟨P, Q, ?_, ?_, HasLinkingMatrix.eq_congr F hS hS' a hc hp hm h0
    (fun i => (hc' i).continuous) hp' hm' h0' P ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  have hcol : ∀ i, comb (fun k => P k i) = ψ.symm (comb' (Pi.single i 1)) := fun i => by
    have : (fun k => P k i) = E (Pi.single i 1) := funext fun k => by
      simp [P, LinearMap.toMatrix'_apply]
    rw [this]
    exact (AddEquiv.ofBijective comb hb).apply_symm_apply _
  refine fun i => ?_
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul (comb fun k => P k i))
  have hg' : abelianizedClass g = comb fun k => P k i := congrArg Additive.ofMul hg
  refine ⟨g, hg', ?_⟩
  calc abelianizedClass (FundamentalGroup.fundamentalGroupMulEquivOfPath a g)
      = ψ (abelianizedClass g) := rfl
    _ = comb' (Pi.single i 1) := by rw [hg', hcol, AddEquiv.apply_symm_apply]
    _ = _ := by
        simp only [comb', AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_apply, ite_smul,
          one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end SeifertSurface

end Canon
