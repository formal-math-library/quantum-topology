/-
Orbit maps of torus actions with finite stabilisers, and their homotopy quotients.
-/
import Canon.Lemmas.StableMappingClass.Recon.Gysin.RationalIso
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Tower
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Orbit maps of torus actions with finite stabilisers

A map is a torus quotient when it is open and onto, its fibres are the orbits, and every point of
the base has a slice: an open set of `ℂ^d` with a finite group acting linearly, mapped into the
space so that the orbit of the slice is open and two of its points are in one orbit exactly when
the finite group moves one to the other.  The homotopy quotient then maps to the base by an
isomorphism in complex cohomology.

## Main definitions

* `StableMappingClass.Recon.IsTorusQuotient`.
* `StableMappingClass.Recon.IsTorusQuotient.proj`: the map of the homotopy quotient to the base.

## Main results

* `StableMappingClass.Recon.IsTorusQuotient.bijective_map_proj`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Moduli
open scoped BoundedContinuousFunction

noncomputable section

namespace StableMappingClass.Recon

attribute [local instance] nonzeroSeqAction

/-- A chain homotopy from a homotopy: the images of a cycle differ by a boundary. -/
theorem exists_succBoundary_eq_push_sub {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) {S : Set X} {T : Set Y} (h : ∀ x ∈ S, ∀ t, H (t, x) ∈ T) {k : ℕ}
    {z : singularChain X k} (hz : z ∈ singularChainsIn X S k)
    (hdz : singularChainBoundary X k z = 0) :
    ∃ r ∈ singularChainsIn Y T (k + 1), succBoundary Y k r =
      singularChainPush k (homotopySlice H 1) z - singularChainPush k (homotopySlice H 0) z := by
  refine ⟨_, prismOperator_mem_singularChainsIn H k h hz, ?_⟩
  cases k with
  | zero => exact singularChainBoundary_prismOperator_zero H z
  | succ n =>
    exact (singularChainBoundary_prismOperator_succ H n z).trans
      (by rw [hdz, map_zero, sub_zero])

section Def

variable {ι : Type} {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [MulAction (ι → ℂˣ) P]

/-- The orbit map of a torus action with linear slices with finite groups. -/
structure IsTorusQuotient (p : C(P, X)) : Prop where
  isOpenMap : IsOpenMap p
  surjective : Function.Surjective p
  eq_iff : ∀ a b, p a = p b ↔ ∃ t : ι → ℂˣ, t • a = b
  exists_slice : ∀ x, ∃ (d : ℕ) (Γ : Type) (_ : Group Γ) (_ : Finite Γ)
    (act : Γ →* ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))) (χ : Γ →* (ι → ℂˣ)) (B : Set (Fin d → ℂ)),
    IsOpen B ∧ (∀ γ, ∀ v ∈ B, act γ v ∈ B) ∧ ∃ s : C(↥B, P), x ∈ range (p ∘ s) ∧
      IsOpenMap (fun a : (ι → ℂˣ) × ↥B => a.1 • s a.2) ∧
      ∀ (t : ι → ℂˣ) (b b' : ↥B), t • s b = s b' ↔ ∃ γ, act γ b.1 = b'.1 ∧ χ γ = t

end Def

variable {ι : Type} {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [MulAction (ι → ℂˣ) P]

namespace IsTorusQuotient

variable {p : C(P, X)} (hp : IsTorusQuotient (ι := ι) p)

/-- The map of the homotopy quotient to the base. -/
def proj : C(HomotopyQuotient ι P, X) :=
  ⟨Quotient.lift (fun a : P × (ι → NonzeroSeq) => p a.1) fun _ b hab => by
    obtain ⟨t, rfl⟩ := hab
    exact ((hp.eq_iff b.1 _).2 ⟨t.1, rfl⟩).symm,
    (p.continuous.comp continuous_fst).quotient_lift _⟩

variable [ContinuousSMul (ι → ℂˣ) P] [Fintype ι]

include hp in
omit [ContinuousSMul (ι → ℂˣ) P] [Fintype ι] in
/-- A slice followed by the orbit map is open. -/
theorem isOpenMap_comp_slice {d : ℕ} {B : Set (Fin d → ℂ)} (s : C(↥B, P))
    (hopen : IsOpenMap fun a : (ι → ℂˣ) × ↥B => a.1 • s a.2) :
    IsOpenMap (p.comp s) := fun O hO => by
  have h : (p.comp s) '' O = p '' ((fun a : (ι → ℂˣ) × ↥B => a.1 • s a.2) '' (univ ×ˢ O)) := by
    ext y
    simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, ⟨1, b, hb, rfl⟩, by rw [one_smul]; rfl⟩
    · rintro ⟨_, ⟨t, b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, (hp.eq_iff _ _).2 ⟨t, rfl⟩⟩
  rw [h]
  exact hp.isOpenMap _ (hopen _ (isOpen_univ.prod hO))

omit [Fintype ι] in
/-- A slice times the sequences is open in the homotopy quotient. -/
theorem isOpenMap_toHomotopyQuotient_slice {d : ℕ} {B : Set (Fin d → ℂ)} (s : C(↥B, P))
    (hopen : IsOpenMap fun a : (ι → ℂˣ) × ↥B => a.1 • s a.2) :
    IsOpenMap (toHomotopyQuotient.comp (s.prodMap (ContinuousMap.id (ι → NonzeroSeq)))) :=
  fun O hO => by
  let sh : (ι → ℂˣ) × (↥B × (ι → NonzeroSeq)) ≃ₜ
      ((ι → ℂˣ) × ↥B) × (ι → NonzeroSeq) :=
    { toFun := fun a => ((a.1, a.2.1), a.1 • a.2.2)
      invFun := fun a => (a.1.1, (a.1.2, a.1.1⁻¹ • a.2))
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hsh : IsOpenMap ((Prod.map (fun a : (ι → ℂˣ) × ↥B => a.1 • s a.2) id) ∘ sh) :=
    (hopen.prodMap IsOpenMap.id).comp sh.isOpenMap
  have h : (toHomotopyQuotient.comp (s.prodMap (ContinuousMap.id (ι → NonzeroSeq)))) '' O =
      toHomotopyQuotient (P := P) ''
      ((Prod.map (fun a : (ι → ℂˣ) × ↥B => a.1 • s a.2) id) ∘ sh) '' (univ ×ˢ O) := by
    ext y
    simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨b, e, hbe, rfl⟩
      exact ⟨_, _, ⟨1, b, e, hbe, rfl⟩, toOrbitSpace_eq_iff.2 ⟨1, by simp⟩⟩
    · rintro ⟨_, _, ⟨t, b, e, hbe, h⟩, rfl⟩
      refine ⟨b, e, hbe, ?_⟩
      rw [← h]
      exact (toOrbitSpace_eq_iff.2 ⟨⟨t, Subgroup.mem_top t⟩, rfl⟩).symm
  rw [h]
  exact (isOpenQuotientMap_toOrbitSpace (⊤ : Subgroup (ι → ℂˣ))).isOpenMap _
    (hsh _ (isOpen_univ.prod hO))

/-- The base isomorphism over the open subsets of the image of a slice. -/
theorem isRationalIso_proj {d : ℕ} {Γ : Type} [Group Γ] [Finite Γ]
    (act : Γ →* ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))) (χ : Γ →* (ι → ℂˣ)) {B : Set (Fin d → ℂ)}
    (hB : IsOpen B) (hact : ∀ γ, ∀ v ∈ B, act γ v ∈ B) (s : C(↥B, P))
    (hopen : IsOpenMap fun a : (ι → ℂˣ) × ↥B => a.1 • s a.2)
    (hfib : ∀ (t : ι → ℂˣ) (b b' : ↥B), t • s b = s b' ↔ ∃ γ, act γ b.1 = b'.1 ∧ χ γ = t)
    {W : Set X} (hW : IsOpen W) (hWs : W ⊆ range (p ∘ s)) : IsRationalIso hp.proj W := by
  have : Fintype Γ := Fintype.ofFinite Γ
  let _ : MulAction Γ ↥B :=
    { smul := fun γ b => ⟨act γ b.1, hact γ b.1 b.2⟩
      one_smul := fun b => Subtype.ext (by change act 1 b.1 = b.1; rw [map_one]; rfl)
      mul_smul := fun γ γ' b => Subtype.ext (by
        change act (γ * γ') b.1 = act γ (act γ' b.1)
        rw [map_mul]
        rfl) }
  have : ContinuousConstSMul Γ ↥B :=
    ⟨fun γ => ((act γ).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let _ : MulAction Γ (↥B × (ι → NonzeroSeq)) :=
    { smul := fun γ a => (γ • a.1, χ γ • a.2)
      one_smul := fun a => Prod.ext (one_smul Γ a.1) (by
        change χ 1 • a.2 = a.2
        rw [map_one, one_smul])
      mul_smul := fun γ γ' a => Prod.ext (mul_smul γ γ' a.1) (by
        change χ (γ * γ') • a.2 = χ γ • χ γ' • a.2
        rw [map_mul, mul_smul]) }
  have : ContinuousConstSMul Γ (↥B × (ι → NonzeroSeq)) :=
    ⟨fun γ => ((continuous_const_smul γ).comp continuous_fst).prodMk
      ((continuous_const_smul (χ γ)).comp continuous_snd)⟩
  -- the two charts
  let c : C(↥B, X) := p.comp s
  let c' : C(↥B × (ι → NonzeroSeq), HomotopyQuotient ι P) :=
    toHomotopyQuotient.comp (s.prodMap (ContinuousMap.id _))
  let pr : C(↥B × (ι → NonzeroSeq), ↥B) := ContinuousMap.fst
  have hcomm : hp.proj.comp c' = c.comp pr := ContinuousMap.ext fun _ => rfl
  have hc_open : IsOpenMap c := hp.isOpenMap_comp_slice s hopen
  have hc'_open : IsOpenMap c' := isOpenMap_toHomotopyQuotient_slice s hopen
  have hc_fib : ∀ a b, c a = c b ↔ ∃ γ : Γ, γ • a = b := fun a b => by
    refine (hp.eq_iff _ _).trans ⟨fun ⟨t, ht⟩ => ?_, fun ⟨γ, hγ⟩ => ⟨χ γ, ?_⟩⟩
    · obtain ⟨γ, hγ, -⟩ := (hfib t a b).1 ht
      exact ⟨γ, Subtype.ext hγ⟩
    · exact (hfib _ a b).2 ⟨γ, congrArg Subtype.val hγ, rfl⟩
  have hc'_fib : ∀ a b, c' a = c' b ↔ ∃ γ : Γ, γ • a = b := fun a b => by
    refine (eq_comm.trans toOrbitSpace_eq_iff).trans ⟨fun ⟨t, ht⟩ => ?_, fun ⟨γ, hγ⟩ =>
      ⟨⟨χ γ, Subgroup.mem_top _⟩, ?_⟩⟩
    · obtain ⟨γ, hγ, hχ⟩ := (hfib t.1 a.1 b.1).1 (congrArg Prod.fst ht)
      refine ⟨γ, Prod.ext (Subtype.ext hγ) ?_⟩
      change χ γ • a.2 = b.2
      rw [hχ]
      exact congrArg Prod.snd ht
    · rw [← hγ]
      exact Prod.ext ((hfib _ a.1 _).2 ⟨γ, rfl, rfl⟩) rfl
  -- the linear models
  let L : Γ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun γ =>
    (act γ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).restrictScalars ℝ
  let L' : Γ → ((Fin d → ℂ) × (ι → ℕ →ᵇ ℂ)) →L[ℝ] ((Fin d → ℂ) × (ι → ℕ →ᵇ ℂ)) := fun γ =>
    (L γ).prodMap (ContinuousLinearMap.pi fun i =>
      (((χ γ i : ℂ) • ContinuousLinearMap.id ℂ (ℕ →ᵇ ℂ)).restrictScalars ℝ).comp
        (ContinuousLinearMap.proj i))
  let j₁ : ↥B × (ι → NonzeroSeq) → (Fin d → ℂ) × (ι → ℕ →ᵇ ℂ) :=
    Prod.map Subtype.val fun e i => (e i).1
  have hj₁ : IsOpenEmbedding j₁ := by
    refine hB.isOpenEmbedding_subtypeVal.prodMap
      (IsOpenEmbedding.of_continuous_injective_isOpenMap (by fun_prop)
        (fun e e' h => funext fun i => Subtype.ext (congrFun h i)) ?_)
    exact IsOpenMap.piMap (fun _ => isOpen_ne.isOpenMap_subtype_val)
      (Filter.eventually_cofinite.2 (Set.toFinite _))
  have hrange' : hp.proj ⁻¹' W ⊆ range c' := fun u hu => by
    obtain ⟨⟨a, e⟩, rfl⟩ := Quotient.mk_surjective u
    obtain ⟨b, hb⟩ := hWs hu
    obtain ⟨t, ht⟩ := (hp.eq_iff a (s b)).1 hb.symm
    exact ⟨(b, t • e), toOrbitSpace_eq_iff.2 ⟨⟨t, Subgroup.mem_top t⟩, Prod.ext ht rfl⟩⟩
  have T : ∀ k, LiftsCycles c W k ∧ DetectsBoundaries Γ c W k := fun k =>
    liftsCycles_and_detectsBoundaries (L := L) hB.isOpenEmbedding_subtypeVal (fun _ _ => rfl)
      hc_open hc_fib hW hWs k
  have T' : ∀ k, LiftsCycles c' (hp.proj ⁻¹' W) k ∧
      DetectsBoundaries Γ c' (hp.proj ⁻¹' W) k := fun k =>
    liftsCycles_and_detectsBoundaries (L := L') hj₁ (fun _ _ => rfl) hc'_open hc'_fib
      (hW.preimage hp.proj.continuous) hrange' k
  obtain ⟨e₀, ⟨K⟩⟩ := (contractible_iff_id_nullhomotopic NonzeroSeq).1 inferInstance
  let j : C(↥B, HomotopyQuotient ι P) :=
    c'.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ fun _ => e₀))
  have hj : hp.proj.comp j = c := ContinuousMap.ext fun _ => rfl
  refine isRationalIso_of (fun k z hz hdz => ?_) fun k z' hz' hdz' b hb hdb => ?_
  · obtain ⟨N, hN, w, hw, hdw, r, hr, hNz⟩ := (T k).1 z hz hdz
    refine ⟨N, hN, singularChainPush k j w,
      singularChainPush_mem_singularChainsIn k j (fun x hx => hx) hw, ?_, r, hr, ?_⟩
    · rw [singularChainBoundary_singularChainPush, hdw, map_zero]
    · rw [hNz, ← singularChainPush_comp, hj]
  obtain ⟨N, hN, w, hw, hdw, r, hr, hNz⟩ := (T' k).1 z' hz' hdz'
  -- the image of the lift bounds, so its sum of translates bounds in the slice
  have hw₀ : singularChainPush k pr w ∈ singularChainsIn ↥B (c ⁻¹' W) k :=
    singularChainPush_mem_singularChainsIn k pr (fun x hx => hx) hw
  have hrW : singularChainPush (k + 1) hp.proj r ∈ singularChainsIn X W (k + 1) :=
    singularChainPush_mem_singularChainsIn (k + 1) hp.proj (fun x hx => hx) hr
  obtain ⟨M, hM, a, ha, hda⟩ := (T k).2 (singularChainPush k pr w) hw₀
    (by rw [singularChainBoundary_singularChainPush, hdw, map_zero])
    (N • b - singularChainPush (k + 1) hp.proj r)
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ hb) hrW) (by
      rw [map_sub, map_zsmul, hdb, succBoundary_singularChainPush, ← map_zsmul, hNz, map_add,
        add_sub_cancel_right, ← singularChainPush_comp, ← singularChainPush_comp, hcomm])
  -- moving the sequences to the constant one
  have hg : ∀ γ : Γ, ∃ q ∈ singularChainsIn (HomotopyQuotient ι P) (hp.proj ⁻¹' W) (k + 1),
      succBoundary _ k q = singularChainPush k j (singularChainPush k (translateMap Γ γ)
        (singularChainPush k pr w)) - singularChainPush k c' w := fun γ => by
    let H : C(unitInterval × (↥B × (ι → NonzeroSeq)), HomotopyQuotient ι P) :=
      c'.comp ⟨fun a => (γ • a.2.1, fun i => K (a.1, χ γ i • a.2.2 i)),
        ((continuous_const_smul γ).comp continuous_snd.fst).prodMk
          (continuous_pi fun i => K.continuous.comp (continuous_fst.prodMk
            ((continuous_const_smul (χ γ i)).comp
              ((continuous_apply i).comp continuous_snd.snd))))⟩
    obtain ⟨q, hq, hdq⟩ := exists_succBoundary_eq_push_sub H (T := hp.proj ⁻¹' W)
      (fun x hx t => by
        change c (γ • x.1) ∈ W
        rw [← (hc_fib x.1 _).2 ⟨γ, rfl⟩]
        exact hx) hw hdw
    refine ⟨q, hq, hdq.trans ?_⟩
    have h0 : homotopySlice H 0 = c' := by
      refine ContinuousMap.ext fun x => ?_
      refine Eq.trans ?_ ((hc'_fib x (γ • x)).2 ⟨γ, rfl⟩).symm
      exact congrArg c' (Prod.ext rfl (funext fun i => K.map_zero_left _))
    have h1 : homotopySlice H 1 = j.comp ((translateMap Γ γ).comp pr) :=
      ContinuousMap.ext fun x => congrArg c' (Prod.ext rfl (funext fun i => K.map_one_left _))
    rw [h0, h1, singularChainPush_comp k j, singularChainPush_comp k (translateMap Γ γ) pr]
  choose q hq hdq using hg
  have hcard : (Fintype.card Γ : ℤ) ≠ 0 := Int.natCast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨M * Fintype.card Γ * N, mul_ne_zero (mul_ne_zero hM hcard) hN,
    singularChainPush (k + 1) j a - M • ∑ γ, q γ + (M * Fintype.card Γ) • r,
    Submodule.add_mem _ (Submodule.sub_mem _
      (singularChainPush_mem_singularChainsIn _ j (fun x hx => hx) ha)
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun γ _ => hq γ)))
      (Submodule.smul_mem _ _ hr), ?_⟩
  rw [map_add, map_sub, map_zsmul, map_zsmul, map_sum, succBoundary_singularChainPush, hda,
    map_zsmul, transferSum_apply, map_sum, Finset.sum_congr rfl fun γ _ => hdq γ,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← natCast_zsmul,
    show succBoundary (HomotopyQuotient ι P) k r = N • z' - singularChainPush k c' w by
      rw [hNz, add_sub_cancel_left]]
  module

/-- **The homotopy quotient has the complex cohomology of the base.** -/
theorem bijective_map_proj (n : ℕ) :
    Function.Bijective (singularCohomologyB.map ℂ ℂ n hp.proj) := by
  refine IsRationalIso.bijective_map (isRationalIso_univ (fun x => ?_)
    (𝒰 := {U | IsOpen U ∧ ∀ W ⊆ U, IsOpen W → IsRationalIso hp.proj W}) (fun U hU => hU.1) ?_
    fun U hU => hU.2) n
  · obtain ⟨a, rfl⟩ := hp.surjective x
    exact ⟨toHomotopyQuotient (a, fun _ => NonzeroSeq.basic), rfl⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨d, Γ, _, _, act, χ, B, hB, hact, s, hx, hopen, hfib⟩ := hp.exists_slice x
  refine ⟨range (p ∘ s), ⟨?_, fun W hW hWo =>
    hp.isRationalIso_proj act χ hB hact s hopen hfib hWo hW⟩, hx⟩
  have h : range (p ∘ s) = p '' range fun a : (ι → ℂˣ) × ↥B => a.1 • s a.2 := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨_, ⟨(1, b), rfl⟩, by simp⟩
    · rintro ⟨_, ⟨⟨t, b⟩, rfl⟩, rfl⟩
      exact ⟨b, (hp.eq_iff _ _).2 ⟨t, rfl⟩⟩
  rw [h]
  exact hp.isOpenMap _ hopen.isOpen_range

end IsTorusQuotient

end StableMappingClass.Recon
