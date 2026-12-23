import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Collar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertPairing.Congruence
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Linking with the basis loops of a Seifert surface

Linking with each of finitely many loops on a Seifert surface is a homomorphism on the first
homology of the complement of the surface in space. After the two push-offs of the surface it is
given by the Seifert matrix and by its transpose.

## Main results

* `Canon.SeifertSurface.eventually_linkingVector_side`: `L ∘ A = S` and `L ∘ B = Sᵀ`.
-/

noncomputable section

open Matrix Filter Set Topology

namespace Canon

namespace GaussIntegral

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Linking with a curve commutes with maps. -/
theorem linkingWith_map (hγ : ContDiff ℝ 1 γ) (hγp : Function.Periodic γ 1)
    (f : C(X, EuclideanSpace ℝ (Fin 3))) (hf : ∀ y s, γ s ≠ f y) (g : C(Y, X)) (y : Y)
    (c : AbelianizedFundamentalGroup Y y) :
    linkingWith hγ hγp f hf (g y) (AbelianizedFundamentalGroup.map g y c) =
      linkingWith hγ hγp (f.comp g) (fun z => hf (g z)) y c := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul c)
  obtain rfl : abelianizedClass a = c := congrArg Additive.ofMul ha
  induction a using Path.Homotopic.Quotient.ind with
  | mk p => rfl

end GaussIntegral

open GaussIntegral

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- The inclusion of the complement of the surface in space. -/
def complementInclusion : C(↥F.carrierᶜ, EuclideanSpace ℝ (Fin 3)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- For small amounts both push-offs miss the surface. -/
theorem eventually_pushOff_notMem_both :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p ∈ F.carrier,
      F.pushOff s p ∉ F.carrier ∧ F.pushOff (-s) p ∉ F.carrier := by
  obtain ⟨δ, ⟨hinj, -⟩, hδ0⟩ := (F.eventually_collar.and self_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ from hδ0)] with s hs p hp
  exact ⟨F.pushOff_notMem hinj hp ⟨by linarith [hs.1, hs.2], hs.2⟩ hs.1.ne',
    F.pushOff_notMem hinj hp ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩ (by linarith [hs.1])⟩

/-- The push-off of the surface as a map into its complement. -/
def side (ε : ℝ) (h : ∀ p ∈ F.carrier, F.pushOff ε p ∉ F.carrier) : C(F.carrier, ↥F.carrierᶜ) :=
  ⟨fun p => ⟨F.pushOff ε p, h p p.2⟩, (F.pushOffMap ε).continuous.subtype_mk _⟩

/-- A loop on the surface misses the complement. -/
lemma ne_complement {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hδ : ∀ t, δ t ∈ F.carrier)
    (z : ↥F.carrierᶜ) (s : ℝ) : δ s ≠ F.complementInclusion z := fun e => z.2 <| by
  rw [← show δ s = z from e]
  exact hδ s

/-- For all small amounts `s` and any two loops `α` and `β` on the surface, each misses the
push-offs of the other, and `α` links `β` pushed against the normal as `β` links `α` pushed along
it. -/
theorem eventually_linkingNumber_swap :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ {α β : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 α →
      Function.Periodic α 1 → (∀ t, α t ∈ F.carrier) → ContDiff ℝ 1 β → Function.Periodic β 1 →
      (∀ t, β t ∈ F.carrier) →
      AreDisjointLoops α (fun t => F.pushOff s (β t)) ∧
        ∃ hneg : AreDisjointLoops α fun t => F.pushOff (-s) (β t),
          ∀ h : AreDisjointLoops β fun t => F.pushOff s (α t),
            linkingNumber hneg = linkingNumber h := by
  obtain ⟨δ, ⟨hinj, -⟩, hδ0⟩ := (F.eventually_collar.and self_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ from hδ0)] with s hs α β hα hαp hαm hβ hβp hβm
  have hpush : ∀ (a : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 γ →
      (∀ t, γ t ∈ F.carrier) → ContDiff ℝ 1 fun t => F.pushOff a (γ t) := fun a γ hγ hγm =>
    hγ.add ((F.contDiff_normal_comp hγ hγm).const_smul a)
  have hper : ∀ (a : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}, Function.Periodic γ 1 →
      Function.Periodic (fun t => F.pushOff a (γ t)) 1 := fun a γ hγ t => by simp only [hγ t]
  have hne : ∀ (a b : ℝ), a ∈ Ioo (-δ) δ → b ∈ Ioo (-δ) δ → a ≠ b → ∀ p ∈ F.carrier,
      ∀ q ∈ F.carrier, F.pushOff a p ≠ F.pushOff b q := fun a b ha hb hab p hp q hq e =>
    hab (congrArg Prod.snd (hinj (x₁ := (p, a)) ⟨hp, ha⟩ (x₂ := (q, b)) ⟨hq, hb⟩ e))
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hs' : s ∈ Ioo (-δ) δ := ⟨by linarith [hs.1, hs.2], hs.2⟩
  have hns : -s ∈ Ioo (-δ) δ := ⟨by linarith [hs.2], by linarith [hs.1, hs.2]⟩
  have e0 : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (fun t => F.pushOff 0 (γ t)) = γ := fun γ => by
    simp [pushOff]
  have hdisj : ∀ (a b : ℝ), a ∈ Ioo (-δ) δ → b ∈ Ioo (-δ) δ → a ≠ b →
      ∀ {γ η : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 γ → Function.Periodic γ 1 →
        (∀ t, γ t ∈ F.carrier) → ContDiff ℝ 1 η → Function.Periodic η 1 →
        (∀ t, η t ∈ F.carrier) →
        AreDisjointLoops (fun t => F.pushOff a (γ t)) fun t => F.pushOff b (η t) :=
    fun a b ha hb hab γ η hγ hγp hγm hη hηp hηm => ⟨hpush a hγ hγm, hpush b hη hηm, hper a hγp,
      hper b hηp, fun t u => hne a b ha hb hab _ (hγm t) _ (hηm u)⟩
  have h1 : AreDisjointLoops α fun t => F.pushOff s (β t) := by
    simpa only [e0] using hdisj 0 s h0 hs' hs.1.ne hα hαp hαm hβ hβp hβm
  have h2 : AreDisjointLoops α fun t => F.pushOff (-s) (β t) := by
    simpa only [e0] using hdisj 0 (-s) h0 hns (by linarith [hs.1]) hα hαp hαm hβ hβp hβm
  refine ⟨h1, h2, fun h => linkingNumber_eq_of_eq_intCast h2 ?_⟩
  let A : unitInterval → ℝ := fun u => u * s
  let B : unitInterval → ℝ := fun u => (u - 1) * s
  have hd : ∀ u, AreDisjointLoops (fun t => F.pushOff (A u) (α t))
      (fun t => F.pushOff (B u) (β t)) := fun u =>
    hdisj _ _ ⟨by nlinarith [u.2.1, hs.1, hs.2], by nlinarith [u.2.2, hs.1, hs.2]⟩
      ⟨by nlinarith [u.2.1, hs.1, hs.2], by nlinarith [u.2.2, hs.1, hs.2]⟩
      (fun e => hs.1.ne' (by simp only [A, B] at e; linarith)) hα hαp hαm hβ hβp hβm
  have hcont : ∀ (C : unitInterval → ℝ), Continuous C → ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ 1 γ → (∀ t, γ t ∈ F.carrier) →
      Continuous (fun q : unitInterval × ℝ => F.pushOff (C q.1) (γ q.2)) ∧
        Continuous fun q : unitInterval × ℝ =>
          deriv (fun t => F.pushOff (C q.1) (γ t)) q.2 := fun C hC γ hγ hγm => by
    have hw := F.contDiff_normal_comp hγ hγm
    refine ⟨(hγ.continuous.comp continuous_snd).add ((hC.comp continuous_fst).smul
      (hw.continuous.comp continuous_snd)), ?_⟩
    have e : (fun q : unitInterval × ℝ => deriv (fun t => F.pushOff (C q.1) (γ t)) q.2) =
        fun q => deriv γ q.2 + C q.1 • deriv (fun t => F.normal (γ t)) q.2 :=
      funext fun q => ((hγ.differentiable one_ne_zero q.2).hasDerivAt.add
        ((hw.differentiable one_ne_zero q.2).hasDerivAt.const_smul (C q.1))).deriv
    rw [e]
    exact ((hγ.continuous_deriv le_rfl).comp continuous_snd).add
      ((hC.comp continuous_fst).smul ((hw.continuous_deriv le_rfl).comp continuous_snd))
  have hA := hcont A (by fun_prop) hα hαm
  have hB := hcont B (by fun_prop) hβ hβm
  have hg := gaussLinkingIntegral_eq_of_homotopy hA.1 hA.2 hB.1 hB.2 hd 0 1
  obtain ⟨hA0, hA1, hB0, hB1⟩ : A 0 = 0 ∧ A 1 = s ∧ B 0 = -s ∧ B 1 = 0 := by simp [A, B]
  rw [hA0, hA1, hB0, hB1, e0, e0] at hg
  rw [hg, ← linkingNumber_cast h.symm, linkingNumber_comm h]

variable {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ∀ i, ContDiff ℝ 1 (γ i))
  (hp : ∀ i, Function.Periodic (γ i) 1) (hm : ∀ i t, γ i t ∈ F.carrier)

/-- The linking numbers with the loops `γ i` of classes in the complement of the surface. -/
def linkingVector (y : ↥F.carrierᶜ) : AbelianizedFundamentalGroup ↥F.carrierᶜ y →+ (Fin n → ℤ) :=
  AddMonoidHom.pi fun i =>
    linkingWith (hc i) (hp i) F.complementInclusion (F.ne_complement (hm i)) y

/-- The linking numbers of a class do not depend on the base point. -/
theorem linkingVector_conj {y z : ↥F.carrierᶜ} (a : Path y z)
    (g : FundamentalGroup ↥F.carrierᶜ y) :
    F.linkingVector hc hp hm z
        (abelianizedClass (FundamentalGroup.fundamentalGroupMulEquivOfPath a g)) =
      F.linkingVector hc hp hm y (abelianizedClass g) :=
  funext fun i =>
    linkingWith_conj (hc i) (hp i) F.complementInclusion (F.ne_complement (hm i)) a g

include hc hp hm in
/-- For loops with a linking matrix and all small amounts `s`, the two loops pushed along and
against the normal link as the matrix says. -/
theorem eventually_linkingNumber_sides {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : F.HasLinkingMatrix γ S) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i j,
      (∃ h : AreDisjointLoops (γ i) (fun t => F.pushOff s (γ j t)), linkingNumber h = S i j) ∧
      ∃ h : AreDisjointLoops (γ i) (fun t => F.pushOff (-s) (γ j t)), linkingNumber h = S j i := by
  filter_upwards [(eventually_all.2 fun i => eventually_all.2 (hS i) :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i j,
        ∃ h : AreDisjointLoops (γ i) (fun t => F.pushOff s (γ j t)), linkingNumber h = S i j),
    F.eventually_linkingNumber_swap] with s hs hswap i j
  obtain ⟨-, hneg, hswap⟩ := hswap (hc i) (hp i) (hm i) (hc j) (hp j) (hm j)
  obtain ⟨hji, hval⟩ := hs j i
  exact ⟨hs i j, hneg, (hswap hji).trans hval⟩

/-- For loops `γ i` from one point of the surface with linking matrix `S` and all small amounts
`s`, the class `∑ c i • [γ i]` pushed along the normal has the linking numbers `S c`, and pushed
against it `Sᵀ c`. -/
theorem eventually_linkingVector_side {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : F.HasLinkingMatrix γ S) {x : F.carrier} (h0 : ∀ i, γ i 0 = x) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ (hpos : ∀ p ∈ F.carrier, F.pushOff s p ∉ F.carrier)
      (hneg : ∀ p ∈ F.carrier, F.pushOff (-s) p ∉ F.carrier), ∀ c : Fin n → ℤ,
      F.linkingVector hc hp hm (F.side s hpos x) (AbelianizedFundamentalGroup.map (F.side s hpos) x
          (∑ i, c i • F.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i))) = S *ᵥ c ∧
      F.linkingVector hc hp hm (F.side (-s) hneg x) (AbelianizedFundamentalGroup.map (F.side (-s) hneg) x
          (∑ i, c i • F.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i))) = Sᵀ *ᵥ c := by
  filter_upwards [F.eventually_linkingNumber_sides hc hp hm hS,
    F.eventually_pushOff_notMem_both] with s hs hmiss
  refine ⟨fun p hp' => (hmiss p hp').1, fun p hp' => (hmiss p hp').2, fun c => ?_⟩
  have key : ∀ (ε : ℝ) (h : ∀ p ∈ F.carrier, F.pushOff ε p ∉ F.carrier)
      (T : Matrix (Fin n) (Fin n) ℤ),
      (∀ i j, ∃ hd : AreDisjointLoops (γ i) (fun t => F.pushOff ε (γ j t)),
        linkingNumber hd = T i j) →
      F.linkingVector hc hp hm (F.side ε h x) (AbelianizedFundamentalGroup.map (F.side ε h) x
        (∑ i, c i • F.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i))) = T *ᵥ c := by
    intro ε h T hT
    funext i
    simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨hd, hval⟩ := hT i j
    rw [mul_comm, ← hval]
    congr 1
    show linkingWith (hc i) (hp i) F.complementInclusion _ _ _ = _
    rw [linkingWith_map]
    exact linkingWith_eq_linkingNumber (hc i) (hp i) _ _ _ (δ := fun t => F.pushOff ε (γ j t))
      (fun t => rfl) hd
  exact ⟨key s _ S fun i j => (hs i j).1, key (-s) _ Sᵀ fun i j => (hs i j).2⟩

end SeifertSurface

end Canon
