/-
Extensions of endomorphism algebras by a free set of coefficients.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Descend
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Weights

/-!
# Endomorphisms of an extended module

Let `Q` be a quotient of `J` copies of a module `M`, shifted by degrees that are positive except
for one copy, by copies of a subspace that is stable under the endomorphisms of `M` and vanishes
below the weight `top`.  Then the endomorphisms of `Q` are, in small degrees, those of `M` plus
multiples of these by the central classes of the other copies.

## Main results

* `QuantumGroup.PositivityRoute.Presentation`: the hypotheses.
* `QuantumGroup.PositivityRoute.Presentation.exists_isPositiveExtension`
-/

open Finset

namespace QuantumGroup.PositivityRoute

variable {K M Q S S' J β : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup Q]
  [Module K Q] [DecidableEq J]

/-- The presentation `Ψ` of `Q` by `J` copies of `M` in degrees `k`: `U` and `T` are the
operators on `M` and `Q`, `H` and `G` the weights, `S₀` the operators over which `b` generates
`M` freely in weights at most `gen`, and `N` the kernel in each copy. -/
structure Presentation (U : S → Module.End K M) (H : ℤ → Submodule K M) (T : S' → Module.End K Q)
    (G : ℤ → Submodule K Q) (Ψ : (J → M) →ₗ[K] Q) (N : Submodule K M) (k : J → ℤ) (j₀ : J)
    (S₀ : Set S) (b : β → M) (gen top : ℤ) : Prop where
  degree_zero : k j₀ = 0
  degree_pos : ∀ j, j ≠ j₀ → 0 < k j
  surjective : Function.Surjective Ψ
  kernel : ∀ m, Ψ m = 0 ↔ ∀ j, m j ∈ N
  stable : ∀ φ ∈ commutant U, ∀ x ∈ N, φ x ∈ N
  eq_zero_of_lt : ∀ y < top, ∀ x ∈ N, x ∈ H y → x = 0
  weight : ∀ y q, q ∈ G y ↔ ∃ m, (∀ j, m j ∈ H (y - k j)) ∧ Ψ m = q
  bounded_below : ∃ l : ℤ, ∀ y < l, H y = ⊥
  lift_operator : ∀ t, ∃ L : (J → M) →ₗ[K] (J → M), (∀ m, Ψ (L m) = T t (Ψ m)) ∧
    ∀ φ ∈ commutant U, ∀ m, L (fun j => φ (m j)) = fun j => φ (L m j)
  descend_operator : ∀ s, ∃ t, ∀ m, Ψ (fun j => U s (m j)) = T t (Ψ m)
  central : ∀ t t' q, T t (T t' q) = T t' (T t q)
  commute : ∀ s s' x, U s (U s' x) = U s' (U s x)
  operator_mem : ∀ s, ∃ d ≤ (2 : ℤ), s ∈ S₀ ∨ ∀ y, ∀ x ∈ H y, U s x ∈ H (y + d)
  weight_le : ∀ i, ∃ y ≤ gen, b i ∈ H y
  span : ∀ x, x ∈ Submodule.span K {x | ∃ s ∈ S₀, ∃ i, U s (b i) = x}
  extend : ∀ (δ : ℤ) (val : β → M), (∀ i y, b i ∈ H y → val i ∈ H (y + δ)) →
    ∃ φ : Module.End K M, (∀ s ∈ S₀, ∀ x, φ (U s x) = U s (φ x)) ∧
      (∀ y, ∀ x ∈ H y, φ x ∈ H (y + δ)) ∧ ∀ i, φ (b i) = val i
  weight_unique : ∀ i y y', b i ∈ H y → b i ∈ H y' → y = y'
  coefficient : ∀ j, ∃ t, (∀ y, ∀ q ∈ G y, T t q ∈ G (y + k j)) ∧
    ∀ m, Ψ (Function.update 0 j m) = T t (Ψ (Function.update 0 j₀ m))

namespace Presentation

variable {U : S → Module.End K M} {H : ℤ → Submodule K M}
  {T : S' → Module.End K Q} {G : ℤ → Submodule K Q} {Ψ : (J → M) →ₗ[K] Q} {N : Submodule K M}
  {k : J → ℤ} {j₀ : J} {S₀ : Set S} {b : β → M} {gen top : ℤ}

/-- Two maps commuting with the operators of `S₀` that agree on the generators are equal. -/
theorem eq_of_eq_on_generators (h : Presentation U H T G Ψ N k j₀ S₀ b gen top) {P : Type*}
    [AddCommGroup P] [Module K P] (op : S → P → P) (f g : M →ₗ[K] P)
    (hf : ∀ s ∈ S₀, ∀ x, f (U s x) = op s (f x)) (hg : ∀ s ∈ S₀, ∀ x, g (U s x) = op s (g x))
    (hb : ∀ i, f (b i) = g (b i)) : f = g := by
  refine LinearMap.ext fun x => ?_
  induction h.span x using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]
  | add a c _ _ ha hc => rw [map_add, map_add, ha, hc]
  | smul r a _ ha => rw [map_smul, map_smul, ha]
  | mem a ha =>
    obtain ⟨s, hs, i, rfl⟩ := ha
    rw [hf s hs, hg s hs, hb]

/-- The endomorphisms of `M` act on `Q`, and in degrees at most `D` those of `Q` are combinations
of them with the classes of the copies of positive degree. -/
theorem exists_isPositiveExtension [Fintype J]
    (h : Presentation U H T G Ψ N k j₀ S₀ b gen top) {D : ℤ} (hD : 0 ≤ D)
    (htop : gen + 2 + D < top) :
    ∃ (f : commutant U →ₐ[K] commutant T) (c : {j // j ≠ j₀} → commutant T),
      IsPositiveExtension (commutantDegree U H) (commutantDegree T G) f c (fun j => k j.1) D ∧
        ∀ φ m, (f φ : Module.End K Q) (Ψ m) = Ψ fun j => (φ : Module.End K M) (m j) := by
  classical
  let σ : Q → J → M := Function.surjInv h.surjective
  have hσ : ∀ q, Ψ (σ q) = q := Function.surjInv_eq h.surjective
  have hdesc : ∀ φ : commutant U, ∀ m m', Ψ m = Ψ m' →
      Ψ (fun j => (φ : Module.End K M) (m j)) = Ψ fun j => (φ : Module.End K M) (m' j) :=
    fun φ m m' hm => by
      rw [← sub_eq_zero, ← map_sub, h.kernel]
      intro j
      rw [Pi.sub_apply, ← map_sub]
      exact h.stable _ φ.2 _ ((h.kernel (m - m')).1 (by rw [map_sub, hm, sub_self]) j)
  let F : commutant U → Module.End K Q := fun φ =>
    { toFun := fun q => Ψ fun j => (φ : Module.End K M) (σ q j)
      map_add' := fun q q' => by
        rw [hdesc φ (σ (q + q')) (σ q + σ q') (by rw [map_add, hσ, hσ, hσ]), ← map_add]
        exact congrArg Ψ (funext fun j => map_add (φ : Module.End K M) _ _)
      map_smul' := fun r q => by
        rw [hdesc φ (σ (r • q)) (r • σ q) (by rw [map_smul, hσ, hσ]), RingHom.id_apply, ← map_smul]
        exact congrArg Ψ (funext fun j => map_smul (φ : Module.End K M) _ _) }
  have hF : ∀ φ m, F φ (Ψ m) = Ψ fun j => (φ : Module.End K M) (m j) := fun φ m =>
    hdesc φ _ _ (hσ _)
  have hext : ∀ A B : Module.End K Q, (∀ m, A (Ψ m) = B (Ψ m)) → A = B := fun A B hAB =>
    LinearMap.ext fun q => by rw [← hσ q, hAB]
  have hFmem : ∀ φ, F φ ∈ commutant T := fun φ => by
    refine Subalgebra.mem_centralizer_iff K |>.2 ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨L, hL, hLφ⟩ := h.lift_operator t
    refine hext _ _ fun m => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, ← hL m, hF, hF, ← hL, hLφ _ φ.2]
  let f : commutant U →ₐ[K] commutant T :=
    { toFun := fun φ => ⟨F φ, hFmem φ⟩
      map_one' := Subtype.ext (hext _ _ fun m => by simp [hF])
      map_mul' := fun φ ψ => Subtype.ext (hext _ _ fun m => by simp [hF])
      map_zero' := Subtype.ext (hext _ _ fun m => by
        rw [hF]; exact (map_zero Ψ))
      map_add' := fun φ ψ => Subtype.ext (hext _ _ fun m => by
        simp only [hF, AddMemClass.coe_add, LinearMap.add_apply, ← map_add]
        rfl)
      commutes' := fun r => Subtype.ext (hext _ _ fun m => by
        rw [hF]
        exact map_smul Ψ r m) }
  choose τ hτ using h.descend_operator
  choose tc htc hcoef using h.coefficient
  have hTmem : ∀ t, T t ∈ commutant T := fun t => by
    refine Subalgebra.mem_centralizer_iff K |>.2 ?_
    rintro _ ⟨t', rfl⟩
    exact LinearMap.ext fun q => h.central t' t q
  let c : {j // j ≠ j₀} → commutant T := fun j => ⟨T (tc j.1), hTmem _⟩
  choose wb hwb hbw using h.weight_le
  let ι₀ : M →ₗ[K] Q := Ψ ∘ₗ LinearMap.single K (fun _ : J => M) j₀
  have hι₀ : ∀ m, ι₀ m = Ψ (Function.update 0 j₀ m) := fun _ => rfl
  have hι₀w : ∀ y, ∀ m ∈ H y, ι₀ m ∈ G y := fun y m hm => by
    refine (h.weight y _).2 ⟨_, fun j => ?_, rfl⟩
    by_cases hj : j = j₀
    · subst hj
      simpa [h.degree_zero] using hm
    · simp [hj]
  have hι₀s : ∀ s m, ι₀ (U s m) = T (τ s) (ι₀ m) := fun s m => by
    rw [hι₀, hι₀, ← hτ]
    refine congrArg Ψ (funext fun j => ?_)
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [hj]
  have hsum : ∀ m : J → M, Ψ m = ∑ j, T (tc j) (ι₀ (m j)) := fun m => by
    conv_lhs => rw [← Finset.univ_sum_single m, map_sum]
    exact sum_congr rfl fun j _ => (hcoef j _).trans (by rw [hι₀])
  refine ⟨f, c, ?_, hF⟩
  refine ⟨hD, fun δ hδ φ hφ h0 => ?_, fun δ φ hφ => mem_commutantDegree.2 fun y q hq => ?_,
    fun j => h.degree_pos _ j.2, fun j => mem_commutantDegree.2 (htc j.1),
    fun j φ => Subtype.ext (LinearMap.ext fun q => (commutant_apply φ _ q).symm),
    fun δ hδ y hy => ?_, ?_⟩
  · refine Subtype.ext (h.eq_of_eq_on_generators (fun s => U s) _ _
      (fun s _ x => commutant_apply φ s x) (fun s _ x => by simp) fun i => ?_)
    have hz := congrArg (fun A : commutant T => (A : Module.End K Q) (ι₀ (b i))) h0
    simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply] at hz
    change F φ (Ψ _) = 0 at hz
    rw [hF, h.kernel] at hz
    exact h.eq_zero_of_lt _ (by linarith [hwb i]) _ (by simpa using hz j₀) (hφ.2 _ _ (hbw i))
  · obtain ⟨m, hm, rfl⟩ := (h.weight y q).1 hq
    refine (h.weight _ _).2 ⟨fun j => (φ : Module.End K M) (m j), fun j => ?_, (hF φ m).symm⟩
    rw [show y + δ - k j = y - k j + δ by ring]
    exact hφ.2 _ _ (hm j)
  · have hval : ∀ i, ∃ m, (∀ j, m j ∈ H (wb i + δ - k j)) ∧ Ψ m = (y : Module.End K Q) (ι₀ (b i)) :=
      fun i => (h.weight _ _).1 (hy.2 _ _ (hι₀w _ _ (hbw i)))
    choose m hm hΨm using hval
    choose x hxS hxw hxb using fun j => h.extend (δ - k j) (fun i => m i j) fun i a hi => by
      rw [h.weight_unique i a _ hi (hbw i), ← add_sub_assoc]
      exact hm i j
    have hrep : (y : Module.End K Q) ∘ₗ ι₀ = Ψ ∘ₗ LinearMap.pi x := by
      refine h.eq_of_eq_on_generators (fun s => T (τ s)) _ _ (fun s _ a => ?_) (fun s hs a => ?_)
        fun i => ?_
      · change (y : Module.End K Q) (ι₀ (U s a)) = T (τ s) ((y : Module.End K Q) (ι₀ a))
        rw [hι₀s, commutant_apply]
      · change Ψ (fun j => x j (U s a)) = T (τ s) (Ψ fun j => x j a)
        rw [← hτ]
        exact congrArg Ψ (funext fun j => hxS j s hs a)
      · change (y : Module.End K Q) (ι₀ (b i)) = Ψ fun j => x j (b i)
        rw [← hΨm i]
        exact congrArg Ψ (funext fun j => (hxb j i).symm)
    have hrep' : ∀ a, (y : Module.End K Q) (ι₀ a) = Ψ fun j => x j a := LinearMap.congr_fun hrep
    have hxU : ∀ j, x j ∈ commutant U := fun j => by
      refine Subalgebra.mem_centralizer_iff K |>.2 ?_
      rintro _ ⟨s, rfl⟩
      symm
      obtain ⟨d, hd, hs | hds⟩ := h.operator_mem s
      · exact LinearMap.ext fun a => hxS j s hs a
      refine h.eq_of_eq_on_generators (fun s' => U s') _ _ (fun s' hs' a => ?_)
        (fun s' hs' a => ?_) fun i => ?_
      · simp only [Module.End.mul_apply]
        rw [h.commute, hxS j s' hs']
      · simp only [Module.End.mul_apply]
        rw [hxS j s' hs', h.commute]
      · simp only [Module.End.mul_apply]
        rw [← sub_eq_zero]
        have hzero : Ψ (fun l => x l (U s (b i)) - U s (x l (b i))) = 0 := by
          rw [show (fun l => x l (U s (b i)) - U s (x l (b i))) =
            (fun l => x l (U s (b i))) - fun l => U s (x l (b i)) from rfl, map_sub,
            ← hrep', hτ, ← hrep', hι₀s, commutant_apply, sub_self]
        refine h.eq_zero_of_lt (wb i + d + (δ - k j)) ?_ _ ((h.kernel _).1 hzero j) (sub_mem
          (hxw j _ _ (hds _ _ (hbw i))) ?_)
        · have : 0 ≤ k j := by
            by_cases hj : j = j₀
            · rw [hj, h.degree_zero]
            · exact (h.degree_pos j hj).le
          linarith [hwb i]
        · convert hds _ _ (hxw j _ _ (hbw i)) using 2
          ring
    let X : J → commutant U := fun j => ⟨x j, hxU j⟩
    have hX : ∀ j, X j ∈ commutantDegree U H (δ - k j) := fun j => mem_commutantDegree.2 (hxw j)
    refine ⟨X j₀, by simpa [h.degree_zero] using hX j₀, fun j => X j.1, fun j => hX j.1,
      Subtype.ext (hext _ _ fun m' => ?_)⟩
    have hfι : ∀ φ a, (f φ : Module.End K Q) (ι₀ a) = ι₀ ((φ : Module.End K M) a) := fun φ a => by
      rw [hι₀, hι₀]
      change F φ (Ψ _) = _
      rw [hF]
      refine congrArg Ψ (funext fun l => ?_)
      by_cases hl : l = j₀
      · subst hl; simp
      · simp [hl]
    have hone : ∀ a, T (tc j₀) (ι₀ a) = ι₀ a := fun a => by
      rw [hι₀, ← hcoef]
    rw [hsum m', map_sum, map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [commutant_apply, commutant_apply]
    refine congrArg (T (tc l)) ?_
    rw [hrep', hsum, ← add_sum_erase univ _ (mem_univ j₀), hone,
      Finset.sum_subtype (p := fun j => j ≠ j₀) (univ.erase j₀) (by simp)
        (fun j => T (tc j) (ι₀ (x j (m' l))))]
    simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, LinearMap.add_apply,
      LinearMap.sum_apply, MulMemClass.coe_mul, Module.End.mul_apply, hfι]
    rfl
  · obtain ⟨l, hl⟩ := h.bounded_below
    refine ⟨l - gen, fun δ hδ => eq_bot_iff.2 fun φ hφ => ?_⟩
    rw [Submodule.mem_bot]
    refine Subtype.ext (h.eq_of_eq_on_generators (fun s => U s) _ _
      (fun s _ a => commutant_apply φ s a) (fun s _ a => by simp) fun i => ?_)
    have := hφ.2 _ _ (hbw i)
    rw [hl _ (by linarith [hwb i]), Submodule.mem_bot] at this
    simpa using this

end Presentation

end QuantumGroup.PositivityRoute
