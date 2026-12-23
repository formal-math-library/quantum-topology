/-
Freeness of the skein algebra of arcs and links from independence and torsion killed by the map.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.Conclusions
import Canon.Lemmas.Skein.RogerYang.Independence.Integral
import Canon.Lemmas.Skein.RogerYang.Quantum.Descent
import Canon.Lemmas.Skein.RogerYang.Span.Reduced
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The basis of reduced links

When the values of the reduced links, with puncture monomials, are independent and a semilinear
map with these values kills the torsion by powers of a parameter `t` killed by the character, the
reduced links form a basis: the module is free, has no `t`-torsion, and the map is injective on
the quotient by the multiples of `t`.

## Main results

* `Skein.RogerYang.Quantum.char_coeff_eq_zero_of_map_eq_zero`: the coefficients of a combination
  of reduced links in the kernel are killed by the character.
* `Skein.RogerYang.Quantum.exists_eq_smul_of_map_eq_zero`: the kernel.
* `Skein.RogerYang.Quantum.free_of_descent`: freeness, no torsion and the kernel.
* `Skein.RogerYang.Quantum.exists_quantisation_of_values`: the deformation quantisation.
-/

open scoped Manifold ContDiff
open Teichmuller Set

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {U : Type*} [TopologicalSpace U] {ι : U → Sbar} {k : Type*} [CommRing k]
  {s : (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))ˣ}
  {u : ↥(range ι)ᶜ → (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))ˣ}

/-- A family of reduced links whose classes are distinct has, in the kernel of a semilinear map
with the classical values, only combinations with coefficients killed by the character, when the
values with puncture monomials are independent. -/
theorem char_coeff_eq_zero_of_map_eq_zero (ε : k →+* ℂ)
    (Φ : SkeinModule o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u →+ DecoratedSpace ι → ℂ)
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hz : ∀ (z : k) a x, Φ ((AddMonoidAlgebra.single 0 z :
      AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • a) x = ε z * Φ a x)
    (hv : ∀ (v : ↥(range ι)ᶜ) a x, Φ ((u v).val • a) x =
      ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x)
    {κ : Type*} (L : κ → Link (range ι)ᶜ) (hL : Function.Injective fun i => LinkClass.mk (L i))
    (hred : ∀ i, ∃ (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ),
      (L i).IsCrossingless c a ∧ IsEssentialParam (L i) c a ∧ Span.HasSimpleEnds a ∧
        ∀ x, Φ (SkeinModule.mk o _ s u (L i)) x = classicalValue x c a)
    (hind : ∀ (N : ℕ) (L : Fin N → Link (range ι)ᶜ) (p q : Fin N → ℕ)
      (k : ∀ i, Fin (p i) → ℝ × ℝ → Sbar × ℝ) (w : ∀ i, Fin (q i) → ℝ × ℝ → Sbar × ℝ)
      (al : Fin N → ↥(range ι)ᶜ →₀ ℤ),
      (∀ i, (L i).IsCrossingless (k i) (w i)) → (∀ i, IsEssentialParam (L i) (k i) (w i)) →
      (∀ i, Span.HasSimpleEnds (w i)) →
      Function.Injective (fun i => (LinkClass.mk (L i), al i)) →
      ∀ c : Fin N → ℂ, (∀ x : DecoratedSpace ι, ∑ i, c i *
        ((al i).prod fun v z => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ z) *
          classicalValue x (k i) (w i) = 0) → c = 0)
    (c : κ →₀ AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))
    (hc : Φ (Finsupp.linearCombination _ (fun i => SkeinModule.mk o _ s u (L i)) c) = 0)
    (i : κ) (m : ↥(range ι)ᶜ →₀ ℤ) : ε ((c i).coeff m) = 0 := by
  classical
  obtain ⟨χ, hχ, hχv⟩ := exists_ringHom_horocycle ι ε
  have hΦ := map_smul_of_smul hχ hχv Φ hz fun v a x => by rw [← hu, hv]
  have hmono : ∀ (m : ↥(range ι)ᶜ →₀ ℤ) x, χ (AddMonoidAlgebra.single m 1) x =
      m.prod fun v z => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ z := fun m x => by
    rw [horocycleCharacter_single hχ hχv, map_one, one_mul]
  -- the value of the combination as a sum over the monomials of the coefficients
  let T : Finset (κ × (↥(range ι)ᶜ →₀ ℤ)) :=
    c.support.biUnion fun i => (c i).coeff.support.image fun m => (i, m)
  have hval : ∀ x, Φ (Finsupp.linearCombination _ (fun i => SkeinModule.mk o _ s u (L i)) c) x =
      ∑ q ∈ T, ε ((c q.1).coeff q.2) * (χ (AddMonoidAlgebra.single q.2 1) x *
        Φ (SkeinModule.mk o _ s u (L q.1)) x) := by
    intro x
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_apply]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_image fun a _ b _ h => (Prod.ext_iff.1 h).2, hΦ, Pi.mul_apply]
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (c i)]
      rw [Finsupp.sum, map_sum, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show (AddMonoidAlgebra.single m ((c i).coeff m) :
          AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) =
        AddMonoidAlgebra.single 0 ((c i).coeff m) * AddMonoidAlgebra.single m 1 by simp,
        map_mul, Pi.mul_apply, hχ, mul_assoc]
    · intro a _ b _ hab
      simp only [Finset.disjoint_left, Function.onFun, Finset.mem_image]
      rintro _ ⟨m, -, rfl⟩ ⟨m', -, e⟩
      exact hab (Prod.ext_iff.1 e).1.symm
  by_cases hiT : (i, m) ∈ T
  · choose p q K W hcl hess hsim hvalL using hred
    let e := T.equivFin
    have h0 := hind T.card (fun n => L (e.symm n).1.1) (fun n => p (e.symm n).1.1)
      (fun n => q (e.symm n).1.1) (fun n => K (e.symm n).1.1) (fun n => W (e.symm n).1.1)
      (fun n => (e.symm n).1.2) (fun n => hcl _) (fun n => hess _) (fun n => hsim _)
      (fun a b h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact e.symm.injective (Subtype.ext (Prod.ext (hL h1) h2)))
      (fun n => ε ((c (e.symm n).1.1).coeff (e.symm n).1.2)) fun x => by
        have := hval x
        rw [hc, Pi.zero_apply] at this
        rw [← Finset.sum_coe_sort T, ← Fintype.sum_equiv e.symm (fun n => _) _ fun n => rfl] at this
        simpa [mul_assoc, hmono, hvalL] using this.symm
    simpa using congrFun h0 (e ⟨(i, m), hiT⟩)
  · have : (c i).coeff m = 0 := by
      by_contra hne
      refine hiT (Finset.mem_biUnion.2 ⟨i, Finsupp.mem_support_iff.2 fun h => hne (by simp [h]), ?_⟩)
      exact Finset.mem_image.2 ⟨m, Finsupp.mem_support_iff.2 hne, rfl⟩
    rw [this, map_zero]

/-- **The kernel of the map.**  If the reduced links span and their values with puncture
monomials are independent, the map kills only multiples of an element `t₀` whose multiples are
the kernel of the character. -/
theorem exists_eq_smul_of_map_eq_zero (ε : k →+* ℂ) {t₀ : k} (hker : ∀ z, ε z = 0 → t₀ ∣ z)
    (Φ : SkeinModule o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u →+ DecoratedSpace ι → ℂ)
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hz : ∀ (z : k) a x, Φ ((AddMonoidAlgebra.single 0 z :
      AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • a) x = ε z * Φ a x)
    (hv : ∀ (v : ↥(range ι)ᶜ) a x, Φ ((u v).val • a) x =
      ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x)
    (hval : ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
      (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → IsEssentialParam L c a →
        ∀ x, Φ (SkeinModule.mk o _ s u L) x = classicalValue x c a)
    (hspan : Submodule.span (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))
      (Span.reducedSet ι o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u) = ⊤)
    (hind : ∀ (N : ℕ) (L : Fin N → Link (range ι)ᶜ) (p q : Fin N → ℕ)
      (k : ∀ i, Fin (p i) → ℝ × ℝ → Sbar × ℝ) (w : ∀ i, Fin (q i) → ℝ × ℝ → Sbar × ℝ)
      (al : Fin N → ↥(range ι)ᶜ →₀ ℤ),
      (∀ i, (L i).IsCrossingless (k i) (w i)) → (∀ i, IsEssentialParam (L i) (k i) (w i)) →
      (∀ i, Span.HasSimpleEnds (w i)) →
      Function.Injective (fun i => (LinkClass.mk (L i), al i)) →
      ∀ c : Fin N → ℂ, (∀ x : DecoratedSpace ι, ∑ i, c i *
        ((al i).prod fun v z => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ z) *
          classicalValue x (k i) (w i) = 0) → c = 0) :
    let R := AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)
    let e : Span.reducedSet ι o R s u → SkeinModule o R s u := Subtype.val
    (∀ c, Φ (Finsupp.linearCombination R e c) = 0 → ∀ i, AddMonoidAlgebra.single 0 t₀ ∣ c i) ∧
      ∀ x : SkeinModule o R s u, Φ x = 0 →
        ∃ y, x = (AddMonoidAlgebra.single 0 t₀ : R) • y := by
  classical
  intro R e
  let t : R := AddMonoidAlgebra.single 0 t₀
  have hdvd : ∀ r : R, (∀ m, ε (r.coeff m) = 0) → t ∣ r := fun r hr => by
    choose d hd using fun m => hker _ (hr m)
    refine ⟨∑ m ∈ r.coeff.support, AddMonoidAlgebra.single m (d m), ?_⟩
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single r]
    rw [Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by
      rw [hd m, AddMonoidAlgebra.single_mul_single, zero_add]
  choose L hL using fun i : Span.reducedSet ι o R s u => i.2
  choose p q K W hcl hess hsim hmk using hL
  have he : e = fun i => SkeinModule.mk o R s u (L i) := funext hmk
  have hcoeff : ∀ c, Φ (Finsupp.linearCombination R e c) = 0 → ∀ i, t ∣ c i := fun c hc i =>
    hdvd _ (char_coeff_eq_zero_of_map_eq_zero ε Φ hu hz hv L
      (fun a b h => Subtype.ext (by
        rw [hmk a, hmk b]
        exact congrArg (fun l => Submodule.Quotient.mk (Finsupp.single l 1)) h))
      (fun i => ⟨p i, q i, K i, W i, hcl i, hess i, hsim i, hval _ _ _ _ _ (hcl i) (hess i)⟩)
      hind c (by rwa [he] at hc) i)
  refine ⟨hcoeff, fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1
    (show x ∈ Submodule.span R (Set.range e) by
      rw [show Set.range e = Span.reducedSet ι o R s u from Subtype.range_coe, hspan]
      exact Submodule.mem_top)
  choose d hd using hcoeff c hx
  refine ⟨c.sum fun i _ => d i • e i, ?_⟩
  rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun i _ => by rw [hd i, mul_smul]

/-- **The basis of reduced links.**  If the reduced links span, their values with puncture
monomials are independent and the map kills the torsion by powers of `t₀`, whose multiples are
the kernel of the character, then the module is free, has no `t₀`-torsion, and the kernel of the
map consists of multiples of `t₀`. -/
theorem free_of_descent [IsDomain k] [WfDvdMonoid k] (ε : k →+* ℂ) {t₀ : k} (ht₀ : Irreducible t₀)
    (hker : ∀ z, ε z = 0 → t₀ ∣ z)
    (Φ : SkeinModule o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u →+ DecoratedSpace ι → ℂ)
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hz : ∀ (z : k) a x, Φ ((AddMonoidAlgebra.single 0 z :
      AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • a) x = ε z * Φ a x)
    (hv : ∀ (v : ↥(range ι)ᶜ) a x, Φ ((u v).val • a) x =
      ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x)
    (hval : ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
      (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → IsEssentialParam L c a →
        ∀ x, Φ (SkeinModule.mk o _ s u L) x = classicalValue x c a)
    (hspan : Submodule.span (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))
      (Span.reducedSet ι o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u) = ⊤)
    (htor : ∀ (m : ℕ) (x : SkeinModule o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u),
      (AddMonoidAlgebra.single 0 t₀ : AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) ^ m • x = 0 →
        Φ x = 0)
    (hind : ∀ (N : ℕ) (L : Fin N → Link (range ι)ᶜ) (p q : Fin N → ℕ)
      (k : ∀ i, Fin (p i) → ℝ × ℝ → Sbar × ℝ) (w : ∀ i, Fin (q i) → ℝ × ℝ → Sbar × ℝ)
      (al : Fin N → ↥(range ι)ᶜ →₀ ℤ),
      (∀ i, (L i).IsCrossingless (k i) (w i)) → (∀ i, IsEssentialParam (L i) (k i) (w i)) →
      (∀ i, Span.HasSimpleEnds (w i)) →
      Function.Injective (fun i => (LinkClass.mk (L i), al i)) →
      ∀ c : Fin N → ℂ, (∀ x : DecoratedSpace ι, ∑ i, c i *
        ((al i).prod fun v z => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ z) *
          classicalValue x (k i) (w i) = 0) → c = 0) :
    let R := AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)
    Module.Free R (SkeinModule o R s u) ∧
      (∀ x : SkeinModule o R s u, (AddMonoidAlgebra.single 0 t₀ : R) • x = 0 → x = 0) ∧
      ∀ x : SkeinModule o R s u, Φ x = 0 →
        ∃ y, x = (AddMonoidAlgebra.single 0 t₀ : R) • y := by
  classical
  intro R
  let t : R := AddMonoidAlgebra.single 0 t₀
  have ht : IsLeftRegular t := fun a b h => by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m => mul_left_cancel₀ ht₀.ne_zero ?_)
    rw [← AddMonoidAlgebra.coeff_single_zero_mul, ← AddMonoidAlgebra.coeff_single_zero_mul]
    exact congrArg (fun r => r.coeff m) h
  obtain ⟨hcoeff, hkerΦ⟩ := exists_eq_smul_of_map_eq_zero ε hker Φ hu hz hv hval hspan hind
  let e : Span.reducedSet ι o R s u → SkeinModule o R s u := Subtype.val
  have hli : LinearIndependent R e := linearIndependent_of_adicDescent ht e Φ
    (fun r hr => exists_eq_pow_mul_single ht₀ hr) htor hcoeff
  have hsp : ⊤ ≤ Submodule.span R (Set.range e) := by
    rw [show Set.range e = Span.reducedSet ι o R s u from Subtype.range_coe, hspan]
  let b := Module.Basis.mk hli hsp
  refine ⟨Module.Free.of_basis b, fun x hx => ?_, hkerΦ⟩
  refine b.repr.injective (Finsupp.ext fun i => ht ?_)
  have := congrArg (fun r => r i) (congrArg b.repr hx)
  simpa [t] using this

/-- Spanning by reduced links gives spanning by essential crossingless links. -/
theorem span_essential_of_span_reduced
    (h : Submodule.span (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))
      (Span.reducedSet ι o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u) = ⊤) :
    Submodule.span (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))
      (SkeinModule.mk o _ s u '' {L | ∃ (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤ := by
  rw [eq_top_iff, ← h]
  refine Submodule.span_mono ?_
  rintro _ ⟨L, p, q, c, a, hL, he, -, rfl⟩
  exact mem_image_of_mem _ ⟨p, q, c, a, hL, he⟩

/-- **The deformation quantisation.**  Values of links, spanning by reduced links, independence
of the values and the vanishing of the map on torsion by powers of `t` make the algebra free and
without `t`-torsion, and its Poisson reduction modulo `t` maps injectively to functions. -/
theorem exists_quantisation_of_values {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    [IsDomain k] [WfDvdMonoid k] [Algebra ℂ k] (ε : k →ₐ[ℂ] ℂ) {c₀ : k}
    (hs : s.val = AddMonoidAlgebra.single 0 c₀) (hc₀ : ε c₀ = 1)
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) {t : k}
    (htirr : Irreducible t) (ht : ε t = 0)
    (hdecomp : ∀ c : k, ∃ d, c = algebraMap ℂ k (ε c) + t * d)
    (hW : ∀ x : DecoratedSpace ι, ∃ W : Link (range ι)ᶜ → ℂ,
      (∀ L L', L.IsotopicB L' → W L = W L') ∧
      (∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB) ∧
      (∀ (v : ↥(range ι)ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr) ∧
      (∀ L L', IsTrivialLoopUnion o L L' → W L' = -2 * W L) ∧
      (∀ (v : ↥(range ι)ᶜ) L L', IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L) ∧
      (∀ α β, W (α.stack β) = W α * W β) ∧ W (Link.empty _) = 1 ∧
      ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → W L = classicalValue x c a)
    (hspan : Submodule.span (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))
      (Span.reducedSet ι o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u) = ⊤)
    (hind : ∀ (N : ℕ) (L : Fin N → Link (range ι)ᶜ) (p q : Fin N → ℕ)
      (k : ∀ i, Fin (p i) → ℝ × ℝ → Sbar × ℝ) (w : ∀ i, Fin (q i) → ℝ × ℝ → Sbar × ℝ)
      (al : Fin N → ↥(range ι)ᶜ →₀ ℤ),
      (∀ i, (L i).IsCrossingless (k i) (w i)) → (∀ i, IsEssentialParam (L i) (k i) (w i)) →
      (∀ i, Span.HasSimpleEnds (w i)) →
      Function.Injective (fun i => (LinkClass.mk (L i), al i)) →
      ∀ c : Fin N → ℂ, (∀ x : DecoratedSpace ι, ∑ i, c i *
        ((al i).prod fun v z => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ z) *
          classicalValue x (k i) (w i) = 0) → c = 0)
    (mul : SkeinModule o _ s u →ₗ[AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)]
      SkeinModule o _ s u →ₗ[AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)] SkeinModule o _ s u)
    (hmul : ∀ α β : Link (range ι)ᶜ, mul (SkeinModule.mk o _ s u α) (SkeinModule.mk o _ s u β) =
      SkeinModule.mk o _ s u (α.stack β))
    (hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hunit : ∀ x, mul (SkeinModule.mk o _ s u (Link.empty _)) x = x)
    (htor : ∀ Φ : SkeinModule o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u →+
        DecoratedSpace ι → ℂ,
      (∀ (z : k) a x, Φ ((AddMonoidAlgebra.single 0 z :
          AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • a) x = ε z * Φ a x) →
      (∀ (v : ↥(range ι)ᶜ) a x, Φ ((u v).val • a) x =
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x) →
      (∀ a b, Φ (mul a b) = Φ a * Φ b) →
      (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
          ∀ x, Φ (SkeinModule.mk o _ s u L) x = classicalValue x c a) →
      ∀ (m : ℕ) (x : SkeinModule o _ s u),
        (AddMonoidAlgebra.single 0 t : AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) ^ m • x = 0 →
          Φ x = 0) :
    let R := AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)
    let I : Submodule R (SkeinModule o R s u) := LinearMap.range
      ((AddMonoidAlgebra.single 0 t : R) • LinearMap.id (R := R) (M := SkeinModule o R s u))
    let π := I.mkQ
    let C := SkeinModule o R s u ⧸ I
    Module.Free R (SkeinModule o R s u) ∧
    (∀ x : SkeinModule o R s u, (AddMonoidAlgebra.single 0 t : R) • x = 0 → x = 0) ∧
    (∀ x y, ∃ z, mul x y - mul y x = (AddMonoidAlgebra.single 0 t : R) • z) ∧
    ∃ mulC br : C →ₗ[R] C →ₗ[R] C,
      (∀ x y, mulC (π x) (π y) = π (mul x y)) ∧
      (∀ x y z, mul x y - mul y x = (AddMonoidAlgebra.single 0 t : R) • z →
        br (π x) (π y) = π z) ∧
      (∀ a b, mulC a b = mulC b a) ∧ (∀ a b d, mulC (mulC a b) d = mulC a (mulC b d)) ∧
      (∀ a, mulC (π (SkeinModule.mk o R s u (Link.empty _))) a = a) ∧
      (∀ a, br a a = 0) ∧
      (∀ a b d, br a (br b d) + br b (br d a) + br d (br a b) = 0) ∧
      (∀ a b d, br a (mulC b d) = mulC (br a b) d + mulC b (br a d)) ∧
      ∃ Φ : C →+ DecoratedSpace ι → ℂ, Function.Injective Φ ∧
        (∀ (z : ℂ) a x, Φ (algebraMap ℂ R z • a) x = z * Φ a x) ∧
        (∀ (v : ↥(range ι)ᶜ) a x, Φ ((u v).val • a) x =
          ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x) ∧
        (∀ a b, Φ (mulC a b) = Φ a * Φ b) ∧
        Φ (π (SkeinModule.mk o R s u (Link.empty _))) = 1 ∧
        (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧
        ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
          (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
            ∀ x, Φ (π (SkeinModule.mk o R s u L)) x = classicalValue x c a := by
  intro R I π C
  have hspan' := span_essential_of_span_reduced hspan
  obtain ⟨Φ₀, hz₀, hv₀, hm₀, -, -, hval₀, huniq₀⟩ :=
    exists_classicalMap (o := o) hS (ε : k →+* ℂ) hs hc₀ hu hW hspan'
  have hker : ∀ z, (ε : k →+* ℂ) z = 0 → t ∣ z := fun z hz => by
    obtain ⟨d, hd⟩ := hdecomp z
    exact ⟨d, by rwa [show ε z = 0 from hz, map_zero, zero_add] at hd⟩
  obtain ⟨hfree, htf, hΦker⟩ := free_of_descent (ε : k →+* ℂ) htirr hker Φ₀ hu hz₀ hv₀
    (fun L p q c a h _ => hval₀ L p q c a h) hspan (htor Φ₀ hz₀ hv₀ (hm₀ mul hmul) hval₀) hind
  have hdiv : ∀ x y, ∃ z, mul x y - mul y x = (AddMonoidAlgebra.single 0 t : R) • z := fun x y =>
    hΦker _ (by rw [map_sub, hm₀ mul hmul, hm₀ mul hmul, mul_comm (Φ₀ x), sub_self])
  obtain ⟨mulC, br, h1, h2, h3, h4, h5, h6, h7, h8, Φ, hz, hv, hm, hone, hsm, hval, -⟩ :=
    exists_poissonMap_of_values (o := o) hS ε hs hc₀ hu ht hdecomp hW hspan' mul hmul hassoc hunit
      hdiv fun z hz => ⟨0, by rw [map_zero, htf z (htf _ hz)]⟩
  refine ⟨hfree, htf, hdiv, mulC, br, h1, h2, h3, h4, h5, h6, h7, h8, Φ, ?_, hz, hv, hm, hone, hsm, hval⟩
  -- the map on the quotient lifts to the map on the module, whose kernel is `I`
  have hπt : ∀ (d : R) (a : C), ((AddMonoidAlgebra.single 0 t : R) * d) • a = 0 := fun d a => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I a
    rw [← map_smul, mul_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨d • y, rfl⟩
  have hlift : Φ.comp π.toAddMonoidHom = Φ₀ := huniq₀ _ (fun z a x => by
      obtain ⟨d, hd⟩ := hdecomp z
      show Φ (π ((AddMonoidAlgebra.single 0 z : R) • a)) x = ε z * Φ (π a) x
      conv_lhs => rw [hd]
      rw [AddMonoidAlgebra.single_add, add_smul, map_add, map_smul, map_smul,
        show (AddMonoidAlgebra.single 0 (t * d) : R) =
          AddMonoidAlgebra.single 0 t * AddMonoidAlgebra.single 0 d by simp,
        hπt, add_zero, ← hz]
      simp [R])
    (fun v a x => by
      show Φ (π ((u v).val • a)) x = _
      rw [map_smul, hv]
      rfl) fun L p q c a h _ x => hval L p q c a h x
  refine (injective_iff_map_eq_zero Φ).2 fun a ha => ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I a
  obtain ⟨y', hy'⟩ := hΦker y (by rw [← hlift]; exact ha)
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y', hy'.symm⟩

end Skein.RogerYang.Quantum
