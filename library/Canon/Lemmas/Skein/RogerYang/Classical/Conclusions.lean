/-
The conclusions on the Roger–Yang map from values, spanning and independence.
-/
import Canon.Lemmas.Poisson.QuotientBracket
import Canon.Lemmas.Skein.RogerYang.Classical.ClassicalMap

/-!
# The algebra at `q ^ (1/2) = 1` and its map to functions

Values of links at every point, spanning by crossingless essential links and injectivity give
the commutative algebra at `q ^ (1/2) = 1` with its unique, injective map to functions; over
Laurent polynomials, divisibility of commutators and absence of torsion give the Poisson algebra
modulo `q ^ (1/2) - 1` with its unique map.

## Main results

* `Skein.RogerYang.exists_injectiveMap_of_values`: the algebra at `q ^ (1/2) = 1`.
* `Skein.RogerYang.exists_poissonMap_of_values`: the classical limit.
-/

open scoped Manifold ContDiff
open Teichmuller Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {U : Type*} [TopologicalSpace U] {ι : U → Sbar} {g n : ℕ}

/-- **The algebra at `q ^ (1/2) = 1`.**  It is commutative and has one multiplicative map with the
values of all crossingless links, once semilinear maps with these values are injective. -/
theorem exists_injectiveMap_of_values (hS : Surface.IsPuncturedSurface ι g n) {k : Type*}
    [CommRing k] (ε : k →+* ℂ)
    {u : ↥(range ι)ᶜ → (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))ˣ}
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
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
      (SkeinModule.mk o _ 1 u '' {L | ∃ (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤)
    (hinj : ∀ Φ : SkeinModule o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) 1 u →+
        DecoratedSpace ι → ℂ,
      (∀ (z : k) a x, Φ ((AddMonoidAlgebra.single 0 z :
          AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • a) x = ε z * Φ a x) →
      (∀ (v : ↥(range ι)ᶜ) a x, Φ ((u v).val • a) x =
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x) →
      (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → IsEssentialParam L c a →
          ∀ x, Φ (SkeinModule.mk o _ 1 u L) x = classicalValue x c a) → Function.Injective Φ)
    (mul : SkeinModule o _ 1 u →ₗ[AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)]
      SkeinModule o _ 1 u →ₗ[AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)] SkeinModule o _ 1 u)
    (hmul : ∀ α β : Link (range ι)ᶜ, mul (SkeinModule.mk o _ 1 u α) (SkeinModule.mk o _ 1 u β) =
      SkeinModule.mk o _ 1 u (α.stack β)) :
    (∀ a b, mul a b = mul b a) ∧
    ∃ Φ : SkeinModule o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) 1 u →+ DecoratedSpace ι → ℂ,
      (∀ (z : k) a x, Φ ((AddMonoidAlgebra.single 0 z :
          AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • a) x = ε z * Φ a x) ∧
      (∀ (v : ↥(range ι)ᶜ) a x, Φ ((u v).val • a) x =
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x) ∧
      (∀ a b, Φ (mul a b) = Φ a * Φ b) ∧
      Φ (SkeinModule.mk o _ 1 u (Link.empty _)) = 1 ∧
      (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧
      (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
          ∀ x, Φ (SkeinModule.mk o _ 1 u L) x = classicalValue x c a) ∧
      Function.Injective Φ ∧
      ∀ Φ' : SkeinModule o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) 1 u →+ DecoratedSpace ι → ℂ,
        (∀ (z : k) a x, Φ' ((AddMonoidAlgebra.single 0 z :
            AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • a) x = ε z * Φ' a x) →
        (∀ (v : ↥(range ι)ᶜ) a x, Φ' ((u v).val • a) x =
          ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ' a x) →
        (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
          (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → IsEssentialParam L c a →
            ∀ x, Φ' (SkeinModule.mk o _ 1 u L) x = classicalValue x c a) → Φ' = Φ := by
  obtain ⟨Φ, hz, hv, hΦmul, hone, hsm, hval, huniq⟩ := exists_classicalMap (o := o) (s := 1) hS ε
    (c₀ := 1) (by rw [Units.val_one, AddMonoidAlgebra.one_def]) (map_one ε) hu hW hspan
  have hI := hinj Φ hz hv fun L p q c a h _ => hval L p q c a h
  refine ⟨fun a b => hI ?_, Φ, hz, hv, hΦmul mul hmul, hone, hsm, hval, hI, huniq⟩
  rw [hΦmul mul hmul, hΦmul mul hmul, mul_comm]

/-- **The classical limit.**  With commutators divisible by `q ^ (1/2) - 1` and no torsion by its
square modulo it, the quotient by it is a Poisson algebra with one map to functions. -/
theorem exists_poissonMap_of_values (hS : Surface.IsPuncturedSurface ι g n) {k : Type*}
    [CommRing k] [Algebra ℂ k] (ε : k →ₐ[ℂ] ℂ)
    {s : (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))ˣ}
    {u : ↥(range ι)ᶜ → (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))ˣ} {c₀ : k}
    (hs : s.val = AddMonoidAlgebra.single 0 c₀) (hc₀ : ε c₀ = 1)
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) {t : k} (ht : ε t = 0)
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
      (SkeinModule.mk o _ s u '' {L | ∃ (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤)
    (mul : SkeinModule o _ s u →ₗ[AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)]
      SkeinModule o _ s u →ₗ[AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)] SkeinModule o _ s u)
    (hmul : ∀ α β : Link (range ι)ᶜ, mul (SkeinModule.mk o _ s u α) (SkeinModule.mk o _ s u β) =
      SkeinModule.mk o _ s u (α.stack β))
    (hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hunit : ∀ x, mul (SkeinModule.mk o _ s u (Link.empty _)) x = x)
    (hdiv : ∀ x y, ∃ z, mul x y - mul y x =
      (AddMonoidAlgebra.single 0 t : AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • z)
    (htor : ∀ z : SkeinModule o _ s u,
      (AddMonoidAlgebra.single 0 t : AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) •
        (AddMonoidAlgebra.single 0 t : AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • z = 0 →
      z ∈ LinearMap.range ((AddMonoidAlgebra.single 0 t :
        AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • LinearMap.id
          (R := AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) (M := SkeinModule o _ s u))) :
    let R := AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)
    let I : Submodule R (SkeinModule o R s u) := LinearMap.range
      ((AddMonoidAlgebra.single 0 t : R) • LinearMap.id (R := R) (M := SkeinModule o R s u))
    let π := I.mkQ
    let C := SkeinModule o R s u ⧸ I
    ∃ mulC br : C →ₗ[R] C →ₗ[R] C,
      (∀ x y, mulC (π x) (π y) = π (mul x y)) ∧
      (∀ x y z, mul x y - mul y x = (AddMonoidAlgebra.single 0 t : R) • z →
        br (π x) (π y) = π z) ∧
      (∀ a b, mulC a b = mulC b a) ∧ (∀ a b d, mulC (mulC a b) d = mulC a (mulC b d)) ∧
      (∀ a, mulC (π (SkeinModule.mk o R s u (Link.empty _))) a = a) ∧
      (∀ a, br a a = 0) ∧
      (∀ a b d, br a (br b d) + br b (br d a) + br d (br a b) = 0) ∧
      (∀ a b d, br a (mulC b d) = mulC (br a b) d + mulC b (br a d)) ∧
      ∃ Φ : C →+ DecoratedSpace ι → ℂ,
        (∀ (z : ℂ) a x, Φ (algebraMap ℂ R z • a) x = z * Φ a x) ∧
        (∀ (v : ↥(range ι)ᶜ) a x, Φ ((u v).val • a) x =
          ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x) ∧
        (∀ a b, Φ (mulC a b) = Φ a * Φ b) ∧
        Φ (π (SkeinModule.mk o R s u (Link.empty _))) = 1 ∧
        (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧
        (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
          (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
            ∀ x, Φ (π (SkeinModule.mk o R s u L)) x = classicalValue x c a) ∧
        ∀ Φ' : C →+ DecoratedSpace ι → ℂ,
          (∀ (z : ℂ) a x, Φ' (algebraMap ℂ R z • a) x = z * Φ' a x) →
          (∀ (v : ↥(range ι)ᶜ) a x, Φ' ((u v).val • a) x =
            ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ' a x) →
          (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
            (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → IsEssentialParam L c a →
              ∀ x, Φ' (π (SkeinModule.mk o R s u L)) x = classicalValue x c a) → Φ' = Φ := by
  intro R I π C
  obtain ⟨mulC, br, hC, hbr, hcomm, hCassoc, hCone, hanti, hjac, hleib⟩ :=
    LinearMap.exists_quotient_poisson mul hassoc _ hunit (AddMonoidAlgebra.single 0 t : R) hdiv htor
  obtain ⟨Φ, hz, hv, hΦmul, hone, hsm, hval, huniq⟩ :=
    exists_classicalMap_quotient (o := o) hS ε hs hc₀ hu ht hdecomp hW hspan
  exact ⟨mulC, br, hC, hbr, hcomm, hCassoc, hCone, hanti, hjac, hleib, Φ, hz, hv,
    hΦmul mul mulC hmul hC, hone, hsm, hval, huniq⟩

end Skein.RogerYang
