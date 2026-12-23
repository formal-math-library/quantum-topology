/-
The Roger–Yang map over coefficients with a character, its smoothness and its uniqueness.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.MapExists
import Canon.Lemmas.Skein.RogerYang.Classical.Smooth

/-!
# The Roger–Yang map

Let the coefficients be the Laurent polynomials in the punctures over a ring `k` with a
homomorphism `ε` to `ℂ` that sends `q ^ (1/2)` to `1`.  Given values of links at every point of
decorated space and spanning by crossingless essential links, there is exactly one map of the
skein module, and of its quotient by a scalar that `ε` kills, to the smooth functions with the
generalized traces as values.

## Main results

* `Skein.RogerYang.exists_classicalMap`: the map on the skein module, and its uniqueness.
* `Skein.RogerYang.exists_classicalMap_quotient`: the map on the quotient, and its uniqueness.
-/

open scoped Manifold ContDiff
open Teichmuller Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {U : Type*} [TopologicalSpace U] {ι : U → Sbar} {g n : ℕ} {k : Type*} [CommRing k]
  {s : (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))ˣ}
  {u : ↥(range ι)ᶜ → (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))ˣ}

/-- **The Roger–Yang map.**  It is semilinear, multiplicative, smooth, has the values of
crossingless links, and is the only semilinear map with these values on essential ones. -/
theorem exists_classicalMap (hS : Surface.IsPuncturedSurface ι g n) (ε : k →+* ℂ) {c₀ : k}
    (hs : s.val = AddMonoidAlgebra.single 0 c₀) (hc₀ : ε c₀ = 1)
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
      (SkeinModule.mk o _ s u '' {L | ∃ (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤) :
    ∃ Φ : SkeinModule o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u →+ DecoratedSpace ι → ℂ,
      (∀ (z : k) a x, Φ ((AddMonoidAlgebra.single 0 z :
          AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • a) x = ε z * Φ a x) ∧
      (∀ (v : ↥(range ι)ᶜ) a x, Φ ((u v).val • a) x =
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x) ∧
      (∀ mul : SkeinModule o _ s u →ₗ[AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)]
          SkeinModule o _ s u →ₗ[AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)] SkeinModule o _ s u,
        (∀ α β : Link (range ι)ᶜ, mul (SkeinModule.mk o _ s u α) (SkeinModule.mk o _ s u β) =
          SkeinModule.mk o _ s u (α.stack β)) → ∀ a b, Φ (mul a b) = Φ a * Φ b) ∧
      Φ (SkeinModule.mk o _ s u (Link.empty _)) = 1 ∧
      (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧
      (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
          ∀ x, Φ (SkeinModule.mk o _ s u L) x = classicalValue x c a) ∧
      ∀ Φ' : SkeinModule o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u →+ DecoratedSpace ι → ℂ,
        (∀ (z : k) a x, Φ' ((AddMonoidAlgebra.single 0 z :
            AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • a) x = ε z * Φ' a x) →
        (∀ (v : ↥(range ι)ᶜ) a x, Φ' ((u v).val • a) x =
          ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ' a x) →
        (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
          (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → IsEssentialParam L c a →
            ∀ x, Φ' (SkeinModule.mk o _ s u L) x = classicalValue x c a) → Φ' = Φ := by
  obtain ⟨χ, hχ, hχv⟩ := exists_ringHom_horocycle ι ε
  have hχu : ∀ v x, χ (u v).val x = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) := fun v x => by
    rw [hu, hχv]
  obtain ⟨Φ, hΦ, hmul, hone, hval⟩ := exists_map_of_pointValues (o := o) (s := s) (u := u) χ
    (funext fun x => by rw [hs, hχ, hc₀, Pi.one_apply]) fun x => by
      simpa only [hχu] using hW x
  refine ⟨Φ, fun z a x => by rw [hΦ, Pi.mul_apply, hχ],
    fun v a x => by rw [hΦ, Pi.mul_apply, hχu], hmul, hone,
    isSmooth_of_linkValue hΦ (isSmooth_horocycleCharacter hS hχ hχv fun v =>
      DecoratedSpace.isSmooth_horocycleLength hS ⟨v.1, v.2⟩) hspan ?_, hval,
    fun Φ' hz hv hval' => ?_⟩
  · rintro L ⟨p, q, c, a, h, -⟩
    rw [show Φ (SkeinModule.mk o _ s u L) = fun x => classicalValue x c a from
      funext (hval L p q c a h)]
    exact isSmooth_classicalValue hS c a
  · refine addMonoidHom_eq_of_span hΦ hspan Φ'
      (map_smul_of_smul hχ hχv Φ' hz fun v a x => by rw [← hu, hv]) ?_
    rintro L ⟨p, q, c, a, h, he⟩
    exact funext fun x => (hval' L p q c a h he x).trans (hval L p q c a h x).symm

/-- **The Roger–Yang map on the quotient by a scalar.**  If `h` is killed by `ε` and every element
of `k` is a complex number modulo `h`, the map descends to the quotient by the multiples of `h`
and is unique there. -/
theorem exists_classicalMap_quotient (hS : Surface.IsPuncturedSurface ι g n) [Algebra ℂ k]
    (ε : k →ₐ[ℂ] ℂ) {c₀ : k} (hs : s.val = AddMonoidAlgebra.single 0 c₀) (hc₀ : ε c₀ = 1)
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
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤) :
    let R := AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)
    let I : Submodule R (SkeinModule o R s u) := LinearMap.range
      ((AddMonoidAlgebra.single 0 t : R) • LinearMap.id (R := R) (M := SkeinModule o R s u))
    ∃ Φ : (SkeinModule o R s u ⧸ I) →+ DecoratedSpace ι → ℂ,
      (∀ (z : ℂ) a x, Φ (algebraMap ℂ R z • a) x = z * Φ a x) ∧
      (∀ (v : ↥(range ι)ᶜ) a x, Φ ((u v).val • a) x =
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x) ∧
      (∀ (mul : SkeinModule o R s u →ₗ[R] SkeinModule o R s u →ₗ[R] SkeinModule o R s u)
        (mulC : (SkeinModule o R s u ⧸ I) →ₗ[R] (SkeinModule o R s u ⧸ I) →ₗ[R]
          SkeinModule o R s u ⧸ I),
        (∀ α β : Link (range ι)ᶜ, mul (SkeinModule.mk o R s u α) (SkeinModule.mk o R s u β) =
          SkeinModule.mk o R s u (α.stack β)) →
        (∀ a b, mulC (I.mkQ a) (I.mkQ b) = I.mkQ (mul a b)) →
          ∀ a b, Φ (mulC a b) = Φ a * Φ b) ∧
      Φ (I.mkQ (SkeinModule.mk o R s u (Link.empty _))) = 1 ∧
      (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧
      (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
          ∀ x, Φ (I.mkQ (SkeinModule.mk o R s u L)) x = classicalValue x c a) ∧
      ∀ Φ' : (SkeinModule o R s u ⧸ I) →+ DecoratedSpace ι → ℂ,
        (∀ (z : ℂ) a x, Φ' (algebraMap ℂ R z • a) x = z * Φ' a x) →
        (∀ (v : ↥(range ι)ᶜ) a x, Φ' ((u v).val • a) x =
          ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ' a x) →
        (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
          (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → IsEssentialParam L c a →
            ∀ x, Φ' (I.mkQ (SkeinModule.mk o R s u L)) x = classicalValue x c a) → Φ' = Φ := by
  intro R I
  obtain ⟨Φ, hz, hv, hmul, hone, hsm, hval, huniq⟩ :=
    exists_classicalMap hS (ε : k →+* ℂ) hs hc₀ hu hW hspan
  have hI : I.toAddSubgroup ≤ Φ.ker := by
    rintro _ ⟨a, rfl⟩
    refine AddMonoidHom.mem_ker.2 (funext fun x => ?_)
    rw [LinearMap.smul_apply, LinearMap.id_apply, hz, RingHom.coe_coe, ht, zero_mul,
      Pi.zero_apply]
  let Ψ : (SkeinModule o R s u ⧸ I) →+ DecoratedSpace ι → ℂ :=
    QuotientAddGroup.lift I.toAddSubgroup Φ hI
  have hΨ : ∀ a, Ψ (I.mkQ a) = Φ a := fun a => rfl
  have halg : ∀ z : ℂ, algebraMap ℂ R z = AddMonoidAlgebra.single 0 (algebraMap ℂ k z) :=
    fun z => by simp [R]
  have hkill : ∀ a : SkeinModule o R s u ⧸ I, (AddMonoidAlgebra.single 0 t : R) • a = 0 := by
    intro a
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I a
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero I).2 ⟨a, rfl⟩
  refine ⟨Ψ, fun z a x => ?_, fun v a x => ?_, fun mul mulC hm hmC a b => ?_, ?_, fun a => ?_,
    fun L p q c a h x => by rw [hΨ]; exact hval L p q c a h x, fun Φ' hz' hv' hval' => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I a
    rw [← map_smul, hΨ, hΨ, halg, hz, RingHom.coe_coe, AlgHom.commutes]
    rfl
  · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I a
    rw [← map_smul, hΨ, hΨ, hv]
  · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I a
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective I b
    rw [hmC, hΨ, hΨ, hΨ, hmul mul hm]
  · rw [hΨ, hone]
  · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I a
    rw [hΨ]
    exact hsm a
  · have hc : ∀ (c : k) (a : SkeinModule o R s u ⧸ I),
        (AddMonoidAlgebra.single 0 c : R) • a = algebraMap ℂ R (ε c) • a := fun c a => by
      obtain ⟨d, hd⟩ := hdecomp c
      conv_lhs => rw [hd]
      rw [AddMonoidAlgebra.single_add, ← halg, add_smul,
        show (AddMonoidAlgebra.single 0 (t * d) : R) =
          AddMonoidAlgebra.single 0 d * AddMonoidAlgebra.single 0 t by simp [mul_comm],
        mul_smul, hkill, smul_zero, add_zero]
    have h := huniq (Φ'.comp I.mkQ.toAddMonoidHom) (fun c a x => ?_) (fun v a x => ?_)
      fun L p q c a hL he x => hval' L p q c a hL he x
    · refine AddMonoidHom.ext fun a => ?_
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I a
      rw [hΨ, ← h]
      rfl
    · change Φ' (I.mkQ ((AddMonoidAlgebra.single 0 c : R) • a)) x = ε c * Φ' (I.mkQ a) x
      rw [map_smul, hc, hz']
    · change Φ' (I.mkQ ((u v).val • a)) x = _ * Φ' (I.mkQ a) x
      rw [map_smul, hv']

end Skein.RogerYang
