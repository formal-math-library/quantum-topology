/-
The values of every link under the Roger–Yang map.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ClassicalMap

/-!
# The values of the Roger–Yang map on links with crossings

A map of the skein module, or of its quotient by a scalar, into the functions on decorated space
that is semilinear and has the generalized traces as values of crossingless essential links takes
at every link the value of any function of links that satisfies the four relations at that point
and has these values.  Properties of such functions that are visible only on links with crossings
pass in this way to the map.

## Main results

* `Skein.RogerYang.map_mk_eq_linkValue`: the values on the skein module.
* `Skein.RogerYang.map_mkQ_mk_eq_linkValue`: the values on the quotient.
-/

open scoped Manifold ContDiff
open Teichmuller Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {o : Manifold.Orientation (𝓡 2) Sbar}
  {U : Type*} [TopologicalSpace U] {ι : U → Sbar} {k : Type*} [CommRing k]
  {s : (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))ˣ}
  {u : ↥(range ι)ᶜ → (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))ˣ}

/-- **The values on the skein module.** -/
theorem map_mk_eq_linkValue (ε : k →+* ℂ) {c₀ : k} (hs : s.val = AddMonoidAlgebra.single 0 c₀)
    (hc₀ : ε c₀ = 1) (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hspan : Submodule.span (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))
      (SkeinModule.mk o _ s u '' {L | ∃ (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤)
    (Φ : SkeinModule o (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) s u →+ DecoratedSpace ι → ℂ)
    (hz : ∀ (z : k) a x, Φ ((AddMonoidAlgebra.single 0 z :
        AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)) • a) x = ε z * Φ a x)
    (hv : ∀ (v : ↥(range ι)ᶜ) a x, Φ ((u v).val • a) x =
      ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x)
    (hval : ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
      (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → IsEssentialParam L c a →
        ∀ x, Φ (SkeinModule.mk o _ s u L) x = classicalValue x c a)
    {x : DecoratedSpace ι} (W : Link (range ι)ᶜ → ℂ)
    (hiso : ∀ L L', L.IsotopicB L' → W L = W L')
    (hcross : ∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB)
    (hpunct : ∀ (v : ↥(range ι)ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
      ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr)
    (htriv : ∀ L L', IsTrivialLoopUnion o L L' → W L' = -2 * W L)
    (hloop : ∀ (v : ↥(range ι)ᶜ) L L', IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L)
    (hW : ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
      (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → W L = classicalValue x c a)
    (L : Link (range ι)ᶜ) : Φ (SkeinModule.mk o _ s u L) x = W L := by
  obtain ⟨χ, hχ, hχv⟩ := exists_ringHom_horocycle ι ε
  let e := Pi.evalRingHom (fun _ : DecoratedSpace ι => ℂ) x
  obtain ⟨Ψ, hΨ, hΨW⟩ := exists_addMonoidHom_of_linkValue o (u := u) (s := s) (e.comp χ)
    (by simp [e, hs, hχ, hc₀]) W hiso hcross
    (fun v Lp Ll Lr h => by simpa [e, hu, hχv] using hpunct v Lp Ll Lr h) htriv hloop
  have h : (Pi.evalAddMonoidHom (fun _ : DecoratedSpace ι => ℂ) x).comp Φ = Ψ := by
    refine addMonoidHom_eq_of_span hΨ hspan _ (fun r a => ?_) ?_
    · exact congrFun
        (map_smul_of_smul hχ hχv Φ hz (fun v a x => by rw [← hu, hv]) r a) x
    · rintro L ⟨p, q, c, a, hL, he⟩
      exact (hval L p q c a hL he x).trans ((hW L p q c a hL).symm.trans (hΨW L).symm)
  exact (DFunLike.congr_fun h _).trans (hΨW L)

/-- **The values on the quotient by a scalar.** -/
theorem map_mkQ_mk_eq_linkValue [Algebra ℂ k] (ε : k →ₐ[ℂ] ℂ) {c₀ : k}
    (hs : s.val = AddMonoidAlgebra.single 0 c₀) (hc₀ : ε c₀ = 1)
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) {t : k}
    (hdecomp : ∀ c : k, ∃ d, c = algebraMap ℂ k (ε c) + t * d)
    (hspan : Submodule.span (AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ))
      (SkeinModule.mk o _ s u '' {L | ∃ (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤) :
    let R := AddMonoidAlgebra k (↥(range ι)ᶜ →₀ ℤ)
    let I : Submodule R (SkeinModule o R s u) := LinearMap.range
      ((AddMonoidAlgebra.single 0 t : R) • LinearMap.id (R := R) (M := SkeinModule o R s u))
    ∀ Φ : (SkeinModule o R s u ⧸ I) →+ DecoratedSpace ι → ℂ,
      (∀ (z : ℂ) a x, Φ (algebraMap ℂ R z • a) x = z * Φ a x) →
      (∀ (v : ↥(range ι)ᶜ) a x, Φ ((u v).val • a) x =
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * Φ a x) →
      (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → IsEssentialParam L c a →
          ∀ x, Φ (I.mkQ (SkeinModule.mk o R s u L)) x = classicalValue x c a) →
      ∀ (x : DecoratedSpace ι) (W : Link (range ι)ᶜ → ℂ),
        (∀ L L', L.IsotopicB L' → W L = W L') →
        (∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB) →
        (∀ (v : ↥(range ι)ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
          ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr) →
        (∀ L L', IsTrivialLoopUnion o L L' → W L' = -2 * W L) →
        (∀ (v : ↥(range ι)ᶜ) L L', IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L) →
        (∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
          (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → W L = classicalValue x c a) →
        ∀ L, Φ (I.mkQ (SkeinModule.mk o R s u L)) x = W L := by
  intro R I Φ hz hv hval x W hiso hcross hpunct htriv hloop hW L
  have halg : ∀ z : ℂ, algebraMap ℂ R z = AddMonoidAlgebra.single 0 (algebraMap ℂ k z) :=
    fun z => by simp [R]
  refine map_mk_eq_linkValue (o := o) (ε : k →+* ℂ) hs hc₀ hu hspan
    (Φ.comp I.mkQ.toAddMonoidHom) (fun c a y => ?_) (fun v a y => ?_) hval W hiso hcross hpunct
    htriv hloop hW L
  · obtain ⟨d, hd⟩ := hdecomp c
    have hkill : I.mkQ ((AddMonoidAlgebra.single 0 (t * d) : R) • a) = 0 := by
      refine (Submodule.Quotient.mk_eq_zero I).2
        ⟨(AddMonoidAlgebra.single 0 d : R) • a, ?_⟩
      simp [smul_smul, mul_comm]
    change Φ (I.mkQ ((AddMonoidAlgebra.single 0 c : R) • a)) y = ε c * Φ (I.mkQ a) y
    conv_lhs => rw [hd]
    rw [AddMonoidAlgebra.single_add, ← halg, add_smul, map_add, hkill, add_zero, map_smul, hz]
  · change Φ (I.mkQ ((u v).val • a)) y = _ * Φ (I.mkQ a) y
    rw [map_smul, hv]

end Skein.RogerYang
