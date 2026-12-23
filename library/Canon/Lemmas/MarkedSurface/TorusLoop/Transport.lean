/-
Loops that traverse a curve diagram once: images under homeomorphisms, the reversed loop, and a
loop of each class on the torus.
-/
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Lemmas.MarkedSurface.TorusLoop.Examples

/-!
# Transport of loops

A loop `c` traverses a curve diagram `C` without marked points once when its image is `C`, it
takes distinct parameters to distinct points except at crossings, and at each crossing it runs
along the real axis of a planar chart in which `C` is the cross.  These three properties are
carried along homeomorphisms and are shared by the reversed loop.

* `MarkedSurface.isCrossing_image_iff`, `MarkedSurface.ncard_isCrossing_image`: a homeomorphism
  carries crossings to crossings.
* `MarkedSurface.loop_image`: the image of a loop that traverses a diagram once.
* `MarkedSurface.loop_comp_zpow_neg_one`: the reversed loop.
* `MarkedSurface.loopClass_comp_of_forall_eq`: the class of the image of a loop on the torus
  under an automorphism `(z, w) ↦ (z ^ p * w ^ u, z ^ q * w ^ v)`.
* `MarkedSurface.exists_loop_of_class`: every nonzero class contains a loop that traverses a
  curve diagram once.
-/

open Set Filter Topology

namespace MarkedSurface

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- A homeomorphism carries the crossings of a subset to the crossings of its image. -/
theorem isCrossing_image_iff (h : S ≃ₜ T) {K : Set S} {p : S} :
    IsCrossing ∅ (h '' K) (h p) ↔ IsCrossing ∅ K p := by
  constructor
  · rintro ⟨hp, -, hX⟩
    refine ⟨(h.injective.mem_set_image).1 hp, notMem_empty p, ?_⟩
    have h1 := hX.image h.symm
    have h2 : h.symm '' (h '' K) = K := h.symm_image_image K
    rwa [h.symm_apply_apply, h2] at h1
  · rintro ⟨hp, -, hX⟩
    exact ⟨mem_image_of_mem h hp, notMem_empty _, hX.image h⟩

/-- A subset and its image under a homeomorphism have the same number of crossings. -/
theorem ncard_isCrossing_image (h : S ≃ₜ T) (K : Set S) :
    {q : T | IsCrossing ∅ (h '' K) q}.ncard = {p : S | IsCrossing ∅ K p}.ncard := by
  have e : {q : T | IsCrossing ∅ (h '' K) q} = h '' {p : S | IsCrossing ∅ K p} := by
    ext q
    constructor
    · intro hq
      refine ⟨h.symm q, ?_, h.apply_symm_apply q⟩
      rw [mem_ofPred_eq, ← isCrossing_image_iff h, h.apply_symm_apply]
      exact hq
    · rintro ⟨p, hp, rfl⟩
      exact (isCrossing_image_iff h).2 hp
  rw [e, ncard_image_of_injective _ h.injective]

/-- **The image of a loop under a homeomorphism.**  If the loop `c` traverses the curve diagram
`C` once, then its image under a homeomorphism `h` traverses the curve diagram `h '' C` once. -/
theorem loop_image (h : S ≃ₜ T) {C : Set S} {c : C(Circle, S)} (hC : IsCurveDiagram ∅ C)
    (hr : range c = C) (hinj : ∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ C (c ζ))
    (hst : ∀ ζ, IsCrossing ∅ C (c ζ) → ∃ e : OpenPartialHomeomorph S ℂ, c ζ ∈ e.source ∧
      e (c ζ) = 0 ∧ e '' (C ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ)) :
    IsCurveDiagram ∅ (h '' C) ∧ range ((h : C(S, T)).comp c) = h '' C ∧
      (∀ ζ ζ', (h : C(S, T)).comp c ζ = (h : C(S, T)).comp c ζ' →
        ζ = ζ' ∨ IsCrossing ∅ (h '' C) ((h : C(S, T)).comp c ζ)) ∧
      ∀ ζ, IsCrossing ∅ (h '' C) ((h : C(S, T)).comp c ζ) →
        ∃ e : OpenPartialHomeomorph T ℂ, (h : C(S, T)).comp c ζ ∈ e.source ∧
          e ((h : C(S, T)).comp c ζ) = 0 ∧ e '' (h '' C ∩ e.source) = cross ∩ e.target ∧
          ∀ᶠ ξ in 𝓝 ζ, (e ((h : C(S, T)).comp c ξ)).im = 0 ∧
            ((h : C(S, T)).comp c ξ = (h : C(S, T)).comp c ζ → ξ = ζ) := by
  refine ⟨?_, ?_, fun ζ ζ' hζ => ?_, fun ζ hX => ?_⟩
  · have := hC.image h
    rwa [image_empty] at this
  · rw [← hr, ← range_comp]
    rfl
  · rcases hinj ζ ζ' (h.injective hζ) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((isCrossing_image_iff h).2 h1)
  · obtain ⟨e, he, he0, hKe, hev⟩ := hst ζ ((isCrossing_image_iff h).1 hX)
    refine ⟨h.symm.transOpenPartialHomeomorph e, ?_, ?_, ?_, ?_⟩
    · change h.symm (h (c ζ)) ∈ e.source
      rwa [h.symm_apply_apply]
    · change e (h.symm (h (c ζ))) = 0
      rwa [h.symm_apply_apply]
    · rw [image_inter_source_eq_iff] at hKe ⊢
      intro y hy
      have hy' : h.symm y ∈ e.source := hy
      change y ∈ h '' C ↔ e (h.symm y) ∈ cross
      rw [← hKe _ hy']
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [h.symm_apply_apply]
      · intro hx
        exact ⟨h.symm y, hx, h.apply_symm_apply y⟩
    · filter_upwards [hev] with ξ hξ
      refine ⟨?_, fun h1 => hξ.2 (h.injective h1)⟩
      change (e (h.symm (h (c ξ)))).im = 0
      rw [h.symm_apply_apply, hξ.1]

/-- **The reversed loop.**  If the loop `c` traverses the set `C` once, then so does the loop
`ζ ↦ c ζ⁻¹`. -/
theorem loop_comp_zpow_neg_one {C : Set S} {c : C(Circle, S)} (hr : range c = C)
    (hinj : ∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ C (c ζ))
    (hst : ∀ ζ, IsCrossing ∅ C (c ζ) → ∃ e : OpenPartialHomeomorph S ℂ, c ζ ∈ e.source ∧
      e (c ζ) = 0 ∧ e '' (C ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ)) :
    range (c.comp ⟨fun ζ : Circle => ζ ^ (-1 : ℤ), continuous_zpow (-1)⟩) = C ∧
      (∀ ζ ζ', c.comp ⟨fun ζ : Circle => ζ ^ (-1 : ℤ), continuous_zpow (-1)⟩ ζ =
          c.comp ⟨fun ζ : Circle => ζ ^ (-1 : ℤ), continuous_zpow (-1)⟩ ζ' →
        ζ = ζ' ∨ IsCrossing ∅ C (c.comp ⟨fun ζ : Circle => ζ ^ (-1 : ℤ), continuous_zpow (-1)⟩ ζ)) ∧
      ∀ ζ, IsCrossing ∅ C (c.comp ⟨fun ζ : Circle => ζ ^ (-1 : ℤ), continuous_zpow (-1)⟩ ζ) →
        ∃ e : OpenPartialHomeomorph S ℂ,
          c.comp ⟨fun ζ : Circle => ζ ^ (-1 : ℤ), continuous_zpow (-1)⟩ ζ ∈ e.source ∧
          e (c.comp ⟨fun ζ : Circle => ζ ^ (-1 : ℤ), continuous_zpow (-1)⟩ ζ) = 0 ∧
          e '' (C ∩ e.source) = cross ∩ e.target ∧ ∀ᶠ ξ in 𝓝 ζ,
            (e (c.comp ⟨fun ζ : Circle => ζ ^ (-1 : ℤ), continuous_zpow (-1)⟩ ξ)).im = 0 ∧
              (c.comp ⟨fun ζ : Circle => ζ ^ (-1 : ℤ), continuous_zpow (-1)⟩ ξ =
                c.comp ⟨fun ζ : Circle => ζ ^ (-1 : ℤ), continuous_zpow (-1)⟩ ζ → ξ = ζ) := by
  refine ⟨?_, fun ζ ζ' hζ => ?_, fun ζ hX => ?_⟩
  · rw [← hr]
    ext x
    constructor
    · rintro ⟨ζ, rfl⟩
      exact ⟨ζ ^ (-1 : ℤ), rfl⟩
    · rintro ⟨ζ, rfl⟩
      exact ⟨ζ ^ (-1 : ℤ), by
        change c ((ζ ^ (-1 : ℤ)) ^ (-1 : ℤ)) = c ζ
        rw [← zpow_mul]
        simp⟩
  · rcases hinj _ _ hζ with h1 | h1
    · refine Or.inl ?_
      have h2 : ζ ^ (-1 : ℤ) = ζ' ^ (-1 : ℤ) := h1
      simpa using h2
    · exact Or.inr h1
  · obtain ⟨e, he, he0, hKe, hev⟩ := hst _ hX
    refine ⟨e, he, he0, hKe, ?_⟩
    refine (((continuous_zpow (-1 : ℤ)).tendsto ζ).eventually hev).mono fun ξ hξ =>
      ⟨hξ.1, fun h1 => ?_⟩
    have h2 : ξ ^ (-1 : ℤ) = ζ ^ (-1 : ℤ) := hξ.2 h1
    simpa using h2

/-- Running twice around a loop does not change its image. -/
theorem range_comp_zpow_two (c : C(Circle, S)) :
    range (c.comp ⟨fun ζ : Circle => ζ ^ (2 : ℤ), continuous_zpow 2⟩) = range c := by
  ext x
  constructor
  · rintro ⟨ζ, rfl⟩
    exact ⟨ζ ^ (2 : ℤ), rfl⟩
  · rintro ⟨ζ, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    refine ⟨Circle.exp (θ / 2), ?_⟩
    change c (Circle.exp (θ / 2) ^ (2 : ℤ)) = _
    rw [← Circle.exp_intCast_mul]
    congr 2
    push_cast
    ring

/-- The class of the image of a loop on the torus under a continuous map of the form
`(z, w) ↦ (z ^ p * w ^ u, z ^ q * w ^ v)`. -/
theorem loopClass_comp_of_forall_eq {h : C(Circle × Circle, Circle × Circle)} {p u q v : ℤ}
    (hh : ∀ x, h x = (x.1 ^ p * x.2 ^ u, x.1 ^ q * x.2 ^ v)) (c : C(Circle, Circle × Circle)) :
    Torus.loopClass (h.comp c) =
      ![p * Torus.loopClass c 0 + u * Torus.loopClass c 1,
        q * Torus.loopClass c 0 + v * Torus.loopClass c 1] := by
  have e : h = Torus.monomialMap !![p, u; q, v] := by
    ext1 x
    rw [hh, Torus.monomialMap_apply]
    rfl
  rw [e, Torus.loopClass_monomialMap_comp]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **A loop of each class.**  For integers `a`, `b`, not both zero, some loop on the torus of
class `(a, b)` traverses a curve diagram once. -/
theorem exists_loop_of_class {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ (C : Set (Circle × Circle)) (c : C(Circle, Circle × Circle)),
      Torus.loopClass c = ![a, b] ∧ IsCurveDiagram ∅ C ∧ range c = C ∧
      (∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ C (c ζ)) ∧
      ∀ ζ, IsCrossing ∅ C (c ζ) → ∃ e : OpenPartialHomeomorph (Circle × Circle) ℂ,
        c ζ ∈ e.source ∧ e (c ζ) = 0 ∧ e '' (C ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ) := by
  have hd : (Int.gcd a b : ℤ) ≠ 0 := by
    intro h0
    have h0' : Int.gcd a b = 0 := by exact_mod_cast h0
    have := Int.gcd_eq_zero_iff.1 h0'
    rcases hab with h | h
    · exact h this.1
    · exact h this.2
  obtain ⟨p₀, hp₀⟩ := Int.gcd_dvd_left a b
  obtain ⟨q₀, hq₀⟩ := Int.gcd_dvd_right a b
  have hbez := Int.gcd_eq_gcd_ab a b
  have hdet : p₀ * Int.gcdA a b - -Int.gcdB a b * q₀ = 1 := by
    have h1 : (Int.gcd a b : ℤ) * (p₀ * Int.gcdA a b - -Int.gcdB a b * q₀) =
        (Int.gcd a b : ℤ) * 1 := by
      calc (Int.gcd a b : ℤ) * (p₀ * Int.gcdA a b - -Int.gcdB a b * q₀)
          = ((Int.gcd a b : ℤ) * p₀) * Int.gcdA a b + ((Int.gcd a b : ℤ) * q₀) * Int.gcdB a b := by
            ring
        _ = a * Int.gcdA a b + b * Int.gcdB a b := by rw [← hp₀, ← hq₀]
        _ = (Int.gcd a b : ℤ) * 1 := by rw [← hbez, mul_one]
    exact mul_left_cancel₀ hd h1
  obtain ⟨A, hA⟩ := Circle.exists_homeomorph_torus_of_det_eq_one p₀ (-Int.gcdB a b) q₀
    (Int.gcdA a b) hdet
  obtain ⟨c, -, hclass, -, hC, hinj, hst⟩ := exists_loop_sine hd
  obtain ⟨hC', hr', hinj', hst'⟩ := loop_image A hC rfl hinj hst
  refine ⟨A '' range c, (A : C(Circle × Circle, Circle × Circle)).comp c, ?_, hC', hr', hinj',
    hst'⟩
  rw [loopClass_comp_of_forall_eq (h := (A : C(Circle × Circle, Circle × Circle))) hA, hclass]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    rw [mul_comm]
    exact hp₀.symm
  · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    rw [mul_comm]
    exact hq₀.symm

end MarkedSurface
