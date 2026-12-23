/-
Homeomorphisms of the closed unit disc up to isotopy.
-/
import Canon.Topology.Isotopy
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.Topology.SphereCone
import Canon.Lemmas.Topology.TorusUntwist

/-!
# Homeomorphisms of the disc up to isotopy

A homeomorphism of the closed unit disc of `ℂ` is isotopic to the identity or to the complex
conjugation.

The homeomorphism maps the unit circle onto itself (invariance of domain).  By the Alexander
trick it is isotopic to the radial extension of its restriction to the circle.  This restriction
has degree `1` or `-1`.  A homeomorphism of the circle of degree `1` is joined to the identity
through homeomorphisms of the circle, covered by the convex combinations of the identity of the
line and a strictly increasing lift, and the radial extensions of the stages join the radial
extension to the identity.  In degree `-1` the same is applied after the conjugation.

## Main statements

* `Circle.exists_isotopy_of_degree_eq_one`: a homeomorphism of the circle of degree `1` is joined
  to the identity by a continuous family of bijections of the circle.
* `Homeomorph.SphereCone.isotopicB_coneHomeomorph`: the radial extensions of two homeomorphisms of
  the unit sphere that are joined by a continuous family of bijections are isotopic.
* `Homeomorph.isotopicB_coneHomeomorph_sphereRestrict`: a homeomorphism of the closed unit ball
  that preserves the unit sphere is isotopic to the radial extension of its restriction.
* `Homeomorph.isotopicB_refl_or_conj_closedBall`: the classification for the disc.
-/

open Metric Set Topology

namespace Circle

/-- **Untwisting as an isotopy.**  A homeomorphism `θ` of the circle of degree `1` is joined to
the identity by a continuous family of bijections of the circle: the stage at `s` is covered by
`x ↦ (1 - s) x + s F x` for a strictly increasing lift `F` of `θ`. -/
theorem exists_isotopy_of_degree_eq_one (θ : Circle ≃ₜ Circle)
    (hθ : Circle.degree (θ : C(Circle, Circle)) = 1) :
    ∃ Φ : unitInterval × Circle → Circle, Continuous Φ ∧ (∀ ζ, Φ (0, ζ) = ζ) ∧
      (∀ ζ, Φ (1, ζ) = θ ζ) ∧ ∀ s, Function.Bijective fun ζ => Φ (s, ζ) := by
  obtain ⟨F, hFc, hFm, hF, hshift⟩ := exists_strictMono_lift θ hθ
  set G : ℝ → ℝ → ℝ := fun s x => (1 - s) * x + s * F x with hG
  have hGshift : ∀ (s t : ℝ) (k : ℤ), G s (t + k * (2 * Real.pi)) = G s t + k * (2 * Real.pi) := by
    intro s t k
    simp only [hG, hshift]
    ring
  have hGc : ∀ s, Continuous (G s) := fun s => by
    simp only [hG]
    fun_prop
  have hGm : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono (G s) := by
    intro s hs x y hxy
    have h1 := hFm hxy
    simp only [hG]
    rcases le_or_gt s (1 / 2) with h | h
    · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 h1.le), hs.1, hs.2]
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hxy.le), hs.1, hs.2]
  set Φ : unitInterval × Circle → Circle :=
    fun p => Circle.exp (G (p.1 : ℝ) (Complex.arg (p.2 : ℂ))) with hΦ
  have hΦexp : ∀ (s : unitInterval) (x : ℝ), Φ (s, Circle.exp x) = Circle.exp (G (s : ℝ) x) := by
    intro s x
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
    simp only [hΦ]
    rw [hm, hGshift, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hq : IsQuotientMap (Prod.map id Circle.exp : unitInterval × ℝ → unitInterval × Circle) :=
    (IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).isQuotientMap
      (continuous_id.prodMap Circle.exp.continuous)
      (Function.surjective_id.prodMap Circle.exp_surjective)
  have hG0 : ∀ x, G ((0 : unitInterval) : ℝ) x = x := fun x => by simp [hG]
  have hG1 : ∀ x, G ((1 : unitInterval) : ℝ) x = F x := fun x => by simp [hG]
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · rw [hq.continuous_iff]
    have : Φ ∘ Prod.map id Circle.exp =
        fun p : unitInterval × ℝ => Circle.exp (G (p.1 : ℝ) p.2) := by
      funext p
      exact hΦexp p.1 p.2
    rw [this]
    simp only [hG]
    fun_prop
  · intro ζ
    change Circle.exp (G ((0 : unitInterval) : ℝ) (Complex.arg (ζ : ℂ))) = ζ
    rw [hG0]
    exact Circle.exp_arg ζ
  · intro ζ
    change Circle.exp (G ((1 : unitInterval) : ℝ) (Complex.arg (ζ : ℂ))) = θ ζ
    rw [hG1, hF, Circle.exp_arg]
  · intro s
    constructor
    · intro ζ ζ' h
      simp only [hΦ] at h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      rw [← hGshift] at hm
      have h2 := (hGm s s.2).injective hm
      rw [← Circle.exp_arg ζ, ← Circle.exp_arg ζ', h2, Circle.exp_add,
        Circle.exp_int_mul_two_pi, mul_one]
    · intro η
      obtain ⟨y, rfl⟩ := Circle.exp_surjective η
      obtain ⟨x, hx⟩ := surjective_of_add_int_mul_two_pi (hGc s) (hGshift s) y
      exact ⟨Circle.exp x, (hΦexp s x).trans (by rw [hx])⟩

end Circle

namespace Homeomorph

namespace SphereCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial extension of the identity of the unit sphere is the identity of the ball. -/
theorem coneHomeomorph_refl :
    coneHomeomorph (Homeomorph.refl (sphere (0 : E) 1)) = Homeomorph.refl _ := by
  ext x
  change cone (id : sphere (0 : E) 1 → sphere (0 : E) 1) x = x
  exact cone_id _

/-- The radial extension of a composite is the composite of the radial extensions. -/
theorem coneHomeomorph_trans (k k' : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    coneHomeomorph (k'.trans k) = (coneHomeomorph k').trans (coneHomeomorph k) := by
  ext x
  change cone (k ∘ k') x = cone k (cone k' x)
  rw [cone_cone]

/-- The radial extensions of two homeomorphisms of the unit sphere that are joined by a
continuous family of bijections of the sphere are isotopic. -/
theorem isotopicB_coneHomeomorph [CompactSpace (sphere (0 : E) 1)]
    (k₀ k₁ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    {Φ : unitInterval × sphere (0 : E) 1 → sphere (0 : E) 1} (hΦ : Continuous Φ)
    (h₀ : ∀ u, Φ (0, u) = k₀ u) (h₁ : ∀ u, Φ (1, u) = k₁ u)
    (hbij : ∀ s, Function.Bijective fun u => Φ (s, u)) :
    (coneHomeomorph k₀).IsotopicB (coneHomeomorph k₁) := by
  have hc : Continuous fun p : unitInterval × closedBall (0 : E) 1 =>
      cone (fun u => Φ (p.1, u)) (p.2 : E) :=
    (continuous_cone_family hΦ).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  refine isotopic_iff.2 ⟨⟨fun p => ⟨cone (fun u => Φ (p.1, u)) (p.2 : E),
    cone_mem_closedBall _ p.2.2⟩, hc.subtype_mk _⟩, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change cone (fun u => Φ (0, u)) (x : E) = cone k₀ x
    congr 1
    exact funext h₀
  · intro x
    apply Subtype.ext
    change cone (fun u => Φ (1, u)) (x : E) = cone k₁ x
    congr 1
    exact funext h₁
  · intro s
    have hs : Continuous fun u => Φ (s, u) := hΦ.comp (continuous_const.prodMk continuous_id)
    let ks : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hbij s)) hs
    exact (coneHomeomorph ks).isHomeomorph

end SphereCone

variable {E : Type*} [NormedAddCommGroup E]

/-- The restriction to the unit sphere of a homeomorphism of the closed unit ball that preserves
the unit sphere. -/
def sphereRestrict (φ : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (h : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → ‖(φ x : E)‖ = 1)
    (h' : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → ‖(φ.symm x : E)‖ = 1) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 where
  toFun u := ⟨φ ⟨u, sphere_subset_closedBall u.2⟩,
    mem_sphere_zero_iff_norm.2 (h _ (mem_sphere_zero_iff_norm.1 u.2))⟩
  invFun u := ⟨φ.symm ⟨u, sphere_subset_closedBall u.2⟩,
    mem_sphere_zero_iff_norm.2 (h' _ (mem_sphere_zero_iff_norm.1 u.2))⟩
  left_inv u := by
    apply Subtype.ext
    simp
  right_inv u := by
    apply Subtype.ext
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (φ.continuous.comp ?_)) _
    exact continuous_subtype_val.subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (φ.symm.continuous.comp ?_)) _
    exact continuous_subtype_val.subtype_mk _

/-- The restriction to the unit sphere takes the values of the homeomorphism. -/
theorem coe_sphereRestrict (φ : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (h : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → ‖(φ x : E)‖ = 1)
    (h' : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → ‖(φ.symm x : E)‖ = 1)
    (u : sphere (0 : E) 1) :
    (sphereRestrict φ h h' u : E) = φ ⟨u, sphere_subset_closedBall u.2⟩ := rfl

variable [NormedSpace ℝ E]

/-- **Alexander trick, relative form.**  A homeomorphism of the closed unit ball that preserves
the unit sphere is isotopic to the radial extension of its restriction to the sphere. -/
theorem isotopicB_coneHomeomorph_sphereRestrict
    (φ : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (h : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → ‖(φ x : E)‖ = 1)
    (h' : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → ‖(φ.symm x : E)‖ = 1) :
    φ.IsotopicB (SphereCone.coneHomeomorph (sphereRestrict φ h h')) := by
  set c := SphereCone.coneHomeomorph (sphereRestrict φ h h') with hc
  have hfix : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → (φ.trans c.symm) x = x := by
    intro x hx
    change c.symm (φ x) = x
    rw [Homeomorph.symm_apply_eq]
    apply Subtype.ext
    rw [hc, SphereCone.coneHomeomorph_apply, SphereCone.cone_of_norm_eq_one _ hx,
      coe_sphereRestrict]
  have h1 := (isotopic_refl_of_forall_norm_eq_one (φ.trans c.symm) hfix).trans_homeomorph
    (IsotopicB.refl c)
  have e1 : (Homeomorph.refl (closedBall (0 : E) 1)).trans c = c := by
    ext x
    rfl
  have e2 : (φ.trans c.symm).trans c = φ := by
    ext x
    simp
  rw [e1, e2] at h1
  exact h1.symm

/-- A homeomorphism of the closed unit disc of `ℂ` maps the unit circle into itself. -/
theorem norm_apply_closedBall_eq_one (φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (x : closedBall (0 : ℂ) 1) (hx : ‖(x : ℂ)‖ = 1) : ‖(φ x : ℂ)‖ = 1 := by
  have hb := TopManifold.image_boundary (n := 2) φ
  rw [TopManifold.boundary_complexClosedBall] at hb
  have : φ x ∈ φ '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := mem_image_of_mem _ hx
  rw [hb] at this
  exact this

/-- The circle of Mathlib as the unit sphere of `ℂ`. -/
noncomputable def circleSphereHomeomorph : Circle ≃ₜ sphere (0 : ℂ) 1 :=
  Homeomorph.refl _

/-- The points of the circle and of the unit sphere of `ℂ` are the same complex numbers. -/
theorem coe_circleSphereHomeomorph (z : Circle) : (circleSphereHomeomorph z : ℂ) = z := rfl

/-- The points of the unit sphere of `ℂ` and of the circle are the same complex numbers. -/
theorem coe_circleSphereHomeomorph_symm (u : sphere (0 : ℂ) 1) :
    (circleSphereHomeomorph.symm u : ℂ) = u := rfl

/-- The radial extension of a homeomorphism of the unit circle of `ℂ` of degree `1` is isotopic
to the identity of the disc. -/
theorem isotopicB_refl_coneHomeomorph_of_degree_eq_one
    (k : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1)
    (hk : Circle.degree ((circleSphereHomeomorph.trans
      (k.trans circleSphereHomeomorph.symm) : Circle ≃ₜ Circle) : C(Circle, Circle)) = 1) :
    (Homeomorph.refl (closedBall (0 : ℂ) 1)).IsotopicB (SphereCone.coneHomeomorph k) := by
  obtain ⟨Φ, hΦ, h0, h1, hbij⟩ := Circle.exists_isotopy_of_degree_eq_one _ hk
  have key := SphereCone.isotopicB_coneHomeomorph (Homeomorph.refl _) k
    (Φ := fun p => circleSphereHomeomorph (Φ (p.1, circleSphereHomeomorph.symm p.2)))
    (circleSphereHomeomorph.continuous.comp (hΦ.comp (continuous_fst.prodMk
      (circleSphereHomeomorph.symm.continuous.comp continuous_snd))))
    (fun u => by rw [h0]; simp) (fun u => by rw [h1]; simp)
    (fun s => circleSphereHomeomorph.bijective.comp
      ((hbij s).comp circleSphereHomeomorph.symm.bijective))
  rwa [SphereCone.coneHomeomorph_refl] at key

/-- **Homeomorphisms of the disc.**  A homeomorphism of the closed unit disc of `ℂ` is isotopic
to the identity or to the complex conjugation. -/
theorem isotopicB_refl_or_conj_closedBall (φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (ρ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hρ : ∀ z, ((ρ z : ℂ)) = (starRingEnd ℂ) (z : ℂ)) :
    φ.IsotopicB (Homeomorph.refl _) ∨ φ.IsotopicB ρ := by
  have h := norm_apply_closedBall_eq_one φ
  have h' := norm_apply_closedBall_eq_one φ.symm
  set k := sphereRestrict φ h h' with hk
  have hφ := isotopicB_coneHomeomorph_sphereRestrict φ h h'
  rw [← hk] at hφ
  set θ : Circle ≃ₜ Circle :=
    circleSphereHomeomorph.trans (k.trans circleSphereHomeomorph.symm) with hθ
  rcases Circle.degree_homeomorph θ with hd | hd
  · exact Or.inl (hφ.trans (isotopicB_refl_coneHomeomorph_of_degree_eq_one k hd).symm)
  · right
    -- the conjugation of the unit sphere
    set κ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
      circleSphereHomeomorph.symm.trans ((Homeomorph.inv Circle).trans circleSphereHomeomorph)
      with hκ
    have hκ' : ∀ u : sphere (0 : ℂ) 1, ((κ u : sphere (0 : ℂ) 1) : ℂ) = (starRingEnd ℂ) (u : ℂ) :=
      fun u => Circle.coe_inv_eq_conj (circleSphereHomeomorph.symm u)
    have hdeg : Circle.degree ((circleSphereHomeomorph.trans
        ((κ.trans k).trans circleSphereHomeomorph.symm) : Circle ≃ₜ Circle) : C(Circle, Circle))
        = 1 := by
      have e : ((circleSphereHomeomorph.trans ((κ.trans k).trans circleSphereHomeomorph.symm) :
          Circle ≃ₜ Circle) : C(Circle, Circle)) =
          (θ : C(Circle, Circle)).comp ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
        ext z
        simp [hθ, hκ]
      rw [e, Circle.degree_comp, hd, Circle.degree_zpow]
      norm_num
    have h1 := isotopicB_refl_coneHomeomorph_of_degree_eq_one (κ.trans k) hdeg
    rw [SphereCone.coneHomeomorph_trans] at h1
    have hρκ : SphereCone.coneHomeomorph κ = ρ := by
      ext x
      rw [SphereCone.coneHomeomorph_apply, hρ]
      by_cases hx : (x : ℂ) = 0
      · rw [hx, SphereCone.cone_zero, map_zero]
      · rw [SphereCone.cone_of_ne_zero _ hx, hκ']
        change (‖(x : ℂ)‖ : ℝ) • (starRingEnd ℂ) ((‖(x : ℂ)‖⁻¹ : ℝ) • (x : ℂ)) = _
        rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), Complex.ofReal_one,
          one_mul]
    rw [hρκ] at h1
    have h2 := (IsotopicB.refl ρ).trans_homeomorph h1
    have e1 : ρ.trans (Homeomorph.refl (closedBall (0 : ℂ) 1)) = ρ := by
      ext x
      rfl
    have e2 : ρ.trans (ρ.trans (SphereCone.coneHomeomorph k)) = SphereCone.coneHomeomorph k := by
      ext x
      have hρρ : ρ (ρ x) = x := by
        apply Subtype.ext
        rw [hρ, hρ, Complex.conj_conj]
      change ((SphereCone.coneHomeomorph k) (ρ (ρ x)) : ℂ) = _
      rw [hρρ]
    rw [e1, e2] at h2
    exact hφ.trans h2.symm

end Homeomorph
