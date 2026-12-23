import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Basic
import Canon.Published3.Seifert.VerticalTorus

/-!
# Fibred collars and linear shells in the three-sphere

Some proofs on Seifert fibred link complements use collars and solid tori that are maps to the
three-sphere, and ask that the fibres of an open subset `U` of the sphere follow them. The official
notions speak of maps to the fibred space itself, here `U`. We show that the two versions agree.

## Main results

* `Published3.Links.isFibredCollar_iff`: collars made of fibred tori.
* `Published3.Links.hasLinearShell_iff`: solid tori with linear fibres over a set of radii.
-/

open Set Topology

namespace Published3.Links

variable {U : Set Canon.SphereThree} (S : Manifold3.SeifertFibration ↥U)

/-- **Fibred collars.** Let `S` be a Seifert fibration of an open subset `U` of the three-sphere. A
map `e` to the sphere is a fibred collar in the sense of `Manifold3.SeifertFibration.IsFibredCollar`
exactly when it is an official fibred collar in `U`, followed by the inclusion of `U`. -/
theorem isFibredCollar_iff (hU : IsOpen U) {e : (Circle × Circle) × ℝ → Canon.SphereThree} :
    S.IsFibredCollar e ↔ ∃ c : (Circle × Circle) × ℝ → ↥U,
      Seifert.IsFibredCollar S c ∧ ∀ x, e x = c x := by
  constructor
  · rintro ⟨he, hf⟩
    have hmem : ∀ x, e x ∈ U := fun x => ((hf x (e x)).2 ⟨x.1.2, rfl⟩).1
    refine ⟨fun x => ⟨e x, hmem x⟩, ⟨.of_comp _ hU.isOpenEmbedding_subtypeVal he, fun u v t => ?_⟩,
      fun _ => rfl⟩
    refine Set.ext fun y => ⟨fun hy => ?_, fun ⟨w, hw⟩ => ?_⟩
    · obtain ⟨w, hw⟩ := (hf ((u, v), t) y).1 ⟨_, y.2, hy⟩
      exact ⟨w, Subtype.ext hw.symm⟩
    · exact ((hf ((u, v), t) y).2 ⟨w, congrArg Subtype.val hw.symm⟩).2.2
  · rintro ⟨c, ⟨hc, hf⟩, he⟩
    obtain rfl : e = fun x => (c x : Canon.SphereThree) := funext he
    refine ⟨hU.isOpenEmbedding_subtypeVal.comp hc, fun p y => ?_⟩
    have h := Set.ext_iff.1 (hf p.1.1 p.1.2 p.2)
    constructor
    · rintro ⟨_, hy, hp⟩
      obtain ⟨w, hw⟩ := (h ⟨y, hy⟩).1 hp
      exact ⟨w, congrArg Subtype.val hw.symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(c p).2, (c _).2, (h _).2 ⟨w, rfl⟩⟩

section Shell

variable {g : Circle × ℂ → Canon.SphereThree} {a b : ℤ} {A : Set ℝ} {R : ℝ}
  {e : Metric.closedBall (0 : ℂ) 1 × Circle → ↥U} {x : Metric.closedBall (0 : ℂ) 1 × Circle}

/-- If a map `e` of the solid torus is given by `g` over the radii in `A`, it takes the points of
one fibre of the fibred solid torus to the points of one orbit. -/
private theorem exists_eq_of_fibredSolidTorus
    (he : ∀ x, R * ‖(x.1 : ℂ)‖ ∈ A → e x = g (x.2, R * x.1)) (hx : R * ‖(x.1 : ℂ)‖ ∈ A)
    {y : Metric.closedBall (0 : ℂ) 1 × Circle} (hy : Manifold3.fibredSolidTorus b a x y) :
    ∃ θ : Circle, (e y : Canon.SphereThree) =
      g (θ ^ a * x.2, ((θ ^ b : Circle) : ℂ) * (R * x.1)) := by
  obtain ⟨θ, h₁, h₂⟩ := hy
  exact ⟨θ, by rw [he y (by rwa [h₁, norm_mul, Circle.norm_coe, one_mul]), h₁, h₂, mul_left_comm]⟩

/-- All points of the orbit are obtained in this way. -/
private theorem exists_fibredSolidTorus_eq
    (he : ∀ x, R * ‖(x.1 : ℂ)‖ ∈ A → e x = g (x.2, R * x.1)) (hx : R * ‖(x.1 : ℂ)‖ ∈ A)
    (θ : Circle) : ∃ y, Manifold3.fibredSolidTorus b a x y ∧
      e y = g (θ ^ a * x.2, ((θ ^ b : Circle) : ℂ) * (R * x.1)) := by
  have hn : ‖((θ ^ b : Circle) : ℂ) * x.1‖ = ‖(x.1 : ℂ)‖ := by
    rw [norm_mul, Circle.norm_coe, one_mul]
  exact ⟨(⟨((θ ^ b : Circle) : ℂ) * x.1, mem_closedBall_zero_iff.2
    (hn.trans_le (mem_closedBall_zero_iff.1 x.1.2))⟩, θ ^ a * x.2), ⟨θ, rfl, rfl⟩,
    by rw [he _ (by rwa [hn]), mul_left_comm]⟩

/-- **Linear shells.** Let `S` be a Seifert fibration of a nonempty subset `U` of the three-sphere,
let `g` map a solid torus `S¹ × ℂ` to the sphere, and let `A` be a set of radii, all at most `R`.
The fibres of `S` over the radii in `A` are linear in the sense of
`Manifold3.SeifertFibration.HasLinearShell` exactly when this part of the solid torus, scaled by
`R`, is mapped to `U` and `S` is linear there in the official sense. -/
theorem hasLinearShell_iff [Nonempty U] (hR : 0 < R) (hA : A ⊆ Iic R) :
    S.HasLinearShell g a b A ↔ ∃ e : Metric.closedBall (0 : ℂ) 1 × Circle → ↥U,
      Seifert.IsLinearOn S e b a {r | R * r ∈ A} ∧
        ∀ x, R * ‖(x.1 : ℂ)‖ ∈ A → e x = g (x.2, R * x.1) := by
  classical
  have hnorm : ∀ z : ℂ, ‖(R * z : ℂ)‖ = R * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  constructor
  · intro h
    have hmem : ∀ x : Metric.closedBall (0 : ℂ) 1 × Circle, R * ‖(x.1 : ℂ)‖ ∈ A →
        g (x.2, R * x.1) ∈ U := fun x hx =>
      ((h x.2 (R * x.1) ((hnorm _).symm ▸ hx) (g (x.2, R * x.1))).2 ⟨1, by simp⟩).1
    let e : Metric.closedBall (0 : ℂ) 1 × Circle → ↥U := fun x =>
      if hx : R * ‖(x.1 : ℂ)‖ ∈ A then ⟨g (x.2, R * x.1), hmem x hx⟩ else Classical.arbitrary _
    have he : ∀ x, R * ‖(x.1 : ℂ)‖ ∈ A → e x = g (x.2, R * x.1) := fun x hx =>
      congrArg Subtype.val (dif_pos hx)
    refine ⟨e, fun x hx => Set.ext fun y => ?_, he⟩
    have hy := h x.2 (R * x.1) ((hnorm _).symm ▸ hx)
    rw [← he x hx] at hy
    constructor
    · intro hf
      obtain ⟨θ, hθ⟩ := (hy y).1 ⟨(e x).2, y.2, hf⟩
      obtain ⟨x', hx', he'⟩ := exists_fibredSolidTorus_eq he hx θ
      exact ⟨x', hx', Subtype.ext (he'.trans hθ.symm)⟩
    · rintro ⟨x', hx', rfl⟩
      exact ((hy _).2 (exists_eq_of_fibredSolidTorus he hx hx')).2.2
  · rintro ⟨e, hl, he⟩ w z hz y
    let x : Metric.closedBall (0 : ℂ) 1 × Circle := (⟨z / R, by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact (div_le_one hR).2 (hA hz)⟩, w)
    have hxz : (R * x.1 : ℂ) = z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 hR.ne')
    have hx : R * ‖(x.1 : ℂ)‖ ∈ A := by rwa [← hnorm, hxz]
    have h := Set.ext_iff.1 (hl x hx)
    rw [← hxz, ← he x hx]
    constructor
    · rintro ⟨_, hy, hf⟩
      obtain ⟨x', hx', he'⟩ := (h ⟨y, hy⟩).1 hf
      obtain ⟨θ, hθ⟩ := exists_eq_of_fibredSolidTorus he hx hx'
      exact ⟨θ, (congrArg Subtype.val he').symm.trans hθ⟩
    · rintro ⟨θ, rfl⟩
      obtain ⟨x', hx', he'⟩ := exists_fibredSolidTorus_eq he hx θ
      rw [← he']
      exact ⟨(e x).2, (e x').2, (h (e x')).2 ⟨x', hx', rfl⟩⟩

end Shell

end Published3.Links
