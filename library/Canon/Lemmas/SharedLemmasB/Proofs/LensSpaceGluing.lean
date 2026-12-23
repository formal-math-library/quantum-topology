import Canon.Bridge.Proofs.TuraevViro.OppositeCores
import Canon.Lemmas.Surgery.SolidTorusLensSpace
import Canon.Topology.CWComplex.Classical.Skeleton

/-!
# Lens spaces as quotients and as gluings

A lens space is a quotient of the unit sphere of `ℂ²` by a cyclic group, or two solid tori with
their boundary tori identified by an integer matrix `(a p; b q)` of determinant `-1`. The second
one, `Canon.LensSpace`, is the solid torus filled along a curve that winds `q` times around it and
`p` times along it. So it is the quotient `L(p, q)`, the number `p` being positive for one of the
two signs of `(p, q)`, and every quotient is obtained in this way. For `p = 0` the gluing is the
product of a sphere and a circle, which is no quotient of this kind.

## Main results

* `SharedLemmasB.isDehnFilling_lensGluing`: the gluing is a filling of the solid torus.
* `SharedLemmasB.nonempty_homeomorph_lensGluing`: it is the quotient of the sphere.
* `SharedLemmasB.exists_lensGluing`: every quotient is a gluing.
* `SharedLemmasB.nonempty_homeomorph_lensGluing_zero`: the gluings with `p = 0`.
-/

noncomputable section

open Set Metric Topology
open Canon.LensSpace (left right)
open Canon.LensGluing (phase)

namespace SharedLemmasB

/-- Two solid tori glued by the matrix `(a p; b q)` are a solid torus filled along the curve that
winds `q` times around it and `p` times along it. -/
theorem isDehnFilling_lensGluing (G : Canon.LensGluing) :
    Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ G.q : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ G.q).norm_coe.le⟩,
        u ^ G.p)) (Canon.LensSpace G) := by
  let s : closedBall (0 : ℂ) 1 × Circle → Circle × ℂ := fun x => (x.2, x.1)
  have hs : Function.Injective s := fun x y h =>
    Prod.ext (Subtype.ext (congrArg Prod.snd h)) (congrArg Prod.fst h)
  have hsc : Continuous s := by fun_prop
  -- a point of one torus off the core lies in the other one, at the inverse distance
  have hleft (x : Circle × ℂ) (hx : x.2 ≠ 0) :
      ∃ y : Circle × ℂ, ‖y.2‖ = ‖x.2‖⁻¹ ∧ left G x = right G y :=
    ⟨_, G.norm_torusChange x, Canon.LensSpace.left_eq_right_torusChange hx⟩
  have hright (y : Circle × ℂ) (hy : y.2 ≠ 0) :
      ∃ x : Circle × ℂ, ‖x.2‖ = ‖y.2‖⁻¹ ∧ left G x = right G y :=
    ⟨_, G.symm.norm_torusChange y, Canon.LensSpace.left_eq_right_iff.2
      ⟨G.symm.torusChange_snd_ne_zero hy, G.torusChange_symm hy⟩⟩
  have hmem (x : Circle × ℂ) (hx : ‖x.2‖ ≤ 1) : ∃ y, s y = x ∧ ‖(y.1 : ℂ)‖ = ‖x.2‖ :=
    ⟨(⟨x.2, mem_closedBall_zero_iff.2 hx⟩, x.1), rfl, rfl⟩
  refine Manifold3.IsDehnFillingGluing.isDehnFilling_solidTorus
    (j := right G ∘ s) (g := fun _ => left G ∘ s)
    ⟨((Canon.LensSpace.isOpenEmbedding_right.continuous).comp hsc).isClosedEmbedding
        (Canon.LensSpace.right_injective.comp hs),
      fun _ => ((Canon.LensSpace.isOpenEmbedding_left.continuous).comp hsc).isClosedEmbedding
        (Canon.LensSpace.left_injective.comp hs),
      fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_,
      fun _ u => ?_⟩
  · refine eq_univ_of_forall fun w => ?_
    rw [iUnion_const]
    rcases Canon.LensSpace.range_left_union_range_right.ge (mem_univ w) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rcases le_total ‖x.2‖ 1 with hx | hx
      · obtain ⟨y, rfl, -⟩ := hmem x hx
        exact .inr ⟨y, rfl⟩
      · obtain ⟨y, hy, he⟩ := hleft x (norm_ne_zero_iff.1 (by positivity))
        obtain ⟨z, rfl, -⟩ := hmem y (hy.trans_le (inv_le_one_of_one_le₀ hx))
        exact .inl ⟨z, he.symm⟩
    · rcases le_total ‖x.2‖ 1 with hx | hx
      · obtain ⟨y, rfl, -⟩ := hmem x hx
        exact .inl ⟨y, rfl⟩
      · obtain ⟨y, hy, he⟩ := hright x (norm_ne_zero_iff.1 (by positivity))
        obtain ⟨z, rfl, -⟩ := hmem y (hy.trans_le (inv_le_one_of_one_le₀ hx))
        exact .inr ⟨z, he⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
      obtain ⟨hne, he⟩ := Canon.LensSpace.left_eq_right_iff.1 hy
      have hx : ‖(s x).2‖ = ‖(s y).2‖⁻¹ := by rw [← he, G.norm_torusChange]
      refine ⟨x, le_antisymm (mem_closedBall_zero_iff.1 x.1.2) (hx.ge.trans' ?_), rfl⟩
      exact (one_le_inv₀ (norm_pos_iff.2 hne)).2 (mem_closedBall_zero_iff.1 y.1.2)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := hright (s x) (norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero))
      obtain ⟨z, rfl, -⟩ := hmem y (hy.trans_le (by simp [s, hx.out]))
      exact ⟨⟨x, rfl⟩, z, he⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := hleft (s x) (norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero))
      have hy' : ‖y.2‖ = 1 := hy.trans (by simp [s, hx.out])
      obtain ⟨z, rfl, hz⟩ := hmem y hy'.le
      exact ⟨z, hz.trans hy', he.symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := hright (s x) (norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero))
      have hy' : ‖y.2‖ = 1 := hy.trans (by simp [s, hx.out])
      obtain ⟨z, rfl, hz⟩ := hmem y hy'.le
      exact ⟨z, hz.trans hy', he⟩
  · have hu : phase (u : ℂ) = u := by
      simpa using Canon.LensGluing.phase_ofReal_mul one_pos u
    refine (Canon.LensSpace.left_eq_right_torusChange (Circle.coe_ne_zero u)).trans
      (congrArg (right G) (Prod.ext ?_ ?_))
    · simp [Canon.LensGluing.torusChange, Manifold3.solidTorusMeridian, s, hu]
    · simp [Canon.LensGluing.torusChange, Manifold3.solidTorusMeridian, s, hu, Circle.norm_coe]

/-- The two forms of the quotient `L(p, q)` of the unit sphere of `ℂ²` are homeomorphic. -/
theorem nonempty_homeomorph_lensSpace (p : ℕ+) (q : ℤ) (h : IsCoprime (p : ℤ) q) :
    Nonempty (Manifold3.LensSpace p q ≃ₜ LensSpace p q h) := by
  let r (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : Prop :=
    ∃ k : ℤ, (y : EuclideanSpace ℂ (Fin 2)) = LensSpace.diagRotation p q k x
  have hζ : Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) =
      (Circle.exp (2 * Real.pi / (p : ℕ)) : ℂ) := by
    rw [Circle.coe_exp]
    congr 1
    push_cast
    ring
  have hr : (Manifold3.lensSetoid p q).r = r := by
    funext x y
    refine propext (exists_congr fun k => ?_)
    rw [LensSpace.diagRotation, hζ, PiLp.ext_iff, Fin.forall_fin_two]
    simp
  exact ⟨IsQuotientMap.homeomorphOfKerEq (f := Manifold3.LensSpace.mk p q)
    (g := LensSpace.mk p q h) isQuotientMap_quotient_mk' isQuotientMap_quot_mk fun x y =>
      (Quotient.eq (r := Manifold3.lensSetoid p q)).trans ((iff_of_eq (congrFun₂ hr x y)).trans
        ((hr ▸ (Manifold3.lensSetoid p q).iseqv).quot_mk_eq_iff x y).symm)⟩

/-- The gluing by the matrix `(a p; b q)` with `p` not zero is the quotient `L(p, q)` of the unit
sphere of `ℂ²`; here `(p, q)` is determined up to its sign. -/
theorem nonempty_homeomorph_lensGluing (G : Canon.LensGluing) {p : ℕ+} {q : ℤ}
    (hG : G.p = p ∧ G.q = q ∨ G.p = -p ∧ G.q = -q) (h : IsCoprime (p : ℤ) q) :
    Nonempty (Canon.LensSpace G ≃ₜ LensSpace p q h) := by
  obtain ⟨e⟩ := nonempty_homeomorph_lensSpace p q h
  have key : Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ q : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩,
        u ^ (p : ℤ))) (Canon.LensSpace G) := by
    have hf := isDehnFilling_lensGluing G
    rcases hG with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2] at hf
    · rw [h1, h2] at hf
      simpa only [neg_neg] using Surgery.Unknot.isDehnFilling_solidTorus_neg hf
  obtain ⟨e'⟩ := (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff p p.pos q h).1 key
  exact ⟨e'.symm.trans e⟩

/-- Every quotient `L(p, q)` of the unit sphere of `ℂ²` is a gluing of two solid tori. -/
theorem exists_lensGluing (p : ℕ+) (q : ℤ) (h : IsCoprime (p : ℤ) q) :
    ∃ G : Canon.LensGluing, G.p = p ∧ G.q = q ∧
      Nonempty (Canon.LensSpace G ≃ₜ LensSpace p q h) := by
  obtain ⟨u, v, huv⟩ := id h
  let G : Canon.LensGluing := ⟨-v, p, u, q, by linear_combination -huv⟩
  exact ⟨G, rfl, rfl, nonempty_homeomorph_lensGluing G (.inl ⟨rfl, rfl⟩) h⟩

/-- The gluings that are no quotients of the sphere, those with `p = 0`, are the product of a
sphere and a circle. -/
theorem nonempty_homeomorph_lensGluing_zero (G : Canon.LensGluing) (hp : G.p = 0) :
    Nonempty (Canon.LensSpace G ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  have h := isDehnFilling_lensGluing G
  rw [hp] at h
  exact Surgery.Unknot.nonempty_homeomorph_sphere_prod_circle_of_isDehnFilling h

end SharedLemmasB

end
