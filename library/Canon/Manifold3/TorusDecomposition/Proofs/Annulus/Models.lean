/-
Fibrations of solid tori and thickened tori with prescribed circles on a boundary torus.
-/
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Lemmas.Manifold3.SeifertBoundary
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.Models.SeifertSolidTorus
import Canon.Manifold3.TorusDecomposition.Proofs.TubeFill

/-!
# Fibred models at a torus of circles

A space homeomorphic to the solid torus, with coordinates of its boundary torus, has a Seifert
fibration in which the circles `{u} × S¹` of the coordinates are fibres, unless they are
null-homotopic.  A space homeomorphic to the thickened torus has one for coordinates of either
end, without exception.

Route: the coordinates read in the solid torus have non-zero degree around the core, so
`NormalSurfaces.TorusFamily.exists_fibredSolidTorus_of_boundary` fills them; in the thickened
torus they are extended constantly in the levels and carry the product fibration.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_seifertFibration_of_solidTorus`
* `NormalSurfaces.TorusUniqueness.exists_seifertFibration_of_thickenedTorus`
* `NormalSurfaces.AnnulusCut.exists_seifertFibration_of_model`: both, for a subset of a space.
-/

open Set Metric Topology Function SolidTorusExtension
open scoped unitInterval

noncomputable section

namespace NormalSurfaces.TorusUniqueness

variable {Y : Type} [TopologicalSpace Y]

/-- **A solid torus.**  Circles on the boundary torus that are not null-homotopic are fibres of a
Seifert fibration of the solid torus. -/
theorem exists_seifertFibration_of_solidTorus (e : closedBall (0 : ℂ) 1 × Circle ≃ₜ Y)
    (Φ : C(Circle × Circle, Y)) (hΦ : Injective Φ)
    (hr : ∀ p, e p ∈ range Φ ↔ ‖(p.1 : ℂ)‖ = 1)
    (hcore : ¬ (Φ.comp Torus.loopSnd).Nullhomotopic) :
    ∃ S : Manifold3.SeifertFibration Y,
      ∀ u, (range fun z => Φ (u, z)) ∈ S.fibres.classes := by
  have hbd : TopManifold.boundary 3 Y = e '' {p | ‖(p.1 : ℂ)‖ = 1} := by
    rw [← TopManifold.boundary_solidTorus, ← TopManifold.preimage_boundary e.symm,
      ← e.image_eq_preimage_symm]
  have hb' : range Φ = e '' {p | ‖(p.1 : ℂ)‖ = 1} := by
    ext y
    refine ⟨fun hy => ⟨e.symm y, (hr _).1 (by rwa [e.apply_symm_apply]), e.apply_symm_apply y⟩, ?_⟩
    rintro ⟨p, hp, rfl⟩
    exact (hr p).2 hp
  have hn : ∀ x, ‖((e.symm (Φ x)).1 : ℂ)‖ = 1 := fun x => by
    obtain ⟨p, hp, hpx⟩ := hb'.subset (mem_range_self x)
    rw [← hpx, e.symm_apply_apply]
    exact hp
  let f : Circle × Circle → Circle × Circle := fun x =>
    (⟨(e.symm (Φ x)).1, mem_sphere_zero_iff_norm.2 (hn x)⟩, (e.symm (Φ x)).2)
  have hf : Continuous f := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    exact continuous_subtype_val.comp (continuous_fst.comp (e.symm.continuous.comp Φ.continuous))
  have hκ : ∀ x, e (circleToDisc (f x).1, (f x).2) = Φ x := fun x => by
    rw [show ((circleToDisc (f x).1, (f x).2) : closedBall (0 : ℂ) 1 × Circle) = e.symm (Φ x) from
      Prod.ext (Subtype.ext rfl) rfl, e.apply_symm_apply]
  have hfb : Bijective f := by
    refine ⟨fun x y h => hΦ (by rw [← hκ x, ← hκ y, h]), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hb'.symm.subset
      (mem_image_of_mem e (show (circleToDisc y.1, y.2) ∈ {p | ‖((p.1 :
        closedBall (0 : ℂ) 1) : ℂ)‖ = 1} from y.1.norm_coe))
    refine ⟨x, ?_⟩
    simp only [f, hx, e.symm_apply_apply]
    exact Prod.ext (Subtype.ext rfl) rfl
  let φ : Circle × Circle ≃ₜ Circle × Circle :=
    hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  have hφ : ∀ x, φ x = f x := fun _ => rfl
  obtain ⟨p, q, hpq, hq, g, hg⟩ := TorusFamily.exists_fibredSolidTorus_of_boundary φ fun h0 => by
    obtain ⟨w, hw⟩ := Circle.degree_eq_zero_iff_nullhomotopic.1 h0
    -- the disc factor contracts
    have hd : ContinuousMap.Homotopic
        (⟨fun z => (e.symm (Φ (1, z))).1, by fun_prop⟩ : C(Circle, closedBall (0 : ℂ) 1))
        (.const Circle ⟨0, mem_closedBall_self zero_le_one⟩) := by
      refine ⟨⟨⟨fun r => ⟨((1 - (r.1 : ℝ)) : ℝ) • ((e.symm (Φ (1, r.2))).1 : ℂ),
        mem_closedBall_zero_iff.2 ?_⟩, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
      · rw [norm_smul, Real.norm_of_nonneg (by linarith [r.1.2.2])]
        exact mul_le_one₀ (by linarith [r.1.2.1]) (norm_nonneg _) (hn _).le
      · have hd : Continuous fun r : I × Circle => ((e.symm (Φ (1, r.2))).1 : ℂ) :=
          continuous_subtype_val.comp (continuous_fst.comp (e.symm.continuous.comp
            (Φ.continuous.comp (continuous_const.prodMk continuous_snd))))
        exact Continuous.subtype_mk ((Continuous.smul (f := fun r : I × Circle => 1 - (r.1 : ℝ))
          (by fun_prop) hd)) _
      · ext1; simp
      · ext1; simp
    refine hcore ⟨e (⟨0, mem_closedBall_self zero_le_one⟩, w), ?_⟩
    have h := (ContinuousMap.Homotopic.refl (e : C(closedBall (0 : ℂ) 1 × Circle, Y))).comp
      (hd.prodMk hw)
    refine (Eq.subst (motive := fun l : C(Circle, Y) => ContinuousMap.Homotopic l
      (.const Circle (e (⟨0, mem_closedBall_self zero_le_one⟩, w)))) ?_ h :)
    exact ContinuousMap.ext fun z => e.apply_symm_apply (Φ (1, z))
  let S₁ := Manifold3.SeifertFibration.ofLocalModels Manifold3.isOrientableManifold_solidTorus
    (Manifold3.fibredSolidTorus p q) fun _ => ⟨univ, p, q, Homeomorph.Set.univ _, Filter.univ_mem,
      fun _ _ _ _ => mem_univ _, hpq, hq, fun _ _ => Iff.rfl⟩
  have hS₁ : S₁.fibres = Manifold3.fibredSolidTorus p q := rfl
  refine ⟨S₁.map (g.symm.trans e), fun u => ⟨Φ (u, 1), ?_⟩⟩
  have hrel : ∀ x y, (S₁.map (g.symm.trans e)).fibres (Φ x) (Φ y) ↔ x.1 = y.1 := fun x y => by
    change S₁.fibres (g (e.symm (Φ x))) (g (e.symm (Φ y))) ↔ _
    rw [hS₁, ← hg x y, hφ, hφ, ← hκ x, ← hκ y, e.symm_apply_apply, e.symm_apply_apply]
  refine Subset.antisymm (range_subset_iff.2 fun z => (hrel _ _).2 rfl) fun y hy => ?_
  have hyb : y ∈ range Φ := by
    rw [hb', ← hbd]
    refine (S₁.map (g.symm.trans e)).mem_boundary_of_rel ?_ hy
    rw [hbd, ← hb']
    exact mem_range_self _
  obtain ⟨x, rfl⟩ := hyb
  exact ⟨x.2, congrArg Φ (Prod.ext ((hrel _ _).1 hy).symm rfl)⟩

/-- **A thickened torus.**  Any circles `{u} × S¹` of coordinates of one level are fibres of a
Seifert fibration. -/
theorem exists_seifertFibration_of_thickenedTorus (e : (Circle × Circle) × I ≃ₜ Y)
    (Φ : C(Circle × Circle, Y)) (hΦ : Injective Φ) {t₀ : I}
    (hr : ∀ p, e p ∈ range Φ ↔ p.2 = t₀) :
    ∃ S : Manifold3.SeifertFibration Y,
      ∀ u, (range fun z => Φ (u, z)) ∈ S.fibres.classes := by
  have hlev : ∀ x, (e.symm (Φ x)).2 = t₀ := fun x => by
    exact (hr _).1 (by rw [e.apply_symm_apply]; exact mem_range_self x)
  let f : Circle × Circle → Circle × Circle := fun x => (e.symm (Φ x)).1
  have hf : Continuous f := by fun_prop
  have hκ : ∀ x, e (f x, t₀) = Φ x := fun x => by
    rw [show ((f x, t₀) : (Circle × Circle) × I) = e.symm (Φ x) from Prod.ext rfl (hlev x).symm,
      e.apply_symm_apply]
  have hfb : Bijective f := by
    refine ⟨fun x y h => hΦ (by rw [← hκ x, ← hκ y, h]), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hr (y, t₀)).2 rfl
    exact ⟨x, by simp [f, hx]⟩
  let φ : Circle × Circle ≃ₜ Circle × Circle :=
    hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  let R : (Circle × I) × Circle ≃ₜ (Circle × Circle) × I :=
    { toFun := fun p => (φ (p.1.1, p.2), p.1.2)
      invFun := fun p => (((φ.symm p.1).1, p.2), (φ.symm p.1).2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let h := R.trans e
  refine ⟨(Manifold3.SeifertFibration.prodCircle Manifold3.ThickenedTorus.hasDiscNhds_annulus
    Manifold3.ThickenedTorus.isOrientableManifold).map h, fun u => ⟨Φ (u, 1), ?_⟩⟩
  have hh : ∀ x : Circle × Circle, h ((x.1, t₀), x.2) = Φ x := fun x => hκ x
  ext y
  change _ ↔ (h.symm y).1 = (h.symm (Φ (u, 1))).1
  rw [← hh (u, 1), h.symm_apply_apply]
  constructor
  · rintro ⟨z, rfl⟩
    simp [← hh (u, z)]
  · intro hy
    refine ⟨(h.symm y).2, (hh (u, _)).symm.trans (h.symm.injective ?_)⟩
    rw [h.symm_apply_apply]
    exact Prod.ext hy.symm rfl

end NormalSurfaces.TorusUniqueness

namespace NormalSurfaces.AnnulusCut

open Manifold3 TorusUniqueness

variable {X : Type} [TopologicalSpace X]

/-- **Fibred models.**  A part of a space that is a solid torus or a thickened torus at a torus
with circles that are not null-homotopic has a Seifert fibration in which these circles are
fibres. -/
theorem exists_seifertFibration_of_model {Z : Set X} (Φ : C(Circle × Circle, X))
    (hΦ : Injective Φ) (hΦZ : range Φ ⊆ Z)
    (hn : ∀ u : Circle, ¬ (Φ.comp
      ((ContinuousMap.const Circle u).prodMk (ContinuousMap.id Circle))).Nullhomotopic)
    (h : (∃ φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ Z, ∀ p, (φ p : X) ∈ range Φ ↔ ‖(p.1 : ℂ)‖ = 1) ∨
      ∃ e : (Circle × Circle) × I ≃ₜ Z, ∀ p, (e p : X) ∈ range Φ ↔ p.2 = 0) :
    ∃ S : SeifertFibration Z,
      ∀ u, (Subtype.val ⁻¹' range fun z => Φ (u, z) : Set Z) ∈ S.fibres.classes := by
  let Ψ : C(Circle × Circle, Z) :=
    ⟨fun x => ⟨Φ x, hΦZ (mem_range_self x)⟩, Φ.continuous.subtype_mk _⟩
  have hval : ∀ u, (Subtype.val ⁻¹' range fun z => Φ (u, z) : Set Z) =
      range fun z => Ψ (u, z) := fun u => by
    ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩⟩
  have hΨ : Injective Ψ := fun x y hxy => hΦ (congrArg Subtype.val hxy)
  have hmem : ∀ y : Z, y ∈ range Ψ ↔ (y : X) ∈ range Φ := fun y =>
    ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  simp only [hval]
  rcases h with ⟨e, he⟩ | ⟨e, he⟩
  · refine exists_seifertFibration_of_solidTorus e Ψ hΨ (fun p => (hmem _).trans (he p))
      fun ⟨y, hy⟩ => hn 1 ⟨y, ?_⟩
    exact (ContinuousMap.Homotopic.refl (⟨Subtype.val, continuous_subtype_val⟩ : C(Z, X))).comp hy
  · exact exists_seifertFibration_of_thickenedTorus e Ψ hΨ fun p => (hmem _).trans (he p)

end NormalSurfaces.AnnulusCut
