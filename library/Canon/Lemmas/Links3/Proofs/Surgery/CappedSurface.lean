import Canon.Bridge.Proofs.Surgery.CappedSurface
import Canon.Lemmas.Topology.SphereCone

/-!
# Capped-off Seifert surfaces

In the surgery on a knot of the 3-sphere along the parallel of a tube a Seifert surface is capped
off by a meridian disc of the new solid torus.  The official notion glues the meridian onto the
parallel with the same parameter; in the proofs they are the same set.

## Main results

* `Published3.Links.CappedSurface.isCappedOff_iff`: the two notions agree for Seifert surfaces.
-/

open Set Topology Metric

open scoped Manifold

noncomputable section

namespace Published3.Links.CappedSurface

variable {N : Type*} [TopologicalSpace N]

/-- If two embedded circles are the same set, some homeomorphism of the disc that keeps the norm
carries the parameters of the first to those of the second. -/
theorem exists_homeomorph_closedBall {a b : Circle → N} (ha : IsEmbedding a) (hb : IsEmbedding b)
    (h : range b = range a) :
    ∃ k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1, (∀ x, ‖(k x : ℂ)‖ = ‖(x : ℂ)‖) ∧
      ∀ (x : closedBall (0 : ℂ) 1) (u : Circle), (x : ℂ) = u →
        ∃ v : Circle, (k x : ℂ) = v ∧ a v = b u := by
  let f : Circle ≃ₜ Circle :=
    (hb.toHomeomorph.trans (Homeomorph.setCongr h)).trans ha.toHomeomorph.symm
  refine ⟨Homeomorph.SphereCone.coneHomeomorph (E := ℂ) f,
    fun x => Homeomorph.SphereCone.norm_cone _ _, fun x u hx => ⟨f u, ?_, ?_⟩⟩
  · have hu : ‖(x : ℂ)‖ = 1 := by rw [hx, Circle.norm_coe]
    refine (Homeomorph.SphereCone.cone_of_norm_eq_one _ hu).trans ?_
    congr 2
    exact Subtype.ext hx
  · exact congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply _)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {S : Set N}

/-- **Capped-off surfaces.**  For a Seifert surface `F` the two notions agree.  The one of the
proofs asks `F` only to be a compact orientable surface bounded by the core of the tube. -/
theorem isCappedOff_iff (hF : Knot.IsSeifertSurface K F) :
    Manifold3.IsCappedOff T F S ↔ Canon.IsCappedOffSurface T.solidTorus F S := by
  refine ⟨fun h => h.isCappedOffSurface, fun ⟨_, hτ, j, h, hfill, hA, hmer, hS⟩ => ⟨hF, ?_, ?_⟩⟩
  · rw [← T.range_solidTorus, hA]
    ext x
    constructor
    · rintro ⟨⟨z, w⟩, ⟨r, hr, hw⟩, rfl⟩
      exact ⟨(Complex.arg (z : ℂ), r), ⟨mem_univ _, hr⟩,
        congrArg (fun w => T 0 (Complex.arg (z : ℂ), w)) hw.symm⟩
    · rintro ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩
      exact ⟨(Circle.exp t, ⟨r, by simp [abs_of_nonneg hr.1, hr.2]⟩), ⟨r, hr, rfl⟩,
        T.circleTube_exp 0 t r⟩
  let φ : Canon.knotExterior T.solidTorus ≃ₜ T.exterior :=
    Homeomorph.setCongr T.knotExterior_solidTorus
  let e : Canon.Torus → Canon.knotExterior T.solidTorus := hτ.boundaryTorus ()
  have ha : IsEmbedding fun v : Circle => h () (Canon.SolidTorus.boundaryMap (1, v)) :=
    (hfill.isClosedEmbedding_solidTorus ()).isEmbedding.comp
      ((Canon.SolidTorus.continuous_boundaryMap.comp (by fun_prop)).isClosedEmbedding
        (Canon.SolidTorus.boundaryMap_injective.comp fun _ _ h => congrArg Prod.snd h)).isEmbedding
  have hb : IsEmbedding fun u : Circle => j (e (u, 1)) :=
    hfill.isClosedEmbedding.isEmbedding.comp ((hfill.isEmbedding ()).comp
      (isEmbedding_prodMkLeft 1))
  obtain ⟨k, hk, hkab⟩ := exists_homeomorph_closedBall ha hb (by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨_, ⟨⟨_, v⟩, rfl, rfl⟩, hv⟩ := hmer.symm.subset
        ⟨e (u, 1), ⟨_, ⟨(u, 1), rfl, rfl⟩, rfl⟩, rfl⟩
      exact ⟨v, hv⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨x, ⟨_, ⟨⟨u, _⟩, rfl, rfl⟩, hx⟩, hv⟩ := hmer.subset ⟨_, ⟨(1, v), rfl, rfl⟩, rfl⟩
      exact ⟨u, (congrArg j (Subtype.ext hx)).trans hv⟩)
  let σ : closedBall (0 : ℂ) 1 × Circle ≃ₜ Canon.SolidTorus :=
    (Homeomorph.prodComm _ _).trans ((Homeomorph.refl Circle).prodCongr k)
  have himg : φ '' range e = Subtype.val ⁻¹' T.boundaryTorus 0 := by
    ext y
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨(Complex.arg (p.1 : ℂ), (p.2 : ℂ)), ⟨mem_univ _, p.2.2⟩, rfl⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hy⟩
      exact ⟨e (Circle.exp t, ⟨w, hw⟩), ⟨_, rfl⟩, Subtype.ext ((T.circleTube_exp 0 t w).trans hy)⟩
  have hσ : σ '' {x | ‖(x.1 : ℂ)‖ = 1} = Canon.SolidTorus.boundary := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x.2, ⟨k x.1, mem_sphere_zero_iff_norm.2 ((hk x.1).trans hx)⟩), rfl⟩
    · rintro ⟨⟨z, v⟩, rfl⟩
      refine ⟨σ.symm (Canon.SolidTorus.boundaryMap (z, v)), ?_, σ.apply_symm_apply _⟩
      refine (hk _).symm.trans ((congrArg (fun x : closedBall (0 : ℂ) 1 => ‖(x : ℂ)‖)
        (k.apply_symm_apply _)).trans (Circle.norm_coe v))
  have hj : ∀ A, (j ∘ φ.symm) '' (φ '' A) = j '' A := fun A => by
    rw [← image_comp, Function.comp_assoc, φ.symm_comp_self, Function.comp_id]
  have hrange : range (j ∘ φ.symm) = range j := φ.symm.surjective.range_comp _
  have hrange' : range (h () ∘ σ) = range (h ()) := σ.surjective.range_comp _
  refine ⟨j ∘ φ.symm, h () ∘ σ, ⟨fun _ u => φ (e (u, 1)), fun i u => ?_,
    hfill.isClosedEmbedding.comp φ.symm.isClosedEmbedding,
    fun _ => (hfill.isClosedEmbedding_solidTorus ()).comp σ.isClosedEmbedding,
    fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun i => ?_, fun i => ?_,
    fun i u => ?_⟩, ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    change T 0 (Complex.arg (u : ℂ), ((1 : Circle) : ℂ)) =
      T 0 (((1 : ℤ) : ℝ) * Complex.arg (u : ℂ), ((u ^ (0 : ℤ) : Circle) : ℂ))
    rw [Int.cast_one, one_mul, zpow_zero]
  · rw [iUnion_const, hrange, hrange', ← hfill.union_eq_univ]
    exact congrArg (range j ∪ ·) (iUnion_const (range (h ()))).symm
  · obtain rfl := Subsingleton.elim i 0
    change range (j ∘ φ.symm) ∩ range (h () ∘ σ) = _ '' (Subtype.val ⁻¹' T.boundaryTorus 0)
    rw [← himg, hj, hrange, hrange', hfill.inter_eq]
    exact (hfill.image_torus ()).symm
  · obtain rfl := Subsingleton.elim i 0
    change (h () ∘ σ) '' _ = _ '' (Subtype.val ⁻¹' T.boundaryTorus 0)
    rw [← himg, hj, image_comp, hσ]
    exact (hfill.image_torus ()).symm
  · obtain ⟨v, hv, hvu⟩ := hkab (Manifold3.solidTorusMeridian u).1 u rfl
    have h1 : σ (Manifold3.solidTorusMeridian u) = Canon.SolidTorus.boundaryMap (1, v) :=
      Prod.ext rfl (Subtype.ext hv)
    change h () (σ (Manifold3.solidTorusMeridian u)) = j (φ.symm (φ (e (u, 1))))
    rw [h1, φ.symm_apply_apply, hvu]
  · rw [hS, image_comp, image_comp, φ.image_symm]
    refine congrArg (fun A => _ ∪ h () '' A) ?_
    ext p
    exact ⟨fun hp => ⟨σ.symm p, hp, σ.apply_symm_apply p⟩, fun ⟨x, hx, hxp⟩ => hxp ▸ hx⟩

end Published3.Links.CappedSurface

end
