/-
Sphere bundles over submanifolds that are exact for a potential.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.SphereBundle
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkPath

/-!
# Sphere bundles over paths for potentials

Embeddings of the products of a path of submanifolds with the unit sphere, which respect the
primitives of the Kähler forms of potentials up to differentials, give a path of such submanifolds.

## Main results

* `SeidelSmith.IsPotentialPath.exists_sphereBundle`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Metric Set
open scoped ContDiff

namespace SeidelSmith

/-- **Sphere bundles over the members of a path** of submanifolds that are exact for potentials. -/
theorem IsPotentialPath.exists_sphereBundle {E E' : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [FiniteDimensional ℂ E'] {d : ℕ} {F : ℝ → Set E} {Φ : ℝ → E → ℝ} {A : Set E} {f : ℝ → E → E}
    (hf : IsPotentialPath d F Φ A f) {F' : ℝ → Set E'} {Φ' : ℝ → E' → ℝ}
    {Ξ : (ℝ × E) × EuclideanSpace ℝ (Fin 3) → E'} {m : (ℝ × E) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΞ : ContDiff ℝ ∞ Ξ) (hm : ContDiff ℝ ∞ m)
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (fun z : E × EuclideanSpace ℝ (Fin 3) =>
      Ξ ((r, z.1), z.2)) ((f r '' A) ×ˢ sphere 0 1) (F' r))
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, InjOn (fun z : E × EuclideanSpace ℝ (Fin 3) =>
      Ξ ((r, z.1), z.2)) ((f r '' A) ×ˢ sphere 0 1))
    (hexact : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k ∈ f r '' A, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ k' ∈ tangent (f r '' A) k, ∀ v', inner ℝ v v' = 0 →
        (fderiv ℝ Ξ ((r, k), v) ((0, k'), v') = 0 → k' = 0 ∧ v' = 0) ∧
          potentialForm (Φ' r) (Ξ ((r, k), v)) (fderiv ℝ Ξ ((r, k), v) ((0, k'), v')) =
            potentialForm (Φ r) k k' + fderiv ℝ m ((r, k), v) ((0, k'), v')) :
    ∃ g, IsPotentialPath (d + 2) F' Φ' ((fun z => Ξ ((0, z.1), z.2)) '' A ×ˢ sphere 0 1) g ∧
      ∀ r, g r '' ((fun z => Ξ ((0, z.1), z.2)) '' A ×ˢ sphere 0 1) =
        (fun z => Ξ ((r, z.1), z.2)) '' (f r '' A) ×ˢ sphere 0 1 := by
  let L := hermitianProd A realSphere
  let q : ℝ → WithLp 2 (E × EuclideanSpace ℂ (Fin 3)) → (ℝ × E) × EuclideanSpace ℝ (Fin 3) :=
    fun r x => ((r, f r x.fst), realPart x.snd)
  have hq : ContDiff ℝ ∞ (uncurry q) :=
    (contDiff_fst.prodMk (hf.contDiff.comp (contDiff_fst.prodMk
      (contDiff_withLp_fst.comp contDiff_snd)))).prodMk
        (realPart.contDiff.comp (contDiff_withLp_snd.comp contDiff_snd))
  have hmem : ∀ r, ∀ x ∈ L, (f r x.fst, realPart x.snd) ∈ (f r '' A) ×ˢ sphere 0 1 :=
    fun r x hx => ⟨mem_image_of_mem _ hx.1, hx.2.1⟩
  have hfd := differentiable_of_uncurry hf.contDiff
  have hqd : ∀ r x, HasFDerivAt (q r) (((0 : _ →L[ℝ] ℝ).prod ((fderiv ℝ (f r) x.fst).comp
      (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin 3))))).prod
        (realPart.comp (WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin 3))))) x := fun r x =>
    ((hasFDerivAt_const r x).prodMk ((hfd r x.fst).hasFDerivAt.comp x
      (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin 3))).hasFDerivAt)).prodMk
        (realPart.comp (WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin 3)))).hasFDerivAt
  -- derivatives of functions of these points
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {u : (ℝ × E) × EuclideanSpace ℝ (Fin 3) → V}, ContDiff ℝ ∞ u → ∀ r x v,
        fderiv ℝ (fun x => u (q r x)) x v =
          fderiv ℝ u (q r x) ((0, fderiv ℝ (f r) x.fst v.fst), realPart v.snd) :=
    fun hu r x v => DFunLike.congr_fun
      ((hu.differentiable (by simp) _).hasFDerivAt.comp x (hqd r x)).fderiv v
  have htan : ∀ r, ∀ x ∈ L, ∀ v ∈ tangent L x,
      fderiv ℝ (f r) x.fst v.fst ∈ tangent (f r '' A) (f r x.fst) ∧
        inner ℝ (realPart x.snd) (realPart v.snd) = 0 := fun r x hx v hv =>
    ⟨fderiv_mem_tangent (hfd r x.fst) (mapsTo_image _ _) (tangent_hermitianProd hv).1,
      (tangent_realSphere hx.2 (tangent_hermitianProd hv).2).1⟩
  obtain ⟨k, hk, hk'⟩ := hf.exact
  obtain ⟨g, hg, hg'⟩ := exists_isPotentialPath (L := L) (F := F') (Φ := Φ')
    (Ξ := fun r x => Ξ (q r x)) (k := fun r x => k r x.fst + m (q r x))
    (isCompact_hermitianProd hf.isCompact isCompact_realSphere)
    (isSubmanifold_hermitianProd hf.isSubmanifold isSubmanifold_realSphere) (hΞ.comp hq)
    (fun r hr x hx => hmaps r hr (hmem r x hx))
    (fun r hr x hx y hy hxy => by
      have h1 := hinj r hr (hmem r x hx) (hmem r y hy) hxy
      have h2 := hf.injOn r hr hx.1 hy.1 (congrArg Prod.fst h1)
      have h3 : realPart x.snd = realPart y.snd := congrArg Prod.snd h1
      rw [← ofRealCoord_realCoord hx, ← ofRealCoord_realCoord hy, realCoord, realCoord, h2, h3])
    (fun r hr x hx v hv h0 => by
      rw [hd hΞ] at h0
      obtain ⟨h1, h2⟩ := htan r x hx v hv
      obtain ⟨h3, h4⟩ := (hexact r hr _ (hmem r x hx).1 _ (hmem r x hx).2 _ h1 _ h2).1 h0
      exact eq_zero_of_realCoord hx hv
        ⟨hf.injective_fderiv r hr _ hx.1 _ (tangent_hermitianProd hv).1 h3, h4⟩)
    ((hk.comp (contDiff_fst.prodMk (contDiff_withLp_fst.comp contDiff_snd))).add (hm.comp hq))
    fun r hr x hx v hv => by
      obtain ⟨h1, h2⟩ := htan r x hx v hv
      have h3 : HasFDerivAt (fun x : WithLp 2 (E × EuclideanSpace ℂ (Fin 3)) => k r x.fst) _ x :=
        (differentiable_of_uncurry hk r x.fst).hasFDerivAt.comp x
          (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin 3))).hasFDerivAt
      have h4 : DifferentiableAt ℝ (fun x => m (q r x)) x :=
        ((hm.differentiable (by simp) _).hasFDerivAt.comp x (hqd r x)).differentiableAt
      rw [hd hΞ, (hexact r hr _ (hmem r x hx).1 _ (hmem r x hx).2 _ h1 _ h2).2,
        fderiv_fun_add h3.differentiableAt h4, add_apply, hd hm, h3.fderiv,
        hk' r hr _ hx.1 _ (tangent_hermitianProd hv).1]
      rfl
  have himage : ∀ r, (fun x => Ξ (q r x)) '' L =
      (fun z : E × EuclideanSpace ℝ (Fin 3) => Ξ ((r, z.1), z.2)) '' (f r '' A) ×ˢ sphere 0 1 :=
    fun r => by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, hmem r x hx, rfl⟩
      · rintro _ ⟨⟨_, v⟩, ⟨⟨y, hy, rfl⟩, hv⟩, rfl⟩
        refine ⟨ofRealCoord (y, v), ⟨hy, complexify_mem_realSphere hv⟩, ?_⟩
        exact congrArg (fun v => Ξ ((r, f r y), v)) (realPart_complexify v)
  have h0 : f 0 '' A = A := (image_congr hf.zero).trans (image_id' A)
  have h1 := himage 0
  rw [h0] at h1
  rw [← h1]
  refine ⟨g, hg, fun r => ?_⟩
  rw [← himage r, image_image]
  exact image_congr (hg' r)

end SeidelSmith
