/-
The map of the skein module of a knot complement to that of a surgery of the knot.
-/
import Canon.Skein.PeripheralAction
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Skein.CoreComplement.Pushout
import Canon.Lemmas.Skein.LensSpace
import Canon.Lemmas.Skein.LensSpace.ShellKernel
import Canon.Lemmas.Skein.ProjectiveSpace.GeneralPosition
import Canon.Lemmas.Skein.SurgeryFilling.Collar
import Canon.Lemmas.Skein.SurgeryFilling.Factorisation
import Canon.Lemmas.Skein.TubeBand

/-!
# The skein module of a surgery as a filling

The inclusion of the complement of the knot in a surgery induces a surjection of skein modules,
since links miss the new core up to isotopy, and the action of the boundary torus followed by
it factors through the new solid torus.

## Main results

* `Manifold3.IsOrientedDehnSurgery.exists_gluedTube`: the surgery data as a glued tube.
* `Skein.exists_fillingMap`: the surjection with its factorisations.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M 1}

/-- A band of the tube about the parallel circle through a point of the disc. -/
theorem isBandFamily_translate (T : Tube L) (c : ℂ) :
    Skein.IsBandFamily (𝓡 3) fun (_ : Fin 1) (x : ℝ × ℝ) =>
      T 0 (2 * Real.pi * x.1, c + (x.2 : ℂ)) := by
  let φ : ℝ × ℝ →L[ℝ] ℝ × ℂ :=
    ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  set ψ : ℝ × ℝ → ℝ × ℂ := fun x => φ x + (0, c) with hψ
  have hψ' : ∀ x, ψ x = (2 * Real.pi * x.1, c + (x.2 : ℂ)) := fun x => by
    simp [hψ, φ, add_comm]
  have hd : ∀ x, HasFDerivAt ψ φ x := fun x => φ.hasFDerivAt.add_const _
  have hφinj : Injective φ := by
    intro x y h
    simp only [φ, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at h
    refine Prod.ext ?_ (Complex.ofReal_injective h.2)
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by simpa using h.1)
  have hψs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ ψ :=
    (φ.contDiff.add contDiff_const).contMDiff
  have hb : (fun x : ℝ × ℝ => T 0 (2 * Real.pi * x.1, c + (x.2 : ℂ))) = T 0 ∘ ψ :=
    funext fun x => by rw [comp_apply, hψ']
  refine ⟨fun _ => ?_, fun _ s t => ?_, fun _ s t _ => ?_, fun i j s t s' t' _ _ h => ?_,
    fun _ s t _ => BoundarylessManifold.isInteriorPoint⟩
  · beta_reduce
    rw [hb]
    exact (T.contMDiff_self 0).comp hψs
  · change T 0 (2 * Real.pi * (s + 1), c + (t : ℂ)) = T 0 (2 * Real.pi * s, c + (t : ℂ))
    rw [mul_add, mul_one, T.periodic]
  · beta_reduce
    rw [hb, mfderiv_comp (s, t) ((T.contMDiff_self 0).mdifferentiableAt (by simp))
      (hψs.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, (hd _).fderiv]
    exact (T.mfderiv_self_injective 0 _).comp hφinj
  · obtain ⟨-, hw, k, hk⟩ := T.injective h
    refine ⟨Subsingleton.elim i j, Complex.ofReal_injective (add_left_cancel hw), -k, ?_⟩
    have h1 : 2 * Real.pi * (s - s') = 2 * Real.pi * k := by linarith
    have h2 : s - s' = k := mul_left_cancel₀ (by positivity) h1
    push_cast
    linarith

/-- The component of a link of one component is the range of the core of its tube. -/
theorem carrier_eq_range_core (T : Tube L) :
    L.carrier = range fun s : ℝ => T 0 (2 * Real.pi * s, (0 : ℂ)) := by
  ext x
  simp only [Link.carrier, mem_iUnion, mem_range, T.core]
  constructor
  · rintro ⟨i, t, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨t / (2 * Real.pi), by rw [mul_div_cancel₀ _ (by positivity)]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨0, _, rfl⟩

end Knot.Tube

namespace Manifold3

open Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The data of a surgery as a glued tube.** -/
theorem IsOrientedDehnSurgery.exists_gluedTube {p : ℕ} {q : ℤ}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![q] oM) :
    ∃ (e : K.complement → M) (L : Knot.Link (𝓡 3) M 1) (N : Knot.Tube L) (r s : ℤ),
      IsGluedTube T N e p q r s ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧ Injective e ∧
        ((Manifold.sphereOrientation 3).restrictOpens K.complement).Preserves oM e ∧
        range e = (L.complement : Set M) := by
  obtain ⟨-, -, e, h, r, s, he, hes, ⟨oU, hU, hUe⟩, hhs, hho, hcov, hdet, hglue⟩ := hM
  obtain ⟨L, N, hN⟩ := SurgeryData.exists_tube he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
  have hL : ∀ i t, L i t = h i (t, 0) := fun i t => by rw [← N.core, hN]
  refine ⟨e, L, N, r 0, s 0, ⟨by simpa using hdet 0, fun y t u θ hy => ?_⟩, hes, he.injective,
    (Manifold.Orientation.eq_restrictOpens_of_preserves hU) ▸ hUe,
    SurgeryData.range_eq_complement he.isInducing (fun i => (hhs i).continuous) hcov hglue hL⟩
  rw [hN]
  exact hglue 0 y t u θ (by simpa using hy)

end Manifold3

namespace Skein

open QuantumTorus

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- A map onto the complement of the core of a tube induces a surjection of skein modules. -/
theorem SkeinModule.surjective_map_of_range_eq_complement {L : Knot.Link (𝓡 3) M 1}
    (N : Knot.Tube L) {e : K.complement → M} (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (hei : Injective e)
    (heo : ((Manifold.sphereOrientation 3).restrictOpens K.complement).Preserves oM e)
    (hr : range e = (L.complement : Set M)) (R : Type*) [CommRing R] (A : Rˣ) :
    Surjective (SkeinModule.map ((Manifold.sphereOrientation 3).restrictOpens K.complement) oM
      R A e) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have h₁ := isTubedCircle_of_isBandFamily oM hE (N.isBandFamily_translate 0)
  have h₂ := isTubedCircle_of_isBandFamily oM hE (N.isBandFamily_translate 2)
  have hc₁ : (range fun s : ℝ => N 0 (2 * Real.pi * s, (0 : ℂ) + ((0 : ℝ) : ℂ))) = L.carrier := by
    simp [N.carrier_eq_range_core]
  rw [hc₁] at h₁
  set c₂ : Set M := range fun s : ℝ => N 0 (2 * Real.pi * s, (2 : ℂ) + ((0 : ℝ) : ℂ))
  have hd : Disjoint L.carrier c₂ := by
    rw [← hc₁]
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨s', hs'⟩
    have h := N.disc_eq_of_apply_eq hs'
    norm_num at h
  set W : TopologicalSpace.Opens M :=
    ⟨(L.carrier ∪ c₂)ᶜ, (h₁.isCompact.isClosed.union h₂.isCompact.isClosed).isOpen_compl⟩
  have hWe : (W : Set M) ⊆ range e := fun x hx => by
    rw [hr]
    exact fun h => hx (Or.inl h)
  rw [← LinearMap.range_eq_top, eq_top_iff, ← SkeinModule.span_range_mk oM R A, Submodule.span_le]
  rintro _ ⟨L', rfl⟩
  obtain ⟨K', hK'⟩ := FramedLink.exists_isotopicB_map_val_compl_circles hE h₁ h₂ hd
    (U := W) rfl L'
  obtain ⟨n, b, hb, hbK⟩ := (K'.map (Subtype.val : W → M) : FramedLink (𝓡 3) M).exists_bands
  obtain ⟨K'', hK''⟩ := hb.exists_framedLink_image_eq he hei
    (fun x => ⟨injective_mfderiv_of_preservesAt (heo x), surjective_mfderiv_of_preservesAt (heo x)⟩)
    (by
      intro x hx
      have hbK' : ((K'.map (Subtype.val : W → M) : FramedLink (𝓡 3) M) : Set M) = bandSet b := hbK
      rw [← hbK', FramedLink.coe_map_subtype_val] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact hWe y.2)
  refine ⟨SkeinModule.mk _ R A K'', ?_⟩
  rw [SkeinModule.map_mk_of_coe_eq he hei heo (L' := K'.map (Subtype.val : W → M))
    (hbK.trans hK''.symm)]
  exact (SkeinModule.mk_eq_of_isotopic oM R A hK').symm

/-- The gluing map of skein algebras is the gluing map of the quantum torus. -/
theorem torusIdentification_map_gluing (R : Type*) [CommRing R] (A : Rˣ) {a b : ℤ} {p : ℕ}
    {q : ℤ} (hdet : a * q - b * p = -1) (x : SkeinAlgebra Surface.torusOrientation R A) :
    torusIdentification R A (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation Surface.torusOrientation) R A (Lens.gluing a b p q) x) =
      torusGluing R A a b p q (torusIdentification R A x) := by
  refine LinearMap.congr_fun (f := (torusIdentification R A).toLinearMap ∘ₗ
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation Surface.torusOrientation) R A (Lens.gluing a b p q))
    (g := torusGluing R A a b p q ∘ₗ (torusIdentification R A).toLinearMap) ?_ x
  refine LinearMap.ext_on_range (span_repFamily_torusThreaded_eq_top _ _
    (span_curveClass_torus_eq_top R A)) fun o => ?_
  rcases o with _ | ⟨⟨m, n⟩, hv⟩
  · show torusIdentification R A (SkeinModule.map _ _ R A (Lens.gluing a b p q)
      (1 : SkeinAlgebra Surface.torusOrientation R A)) =
        torusGluing R A a b p q (torusIdentification R A 1)
    have h1 := Lens.map_gluing_algebraMap R A hdet (1 : R)
    rw [map_one] at h1
    rw [h1, map_one (torusIdentification R A), torusGluing_one]
  · show torusIdentification R A (SkeinModule.map _ _ R A (Lens.gluing a b p q)
      (torusThreaded R A (m, n))) =
        torusGluing R A a b p q (torusIdentification R A (torusThreaded R A (m, n)))
    rw [Lens.map_gluing_torusThreaded R A hdet, torusIdentification_torusThreaded,
      torusIdentification_torusThreaded, torusGluing_threaded]

/-- **The filling map.**  A surgery of a knot has a surjection from the skein module of the
complement which, after the action of the boundary torus, factors through the solid torus. -/
theorem exists_fillingMap {p : ℕ} {q : ℤ}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![q] oM)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (h : IsCollarOfEnd Surface.torusOrientation
        ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T.conj))
      (ε : KnotSkeinModule K R A →ₗ[R] SkeinModule oM R A) (r s : ℤ),
      s * p - q * r = 1 ∧ Surjective ε ∧
      ∀ v, ∃ G : SolidTorusSkein R A →ₗ[R] SkeinModule oM R A, ∀ x,
        ε (peripheralAction h R A x v) = G (solidTorusClass R A (torusGluing R A q s p r x)) := by
  obtain ⟨e, L, N, r, s, hg, he, hei, heo, hr⟩ := hM.exists_gluedTube
  have h := T.isCollarOfEnd_tubeCollar_conj hM.2.1
  refine ⟨h, SkeinModule.map _ oM R A e, r, s, hg.det,
    SkeinModule.surjective_map_of_range_eq_complement N he hei heo hr R A, fun v => ?_⟩
  have hcore : ∀ t, N 0 (t, 0) ∉ range e := fun t ht => by
    rw [hr] at ht
    exact ht ((N.apply_mem_carrier_iff 0 t 0).2 rfl)
  obtain ⟨G, hG⟩ := hg.exists_factor_collarAction h he heo R A hei hcore v
  obtain ⟨Φ, hΦ⟩ := Lens.exists_linearEquiv_solidTorusSkein R A (torusIdentification R A)
    (torusIdentification_torusThreaded R A)
  refine ⟨G ∘ₗ Φ.toLinearMap, fun x => ?_⟩
  show SkeinModule.map _ oM R A e (collarAction h R A ((torusIdentification R A).symm x) v) =
    G (Φ (solidTorusClass R A (torusGluing R A q s p r x)))
  rw [hG, solidTorusClass_apply]
  conv_rhs => rw [show x = torusIdentification R A ((torusIdentification R A).symm x) from
    ((torusIdentification R A).apply_symm_apply x).symm,
    ← torusIdentification_map_gluing R A hg.det_gluing, hΦ]
  rfl

end Skein

end
