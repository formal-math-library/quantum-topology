/-
Framings of the core of a solid torus chart: the classes of their cables are triangular over the
powers of the longitude.
-/
import Canon.Lemmas.Skein.LensSpace.Framings
import Canon.Lemmas.Skein.LensSpace.TwistAlgebra
import Canon.Lemmas.Skein.LensSpace.ShellKernel
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Lemmas.Skein.TorusCurveSpan
import Canon.Lemmas.Skein.Shadow.Span

/-!
# Cables of the framings of the core of a solid torus

Let `T` be a smooth injective orientation-preserving map of the open solid torus
`(Circle × ℝ) × ℝ` into an oriented three-manifold `M`: a solid torus chart, such as the tube
chart of a lens space.  Its core is the image of the core circle `Circle × 0`, and the thickened
torus maps to the complement of the core in the chart by `T ∘ Skein.Lens.shell`.

For every framed link `K` which is a framing of the core, and every `k`, the class of a link
made of `k` parallel copies of `K` is a unit times the image of the `k`-th power of the
longitude `(1, 0)_T`, plus a combination of the images of its lower powers
(`Skein.Lens.exists_mk_cable_eq_sum`).  Hence, if the images of the powers `(1, 0)_T ^ k`,
`k ≤ n`, form a basis of the skein module of `M`, so do the classes of the cables of any framing
of the core (`Skein.Lens.exists_basis_mk_cable_of_isFramingOf`).

The proof reads `T` as a tube, `Skein.Lens.tubeCover T`, whose torus shell in the directions of
the constant normal field is `T ∘ Skein.Lens.shell`.  A framing of the core is the image of a
curve of slope `(1, m)` of the shell (`Skein.KCF.exists_mk_eq_map_shell_pow`), the induced map of
skein modules factors through the skein module of the solid torus of Frohman and Gelca
(`Skein.Lens.exists_linearEquiv_solidTorusSkein`), and there the powers of `(1, m)_T` are
triangular over the powers of `(1, 0)_T` (`Skein.exists_apply_solidTorusClass_pow_eq`).

## Main definitions and results

* `Skein.Lens.tubeCover T`: the tube `p ↦ T ((e^{2πi p 0}, p 1), p 2)` of a solid torus chart.
* `Skein.Lens.isLatticeCover_tubeCover`, `Skein.Lens.preserves_tubeCover`,
  `Skein.Lens.shell_tubeCover`, `Skein.Lens.range_tubeCover_axis`.
* `Skein.Lens.exists_isFramingOf_core`: the core has a framing.
* `Skein.Lens.exists_mk_cable_eq_sum`: the triangular form of the classes of the cables.
* `Skein.Lens.exists_basis_mk_cable_of_isFramingOf`: the cables of any framing form a basis as
  soon as the images of the powers of the longitude do.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Lens

open QuantumTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### The tube of a solid torus chart -/

/-- The tube of a chart `T` of the open solid torus: the point `p` of `ℝ³` goes to
`T ((e^{2πi p 0}, p 1), p 2)`. -/
def tubeCover (T : (Circle × ℝ) × ℝ → M) (p : EuclideanSpace ℝ (Fin 3)) : M :=
  T (solidCover (2 * Real.pi) p)

variable {T : (Circle × ℝ) × ℝ → M} {o : Manifold.Orientation I M}

omit [IsManifold I ∞ M] in
/-- The tube of a smooth solid torus chart is smooth. -/
theorem contMDiff_tubeCover
    (hT : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T) :
    ContMDiff (𝓡 3) I ∞ (tubeCover T) :=
  hT.comp (contMDiff_solidCover (2 * Real.pi))

/-- The tube of an orientation-preserving solid torus chart preserves orientation. -/
theorem preserves_tubeCover
    (hT : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T)
    (hTo : (thickenedOrientation annulusOrientation).Preserves o T) :
    (Manifold.Orientation.euclidean 3).Preserves o (tubeCover T) := fun p =>
  Manifold.Orientation.PreservesAt.comp (hTo (solidCover (2 * Real.pi) p))
    (preserves_solidCover Real.two_pi_pos p) (hT.mdifferentiableAt (by simp))
    ((contMDiff_solidCover (2 * Real.pi)).mdifferentiableAt (by simp))

/-- The tube of a smooth injective orientation-preserving solid torus chart is a cover of its
image with fibres the cosets of the integer translations along the first axis. -/
theorem isLatticeCover_tubeCover
    (hT : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T) (hTinj : Injective T)
    (hTo : (thickenedOrientation annulusOrientation).Preserves o T) :
    IsLatticeCover I (tubeCover T) KCF.axisLattice := by
  have hpr := preserves_tubeCover hT hTo
  have hsm := contMDiff_tubeCover hT
  refine ⟨hsm, fun q => injective_mfderiv_of_preserves hpr q,
    fun q => isInteriorPoint_of_preserves hsm hpr BoundarylessManifold.isInteriorPoint,
    fun x y => ?_⟩
  have hpi := Real.pi_pos
  rw [tubeCover, tubeCover, hTinj.eq_iff, solidCover_apply, solidCover_apply,
    KCF.mem_axisLattice_iff]
  simp only [Prod.mk.injEq, Circle.exp_eq_exp, PiLp.sub_apply]
  constructor
  · rintro ⟨⟨⟨k, hk⟩, h1⟩, h2⟩
    refine ⟨k, ?_, by rw [h1, sub_self], by rw [h2, sub_self]⟩
    have e : 2 * Real.pi * (x 0 - y 0) = 2 * Real.pi * k := by linarith
    exact mul_left_cancel₀ (by positivity) e
  · rintro ⟨k, h0, h1, h2⟩
    refine ⟨⟨⟨k, ?_⟩, sub_eq_zero.1 h1⟩, sub_eq_zero.1 h2⟩
    have e : x 0 = y 0 + k := by linarith
    rw [e]
    ring

/-- The torus shell of the tube of a solid torus chart `T`, in the directions of the constant
normal field, is the shell of the solid torus followed by `T`. -/
theorem shell_tubeCover (hT : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T)
    (hTinj : Injective T) (hTo : (thickenedOrientation annulusOrientation).Preserves o T) :
    KCF.shell (tubeCover T)
        (fun _ : ℝ => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) = T ∘ shell := by
  have hpi := Real.pi_pos
  funext x
  obtain ⟨q, rfl⟩ := KCF.exists_thickTorus_eq x
  rw [KCF.shell_thickTorus (isLatticeCover_tubeCover hT hTinj hTo) KCF.isAxisNormal_const,
    KCF.shellLift_eq KCF.isAxisNormal_const, comp_apply, SmoothCover.thickTorus_apply, shell_exp,
    tubeCover, solidCover_apply]
  have e : 2 * Real.pi * (q.1.1 / (2 * Real.pi)) = q.1.1 := by field_simp
  simp [e]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The core of the tube of a solid torus chart is the image of the core circle. -/
theorem range_tubeCover_axis (T : (Circle × ℝ) × ℝ → M) :
    (range fun s : ℝ => tubeCover T !₂[s, 0, 0]) = T '' {x | x.1.2 = 0 ∧ x.2 = 0} := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨solidCover (2 * Real.pi) !₂[s, 0, 0], ?_, rfl⟩
    rw [solidCover_apply]
    simp
  · rintro ⟨⟨⟨l, v⟩, u⟩, ⟨hv, hu⟩, rfl⟩
    have hv' : v = 0 := hv
    have hu' : u = 0 := hu
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective l
    have hpi := Real.pi_pos
    refine ⟨θ / (2 * Real.pi), ?_⟩
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
    simp only [tubeCover]
    rw [solidCover_apply]
    simp [e, hv', hu']

/-- **The core of a solid torus chart has a framing.** -/
theorem exists_isFramingOf_core [T2Space M]
    (hT : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T) (hTinj : Injective T)
    (hTo : (thickenedOrientation annulusOrientation).Preserves o T) :
    ∃ K : FramedLink I M, K.IsFramingOf (T '' {x | x.1.2 = 0 ∧ x.2 = 0}) := by
  have hπ := isLatticeCover_tubeCover hT hTinj hTo
  have hF := KCF.isBandFamilyMod_flatBand KCF.isAxisNormal_const
  refine ⟨hπ.link hF, inferInstance, inferInstance, 1, _, hπ.isBandFamily hF,
    (hπ.coe_link hF).trans (bandSet_comp _ _).symm, ?_⟩
  rw [← range_tubeCover_axis]
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨0, s, by rw [KCF.flatBand_axis]⟩
  · rintro ⟨i, s, rfl⟩
    exact ⟨s, by rw [KCF.flatBand_axis]⟩

variable [T2Space M] {R : Type*} [CommRing R] (A : Rˣ) (o)

/-- **The cables of a framing of the core of a solid torus.**  Let `T` be a smooth injective
orientation-preserving map of the open solid torus into the oriented three-manifold `M`, and `K`
a framing of its core, the image of the core circle.  For every `k` there are a unit `u` and
coefficients `c i` such that the class of every framed link made of `k` parallel copies of `K`
is `u` times the image of `(1, 0)_T ^ k` plus the combination with the coefficients `c i` of
the images of the lower powers `(1, 0)_T ^ i`, `i < k`, under the map of skein modules induced
by `T ∘ shell`. -/
theorem exists_mk_cable_eq_sum
    (hT : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T) (hTinj : Injective T)
    (hTo : (thickenedOrientation annulusOrientation).Preserves o T) {K : FramedLink I M}
    (hK : K.IsFramingOf (T '' {x | x.1.2 = 0 ∧ x.2 = 0})) (k : ℕ) :
    ∃ (u : Rˣ) (c : ℕ → R), ∀ L : FramedLink I M, L.IsCableOf k K →
      SkeinModule.mk o R A L =
        (u : R) • SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A
            (T ∘ shell) (torusThreaded R A (1, 0) ^ k) +
          ∑ i ∈ Finset.range k, c i •
            SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A
              (T ∘ shell) (torusThreaded R A (1, 0) ^ i) := by
  -- the skein module of the solid torus of Frohman and Gelca
  obtain ⟨⟨Υ, ⟨-, hΥ⟩, -⟩, -⟩ := exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_solidTorusSkein R A Υ hΥ
  set Ψ : SolidTorusSkein R A →ₗ[R] SkeinModule o R A :=
    (SkeinModule.map (thickenedOrientation annulusOrientation) o R A T).comp Φ.toLinearMap
    with hΨdef
  have hcomp : ∀ x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A,
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (T ∘ shell) x =
        SkeinModule.map (thickenedOrientation annulusOrientation) o R A T
          (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
            (thickenedOrientation annulusOrientation) R A shell x) := fun x => by
    rw [SkeinModule.map_comp hT hTinj hTo contMDiff_shell injective_shell preserves_shell]
    rfl
  have hpow : ∀ (m : ℤ) (j : ℕ),
      Ψ (solidTorusClass R A (threaded A detForm (1, m) ^ j)) =
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (T ∘ shell)
          (torusThreaded R A (1, m) ^ j) := fun m j => by
    rw [hcomp, ← hΦ, map_pow Υ, hΥ]
    rfl
  -- the framing as a curve of the shell
  have hπ := isLatticeCover_tubeCover hT hTinj hTo
  have hK' : K.IsFramingOf (range fun s : ℝ => tubeCover T !₂[s, 0, 0]) := by
    rw [range_tubeCover_axis]
    exact hK
  obtain ⟨m, hm⟩ := KCF.exists_mk_eq_map_shell_pow (R := R) o A hπ (preserves_tubeCover hT hTo)
    KCF.isAxisNormal_const hK'
  obtain ⟨u, c, huc⟩ := exists_apply_solidTorusClass_pow_eq R A Ψ m k
  refine ⟨u, c, fun L hL => ?_⟩
  rw [hm k L hL, shell_tubeCover hT hTinj hTo, ← hpow m k, huc]
  simp only [hpow]

/-- **The cables of any framing of the core form a basis.**  Let `T` be a smooth injective
orientation-preserving map of the open solid torus into the oriented three-manifold `M`.
Suppose that the images of the powers `(1, 0)_T ^ k`, `k ≤ n`, of the longitude under the map
of skein modules induced by `T ∘ shell` form a basis of the skein module of `M`.  Then for every
framing `K` of the core and all framed links `L k` made of `k` parallel copies of `K`, the
classes of the links `L k`, `k ≤ n`, form a basis. -/
theorem exists_basis_mk_cable_of_isFramingOf
    (hT : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T) (hTinj : Injective T)
    (hTo : (thickenedOrientation annulusOrientation).Preserves o T) {n : ℕ}
    (b₀ : Module.Basis (Fin (n + 1)) R (SkeinModule o R A))
    (hb₀ : ∀ k : Fin (n + 1), b₀ k =
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (T ∘ shell)
        (torusThreaded R A (1, 0) ^ (k : ℕ)))
    {K : FramedLink I M} (hK : K.IsFramingOf (T '' {x | x.1.2 = 0 ∧ x.2 = 0}))
    {L : Fin (n + 1) → FramedLink I M} (hL : ∀ k, (L k).IsCableOf (k : ℕ) K) :
    ∃ b : Module.Basis (Fin (n + 1)) R (SkeinModule o R A),
      ∀ k, b k = SkeinModule.mk o R A (L k) := by
  choose u c huc using fun k : Fin (n + 1) =>
    exists_mk_cable_eq_sum (R := R) o A hT hTinj hTo hK (k : ℕ)
  exact exists_basis_of_triangular b₀
    (fun i => SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (T ∘ shell)
      (torusThreaded R A (1, 0) ^ i)) hb₀ (fun k => SkeinModule.mk o R A (L k)) u c
    fun k => huc k (L k) (hL k)

end Skein.Lens
