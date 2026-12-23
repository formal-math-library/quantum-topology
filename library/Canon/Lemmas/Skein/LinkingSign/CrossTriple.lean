/-
The model transports of a crossing and of its smoothings in a linking transport.
-/
import Canon.Lemmas.Skein.LinkingSign.CrossCores
import Canon.Lemmas.Skein.LinkingSign.CrossImplant
import Canon.Lemmas.Skein.LinkingSign.CrossModel

/-!
# The model transports of a crossing and of its smoothings in a linking transport

Let `φ` be an oriented coordinate ball of an oriented three-manifold and `b`, `b'` two families
of bands whose centre lines agree off the image of the box of half-side `5/2`, the centre lines
of `b'` being, inside the image of the open cube of half-side `3`, the image of the cores of the
standard crossing, of its `0`-smoothing or of its `∞`-smoothing.  A linking transport of `b`,
given by a cocycle `Φ` off the centre lines of `b`, is then turned into a linking transport of
`b'`, a cocycle `Ψ` off the centre lines of `b'` which agrees with `Φ` off the centre lines and
the image of the box and which is, up to a gauge, the model cocycle of the picture on the paths
of the cube: `Skein.CrossShell.crossCocycle`, `Skein.CrossShell.zeroCocycle` or
`Skein.CrossShell.inftyCocycle`.

These are the three cases of `Skein.IsOrientedBall.exists_isLinkingTransport_implant` which
relate the links of a skein triple: the hypotheses of that theorem on the model set and on the
model cocycle are the properties of the three pictures, and no centre line of `b'` stays in the
box (`Skein.IsOrientedBall.exists_core_notMem_image_crossBox`).

## Main results

* `Skein.IsOrientedBall.exists_isLinkingTransport_of_model`: the statement for any of the
  three pictures, with the gauge of the model on all paths of the cube.
* `Skein.IsOrientedBall.exists_isLinkingTransport_crossCocycle`,
  `Skein.IsOrientedBall.exists_isLinkingTransport_zeroCocycle`,
  `Skein.IsOrientedBall.exists_isLinkingTransport_inftyCocycle`: the three cases.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Skein

namespace CrossShell

open Skein.KauffmanSphere (E3 crossArcs zeroArcs inftyArcs)

/-- The cores of the standard crossing form a closed set. -/
theorem isClosed_crossArcs : IsClosed crossArcs := by
  have e : crossArcs = overFun ⁻¹' {0} ∪ underFun ⁻¹' {0} := by
    ext q
    exact mem_crossArcs_iff
  rw [e]
  exact (isClosed_singleton.preimage continuous_overFun).union
    (isClosed_singleton.preimage continuous_underFun)

/-- The cores of the standard `0`-smoothing form a closed set. -/
theorem isClosed_zeroArcs : IsClosed zeroArcs := by
  have e : zeroArcs = zeroFun ⁻¹' {0} := by
    ext q
    exact mem_zeroArcs_iff
  rw [e]
  exact isClosed_singleton.preimage continuous_zeroFun

/-- The cores of the standard `∞`-smoothing form a closed set. -/
theorem isClosed_inftyArcs : IsClosed inftyArcs := by
  have e : inftyArcs = inftyFun ⁻¹' {0} := by
    ext q
    exact mem_inftyArcs_iff
  rw [e]
  exact isClosed_singleton.preimage continuous_inftyFun

/-- The meridians of the stubs of the shell of half-side `5/2` are the circles half-way between
the box and the cube. -/
theorem shellMeridian_eq_stubCircle (d : Fin 4) (t : unitInterval) :
    shellMeridian d t = stubCircle ((5 / 2 + 3) / 2) ((0 + 3) / 2) d t := by
  have e1 : ((5 : ℝ) / 2 + 3) / 2 = 11 / 4 := by norm_num
  have e2 : ((0 : ℝ) + 3) / 2 = 3 / 2 := by norm_num
  rw [e1, e2]
  rfl

end CrossShell

open KauffmanSphere VanKampen CrossShell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
  {o : Manifold.Orientation I M} {φ : E3 → M} {Φ : ∀ a c : M, Path a c → ℤˣ}

/-- **A linking transport through a model picture.**  Let `K'` be the set of the cores of the
standard crossing or of one of its two smoothings and `μ` a cocycle with values `±1` on the
paths off `K'` with the value `-1` on the meridians of the four stubs.  Let `φ` be an oriented
coordinate ball of an oriented Hausdorff three-manifold and `b`, `b'` two families of bands
whose centre lines agree off the image of the box of half-side `5/2`, those of `b'` being the
image of `K'` inside the image of the open cube of half-side `3`.  A cocycle `Φ` off the centre
lines of `b` whose path transport is a linking transport of `b` gives a cocycle `Ψ` off the
centre lines of `b'` whose path transport is a linking transport of `b'`, which agrees with `Φ`
on the paths off the centre lines of `b` and the image of the box and which is, up to a gauge
`u`, the cocycle `μ` on the images of the paths of the cube off `K'`. -/
theorem IsOrientedBall.exists_isLinkingTransport_of_model (hE : Module.finrank ℝ E = 3)
    (hφ : IsOrientedBall o φ) (hb : IsBandFamily I b) (hb' : IsBandFamily I b') {K' : Set E3}
    (hK : K' = crossArcs ∨ K' = zeroArcs ∨ K' = inftyArcs)
    {μ : ∀ a c : E3, Path a c → ℤˣ} (hμ : IsCocycleOn K'ᶜ μ)
    (hμm : ∀ d, μ _ _ (shellMeridian d) = -1)
    (hcore' : ∀ q : E3, (∀ k, |q k| < 3) → (φ q ∈ coreSet b' ↔ q ∈ K'))
    (hout : ∀ x, x ∉ φ '' crossBox → (x ∈ coreSet b ↔ x ∈ coreSet b'))
    (hΦ : IsCocycleOn (coreSet b)ᶜ Φ) (hlink : IsLinkingTransport b hΦ.toPathTransport) :
    ∃ (Ψ : ∀ a c : M, Path a c → ℤˣ) (hΨ : IsCocycleOn (coreSet b')ᶜ Ψ) (u : E3 → ℤˣ),
      IsLinkingTransport b' hΨ.toPathTransport ∧
      (∀ {a c : M} (p : Path a c), (∀ t, p t ∉ coreSet b ∧ p t ∉ φ '' crossBox) →
        Ψ _ _ p = Φ _ _ p) ∧
      (∀ {a c : E3} (p : Path a c), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ K') →
        Ψ _ _ (p.map hφ.1.continuous) = u a * μ _ _ p * u c) ∧
      ∀ {a : E3} (p : Path a a), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ K') →
        Ψ _ _ (p.map hφ.1.continuous) = μ _ _ p := by
  have hclosed : IsClosed K' := by
    rcases hK with rfl | rfl | rfl
    · exact isClosed_crossArcs
    · exact isClosed_zeroArcs
    · exact isClosed_inftyArcs
  have hR' : ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ K' = crossRegion (5 / 2) (5 / 2) 0 := by
    rcases hK with rfl | rfl | rfl
    · exact cube_diff_crossBox_diff_crossArcs
    · exact cube_diff_crossBox_diff_zeroArcs
    · exact cube_diff_crossBox_diff_inftyArcs
  exact hφ.exists_isLinkingTransport_implant hE hb hb' hclosed hR' hcore' hout
    (fun j => hφ.exists_core_notMem_image_crossBox hb' hK hcore' j) hΦ hlink
    (hμ.mono fun _ hq => hq.2) shellMeridian shellMeridian_eq_stubCircle hμm

/-- **A linking transport through a crossing.**  Let `φ` be an oriented coordinate ball of an
oriented Hausdorff three-manifold and `b`, `b'` two families of bands whose centre lines agree
off the image of the box of half-side `5/2`, those of `b'` being the image of the cores of the
standard crossing inside the image of the open cube of half-side `3`.  A cocycle `Φ` off the
centre lines of `b` whose path transport is a linking transport of `b` gives a cocycle `Ψ` off
the centre lines of `b'` whose path transport is a linking transport of `b'`, which agrees with
`Φ` on the paths off the centre lines of `b` and the image of the box and which is, up to a
gauge `u`, the model cocycle of the crossing on the images of the paths of the cube off the
cores. -/
theorem IsOrientedBall.exists_isLinkingTransport_crossCocycle (hE : Module.finrank ℝ E = 3)
    (hφ : IsOrientedBall o φ) (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hcore' : ∀ q : E3, (∀ k, |q k| < 3) → (φ q ∈ coreSet b' ↔ q ∈ crossArcs))
    (hout : ∀ x, x ∉ φ '' crossBox → (x ∈ coreSet b ↔ x ∈ coreSet b'))
    (hΦ : IsCocycleOn (coreSet b)ᶜ Φ) (hlink : IsLinkingTransport b hΦ.toPathTransport) :
    ∃ (Ψ : ∀ a c : M, Path a c → ℤˣ) (hΨ : IsCocycleOn (coreSet b')ᶜ Ψ) (u : E3 → ℤˣ),
      IsLinkingTransport b' hΨ.toPathTransport ∧
      (∀ {a c : M} (p : Path a c), (∀ t, p t ∉ coreSet b ∧ p t ∉ φ '' crossBox) →
        Ψ _ _ p = Φ _ _ p) ∧
      (∀ {a c : E3} (p : Path a c), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ crossArcs) →
        Ψ _ _ (p.map hφ.1.continuous) = u a * crossCocycle _ _ p * u c) ∧
      ∀ {a : E3} (p : Path a a), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ crossArcs) →
        Ψ _ _ (p.map hφ.1.continuous) = crossCocycle _ _ p :=
  hφ.exists_isLinkingTransport_of_model hE hb hb' (Or.inl rfl) isCocycleOn_crossCocycle
    crossCocycle_shellMeridian hcore' hout hΦ hlink

/-- **A linking transport through a `0`-smoothing.**  Let `φ` be an oriented coordinate ball of
an oriented Hausdorff three-manifold and `b`, `b'` two families of bands whose centre lines
agree off the image of the box of half-side `5/2`, those of `b'` being the image of the cores of
the standard `0`-smoothing inside the image of the open cube of half-side `3`.  A cocycle `Φ`
off the centre lines of `b` whose path transport is a linking transport of `b` gives a cocycle
`Ψ` off the centre lines of `b'` whose path transport is a linking transport of `b'`, which
agrees with `Φ` on the paths off the centre lines of `b` and the image of the box and which is,
up to a gauge `u`, the model cocycle of the `0`-smoothing on the images of the paths of the cube
off the cores. -/
theorem IsOrientedBall.exists_isLinkingTransport_zeroCocycle (hE : Module.finrank ℝ E = 3)
    (hφ : IsOrientedBall o φ) (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hcore' : ∀ q : E3, (∀ k, |q k| < 3) → (φ q ∈ coreSet b' ↔ q ∈ zeroArcs))
    (hout : ∀ x, x ∉ φ '' crossBox → (x ∈ coreSet b ↔ x ∈ coreSet b'))
    (hΦ : IsCocycleOn (coreSet b)ᶜ Φ) (hlink : IsLinkingTransport b hΦ.toPathTransport) :
    ∃ (Ψ : ∀ a c : M, Path a c → ℤˣ) (hΨ : IsCocycleOn (coreSet b')ᶜ Ψ) (u : E3 → ℤˣ),
      IsLinkingTransport b' hΨ.toPathTransport ∧
      (∀ {a c : M} (p : Path a c), (∀ t, p t ∉ coreSet b ∧ p t ∉ φ '' crossBox) →
        Ψ _ _ p = Φ _ _ p) ∧
      (∀ {a c : E3} (p : Path a c), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ zeroArcs) →
        Ψ _ _ (p.map hφ.1.continuous) = u a * zeroCocycle _ _ p * u c) ∧
      ∀ {a : E3} (p : Path a a), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ zeroArcs) →
        Ψ _ _ (p.map hφ.1.continuous) = zeroCocycle _ _ p :=
  hφ.exists_isLinkingTransport_of_model hE hb hb' (Or.inr (Or.inl rfl)) isCocycleOn_zeroCocycle
    zeroCocycle_shellMeridian hcore' hout hΦ hlink

/-- **A linking transport through an `∞`-smoothing.**  Let `φ` be an oriented coordinate ball of
an oriented Hausdorff three-manifold and `b`, `b'` two families of bands whose centre lines
agree off the image of the box of half-side `5/2`, those of `b'` being the image of the cores of
the standard `∞`-smoothing inside the image of the open cube of half-side `3`.  A cocycle `Φ`
off the centre lines of `b` whose path transport is a linking transport of `b` gives a cocycle
`Ψ` off the centre lines of `b'` whose path transport is a linking transport of `b'`, which
agrees with `Φ` on the paths off the centre lines of `b` and the image of the box and which is,
up to a gauge `u`, the model cocycle of the `∞`-smoothing on the images of the paths of the cube
off the cores. -/
theorem IsOrientedBall.exists_isLinkingTransport_inftyCocycle (hE : Module.finrank ℝ E = 3)
    (hφ : IsOrientedBall o φ) (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hcore' : ∀ q : E3, (∀ k, |q k| < 3) → (φ q ∈ coreSet b' ↔ q ∈ inftyArcs))
    (hout : ∀ x, x ∉ φ '' crossBox → (x ∈ coreSet b ↔ x ∈ coreSet b'))
    (hΦ : IsCocycleOn (coreSet b)ᶜ Φ) (hlink : IsLinkingTransport b hΦ.toPathTransport) :
    ∃ (Ψ : ∀ a c : M, Path a c → ℤˣ) (hΨ : IsCocycleOn (coreSet b')ᶜ Ψ) (u : E3 → ℤˣ),
      IsLinkingTransport b' hΨ.toPathTransport ∧
      (∀ {a c : M} (p : Path a c), (∀ t, p t ∉ coreSet b ∧ p t ∉ φ '' crossBox) →
        Ψ _ _ p = Φ _ _ p) ∧
      (∀ {a c : E3} (p : Path a c), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ inftyArcs) →
        Ψ _ _ (p.map hφ.1.continuous) = u a * inftyCocycle _ _ p * u c) ∧
      ∀ {a : E3} (p : Path a a), (∀ t, p t ∈ {q : E3 | ∀ k, |q k| < 3} \ inftyArcs) →
        Ψ _ _ (p.map hφ.1.continuous) = inftyCocycle _ _ p :=
  hφ.exists_isLinkingTransport_of_model hE hb hb' (Or.inr (Or.inr rfl)) isCocycleOn_inftyCocycle
    inftyCocycle_shellMeridian hcore' hout hΦ hlink

end Skein
