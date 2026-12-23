import Canon.Bridge.Proofs.Export.Skein.ModuleThreading
import Canon.Lemmas.Links3.Proofs.Skein.Thickening
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Frame
import Canon.Skein.ThreadPolynomial

/-!
# Threading polynomials along framed links

`Canon.SkeinModule.threadEach` threads a polynomial along each component of a framed link given by
curves with vector fields.  The published `Skein.threadPolynomial` threads one polynomial along all
components of a framed link given by annuli.  For one polynomial they agree; for several the first
agrees with the sum by which the second is defined.

## Main results

* `Published3.Links.threadEach_eq_threadFamily`: one polynomial for each component.
* `Published3.Links.threadEach_eq_threadPolynomial`: one polynomial for the whole link of a
  thickened surface.
-/

open Set Function
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace Published3.Links

open Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The bands `b` thicken the framed link `L`, given by curves with vector fields: they are pairwise
disjoint embedded annuli, one for each component, and the differential of the band `b i` at the
point `(t, 0)` of its core takes a vector `(0, c)` across the band, `c > 0`, to the framing vector
of `L` at the parameter `t`.  The sets swept out by such bands are the thickenings
`IsThickening L`. -/
def IsThickenedBy (L : Canon.FramedLink I M) (b : Fin L.numComponents → ℝ × ℝ → M) : Prop :=
  Skein.IsBandFamily I b ∧ ∀ i t, ∃ c : ℝ, 0 < c ∧
    tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), c)⟩ = L.band i t

/-- The sum of two smooth fields of tangent vectors along one map is smooth. -/
theorem contMDiff_add_field {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {γ : P → M}
    {v w : P → E} (hv : ContMDiff 𝓘(ℝ, P) I.tangent ∞ fun p => (⟨γ p, v p⟩ : TangentBundle I M))
    (hw : ContMDiff 𝓘(ℝ, P) I.tangent ∞ fun p => (⟨γ p, w p⟩ : TangentBundle I M)) :
    ContMDiff 𝓘(ℝ, P) I.tangent ∞ fun p => (⟨γ p, v p + w p⟩ : TangentBundle I M) := by
  intro p
  set U := γ ⁻¹' (extChartAt I (γ p)).source
  have hU : IsOpen U := (isOpen_extChartAt_source (γ p)).preimage
    ((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp hv).continuous
  have hp : p ∈ U := mem_extChartAt_source (γ p)
  have hc : ∀ {z : P → E},
      ContMDiff 𝓘(ℝ, P) I.tangent ∞ (fun p => (⟨γ p, z p⟩ : TangentBundle I M)) →
      ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, E × E) ∞
        (fun q => Canon.Skein.tangentCoord I (γ p) (⟨γ q, z q⟩ : TangentBundle I M)) U := fun hz =>
    (Canon.Skein.contMDiffOn_tangentCoord (γ p)).comp hz.contMDiffOn fun q hq => hq
  refine (((Canon.Skein.contMDiffOn_tangentPoint (γ p)).comp
    ((contDiff_fst.contMDiff.comp_contMDiffOn (hc hv)).prodMk_space
      ((contDiff_snd.contMDiff.comp_contMDiffOn (hc hv)).add
        (contDiff_snd.contMDiff.comp_contMDiffOn (hc hw)))) fun q hq =>
          ⟨(extChartAt I (γ p)).map_source hq, mem_univ _⟩).contMDiffAt
            (hU.mem_nhds hp)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hp] with q hq
  refine (Canon.Skein.tangentPoint_tangentCoord (p := ⟨γ q, v q + w q⟩) hq).symm.trans ?_
  refine congrArg (Canon.Skein.tangentPoint I (γ p)) (Prod.ext rfl ?_)
  show mfderiv I 𝓘(ℝ, E) (extChartAt I (γ p)) (γ q) (v q + w q) = _
  exact map_add _ _ _

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] {R : Type*} [CommRing R]

/-- Two framings of the same curves of which one is a positive multiple of the other give the same
threaded skeins. -/
theorem threadEach_eq_of_pos_smul (o : Canon.ManifoldOrientation I M) (A : Rˣ) {n : ℕ}
    {a a' : Fin n → ℝ → TangentBundle I M} (hv : Canon.IsFramedLinkBand a)
    (hw : Canon.IsFramedLinkBand a')
    (h : ∀ i t, ∃ (x : M) (v : E) (c : ℝ), 0 < c ∧ a i t = ⟨x, v⟩ ∧ a' i t = ⟨x, c • v⟩)
    (P : Fin n → R[X]) :
    Canon.SkeinModule.threadEach o A ⟨n, a, hv⟩ P =
      Canon.SkeinModule.threadEach o A ⟨n, a', hw⟩ P := by
  choose γ v c hc ha ha' using h
  obtain rfl : a = fun i t => ⟨γ i t, v i t⟩ := funext₂ ha
  obtain rfl : a' = fun i t => ⟨γ i t, c i t • v i t⟩ := funext₂ ha'
  let w : Fin n → ℝ → E := fun i t => c i t • v i t
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  let Φ : Fin n → ℝ × ℝ → TangentBundle I M := fun i p =>
    ⟨γ i p.2, (1 - σ p.1) • v i p.2 + σ p.1 • w i p.2⟩
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i) := fun i =>
    contMDiff_add_field (Canon.Skein.contMDiff_smul_field
      ((hv.smooth i).comp contDiff_snd.contMDiff) (contDiff_const.sub hσ))
      (Canon.Skein.contMDiff_smul_field ((hw.smooth i).comp contDiff_snd.contMDiff) hσ)
  have hΦ : Canon.FramedLink.IsSmoothFamily Φ := by
    refine ⟨hsm, fun s => ⟨fun i => (hsm i).comp (contDiff_const.prodMk contDiff_id).contMDiff,
      fun i t => ?_, hv.injective, fun i t => ?_⟩⟩
    · have hγ : γ i (t + 1) = γ i t := congrArg Bundle.TotalSpace.proj (hv.periodic i t)
      have hv' : v i (t + 1) = v i t :=
        congrArg (fun x : TangentBundle I M => (x.2 : E)) (hv.periodic i t)
      have hw' : w i (t + 1) = w i t :=
        congrArg (fun x : TangentBundle I M => (x.2 : E)) (hw.periodic i t)
      show (⟨γ i (t + 1), (1 - σ s) • v i (t + 1) + σ s • w i (t + 1)⟩ : TangentBundle I M) = _
      rw [hv', hw']
      exact congrArg (fun x => (⟨x, (_ : E)⟩ : TangentBundle I M)) hγ
    · have hpos : 0 < 1 - σ s + σ s * c i t := by
        rcases (Real.smoothTransition.le_one s).eq_or_lt with h | h
        · rw [show σ s = 1 from h]; linarith [hc i t]
        · nlinarith [Real.smoothTransition.nonneg s, sub_pos.2 h,
            mul_nonneg (Real.smoothTransition.nonneg s) (hc i t).le]
      let u : E := Canon.curveVelocity I (γ i) t
      have hli : LinearIndependent ℝ ![u, v i t] := hv.independent i t
      show LinearIndependent ℝ ![u, (1 - σ s) • v i t + σ s • w i t]
      rw [LinearIndependent.pair_iff] at hli ⊢
      intro x y hxy
      obtain ⟨hx, hy⟩ := hli x (y * (1 - σ s + σ s * c i t)) (by
        rw [← hxy, show w i t = c i t • v i t from rfl, smul_smul, ← add_smul, smul_smul])
      exact ⟨hx, (mul_eq_zero.1 hy).resolve_right hpos.ne'⟩
  have hcongr : ∀ {a a' : Fin n → ℝ → TangentBundle I M} (ha : Canon.IsFramedLinkBand a)
      (ha' : Canon.IsFramedLinkBand a'), a = a' →
      Canon.SkeinModule.threadEach o A ⟨n, a, ha⟩ P =
        Canon.SkeinModule.threadEach o A ⟨n, a', ha'⟩ P := by
    rintro a _ ha ha' rfl
    rfl
  exact (hcongr hv (hΦ.2 0) (by simp [Φ, σ])).trans ((hΦ.threadEach_eq P 0 1).trans
    (hcongr (hΦ.2 1) hw (by simp [Φ, σ, w])))

/-- **Threading.**  The skein module of an oriented three-manifold without boundary that is made
from curves with vector fields is isomorphic to the published one by a map that sends the class of a
link to that of every thickening.  This isomorphism carries the skein
`Canon.SkeinModule.threadEach`, which threads a polynomial `P i` along each component `i` of a
framed link `L`, to the published sum `Skein.threadFamily` along any bands that thicken `L`. -/
theorem threadEach_eq_threadFamily [SecondCountableTopology M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ Φ : Canon.SkeinModule o.toOther R A ≃ₗ[R] Skein.SkeinModule o R A,
      (∀ (L : Canon.FramedLink I M) (K : Skein.FramedLink I M), IsThickening L K →
        Φ (Canon.SkeinModule.mk o.toOther R A L) = Skein.SkeinModule.mk o R A K) ∧
      ∀ (L : Canon.FramedLink I M) (b : Fin L.numComponents → ℝ × ℝ → M), IsThickenedBy L b →
        ∀ P : Fin L.numComponents → R[X],
          Φ (Canon.SkeinModule.threadEach o.toOther A L P) = Skein.threadFamily o A P b := by
  refine ⟨skeinModuleEquiv o hE R A, fun L K h => skeinModuleEquiv_mk o hE R A L K h.linkClass_eq,
    fun L b ⟨hb, hL⟩ P => ?_⟩
  rw [← Export.skeinModuleEquiv_threadEach o hE A hb P]
  refine congrArg _ (threadEach_eq_of_pos_smul o.toOther A (Canon.bandCoreLink hb).isFramedLinkBand
    L.isFramedLinkBand (fun i t => ?_) P).symm
  obtain ⟨c, hc, e⟩ := hL i t
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0)
  refine ⟨b i (t, 0), D (0, 1), c, hc, rfl, e.symm.trans (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))⟩
  show D (0, c) = c • D (0, 1)
  rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]

/-- **Threading one polynomial.**  Let `F` be an oriented surface without boundary.  The skein
module of `F × ℝ` that is made from curves with vector fields is isomorphic to the published skein
algebra of `F` by a map that sends the class of a link to that of every thickening.  This
isomorphism carries the skein `Canon.SkeinModule.threadEach`, for one polynomial `P` on all
components of a framed link `L`, to the published `Skein.threadPolynomial` along any bands that
thicken `L`.  Such bands exist for every `L`. -/
theorem threadEach_eq_threadPolynomial {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] [SecondCountableTopology F] (o : Manifold.Orientation I F)
    (hE : Module.finrank ℝ E = 2) (R : Type*) [CommRing R] (A : Rˣ) :
    (∀ L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ), ∃ b, IsThickenedBy L b) ∧
    ∃ Φ : Canon.SkeinModule (Skein.thickenedOrientation o).toOther R A ≃ₗ[R]
        Skein.SkeinAlgebra o R A,
      (∀ (L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)) (K : Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)),
        IsThickening L K → Φ (Canon.SkeinModule.mk _ R A L) = Skein.SkeinModule.mk _ R A K) ∧
      ∀ (L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)) (b : Fin L.numComponents → ℝ × ℝ → F × ℝ),
        IsThickenedBy L b → ∀ P : R[X],
          Φ (Canon.SkeinModule.threadEach _ A L fun _ => P) = Skein.threadPolynomial o A P b := by
  refine ⟨fun L => ?_, ?_⟩
  · obtain ⟨K, b, hb, -, h⟩ := exists_isThickening L
    exact ⟨b, hb, h⟩
  · obtain ⟨Φ, h, h'⟩ := threadEach_eq_threadFamily (Skein.thickenedOrientation o)
      (finrank_thickening hE) R A
    exact ⟨Φ, h, fun L b hb P => h' L b hb fun _ => P⟩

end Published3.Links
