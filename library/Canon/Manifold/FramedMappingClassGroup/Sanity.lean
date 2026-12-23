import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.StandardFramings
import Canon.Manifold.FramedMappingClassGroup
import Canon.Manifold.MappingClassGroupRel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for framed embeddings, framed diffeomorphisms and the framed mapping class group

* The homotopy of a framed embedding is a path of framings from the pulled-back framing to
  the given one, and every continuous path of this kind comes from a framed embedding. A
  framed diffeomorphism is the same as a framed embedding of `M` in itself by a diffeomorphism,
  and on framed surfaces it is a bijective `FactorizationHomology.Surface.FramedEmbedding`.
* The class of a framed diffeomorphism maps to the mapping class of its diffeomorphism.
* On `ℝⁿ` with its standard framing the scalings by positive numbers are framed
  diffeomorphisms with non-constant homotopies, of trivial class, the translations have
  trivial class, and open subsets are framed-embedded by the inclusion. The reflection of the
  line is the map of no framed diffeomorphism and of no framed embedding, and the map
  `x ↦ x + x |x|`, which is not smooth, is the map of no framed embedding.
* Two points: the framed mapping class group has two elements; one point has the trivial
  group; two points do not embed in one.
* The torus `ℝ²/ℤ²` with its coordinate framing: the identity with a homotopy that turns the
  frames once round is not isotopic to the identity, so forgetting the homotopies of framings
  is not injective.
-/

namespace Manifold

namespace FramedMappingClassGroupSanity

open scoped Manifold ContDiff
open Set

noncomputable section

section General

variable {n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x}
  {G : (y : N) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace J y}
  {hF : IsTangentFraming F} {hG : IsTangentFraming G}

/-- The framing at the time `t` of the homotopy of a framed embedding. -/
def framingAt (φ : FramedEmbedding hF hG) (t : unitInterval) (x : M) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x :=
  (ContinuousLinearEquiv.ofUnit (φ.homotopy (t, x))).toLinearEquiv.trans (F x)

/-- The homotopy of a framed embedding is a path of framings of `M`: every stage is a framing,
the stages depend continuously on time, point and vector together, the path starts at the
framing pulled back from `N` and it ends at the framing of `M`. -/
theorem framingAt_isHomotopy (φ : FramedEmbedding hF hG) :
    (∀ t, IsTangentFraming (framingAt φ t)) ∧
    Continuous (fun q : unitInterval × M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.2.1, framingAt φ q.1 q.2.1 q.2.2⟩ : TangentBundle I M)) ∧
    (∀ x v, mfderiv I J φ.toFun x (framingAt φ 0 x v) = G (φ.toFun x) v) ∧
    framingAt φ 1 = F := by
  have hval : Continuous fun q : unitInterval × M × EuclideanSpace ℝ (Fin n) =>
      (φ.homotopy (q.1, q.2.1)).val q.2.2 :=
    (Units.continuous_val.comp (φ.homotopy.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).clm_apply
      (continuous_snd.comp continuous_snd)
  have hall := hF.1.comp ((continuous_fst.comp continuous_snd).prodMk hval)
  refine ⟨fun t => ⟨?_, ?_⟩, hall, φ.homotopy_zero, ?_⟩
  · exact hall.comp (continuous_const.prodMk continuous_id)
  · have hinv : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
        (q.1, (φ.homotopy (t, q.1))⁻¹.val q.2) :=
      continuous_fst.prodMk ((Units.continuous_val.comp (φ.homotopy.continuous.comp
        (continuous_const.prodMk continuous_fst)).inv).clm_apply continuous_snd)
    exact hinv.comp hF.2
  · funext x
    ext v
    change F x ((φ.homotopy (1, x)).val v) = F x v
    rw [φ.homotopy_one]
    rfl

/-- Conversely, a smooth embedding and a continuous path of framings from the pulled-back
framing to the framing of `M` are a framed embedding. -/
theorem exists_framedEmbedding_of_homotopy (f : M → N) (hf : IsSmoothEmbedding I J ∞ f)
    (Γ : unitInterval → (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x)
    (hc : Continuous fun q : unitInterval × M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.2.1, Γ q.1 q.2.1 q.2.2⟩ : TangentBundle I M))
    (h0 : ∀ x v, mfderiv I J f x (Γ 0 x v) = G (f x) v) (h1 : Γ 1 = F) :
    ∃ φ : FramedEmbedding hF hG, φ.toFun = f ∧
      ∀ t x v, F x ((φ.homotopy (t, x)).val v) = Γ t x v := by
  let a : unitInterval × M → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ :=
    fun q => ContinuousLinearEquiv.toUnit
      ((Γ q.1 q.2).trans (F q.2).symm).toContinuousLinearEquiv
  have ha : ∀ q v, F q.2 ((a q).val v) = Γ q.1 q.2 v := fun q v =>
    (F q.2).apply_symm_apply _
  have hcont : Continuous a := by
    refine Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
      (continuous_clm_apply.2 fun v => ?_)
    exact (continuous_snd.comp hF.2).comp (hc.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  refine ⟨{ toFun := f
            isSmoothEmbedding := hf
            homotopy := ⟨a, hcont⟩
            homotopy_zero := fun x v => ?_
            homotopy_one := fun x => ?_ }, rfl, fun t x v => ha (t, x) v⟩
  · change mfderiv I J f x (F x ((a (0, x)).val v)) = _
    rw [ha (0, x) v]
    exact h0 x v
  · refine Units.ext (ContinuousLinearMap.ext fun v => (F x).injective ?_)
    change F x ((a (1, x)).val v) = F x v
    rw [ha (1, x) v, h1]

/-- The diffeomorphism of a framed diffeomorphism. -/
def toDiffeomorph (f : FramedDiffeo hF) : M ≃ₘ⟮I, I⟯ M where
  toEquiv := f.toHomeomorph.toEquiv
  contMDiff_toFun := f.smooth
  contMDiff_invFun := f.smooth_symm

/-- A framed diffeomorphism is the same as a framed embedding of `M` in itself whose map is a
diffeomorphism. -/
theorem exists_framedDiffeo_iff (h : M ≃ₘ⟮I, I⟯ M)
    (a : C(unitInterval × M, (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ)) :
    (∃ f : FramedDiffeo hF, ⇑f.toHomeomorph = h ∧ f.homotopy = a) ↔
      ∃ φ : FramedEmbedding hF hF, φ.toFun = h ∧ φ.homotopy = a := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨{ toFun := f.toHomeomorph
              isSmoothEmbedding := ?_
              homotopy := f.homotopy
              homotopy_zero := f.homotopy_zero
              homotopy_one := f.homotopy_one }, hf, rfl⟩
    exact (IsSmoothEmbedding.id (I := I) (n := ∞) (M := M)).diffeomorph_comp (toDiffeomorph f)
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨{ toHomeomorph := h.toHomeomorph
             homotopy := φ.homotopy
             smooth := h.contMDiff
             smooth_symm := h.symm.contMDiff
             homotopy_zero := fun x v => by
               have e := φ.homotopy_zero x v
               rw [hφ] at e
               exact e
             homotopy_one := φ.homotopy_one }, rfl, rfl⟩

/-- Two framed diffeomorphisms have the same class in the framed mapping class group exactly
when they are isotopic. -/
theorem mk_eq_mk_iff (f g : FramedDiffeo hF) :
    (QuotientGroup.mk f : FramedMCG hF) = QuotientGroup.mk g ↔ FramedDiffeo.Isotopic f g := by
  rw [QuotientGroup.eq]
  change FramedDiffeo.Isotopic (f⁻¹ * g) 1 ↔ _
  constructor
  · intro h
    have h1 := ((FramedDiffeo.Isotopic.refl f).mul h).symm
    simpa using h1
  · intro h
    have h1 := ((FramedDiffeo.Isotopic.refl f⁻¹).mul h).symm
    simpa using h1

/-- Isotopy of framed diffeomorphisms is transitive. -/
theorem isotopic_trans {f g k : FramedDiffeo hF} (h : FramedDiffeo.Isotopic f g)
    (h' : FramedDiffeo.Isotopic g k) : FramedDiffeo.Isotopic f k :=
  (mk_eq_mk_iff f k).1 (((mk_eq_mk_iff f g).2 h).trans ((mk_eq_mk_iff g k).2 h'))

/-- Classes multiply by composing representatives, and the class of the identity is the
unit. -/
theorem mk_mul_mk (f g : FramedDiffeo hF) :
    (QuotientGroup.mk f : FramedMCG hF) * QuotientGroup.mk g = QuotientGroup.mk (f * g) ∧
      (QuotientGroup.mk (1 : FramedDiffeo hF) : FramedMCG hF) = 1 :=
  ⟨rfl, rfl⟩

/-- The map of a composite of framed diffeomorphisms is the composite of the maps: first the
second factor, then the first. -/
theorem mul_toHomeomorph_apply (f g : FramedDiffeo hF) (x : M) :
    (f * g).toHomeomorph x = f.toHomeomorph (g.toHomeomorph x) :=
  rfl

/-- The map of the inverse of a framed diffeomorphism is the inverse map. -/
theorem inv_toHomeomorph_apply (f : FramedDiffeo hF) (x : M) :
    f⁻¹.toHomeomorph (f.toHomeomorph x) = x :=
  f.toHomeomorph.symm_apply_apply x

/-- The map of a framed diffeomorphism is a diffeomorphism: it lies in the group of the
diffeomorphisms of `M`. -/
theorem toHomeomorph_mem_diffeoGroupRel (f : FramedDiffeo hF) :
    f.toHomeomorph ∈ diffeoGroupRel I (fun x : PEmpty.{1} => (x.elim : M)) :=
  ⟨f.smooth, f.smooth_symm, funext fun x => x.elim⟩

/-- Forgetting the homotopies of framings gives a homomorphism from the framed mapping class
group to the mapping class group: the class of a framed diffeomorphism `(f, a)` goes to the
mapping class of `f`. -/
theorem exists_forget :
    ∃ φ : FramedMCG hF →*
        (diffeoGroupRel I (fun x : PEmpty.{1} => (x.elim : M)) ⧸
          isotopicToOneRel I (fun x : PEmpty.{1} => (x.elim : M))),
      ∀ f : FramedDiffeo hF,
      φ (QuotientGroup.mk f) =
        QuotientGroup.mk ⟨f.toHomeomorph, toHomeomorph_mem_diffeoGroupRel f⟩ := by
  let ψ : FramedDiffeo hF →* diffeoGroupRel I (fun x : PEmpty.{1} => (x.elim : M)) :=
    { toFun := fun f => ⟨f.toHomeomorph, toHomeomorph_mem_diffeoGroupRel f⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hψ : framedIsotopicToOne hF ≤
      (isotopicToOneRel I (fun x : PEmpty.{1} => (x.elim : M))).comap ψ := by
    rintro g ⟨Φ, hs, -, h0, h1⟩
    exact ⟨fun t => (Φ t).toHomeomorph, fun t => toHomeomorph_mem_diffeoGroupRel (Φ t), hs,
      congrArg FramedDiffeo.toHomeomorph h0, congrArg FramedDiffeo.toHomeomorph h1⟩
  exact ⟨QuotientGroup.map _ _ ψ hψ, fun f => rfl⟩

end General

/-! ### Framed surfaces -/

section Surfaces

open FactorizationHomology

variable (M : Surface.{0} true)

/-- A framed diffeomorphism of a framed surface gives a framed embedding of the surface in
itself in the sense of `FactorizationHomology.Surface.FramedEmbedding`, which records the
inverse matrices, and composites go to composites. -/
theorem exists_toSurfaceEmbedding :
    ∃ ε : FramedDiffeo M.isTangentFraming_framing → Surface.FramedEmbedding M M,
      (∀ f x, (ε f).toContinuousMap x = f.toHomeomorph x) ∧
      (∀ f x t, (ε f).homotopy (x, t) = (f.homotopy (t, x))⁻¹) ∧
      ∀ f g, ε (f * g) = (ε g).comp (ε f) := by
  let ε : FramedDiffeo M.isTangentFraming_framing → Surface.FramedEmbedding M M := fun f =>
    ⟨(⟨f.toHomeomorph, f.toHomeomorph.continuous⟩,
      ⟨fun q => (f.homotopy (q.2, q.1))⁻¹,
        (f.homotopy.continuous.comp (continuous_snd.prodMk continuous_fst)).inv⟩),
      ⟨f.toHomeomorph.injective, (toDiffeomorph f).isLocalDiffeomorph⟩,
      fun p v => by
        refine (M.framing _).eq_symm_apply.2 ?_
        have h := f.homotopy_zero p ((f.homotopy (0, p))⁻¹.val v)
        have hmul : ∀ u : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ,
            u.val (u⁻¹.val v) = v := fun u => by
          change (u * u⁻¹).val v = v
          rw [mul_inv_cancel]
          rfl
        rw [hmul] at h
        exact h.symm,
      fun p => inv_eq_one.2 (f.homotopy_one p)⟩
  refine ⟨ε, fun f x => rfl, fun f x t => rfl, fun f g => ?_⟩
  exact Surface.FramedEmbedding.ext rfl (ContinuousMap.ext fun q => mul_inv_rev _ _)

/-- A bijective framed embedding of a framed surface in itself comes from a framed
diffeomorphism. -/
theorem exists_framedDiffeo_of_surfaceEmbedding (e : Surface.FramedEmbedding M M)
    (he : Function.Bijective e.toContinuousMap) :
    ∃ f : FramedDiffeo M.isTangentFraming_framing, ⇑f.toHomeomorph = e.toContinuousMap ∧
      ∀ x t, f.homotopy (t, x) = (e.homotopy (x, t))⁻¹ := by
  let Φ := e.isEmbedding.2.diffeomorphOfBijective he
  have hcoe : ⇑Φ = e.toContinuousMap := rfl
  refine ⟨{ toHomeomorph := Φ.toHomeomorph
            homotopy := ⟨fun q => (e.homotopy (q.2, q.1))⁻¹,
              (e.homotopy.continuous.comp (continuous_snd.prodMk continuous_fst)).inv⟩
            smooth := Φ.contMDiff
            smooth_symm := Φ.symm.contMDiff
            homotopy_zero := fun x v => ?_
            homotopy_one := fun x => inv_eq_one.2 (e.homotopy_one x) }, rfl, fun x t => rfl⟩
  change mfderiv M.corners M.corners e.toContinuousMap x
    (M.framing x ((e.homotopy (x, 0))⁻¹.val v)) = M.framing (e.toContinuousMap x) v
  have h := e.homotopy_zero x ((e.homotopy (x, 0))⁻¹.val v)
  have hmul : ∀ u : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ,
      u.val (u⁻¹.val v) = v := fun u => by
    change (u * u⁻¹).val v = v
    rw [mul_inv_cancel]
    rfl
  rw [hmul] at h
  exact ((M.framing _).eq_symm_apply.1 h).symm

end Surfaces

/-! ### Euclidean spaces with their standard framings -/

section Euclidean

variable {n : ℕ}

/-- The standard framing of `ℝⁿ`. -/
def stdFraming (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) x :=
  LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))

/-- The standard framing is a framing. -/
theorem isTangentFraming_std (n : ℕ) : IsTangentFraming (stdFraming n) :=
  isTangentFraming_refl_euclidean n

/-- Multiplication by a non-zero scalar, as a linear automorphism. -/
def scalarUnit (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ :=
  ⟨c • 1, c⁻¹ • 1, by ext; simp [hc], by ext; simp [hc]⟩

/-- The matrix `(1 - t) / c + t` of the homotopy of framings of the scaling by `c > 0` is
positive at every time `t` of the unit interval. -/
theorem scalingMatrix_pos {c : ℝ} (hc : 0 < c) (t : unitInterval) :
    0 < (1 - (t : ℝ)) / c + t := by
  have h1 := t.2.2
  rcases eq_or_lt_of_le t.2.1 with h | h
  · rw [← h]
    simpa using hc
  · have : 0 ≤ (1 - (t : ℝ)) / c := div_nonneg (by linarith) hc.le
    linarith

/-- The scaling of `ℝⁿ` by `c > 0`, as a framed diffeomorphism for the standard framing: the
pulled-back framing is `1 / c` times the standard one, and the homotopy of framings has the
matrix `(1 - t) / c + t`, which is not constant unless `c = 1`. -/
def scaling (n : ℕ) (c : ℝ) (hc : 0 < c) : FramedDiffeo (isTangentFraming_std n) where
  toHomeomorph := Homeomorph.smulOfNeZero c hc.ne'
  homotopy := ⟨fun p => scalarUnit n ((1 - (p.1 : ℝ)) / c + p.1) (scalingMatrix_pos hc p.1).ne',
    by
      have hcont : Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin n) =>
          (1 - (p.1 : ℝ)) / c + p.1 :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const c).add
          (continuous_subtype_val.comp continuous_fst)
      refine Units.continuous_iff.mpr ⟨?_, ?_⟩
      · exact hcont.smul continuous_const
      · exact (hcont.inv₀ fun p => (scalingMatrix_pos hc p.1).ne').smul continuous_const⟩
  smooth := (contDiff_const_smul c).contMDiff
  smooth_symm := (contDiff_const_smul c⁻¹).contMDiff
  homotopy_zero := fun x v => by
    change mfderiv (𝓡 n) (𝓡 n) (⇑(c • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)))) x
      (((1 - ((0 : unitInterval) : ℝ)) / c + ((0 : unitInterval) : ℝ)) • v) = v
    rw [mfderiv_eq_fderiv]
    refine (congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      T (((1 - ((0 : unitInterval) : ℝ)) / c + ((0 : unitInterval) : ℝ)) • v))
      (ContinuousLinearMap.fderiv (x := x) _)).trans ?_
    simp [smul_smul, hc.ne']
  homotopy_one := fun x => by
    refine Units.ext ?_
    change ((1 - ((1 : unitInterval) : ℝ)) / c + ((1 : unitInterval) : ℝ)) • (1 :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = 1
    simp

/-- The scaling by `c` is multiplication by `c`; the matrix of its homotopy of framings goes
from `1 / c` to `1`. -/
theorem scaling_apply (c : ℝ) (hc : 0 < c) :
    (∀ x, (scaling n c hc).toHomeomorph x = c • x) ∧
      ∀ (t : unitInterval) (x v : EuclideanSpace ℝ (Fin n)),
        ((scaling n c hc).homotopy (t, x)).val v = ((1 - (t : ℝ)) / c + t) • v :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- The doubling of `ℝⁿ` is the map of a framed diffeomorphism for the standard framing, with
a homotopy of framings that is not constant: its matrix is `(1 + t) / 2`. -/
theorem exists_framedDiffeo_doubling (n : ℕ) :
    ∃ φ : FramedDiffeo (isTangentFraming_std n), (∀ x, φ.toHomeomorph x = (2 : ℝ) • x) ∧
      ∀ (t : unitInterval) (x v : EuclideanSpace ℝ (Fin n)),
        (φ.homotopy (t, x)).val v = ((1 + (t : ℝ)) / 2) • v := by
  refine ⟨scaling n 2 two_pos, (scaling_apply 2 two_pos).1, fun t x v => ?_⟩
  rw [(scaling_apply 2 two_pos).2 t x v]
  congr 1
  ring

/-- The class of the scaling by `c > 0` in the framed mapping class group is trivial, although
its homotopy of framings is not constant: the scalings by `c ^ (1 - s)` are an isotopy from it
to the identity, along which the homotopies of framings move with the maps. -/
theorem mk_scaling (c : ℝ) (hc : 0 < c) :
    (QuotientGroup.mk (scaling n c hc) : FramedMCG (isTangentFraming_std n)) = 1 := by
  have hpos : ∀ s : ℝ, 0 < Real.exp ((1 - s) * Real.log c) := fun s => Real.exp_pos _
  have hexp : ContDiff ℝ ∞ fun s : ℝ => Real.exp ((1 - s) * Real.log c) :=
    Real.contDiff_exp.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)
  refine (mk_eq_mk_iff (scaling n c hc) 1).mpr
    ⟨fun s => scaling n (Real.exp ((1 - s) * Real.log c)) (hpos s), ?_, ?_, ?_, ?_⟩
  · exact (hexp.contMDiff.comp contMDiff_fst).smul contMDiff_snd
  · have hcont : Continuous fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin n) =>
        (1 - (p.2.1 : ℝ)) / Real.exp ((1 - p.1) * Real.log c) + p.2.1 :=
      ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).div
        (hexp.continuous.comp continuous_fst) fun p => (hpos p.1).ne').add
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact hcont.smul continuous_const
    · exact (hcont.inv₀ fun p => (scalingMatrix_pos (hpos p.1) p.2.1).ne').smul continuous_const
  · have e : Real.exp ((1 - 0) * Real.log c) = c := by
      rw [sub_zero, one_mul, Real.exp_log hc]
    simp only [e]
  · have e : Real.exp ((1 - 1) * Real.log c) = 1 := by
      rw [sub_self, zero_mul, Real.exp_zero]
    simp only [e]
    refine FramedDiffeo.ext (Homeomorph.ext fun x => one_smul ℝ x)
      (ContinuousMap.ext fun p => Units.ext ?_)
    change ((1 - (p.1 : ℝ)) / 1 + p.1) • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) = 1
    simp

/-- The translation of `ℝⁿ` by `c`, with the constant homotopy, as a framed diffeomorphism. -/
def translation (c : EuclideanSpace ℝ (Fin n)) : FramedDiffeo (isTangentFraming_std n) where
  toHomeomorph := Homeomorph.addRight c
  homotopy := ContinuousMap.const _ 1
  smooth := (contDiff_id.add contDiff_const).contMDiff
  smooth_symm := (contDiff_id.add contDiff_const).contMDiff
  homotopy_zero := fun x v => by
    change mfderiv (𝓡 n) (𝓡 n) (fun y => y + c) x v = v
    rw [mfderiv_eq_fderiv, fderiv_add_const]
    exact congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T v)
      (fderiv_id (𝕜 := ℝ) (x := x))
  homotopy_one := fun _ => rfl

/-- The translations are isotopic to the identity through framed diffeomorphisms, so their
classes in the framed mapping class group are trivial. -/
theorem mk_translation (c : EuclideanSpace ℝ (Fin n)) :
    (QuotientGroup.mk (translation c) : FramedMCG (isTangentFraming_std n)) = 1 := by
  refine (mk_eq_mk_iff (translation c) 1).mpr
    ⟨fun s => translation ((1 - s) • c), ?_, continuous_const, ?_, ?_⟩
  · have h : ContDiff ℝ ∞ fun s : ℝ => (1 - s) • c :=
      (contDiff_const.sub contDiff_id).smul contDiff_const
    exact contMDiff_snd.add (h.contMDiff.comp contMDiff_fst)
  · simp
  · refine FramedDiffeo.ext (Homeomorph.ext fun x => ?_) rfl
    change x + (1 - 1 : ℝ) • c = x
    simp

/-- The doubling is the map of a framed embedding whose homotopy of framings is not constant:
its matrix is `(1 + t) / 2`. -/
theorem exists_framedEmbedding_doubling (n : ℕ) :
    ∃ φ : FramedEmbedding (isTangentFraming_std n) (isTangentFraming_std n),
      φ.toFun = (fun x => (2 : ℝ) • x) ∧
        ∀ (t : unitInterval) (x v : EuclideanSpace ℝ (Fin n)),
          (φ.homotopy (t, x)).val v = ((1 + (t : ℝ)) / 2) • v := by
  obtain ⟨f, hf, hfa⟩ := exists_framedDiffeo_doubling n
  obtain ⟨φ, hφ, hφa⟩ := (exists_framedDiffeo_iff (toDiffeomorph f) f.homotopy).1 ⟨f, rfl, rfl⟩
  refine ⟨φ, hφ.trans (funext hf), fun t x v => ?_⟩
  rw [hφa]
  exact hfa t x v

/-- An open subset of `ℝⁿ`, framed by restriction, is framed-embedded in `ℝⁿ` by the inclusion
with the constant homotopy. -/
theorem exists_framedEmbedding_opens (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hU : IsTangentFraming (I := 𝓡 n) (M := U) fun p : U => stdFraming n p) :
    ∃ φ : FramedEmbedding hU (isTangentFraming_std n), φ.toFun = Subtype.val := by
  refine ⟨{ toFun := Subtype.val
            isSmoothEmbedding := IsSmoothEmbedding.of_opens U
            homotopy := ContinuousMap.const _ 1
            homotopy_zero := fun x v => ?_
            homotopy_one := fun _ => rfl }, rfl⟩
  change mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → EuclideanSpace ℝ (Fin n)) x v = v
  rw [mfderiv_opens_subtype_val]
  rfl

/-- The reflection of the line is the map of no framed embedding for the standard framing: it
pulls the framing back to its negative, which no homotopy of framings joins to the framing. -/
theorem not_exists_framedEmbedding_neg :
    ¬ ∃ φ : FramedEmbedding (isTangentFraming_std 1) (isTangentFraming_std 1),
      φ.toFun = fun x => -x := by
  rintro ⟨φ, hφ⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let g : unitInterval → ℝ := fun t => ((φ.homotopy (t, 0)).val e).ofLp 0
  have hg : Continuous g :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
      ((Units.continuous_val.comp (φ.homotopy.continuous.comp
        (continuous_id.prodMk continuous_const))).clm_apply continuous_const)
  have h0 : g 0 = -1 := by
    have h := φ.homotopy_zero 0 e
    rw [hφ] at h
    have h' : -((φ.homotopy (0, 0)).val e) = e := by
      rw [mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_fun_id] at h
      exact h
    have h'' := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp 0) h'
    simp [e] at h''
    linarith
  have h1 : g 1 = 1 := by simp [g, e, φ.homotopy_one 0]
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ Set.range g :=
    intermediate_value_univ (0 : unitInterval) 1 hg (by rw [h0, h1]; constructor <;> norm_num)
  have hzero : (φ.homotopy (t, 0)).val e = 0 := by
    ext i
    rw [Subsingleton.elim i 0]
    exact ht
  have hu : ((φ.homotopy (t, 0))⁻¹ * φ.homotopy (t, 0)).val e = e := by
    rw [inv_mul_cancel]
    rfl
  change (φ.homotopy (t, 0))⁻¹.val ((φ.homotopy (t, 0)).val e) = e at hu
  rw [hzero, map_zero] at hu
  simpa [e] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp 0) hu

/-- The map `x ↦ x + x |x|` of the line, which is once but not twice continuously differentiable, is
the map of no framed embedding for the standard framing: the maps are smooth. -/
theorem not_exists_framedEmbedding_of_class_C1 :
    ¬ ∃ φ : FramedEmbedding (isTangentFraming_std 1) (isTangentFraming_std 1),
      φ.toFun = fun x => (1 + |x 0|) • x := by
  rintro ⟨φ, hφ⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have h : ContDiff ℝ 2 φ.toFun := φ.isSmoothEmbedding.contMDiff.contDiff.of_le (by decide)
  have h1 : ContDiff ℝ 2 fun t : ℝ => φ.toFun (t • e) 0 - t :=
    (contDiff_euclidean.1 (h.comp (contDiff_id.smul contDiff_const)) 0).sub contDiff_id
  refine Real.not_contDiff_two_mul_abs ?_
  rw [show (fun t : ℝ => t * |t|) = fun t => φ.toFun (t • e) 0 - t from funext fun t => by
    simp [hφ, e]
    ring]
  exact h1

/-- The reflection of the line is the map of no framed diffeomorphism. -/
theorem not_exists_framedDiffeo_neg :
    ¬ ∃ φ : FramedDiffeo (isTangentFraming_std 1), ∀ x, φ.toHomeomorph x = -x := by
  rintro ⟨φ, hφ⟩
  obtain ⟨ψ, hψ, -⟩ := (exists_framedDiffeo_iff (toDiffeomorph φ) φ.homotopy).1 ⟨φ, rfl, rfl⟩
  exact not_exists_framedEmbedding_neg ⟨ψ, hψ.trans (funext hφ)⟩

end Euclidean

/-! ### Manifolds of dimension zero -/

section Points

attribute [local instance] ChartedSpace.ofDiscreteTopology

/-- A discrete space is a smooth manifold of dimension zero. -/
@[local instance]
theorem isManifold_point (X : Type) [TopologicalSpace X] [DiscreteTopology X] :
    IsManifold (𝓡 0) ∞ X :=
  IsManifold.of_discreteTopology _

/-- The framing of a manifold of dimension zero: the only one. -/
def pointFraming (X : Type) [TopologicalSpace X] [DiscreteTopology X] (x : X) :
    EuclideanSpace ℝ (Fin 0) ≃ₗ[ℝ] TangentSpace (𝓡 0) x :=
  LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0))

/-- The framing of a manifold of dimension zero is a framing. -/
theorem isTangentFraming_point (X : Type) [TopologicalSpace X]
    [DiscreteTopology X] : IsTangentFraming (pointFraming X) := by
  refine ⟨continuous_of_discreteTopology, ?_⟩
  have h : (fun x : TangentBundle (𝓡 0) X => (x.proj, (pointFraming X x.proj).symm x.2)) =
      fun x => (x.proj, (0 : EuclideanSpace ℝ (Fin 0))) :=
    funext fun x => Prod.ext rfl (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
  rw [h]
  exact (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 0))
    (TangentSpace (𝓡 0) (M := X))).prodMk continuous_const

/-- The swap of two points, with the constant homotopy, as a framed diffeomorphism. -/
def swap : FramedDiffeo (isTangentFraming_point Bool) where
  toHomeomorph :=
    { toFun := not
      invFun := not
      left_inv := Bool.not_not
      right_inv := Bool.not_not
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  homotopy := ContinuousMap.const _ 1
  smooth := contMDiff_of_discreteTopology
  smooth_symm := contMDiff_of_discreteTopology
  homotopy_zero := fun _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  homotopy_one := fun _ => rfl

/-- The swap of the two points is an involution in the group of framed diffeomorphisms. -/
theorem swap_mul_swap : swap * swap = 1 := by
  refine FramedDiffeo.ext (Homeomorph.ext fun x => ?_) (ContinuousMap.ext fun p => ?_)
  · change (!!x) = x
    exact Bool.not_not x
  · exact one_mul _

/-- The class of the swap is not the unit, because an isotopy moves no point of a discrete
manifold. -/
theorem mk_swap_ne_one :
    (QuotientGroup.mk swap : FramedMCG (isTangentFraming_point Bool)) ≠ 1 := by
  intro h
  obtain ⟨Φ, hs, -, h0, h1⟩ := (mk_eq_mk_iff swap 1).mp h
  have hc : Continuous fun t : ℝ => (Φ t).toHomeomorph true :=
    hs.continuous.comp (continuous_id.prodMk continuous_const)
  have hconst : (Φ 0).toHomeomorph true = (Φ 1).toHomeomorph true :=
    PreconnectedSpace.constant inferInstance hc
  rw [h0, h1] at hconst
  have hft : false = true := hconst
  exact Bool.false_ne_true hft

/-- The framed mapping class group of two points has exactly two elements. -/
theorem card_framedMCG_twoPoints : Nat.card (FramedMCG (isTangentFraming_point Bool)) = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨1, QuotientGroup.mk swap, mk_swap_ne_one.symm, ?_⟩
  refine Set.eq_univ_iff_forall.2 fun q => ?_
  induction q using QuotientGroup.induction_on with
  | H f =>
    have hh : ∀ g g' : FramedDiffeo (isTangentFraming_point Bool),
        g.toHomeomorph = g'.toHomeomorph → g = g' := fun g g' h =>
      FramedDiffeo.ext h (ContinuousMap.ext fun p => Units.ext (ContinuousLinearMap.ext fun v =>
        Subsingleton.elim _ _))
    rcases Bool.eq_false_or_eq_true (f.toHomeomorph true) with h | h
    · left
      have hf : f = 1 := hh f 1 (Homeomorph.ext fun x => by
        cases x
        · have hne : f.toHomeomorph false ≠ f.toHomeomorph true :=
            f.toHomeomorph.injective.ne Bool.false_ne_true
          rw [h] at hne
          change f.toHomeomorph false = false
          cases hx : f.toHomeomorph false <;> simp_all
        · exact h)
      rw [hf]
      rfl
    · right
      have hf : f = swap := hh f swap (Homeomorph.ext fun x => by
        cases x
        · have hne : f.toHomeomorph false ≠ f.toHomeomorph true :=
            f.toHomeomorph.injective.ne Bool.false_ne_true
          rw [h] at hne
          change f.toHomeomorph false = true
          cases hx : f.toHomeomorph false <;> simp_all
        · exact h)
      rw [hf]
      rfl

/-- The framed mapping class group of one point is trivial. -/
theorem subsingleton_framedMCG_point : Subsingleton (FramedMCG (isTangentFraming_point Unit)) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientGroup.induction_on with
  | H f =>
    induction b using QuotientGroup.induction_on with
    | H g =>
      have : f = g := FramedDiffeo.ext (Homeomorph.ext fun _ => Subsingleton.elim _ _)
        (ContinuousMap.ext fun p => Units.ext (ContinuousLinearMap.ext fun v =>
          Subsingleton.elim _ _))
      rw [this]

/-- Two points are framed-embedded in no single point. -/
theorem not_nonempty_framedEmbedding_twoPoints :
    ¬ Nonempty (FramedEmbedding (isTangentFraming_point Bool) (isTangentFraming_point Unit)) := by
  rintro ⟨φ⟩
  exact Bool.false_ne_true (φ.isSmoothEmbedding.isEmbedding.injective (Subsingleton.elim _ _))

end Points

/-! ### The torus -/

section Torus

open Complex (exp)

/-- The coordinate framing of the torus `ℝ²/ℤ²`. -/
def torusFraming (q : FlatTorus 2) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) q :=
  LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))

/-- The coordinate framing is a framing. -/
theorem isTangentFraming_torus : IsTangentFraming torusFraming :=
  isTangentFraming_refl_flatTorus 2

/-- The plane as the complex numbers. -/
def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- Multiplication by a complex number, as a linear map of the plane. -/
def mulPlane (z : ℂ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    ((ContinuousLinearMap.mul ℝ ℂ z).comp (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))

theorem planeEquiv_mulPlane (z : ℂ) (v : EuclideanSpace ℝ (Fin 2)) :
    planeEquiv (mulPlane z v) = z * planeEquiv v :=
  planeEquiv.apply_symm_apply _

theorem mulPlane_mul (z w : ℂ) : mulPlane z * mulPlane w = mulPlane (z * w) := by
  refine ContinuousLinearMap.ext fun v => planeEquiv.injective ?_
  change planeEquiv (mulPlane z (mulPlane w v)) = _
  rw [planeEquiv_mulPlane, planeEquiv_mulPlane, planeEquiv_mulPlane, mul_assoc]

theorem mulPlane_one : mulPlane 1 = 1 := by
  refine ContinuousLinearMap.ext fun v => planeEquiv.injective ?_
  rw [planeEquiv_mulPlane, one_mul]
  rfl

theorem continuous_mulPlane : Continuous mulPlane :=
  continuous_const.clm_comp
    ((ContinuousLinearMap.mul ℝ ℂ).continuous.clm_comp continuous_const)

/-- The rotation of the plane through `2 π t`, as a linear automorphism. -/
def turn (t : ℝ) : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ where
  val := mulPlane (exp (2 * Real.pi * t * Complex.I))
  inv := mulPlane (exp (-(2 * Real.pi * t * Complex.I)))
  val_inv := by
    rw [mulPlane_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mulPlane_one]
  inv_val := by
    rw [mulPlane_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mulPlane_one]

theorem turn_zero : turn 0 = 1 :=
  Units.ext (by simp [turn, mulPlane_one])

theorem turn_one : turn 1 = 1 :=
  Units.ext (by simp [turn, mulPlane_one, Complex.exp_two_pi_mul_I])

/-- The identity of the torus with the homotopy of framings that turns the frames once
round. -/
def twist : FramedDiffeo isTangentFraming_torus where
  toHomeomorph := 1
  homotopy := ⟨fun p => turn p.1, by
    have h : Continuous fun p : unitInterval × FlatTorus 2 =>
        (2 * Real.pi * ((p.1 : ℝ) : ℂ) * Complex.I) := by fun_prop
    exact Units.continuous_iff.mpr ⟨continuous_mulPlane.comp (Complex.continuous_exp.comp h),
      continuous_mulPlane.comp (Complex.continuous_exp.comp h.neg)⟩⟩
  smooth := contMDiff_id
  smooth_symm := contMDiff_id
  homotopy_zero := fun x v => by
    change mfderiv (𝓡 2) (𝓡 2) id x ((turn ((0 : unitInterval) : ℝ)).val v) = v
    rw [Set.Icc.coe_zero, turn_zero, mfderiv_id]
    rfl
  homotopy_one := fun x => by
    change turn ((1 : unitInterval) : ℝ) = 1
    rw [Set.Icc.coe_one, turn_one]

/-- An integer-valued continuous function of one real variable is constant. -/
theorem eq_of_integerValued {f : ℝ → ℝ} (hf : Continuous f) (hint : ∀ s, ∃ k : ℤ, f s = k)
    (s t : ℝ) : f s = f t := by
  choose k hk using hint
  have hk' : Continuous k :=
    Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 (hf.congr hk)
  rw [hk s, hk t, PreconnectedSpace.constant inferInstance hk']

/-- Two continuous logarithms of one function of a real variable differ by a constant. -/
theorem sub_eq_of_exp_eq {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s, exp (f s) = exp (g s)) (s t : ℝ) : f s - g s = f t - g t := by
  choose k hk using fun u => Complex.exp_eq_exp_iff_exists_int.1 (h u)
  have hi : ∀ u, (f u - g u).im / (2 * Real.pi) = k u := fun u => by
    rw [hk u]
    simp [Real.pi_ne_zero]
  have hc : Continuous fun u => (f u - g u).im / (2 * Real.pi) :=
    (Complex.continuous_im.comp (hf.sub hg)).div_const _
  have he : (k s : ℝ) = k t := by
    rw [← hi s, ← hi t]
    exact eq_of_integerValued hc (fun u => ⟨k u, hi u⟩) s t
  rw [hk s, hk t, Int.cast_inj.1 he]
  ring

/-- A continuous nowhere zero function of two real variables has a continuous logarithm. -/
theorem exists_log {g : ℝ × ℝ → ℂ} (hg : Continuous g) (h0 : ∀ p, g p ≠ 0) :
    ∃ l : ℝ × ℝ → ℂ, Continuous l ∧ ∀ p, exp (l p) = g p := by
  obtain ⟨l, ⟨-, hl⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨g, hg⟩ (a₀ := (0, 0)) (Complex.exp_log (h0 (0, 0))) h0
  exact ⟨l, l.continuous, fun p => congrFun hl p⟩

/-- The `i`-th coordinate character of the torus, with values in the unit circle. -/
def character (i : Fin 2) (q : FlatTorus 2) : ℂ :=
  (AddCircle.toCircle (q i) : ℂ)

theorem character_proj (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    character i (FlatTorus.proj z) = exp ((2 * Real.pi * z i : ℝ) * Complex.I) := by
  change ((AddCircle.toCircle ((z i : ℝ) : AddCircle (1 : ℝ))) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]

theorem eq_of_character_eq {p q : FlatTorus 2} (h : ∀ i, character i p = character i q) :
    p = q :=
  funext fun i => AddCircle.injective_toCircle one_ne_zero (Subtype.ext (h i))

/-- The derivative of a coordinate character along a differentiable curve of the torus. -/
theorem hasDerivAt_character {c : ℝ → FlatTorus 2} {h : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) c h)
    (hw : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c h (1 : ℝ) = w) (i : Fin 2) :
    HasDerivAt (fun u => character i (c u))
      ((2 * Real.pi * w i : ℝ) * Complex.I * character i (c h)) h := by
  obtain ⟨z, hz⟩ := FlatTorus.proj_surjective (c h)
  have hcomp : (character i ∘ FlatTorus.proj) =
      fun y : EuclideanSpace ℝ (Fin 2) => exp ((2 * Real.pi * y i : ℝ) * Complex.I) :=
    funext (character_proj i)
  have hsmooth : ContDiff ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 2) => exp ((2 * Real.pi * y i : ℝ) * Complex.I)) :=
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)).mul contDiff_const).cexp
  have hloc := FlatTorus.isLocalDiffeomorph_proj (d := 2) ∞ z
  have hχ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (character i) (c h) := by
    rw [← hz]
    obtain ⟨Φ, hzΦ, hΦ⟩ := hloc
    have hev : character i =ᶠ[nhds (FlatTorus.proj z)]
        (fun y : EuclideanSpace ℝ (Fin 2) =>
          exp ((2 * Real.pi * y i : ℝ) * Complex.I)) ∘ Φ.symm := by
      have hmem : FlatTorus.proj z ∈ Φ.target := by
        rw [hΦ hzΦ]
        exact Φ.map_source hzΦ
      filter_upwards [Φ.open_target.mem_nhds hmem] with q hq
      rw [← hcomp]
      change character i q = character i (FlatTorus.proj (Φ.invFun q))
      exact congrArg (character i) ((Φ.right_inv hq).symm.trans (hΦ (Φ.map_target hq)).symm)
    refine (((hsmooth.contMDiff (Φ.symm (FlatTorus.proj z))).comp (FlatTorus.proj z) ?_
      ).congr_of_eventuallyEq hev).mdifferentiableAt (by simp)
    refine (Φ.contMDiffOn_invFun).contMDiffAt (Φ.open_target.mem_nhds ?_)
    rw [hΦ hzΦ]
    exact Φ.map_source hzΦ
  have hd : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (character i) (c h) w =
      (((2 * Real.pi * w i : ℝ) : ℂ) * Complex.I * character i (c h) : ℂ) := by
    have h1 := mfderiv_comp z (hz ▸ hχ)
      ((FlatTorus.contMDiff_proj ∞ z).mdifferentiableAt (by simp))
    rw [hcomp, FlatTorus.mfderiv_proj, hz, mfderiv_eq_fderiv] at h1
    have h2 := DFunLike.congr_fun h1 w
    refine h2.symm.trans ?_
    have hl : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) => ((2 * Real.pi * y i : ℝ) : ℂ) * Complex.I)
        (Complex.I • Complex.ofRealCLM.comp ((2 * Real.pi) • EuclideanSpace.proj (𝕜 := ℝ) i))
        z :=
      (Complex.ofRealCLM.comp ((2 * Real.pi) • EuclideanSpace.proj (𝕜 := ℝ) i)).hasFDerivAt
        |>.mul_const Complex.I
    rw [hl.cexp.fderiv, ← hz, character_proj]
    change exp (((2 * Real.pi * z i : ℝ) : ℂ) * Complex.I) *
      (Complex.I * ((2 * Real.pi * w i : ℝ) : ℂ)) = _
    ring
  have hmain := (hχ.comp h hc).hasMFDerivAt
  rw [mfderiv_comp h hχ hc] at hmain
  let D : ℝ →L[ℝ] ℂ :=
    (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (character i) (c h)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c h)
  have hF : HasFDerivAt (character i ∘ c) D h := hasMFDerivAt_iff_hasFDerivAt.1 hmain
  have hD : HasDerivAt (fun u => character i (c u)) (D 1) h := hF.hasDerivAt
  refine hD.congr_deriv ?_
  change mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (character i) (c h) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c h (1 : ℝ)) = _
  rw [hw]
  exact hd

/-- The loop in the torus through the origin in the first coordinate direction. -/
def axis (h : ℝ) : FlatTorus 2 :=
  FlatTorus.proj (h • EuclideanSpace.single 0 1)

/-- Where the differential of the stage `s` of a family of framed diffeomorphisms sends the
first coordinate vector at the point `axis h`: the inverse of the matrix of its homotopy at time
`0`, applied to that vector. -/
def axisVelocity (Φ : ℝ → FramedDiffeo isTangentFraming_torus) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ((Φ p.1).homotopy (0, axis p.2))⁻¹.val (EuclideanSpace.single 0 1)

theorem continuous_axis : Continuous axis :=
  FlatTorus.continuous_proj.comp (continuous_id.smul continuous_const)

theorem axisVelocity_ne_zero (Φ : ℝ → FramedDiffeo isTangentFraming_torus) (p : ℝ × ℝ) :
    axisVelocity Φ p ≠ 0 := fun hp => by
  have h : ((Φ p.1).homotopy (0, axis p.2)).val (axisVelocity Φ p) =
      EuclideanSpace.single 0 1 := by
    change ((Φ p.1).homotopy (0, axis p.2) * ((Φ p.1).homotopy (0, axis p.2))⁻¹).val
      (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1
    rw [mul_inv_cancel]
    rfl
  rw [hp, map_zero] at h
  simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w.ofLp 0) h

theorem continuous_axisVelocity (Φ : ℝ → FramedDiffeo isTangentFraming_torus)
    (hc : Continuous fun p : ℝ × unitInterval × FlatTorus 2 => (Φ p.1).homotopy p.2) :
    Continuous (axisVelocity Φ) :=
  (Units.continuous_val.comp (hc.comp (continuous_fst.prodMk
    (continuous_const.prodMk (continuous_axis.comp continuous_snd)))).inv).clm_apply
    continuous_const

theorem axis_curve (f : FramedDiffeo isTangentFraming_torus) (u : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun u => f.toHomeomorph (axis u)) u ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u => f.toHomeomorph (axis u)) u (1 : ℝ) =
        (f.homotopy (0, axis u))⁻¹.val (EuclideanSpace.single 0 1) := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he
  have hl : HasFDerivAt (fun t : ℝ => t • e) ((1 : ℝ →L[ℝ] ℝ).smulRight e) u :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight e).hasFDerivAt
  have hp : MDifferentiableAt (𝓡 2) (𝓡 2)
      (FlatTorus.proj : EuclideanSpace ℝ (Fin 2) → FlatTorus 2) (u • e) :=
    (FlatTorus.contMDiff_proj ∞ _).mdifferentiableAt (by simp)
  have hlm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => t • e) u :=
    hl.differentiableAt.mdifferentiableAt
  have hax : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) axis u := hp.comp u hlm
  have hax' : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) axis u (1 : ℝ) = e := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (FlatTorus.proj ∘ fun t : ℝ => t • e) u (1 : ℝ) = e
    rw [mfderiv_comp u hp hlm, FlatTorus.mfderiv_proj, mfderiv_eq_fderiv, hl.fderiv]
    exact one_smul ℝ e
  have hf : MDifferentiableAt (𝓡 2) (𝓡 2) f.toHomeomorph (axis u) :=
    f.smooth.mdifferentiable (by simp) _
  refine ⟨hf.comp u hax, ?_⟩
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (f.toHomeomorph ∘ axis) u (1 : ℝ) = _
  rw [mfderiv_comp u hf hax]
  change mfderiv (𝓡 2) (𝓡 2) f.toHomeomorph (axis u)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) axis u (1 : ℝ)) = _
  rw [hax']
  have h0 := f.homotopy_zero (axis u) ((f.homotopy (0, axis u))⁻¹.val e)
  have hmul : (f.homotopy (0, axis u)).val ((f.homotopy (0, axis u))⁻¹.val e) = e := by
    change (f.homotopy (0, axis u) * (f.homotopy (0, axis u))⁻¹).val e = e
    rw [mul_inv_cancel]
    rfl
  rw [hmul] at h0
  exact h0

/-- The image of the loop `axis` under a stage of the family is its starting point moved by
the integral of the velocity, read through the characters. -/
theorem character_axis (Φ : ℝ → FramedDiffeo isTangentFraming_torus)
    (hc : Continuous fun p : ℝ × unitInterval × FlatTorus 2 => (Φ p.1).homotopy p.2)
    (s h : ℝ) (i : Fin 2) :
    character i ((Φ s).toHomeomorph (axis h)) =
      exp ((2 * Real.pi * (h • ∫ u in (0 : ℝ)..1, axisVelocity Φ (s, h * u)) i : ℝ) *
          Complex.I) *
        character i ((Φ s).toHomeomorph (axis 0)) := by
  have hv : Continuous fun u => axisVelocity Φ (s, u) :=
    (continuous_axisVelocity Φ hc).comp (continuous_const.prodMk continuous_id)
  have hvi : Continuous fun u => (axisVelocity Φ (s, u)) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv
  let G : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, (axisVelocity Φ (s, r)) i
  have hGd : ∀ u, HasDerivAt G ((axisVelocity Φ (s, u)) i) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hvi.intervalIntegrable _ _)
      (hvi.stronglyMeasurableAtFilter _ _) hvi.continuousAt
  let K : ℝ → ℂ := fun u =>
    exp (-((2 * Real.pi * G u : ℝ) * Complex.I)) * character i ((Φ s).toHomeomorph (axis u))
  have hK : ∀ u, HasDerivAt K 0 u := fun u => by
    have ha : HasDerivAt (fun u => exp (-((2 * Real.pi * G u : ℝ) * Complex.I)))
        (exp (-((2 * Real.pi * G u : ℝ) * Complex.I)) *
          -((2 * Real.pi * (axisVelocity Φ (s, u)) i : ℝ) * Complex.I)) u :=
      (((hGd u).const_mul _).ofReal_comp.mul_const Complex.I).neg.cexp
    refine (ha.mul (hasDerivAt_character (c := fun u => (Φ s).toHomeomorph (axis u))
      (axis_curve (Φ s) u).1 (axis_curve (Φ s) u).2 i)).congr_deriv ?_
    change _ + _ * (((2 * Real.pi * (axisVelocity Φ (s, u)) i : ℝ) : ℂ) * Complex.I *
      character i ((Φ s).toHomeomorph (axis u))) = 0
    ring
  have hK' := is_const_of_deriv_eq_zero (fun u => (hK u).differentiableAt)
    (fun u => (hK u).deriv) h 0
  have hGh : G h = (h • ∫ u in (0 : ℝ)..1, axisVelocity Φ (s, h * u)) i := by
    rw [intervalIntegral.smul_integral_comp_mul_left (fun u => axisVelocity Φ (s, u)) h,
      mul_zero, mul_one]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
      (hv.intervalIntegrable 0 h)
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  simp only [K, hGh, hG0, mul_zero, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
    one_mul] at hK'
  rw [← hK', ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- A family of framed diffeomorphisms of the torus that is the identity at time `1`: the
velocity of the image of the loop `axis` at its starting point is joined, through vectors
that are never zero, to the first coordinate vector. -/
theorem exists_homotopy_of_isotopy (Φ : ℝ → FramedDiffeo isTangentFraming_torus)
    (hc : Continuous fun p : ℝ × unitInterval × FlatTorus 2 => (Φ p.1).homotopy p.2)
    (h1 : Φ 1 = 1) :
    ∃ L : ℝ × ℝ → EuclideanSpace ℝ (Fin 2), Continuous L ∧ (∀ p, L p ≠ 0) ∧
      (∀ s, L (s, 0) = ((Φ s).homotopy (0, axis 0))⁻¹.val (EuclideanSpace.single 0 1)) ∧
      (∀ s, L (s, 1) = EuclideanSpace.single 0 1) ∧
      ∀ s, (∀ q, (Φ s).homotopy (0, q) = 1) → ∀ h, L (s, h) = EuclideanSpace.single 0 1 := by
  let L : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun s h =>
    ∫ u in (0 : ℝ)..1, axisVelocity Φ (s, h * u)
  have hL : Continuous fun p : ℝ × ℝ => L p.1 p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) u => axisVelocity Φ (p.1, p.2 * u))
      ((continuous_axisVelocity Φ hc).comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).mul continuous_snd))) 0 1
  have haxis1 : axis 1 = axis 0 := by
    have := FlatTorus.proj_add_single_one (0 : EuclideanSpace ℝ (Fin 2)) 0
    simpa [axis] using this
  have hone : ∀ s, (∀ q, (Φ s).homotopy (0, q) = 1) →
      ∀ h, L s h = EuclideanSpace.single 0 1 := fun s hs h => by
    simp [L, axisVelocity, hs]
  have h1' : ∀ q, (Φ 1).homotopy (0, q) = 1 := fun q => by rw [h1]; rfl
  have hint : ∀ (i : Fin 2) (s : ℝ), ∃ k : ℤ, (L s 1) i = k := fun i s => by
    have h := character_axis Φ hc s 1 i
    rw [haxis1, one_smul] at h
    have hne : character i ((Φ s).toHomeomorph (axis 0)) ≠ 0 := Circle.coe_ne_zero _
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 ((mul_eq_right₀ hne).1 h.symm)
    refine ⟨k, ?_⟩
    have hk' := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, add_zero, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at hk'
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (hk'.trans (mul_comm _ _))
  have hL1 : ∀ s, L s 1 = EuclideanSpace.single 0 1 := by
    intro s
    ext i
    have hcont : Continuous fun s => (L s 1) i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (hL.comp (continuous_id.prodMk continuous_const))
    rw [eq_of_integerValued hcont (hint i) s 1, hone 1 h1' 1]
  have hclamp : Continuous fun p : ℝ × ℝ => (p.1, (projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp
      ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))
  refine ⟨(fun p : ℝ × ℝ => L p.1 p.2) ∘
      fun p : ℝ × ℝ => (p.1, (projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ)),
    hL.comp hclamp, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, h⟩ hzero
    obtain ⟨hl, hr⟩ := (projIcc (0 : ℝ) 1 zero_le_one h).2
    change L s (projIcc (0 : ℝ) 1 zero_le_one h : ℝ) = 0 at hzero
    generalize (projIcc (0 : ℝ) 1 zero_le_one h : ℝ) = r at hzero hl hr
    rcases hl.eq_or_lt with hr0 | hr0
    · have h0 : L s r = axisVelocity Φ (s, 0) := by simp [L, ← hr0]
      exact axisVelocity_ne_zero Φ (s, 0) (h0.symm.trans hzero)
    rcases hr.eq_or_lt with hr1 | hr1
    · rw [hr1, hL1] at hzero
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w.ofLp 0) hzero
    · have hsame : axis r = axis 0 := by
        refine (Φ s).toHomeomorph.injective (eq_of_character_eq fun i => ?_)
        rw [character_axis Φ hc s r i, show (∫ u in (0 : ℝ)..1, axisVelocity Φ (s, r * u)) = 0
          from hzero]
        simp
      obtain ⟨k, hk⟩ := FlatTorus.proj_eq_proj_iff.1 hsame 0
      simp at hk
      have hk0 : (k : ℝ) < 0 := by linarith
      have hk1 : (-1 : ℝ) < k := by linarith
      norm_cast at hk0 hk1
      omega
  · intro s
    simp [L, axisVelocity]
  · intro s
    simpa using hL1 s
  · intro s hs h
    exact hone s hs _

/-- On the torus, the identity with the homotopy of framings that turns the frames once round
is not isotopic to the identity through framed diffeomorphisms. -/
theorem mk_twist_ne_one :
    (QuotientGroup.mk twist : FramedMCG isTangentFraming_torus) ≠ 1 := by
  intro h
  obtain ⟨Φ, -, hc, h0, h1⟩ := (mk_eq_mk_iff twist 1).mp h
  obtain ⟨L, hL, hL0, hLs, hL1, hLe⟩ := exists_homotopy_of_isotopy Φ hc h1
  have he1 : planeEquiv (EuclideanSpace.single 0 1) = 1 := by
    apply Complex.ext <;> simp [planeEquiv]
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  let B : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
    ((Φ p.1).homotopy (P p.2, axis 0))⁻¹.val (EuclideanSpace.single 0 1)
  have hB : Continuous B :=
    (Units.continuous_val.comp (hc.comp (continuous_fst.prodMk
      ((continuous_projIcc.comp continuous_snd).prodMk continuous_const))).inv).clm_apply
      continuous_const
  have hB0 : ∀ p, B p ≠ 0 := fun p hp => by
    have h' : ((Φ p.1).homotopy (P p.2, axis 0)).val (B p) = EuclideanSpace.single 0 1 := by
      change ((Φ p.1).homotopy (P p.2, axis 0) * ((Φ p.1).homotopy (P p.2, axis 0))⁻¹).val
        (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1
      rw [mul_inv_cancel]
      rfl
    rw [hp, map_zero] at h'
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w.ofLp 0) h'
  obtain ⟨lb, hlb, hlb'⟩ := exists_log (planeEquiv.continuous.comp hB)
    (fun p => planeEquiv.map_ne_zero_iff.2 (hB0 p))
  obtain ⟨ll, hll, hll'⟩ := exists_log (planeEquiv.continuous.comp hL)
    (fun p => planeEquiv.map_ne_zero_iff.2 (hL0 p))
  simp only [Function.comp_apply] at hlb' hll'
  -- on the edge `t = 0` the two families agree
  have hP0 : P 0 = 0 := projIcc_left _
  have hP1 : P 1 = 1 := projIcc_right _
  have bottom : lb (0, 0) - ll (0, 0) = lb (1, 0) - ll (1, 0) :=
    sub_eq_of_exp_eq (f := fun s => lb (s, 0)) (g := fun s => ll (s, 0))
      (hlb.comp (continuous_id.prodMk continuous_const))
      (hll.comp (continuous_id.prodMk continuous_const))
      (fun s => by simp [hlb', hll', B, hP0, hLs]) 0 1
  -- along the other edges both are constant, except the frames turned once round at `s = 0`
  have bTop : lb (0, 1) = lb (1, 1) := by
    have := sub_eq_of_exp_eq (f := fun s => lb (s, 1))
      (hlb.comp (continuous_id.prodMk continuous_const))
      (g := fun _ => 0) continuous_const
      (fun s => by simp [hlb', B, hP1, (Φ s).homotopy_one, he1]) 0 1
    simpa using this
  have lTop : ll (0, 1) = ll (1, 1) := by
    have := sub_eq_of_exp_eq (f := fun s => ll (s, 1))
      (hll.comp (continuous_id.prodMk continuous_const))
      (g := fun _ => 0) continuous_const (fun s => by simp [hll', hL1, he1]) 0 1
    simpa using this
  have bRight : lb (1, 0) = lb (1, 1) := by
    have := sub_eq_of_exp_eq (f := fun t => lb (1, t))
      (hlb.comp (continuous_const.prodMk continuous_id))
      (g := fun _ => 0) continuous_const (fun t => by simp [hlb', B, h1, he1]) 0 1
    simpa using this
  have lRight : ll (1, 0) = ll (1, 1) := by
    have := sub_eq_of_exp_eq (f := fun t => ll (1, t))
      (hll.comp (continuous_const.prodMk continuous_id))
      (g := fun _ => 0) continuous_const
      (fun t => by simp [hll', hLe 1 (fun q => by rw [h1]; rfl), he1]) 0 1
    simpa using this
  have lLeft : ll (0, 0) = ll (0, 1) := by
    have hq : ∀ q : FlatTorus 2, (Φ 0).homotopy (0, q) = 1 := fun q => by
      rw [h0]
      change turn ((0 : unitInterval) : ℝ) = 1
      rw [Set.Icc.coe_zero, turn_zero]
    have := sub_eq_of_exp_eq (f := fun t => ll (0, t))
      (hll.comp (continuous_const.prodMk continuous_id))
      (g := fun _ => 0) continuous_const (fun t => by simp [hll', hLe 0 hq, he1]) 0 1
    simpa using this
  have bLeft : lb (0, 0) = lb (0, 1) + 2 * Real.pi * Complex.I := by
    have hcont : Continuous fun t => -(2 * Real.pi * ((P t : ℝ) : ℂ) * Complex.I) := by
      have : Continuous P := continuous_projIcc
      fun_prop
    have := sub_eq_of_exp_eq (f := fun t => lb (0, t))
      (hlb.comp (continuous_const.prodMk continuous_id)) hcont
      (fun t => by
        simp only [hlb', B, h0]
        change planeEquiv (mulPlane (exp (-(2 * Real.pi * ((P t : ℝ) : ℂ) * Complex.I))) _) = _
        rw [planeEquiv_mulPlane, he1, mul_one]) 0 1
    simp [hP0, hP1] at this
    linear_combination this
  have hzero : (2 * Real.pi * Complex.I : ℂ) = 0 := by
    linear_combination bottom - bLeft + lLeft - bTop + lTop + bRight - lRight
  simp [Real.pi_ne_zero] at hzero

/-- Forgetting the homotopies of framings is not injective: on the torus the identity carries
two different framed mapping classes. -/
theorem exists_ne_one_of_toHomeomorph_eq_one :
    ∃ f : FramedDiffeo isTangentFraming_torus,
      f.toHomeomorph = 1 ∧ (QuotientGroup.mk f : FramedMCG isTangentFraming_torus) ≠ 1 :=
  ⟨twist, rfl, mk_twist_ne_one⟩

end Torus

end

end FramedMappingClassGroupSanity

end Manifold
