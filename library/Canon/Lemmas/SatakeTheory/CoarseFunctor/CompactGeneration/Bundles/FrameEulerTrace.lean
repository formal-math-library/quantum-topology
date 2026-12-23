/-
The trace of an infinitesimal automorphism in a frame of an associated bundle.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EulerTrace
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.FrameTrace

/-!
# The trace in a frame

Let a twist of an associated bundle of a family of torsors on a curve have no first cohomology, and
take a frame of its sections. Then the trace of the matrix of an element of the Atiyah algebra over
an infinitesimal automorphism at a point is there the Euler trace of the automorphism.

## Main results

* `SatakeTheory.CoarseFunctor.IsMatrixOf.apply_trace`
* `SatakeTheory.CoarseFunctor.apply_frameTrace`: the trace form of the frame at the point.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

open FamilyDerivation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}

/-- Over the ground field the scaling of pairs of sections is that of the vector space. -/
theorem baseSMul_eq_smul {F : TwoChartTorsor H C k} (r : k) (x : F.P₀.rows c × F.P₁.rows c) :
    F.baseSMul c r x = r • x :=
  Prod.ext (algebraMap_smul (k ⊗[k] C.A₀) r x.1) (algebraMap_smul (k ⊗[k] C.A₁) r x.2)

/-- A frame of the sections of a torsor over a field is a basis. -/
theorem exists_basis_of_isFrame {F : TwoChartTorsor H C k} {w : Fin a → F.P₀.rows c × F.P₁.rows c}
    (hw : F.IsFrame c m w) :
    ∃ b : Module.Basis (Fin a) k (F.sections c m), ∀ i, (b i).1 = w i := by
  let f : (Fin a → k) →ₗ[k] F.sections c m :=
    Fintype.linearCombination k fun i ↦ ⟨w i, hw.mem i⟩
  have hf : ∀ r, (f r).1 = ∑ i, F.baseSMul c (r i) (w i) := fun r ↦ by
    simp [f, Fintype.linearCombination_apply, baseSMul_eq_smul]
  have hbij : Function.Bijective f := by
    refine ⟨fun r r' h ↦ ?_, fun x ↦ ?_⟩
    · exact (hw.existsUnique (f r').1 (f r').2).unique ((hf r).symm.trans (congrArg Subtype.val h))
        (hf r').symm
    · obtain ⟨r, hr, -⟩ := hw.existsUnique x.1 x.2
      exact ⟨r, Subtype.ext ((hf r).trans hr)⟩
  refine ⟨(Pi.basisFun k (Fin a)).map (LinearEquiv.ofBijective f hbij), fun i ↦ ?_⟩
  simp [f, Fintype.linearCombination_apply_single]

variable {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
  {F : TwoChartTorsor H C k} {z : R →ₐ[k] k}

/-- **The trace in a frame** of an element of the Atiyah algebra over an infinitesimal automorphism
is, at the point, the Euler trace of the automorphism. -/
theorem IsMatrixOf.apply_trace {v : Fin a → T.P₀.rows c × T.P₁.rows c} {x : Atiyah T}
    {N : Matrix (Fin a) (Fin a) R} (hN : IsMatrixOf v x N) (hc : FDComod.IsComatrix (k := k) c)
    {h : TwoChartTorsor.Hom z T F} (hT : Function.Surjective (T.cech c m)) (hv : T.IsFrame c m v)
    {s : Atiyah F} (hx : ofSource h x = ofTarget h s) : z N.trace = s.eulerTrace c m := by
  obtain ⟨b, hb⟩ := exists_basis_of_isFrame (h.isFrame hc hT hv)
  have hsub : Subsingleton (F.P.rows c ⧸ LinearMap.range (F.cech c m)) :=
    Submodule.Quotient.subsingleton_iff.2
      (LinearMap.range_eq_top.2 (h.surjective_cech hc hT))
  have hon (i : Fin a) : s.onSections c m (b i) = ∑ j, z (N i j) • b j := Subtype.ext <| by
    calc s.mapPair (b i).1 = (ofTarget h s).mapPair (v i) := by rw [hb]; rfl
      _ = h.mapPair (x.mapPair (v i)) := by rw [← hx]; rfl
      _ = ∑ j, z (N i j) • (b j).1 := by
        rw [hN, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [h.mapPair_baseSMul, baseSMul_eq_smul, hb]
        rfl
      _ = _ := by simp
  have h₁ : LinearMap.trace k _ (s.onH1 c m) = 0 :=
    (congrArg _ (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)).trans (map_zero _)
  have h₂ : LinearMap.trace k _ (s.onSections c m) = ∑ i, z (N i i) := by
    refine (LinearMap.trace_eq_matrix_trace k b _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hon]
    simp [Finsupp.single_apply]
  exact (map_sum z _ _).trans ((congrArg₂ (· - ·) h₂ h₁).trans (sub_zero _)).symm

/-- **The trace form of a frame at a point** is the Euler trace. -/
theorem apply_frameTrace (hc : FDComod.IsComatrix (k := k) c) {h : TwoChartTorsor.Hom z T F}
    (hT : Function.Surjective (T.cech c m)) {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hv : T.IsFrame c m v) {x : Atiyah T} {s : Atiyah F} (hx : ofSource h x = ofTarget h s) :
    z ((frameTrace hv).1 x) = s.eulerTrace c m := by
  obtain ⟨N, hN⟩ := exists_isMatrixOf hv x
  exact (congrArg z (hN.trace_eq hv)).symm.trans (hN.apply_trace hc hT hv hx)

end SatakeTheory.CoarseFunctor
