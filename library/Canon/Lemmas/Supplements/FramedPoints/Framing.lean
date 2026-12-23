import Canon.Bordism.Higher.LinearAction
import Canon.Lemmas.Bordism.Higher.FrameCovector
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Framings of objects of the bordism categories as families of matrices

An object of the `n`-dimensional bordisms cut in `n` directions lies over its box without folds.
Its tangent vectors are given by their box coordinates, so a framing is a continuous family of
invertible matrices.

## Main definitions and results

* `Supplements.FramedPoints.finite_fibre`: an object has finitely many points over each place.
* `Supplements.FramedPoints.framed`: the family of objects framed by matrices.
* `Supplements.FramedPoints.exists_framed`: every framing is one.
-/

open Bundle Filter Matrix Topology

noncomputable section

namespace Supplements.FramedPoints

open HigherBord

variable {r n l : ℕ}

/-- A continuous family of invertible matrices is a continuous map to the general linear group. -/
theorem continuous_unit {Z : Type*} [TopologicalSpace Z] {A : Z → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (h : ∀ z, IsUnit (A z)) : Continuous fun z => (h z).unit := by
  refine Units.continuous_iff.2 ⟨hA, continuous_iff_continuousAt.2 fun z => ?_⟩
  refine ContinuousAt.congr (f := fun z => (A z)⁻¹)
    (ContinuousAt.comp (continuousAt_matrix_inv _ ?_) hA.continuousAt) (.of_forall fun z => by simp)
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).1 (h z)).ne_zero

variable [NeZero n]

/-- Vertical tangent vectors of a family of objects are given by their box coordinates. -/
def boxEquiv (τ : PBordSimplex r n n (fun _ => 0) l) (x : τ.M) :
    verticalSpace τ.M (x : Total r n l) ≃ₗ[ℝ] (Fin n → ℝ) :=
  let f : verticalSpace τ.M (x : Total r n l) →ₗ[ℝ] (Fin n → ℝ) :=
    (LinearMap.snd ℝ _ _).comp (Submodule.subtype _)
  have hf : Function.Surjective f := fun w => by
    have hb := τ.subset_box x x.2 0
    obtain ⟨hx, c, F, -, hF, -, hsurj⟩ := τ.cut_submersive 0 0 x x.2 hb.1.le hb.2.le
    obtain ⟨e, he, h1⟩ := hsurj (fun j => w j.1, 0) ⟨trivial, zero_mem _⟩
    have h2 : ((e.1, e.2.1, 0) : Ambient r n l) = e :=
      Prod.ext rfl (Prod.ext rfl (congrArg Prod.snd h1).symm)
    refine ⟨⟨(e.1, e.2.1), ?_⟩, funext fun j => congrFun (congrArg Prod.fst h1) ⟨j, Fin.zero_le j⟩⟩
    rw [verticalSpace, Submodule.mem_comap, tangentSpace_eq_ker hF hx]
    exact (congrArg (fderiv ℝ F (x : Total r n l).toAmbient) h2).trans he
  LinearEquiv.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((τ.finrank_verticalSpace x.2).trans (by simp))).2 hf, hf⟩

/-- An object has finitely many points over every place of its box. -/
theorem finite_fibre (τ : PBordSimplex r n n (fun _ => 0) 0) {c : Fin n → ℝ}
    (hc : (c, ExtSimplex.vertex 0) ∈ boxFamily τ.I) :
    {x | x ∈ τ.M ∧ x.2.1 = c}.Finite := by
  have hcomp : IsCompact {x | x ∈ τ.M ∧ x.2.1 = c} := by
    convert τ.proper {(c, ExtSimplex.vertex 0)} (Set.singleton_subset_iff.2 hc) isCompact_singleton
      using 1
    exact Set.ext fun x => and_congr_right fun _ =>
      ⟨fun h => Prod.ext h (Subsingleton.elim _ _), fun h => congrArg Prod.fst h⟩
  refine hcomp.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 ?_))
  rintro x ⟨hx, rfl⟩
  obtain ⟨hx', k, F, -, hF, hdir, -⟩ := τ.submersion x hx
  let P : Ambient r n 0 →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hinj : Function.Injective ((fderiv ℝ F x.toAmbient).prod P) := by
    refine (injective_iff_map_eq_zero _).2 fun e he => ?_
    have h1 : fderiv ℝ F x.toAmbient e = 0 := congrArg Prod.fst he
    have h2 : e.2.1 = 0 := congrArg Prod.snd he
    have h3 : e.2.2 = 0 := funext fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact (Fin.sum_univ_one _).symm.trans ((mem_simplexDirection _).1 (hdir e h1))
    have h4 : (e.1, e.2.1) ∈ verticalSpace τ.M x := by
      rw [verticalSpace, Submodule.mem_comap, tangentSpace_eq_ker hF hx']
      have h5 : ((e.1, e.2.1, 0) : Ambient r n 0) = e := Prod.ext rfl (Prod.ext rfl h3.symm)
      exact (congrArg (fderiv ℝ F x.toAmbient) h5).trans h1
    have h5 : (⟨_, h4⟩ : verticalSpace τ.M x) = 0 := (boxEquiv τ ⟨x, hx⟩).injective
      (h2.trans (map_zero (boxEquiv τ ⟨x, hx⟩)).symm)
    exact Prod.ext (congrArg (fun v => v.1.1) h5) (Prod.ext h2 h3)
  obtain ⟨K, -, hK⟩ :=
    ((fderiv ℝ F x.toAmbient).prod P).toLinearMap.injective_iff_antilipschitz.1 hinj
  have hev := ((hF.1.differentiable (by simp) x.toAmbient).hasFDerivAt.prodMk
    P.hasFDerivAt).eventually_ne (c := (0, x.2.1)) ⟨K, hK⟩
  rw [← disjoint_iff, disjoint_principal_right]
  have hto : Tendsto Total.toAmbient (𝓝[≠] x) (𝓝[≠] x.toAmbient) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Total.continuous_toAmbient.continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun y hy h => hy (Total.toAmbient_injective h))
  obtain ⟨-, -, U, hU, hxU, hMU⟩ := hF
  filter_upwards [hto.eventually hev, (hto.mono_right nhdsWithin_le_nhds).eventually
    (hU.mem_nhds hxU)] with y hy hyU hyA
  exact hy (Prod.ext ((Set.ext_iff.1 hMU _).1 ⟨⟨y, hyA.1, rfl⟩, hyU⟩).1 hyA.2)

/-- The family of objects with the framing given by a continuous family of invertible matrices. -/
def framed (τ : PBordSimplex r n n (fun _ => 0) l) (G : C(τ.M, GeneralLinearGroup (Fin n) ℝ)) :
    StrSimplex (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n
      (fun _ => 0) l :=
  StrSimplex.ofContinuous τ (fun _ => PUnit.unit) continuous_const
    (fun x => (boxEquiv τ x).trans
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans (generalLinearEquiv (G x)))) <| by
    refine (Bundle.Trivial.isInducing_toProd PUnit (EuclideanSpace ℝ (Fin n))).continuous_iff.2
      (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp ?_))
    refine Continuous.matrix_mulVec (A := fun p : verticalBundle τ.M => (G ⟨p.1.1, p.2.1⟩).1)
      (Units.continuous_val.comp (G.continuous.comp ?_)) ?_
    · exact Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    · exact continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

/-- The graph of a family of objects framed by matrices. -/
theorem mem_graphInf_framed {τ : PBordSimplex r n n (fun _ => 0) l}
    {G : C(τ.M, GeneralLinearGroup (Fin n) ℝ)}
    {z : GraphInf (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l} :
    z ∈ (framed τ G).graphInf ↔ ∃ x : τ.M, ∃ v ∈ verticalSpace τ.M (x : Total r n l),
      z = (((x : Total r n l).toInf, (extendZero r v.1, v.2)),
        ⟨PUnit.unit, WithLp.toLp 2 ((G x : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.2)⟩) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.1.1, q.2.1⟩, q.1.2, q.2.2, rfl⟩
  · rintro ⟨x, v, hv, rfl⟩
    exact ⟨⟨(x.1, v), x.2, hv⟩, rfl⟩

/-- Every framing of a family of objects is given by matrices. -/
theorem exists_framed (σ : StrSimplex (EuclideanSpace ℝ (Fin n))
    (Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n (fun _ => 0) l) :
    ∃ G, (framed σ.toPBordSimplex G).graphInf = σ.graphInf := by
  let A : σ.M → Matrix (Fin n) (Fin n) ℝ := fun x => Matrix.of fun i => σ.frameCovec i x
  have hA : Continuous A := continuous_pi fun i => σ.continuous_frameCovec i
  have hdet : ∀ x, IsUnit (A x) := fun x => by
    have hb := σ.subset_box x x.2 0
    have h := StrSimplex.linearIndependent_frameCovec (σ := σ) (i₀ := 0) (m := 0) hb.1.le hb.2.le
    exact Matrix.linearIndependent_rows_iff_isUnit.1
      (h.comp (fun j => ⟨j, Fin.zero_le j⟩) fun _ _ h => congrArg Subtype.val h)
  let G : σ.M → GeneralLinearGroup (Fin n) ℝ := fun x => (hdet x).unit⁻¹
  have hG : ∀ x, (G x).1 = (A x)⁻¹ := fun x => by simp [G]
  have key : ∀ (x : σ.M) (v : verticalSpace σ.M (x : Total r n l)),
      (σ.triv x v : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 ((G x).1 *ᵥ v.1.2) := fun x v => by
    have h : A x *ᵥ (σ.triv x v : EuclideanSpace ℝ (Fin n)).ofLp = v.1.2 :=
      funext fun i => σ.frameCovec_dotProduct i x v
    rw [hG, ← h, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hdet x)), Matrix.one_mulVec]
  refine ⟨⟨G, (continuous_unit hA hdet).inv⟩, Set.ext fun z => mem_graphInf_framed.trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, v, hv, rfl⟩
    exact ⟨⟨(x.1, v), x.2, hv⟩, Prod.ext rfl (congrArg (TotalSpace.mk PUnit.unit) (key x ⟨v, hv⟩))⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.1.1, q.2.1⟩, q.1.2, q.2.2, Prod.ext rfl
      (congrArg (TotalSpace.mk PUnit.unit) (key ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩))⟩

end Supplements.FramedPoints
