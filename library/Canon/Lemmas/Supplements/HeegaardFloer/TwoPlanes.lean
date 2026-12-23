/-
Families of almost complex structures on the symmetric square of two planes.
-/
import Canon.FloerAnalysis.Continuation
import Canon.Lemmas.FloerAnalysis.GenericCurves.ShiftProduct
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# The symmetric square of two planes

In the symmetric square of two planes the pairs with one point in each plane form a component,
which is `ℂ²`.  A family of almost complex structures of `ℂ²` extends by multiplication by `i`
over the other components.

## Main definitions

* `Supplements.TwoPlanes.place`: the pair of a point of each plane.
* `Supplements.TwoPlanes.family`: the family that is `(a, b) ↦ (i a, i b + 2 i c ā)` for a
  function `c` on the strip.

## Main results

* `Supplements.TwoPlanes.isClopen_range_place`: these pairs form a union of components.
* `Supplements.TwoPlanes.isAlmostComplexFamily_family`: the family is smooth if `c` is.
-/

noncomputable section

open Set SymmetricProductSpace FloerAnalysis
open scoped Manifold ContDiff ComplexConjugate Topology

namespace Supplements.TwoPlanes

/-- The unordered pair of a point of the first plane and one of the second. -/
def place (p : Fin 2 → ℂ) : SymmetricProductSpace (ℂ ⊕ ℂ) 2 := mk ![Sum.inl (p 0), Sum.inr (p 1)]

/-- The point in the first plane and the one in the second. -/
def coord (x : SymmetricProductSpace (ℂ ⊕ ℂ) 2) : Fin 2 → ℂ :=
  ![((points x).map (Sum.elim id 0)).sum, ((points x).map (Sum.elim 0 id)).sum]

theorem coord_place (p : Fin 2 → ℂ) : coord (place p) = p := by
  funext k
  fin_cases k <;> simp [coord, place, points_mk]

/-- The pairs with one point in each plane form an open and closed set. -/
theorem isClopen_range_place : IsClopen (range place) := by
  have h : (mk : (Fin 2 → ℂ ⊕ ℂ) → _) ⁻¹' range place =
      (fun p => ((p 0).isLeft, (p 1).isLeft)) ⁻¹' {a : Bool × Bool | a.1 ≠ a.2} := by
    ext p
    refine ⟨fun ⟨q, hq⟩ => ?_, fun h => ?_⟩
    · obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff _ _).1 hq
      have h := σ.injective.ne (zero_ne_one (α := Fin 2))
      change (![Sum.inl (q 0), Sum.inr (q 1)] (σ 0)).isLeft ≠
        (![Sum.inl (q 0), Sum.inr (q 1)] (σ 1)).isLeft
      generalize σ 0 = a at *
      generalize σ 1 = b at *
      fin_cases a <;> fin_cases b <;> simp_all
    · rcases h0 : p 0 with a | a <;> rcases h1 : p 1 with b | b <;> simp [h0, h1] at h
      · exact ⟨![a, b], congrArg mk (funext fun k => by fin_cases k <;> simp [h0, h1])⟩
      · exact ⟨![b, a], (mk_eq_mk_iff _ _).2 ⟨Equiv.swap 0 1, funext fun k => by
          fin_cases k <;> simp [h0, h1]⟩⟩
  rw [← isQuotientMap_mk.isClopen_preimage, h]
  exact (isClopen_discrete _).preimage ((continuous_isLeft.comp (continuous_apply 0)).prodMk
    (continuous_isLeft.comp (continuous_apply 1)))

theorem contMDiff_place : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ place := fun p => by
  refine GenericCurves.contMDiffAt_mk fun k => ?_
  fin_cases k
  · exact (ContMDiff.inl.comp (contDiff_apply ℝ ℂ 0).contMDiff) p
  · exact (ContMDiff.inr.comp (contDiff_apply ℝ ℂ 1).contMDiff) p

theorem contMDiffOn_coord : ContMDiffOn 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ coord (range place) := by
  rintro _ ⟨p, rfl⟩
  have hp : Function.Injective ![(Sum.inl (p 0) : ℂ ⊕ ℂ), Sum.inr (p 1)] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨W, σ, hW, hpW, -, hσ, hmk, -⟩ := exists_localSection hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  have key : ∀ g : ℂ ⊕ ℂ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g →
      ContMDiffAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => ((points x).map g).sum) (place p) := by
    intro g hg
    have h := fun k => (hg _).comp _ ((hσ k).contMDiffAt (hW.mem_nhds hpW))
    refine ((h 0).add (h 1)).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hpW] with x hx
    conv_lhs => rw [← (hmk x hx).1]
    simp [points_mk]
  refine contMDiffAt_pi_space.2 fun k => ?_
  fin_cases k
  · exact key _ (contMDiff_id.sumElim contMDiff_const)
  · exact key _ (contMDiff_const.sumElim contMDiff_id)

/-- The real-linear map `(a, b) ↦ (i a, i b + 2 i c ā)`. -/
def shear (c : ℂ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.mul ℝ ℂ Complex.I ∘L .proj 0,
    ContinuousLinearMap.mul ℝ ℂ Complex.I ∘L .proj 1 +
      ContinuousLinearMap.mul ℝ ℂ (2 * Complex.I * c) ∘L (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L .proj 0]

theorem shear_apply (c : ℂ) (v : Fin 2 → ℂ) :
    shear c v = ![Complex.I * v 0, Complex.I * v 1 + 2 * Complex.I * c * conj (v 0)] := by
  funext k
  fin_cases k <;> simp [shear]

theorem shear_shear (c : ℂ) (v : Fin 2 → ℂ) : shear c (shear c v) = -v := by
  funext k
  fin_cases k <;> simp [shear_apply, Complex.conj_I]
  · linear_combination v 0 * Complex.I_mul_I
  · linear_combination v 1 * Complex.I_mul_I

theorem contDiff_shear : ContDiff ℝ ∞ fun a : ℂ × (Fin 2 → ℂ) => shear a.1 a.2 := by
  simp only [shear_apply]
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · exact contDiff_const.mul ((contDiff_apply ℝ ℂ 0).comp contDiff_snd)
  · exact (contDiff_const.mul ((contDiff_apply ℝ ℂ 1).comp contDiff_snd)).add
      ((contDiff_const.mul contDiff_fst).mul (Complex.conjCLE.contDiff.comp
        ((contDiff_apply ℝ ℂ 0).comp contDiff_snd)))

open scoped Classical in
/-- The family that is the map `shear (c s t)` on the pairs of points of different planes, and
multiplication by `i` elsewhere. -/
def family (c : ℝ → ℝ → ℂ) (s t : ℝ) (x : SymmetricProductSpace (ℂ ⊕ ℂ) 2) :
    TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x :=
  if x ∈ range place then
    (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place (coord x) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)) ∘L
      shear (c s t) ∘L
        (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) coord x : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ))
  else ((Complex.I • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).restrictScalars ℝ :
    (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ))

theorem mfderiv_coord_mfderiv_place (p v : Fin 2 → ℂ) :
    mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) coord (place p)
      (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place p v) = v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) coord (place p) :=
    (contMDiffOn_coord.contMDiffAt (isClopen_range_place.2.mem_nhds ⟨p, rfl⟩)).mdifferentiableAt
      (by simp)
  have h2 := mfderiv_comp_apply (I'' := 𝓘(ℝ, Fin 2 → ℂ)) p h1
    ((contMDiff_place p).mdifferentiableAt (by simp)) v
  rw [← h2, show coord ∘ place = id from funext coord_place, mfderiv_id]
  rfl

theorem mfderiv_place_mfderiv_coord {x : SymmetricProductSpace (ℂ ⊕ ℂ) 2} (hx : x ∈ range place)
    (v : Fin 2 → ℂ) :
    mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place (coord x)
      (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) coord x v) = v := by
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) coord x :=
    (contMDiffOn_coord.contMDiffAt (isClopen_range_place.2.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have h2 := mfderiv_comp_apply (I'' := 𝓘(ℝ, Fin 2 → ℂ)) x
    ((contMDiff_place (coord x)).mdifferentiableAt (by simp)) h1 v
  have h3 : place ∘ coord =ᶠ[𝓝 x] id := by
    filter_upwards [isClopen_range_place.2.mem_nhds hx] with y hy
    obtain ⟨q, rfl⟩ := hy
    exact congrArg place (coord_place q)
  rw [← h2, h3.mfderiv_eq, mfderiv_id]
  rfl

theorem family_of_mem (c : ℝ → ℝ → ℂ) (s t : ℝ) {x : SymmetricProductSpace (ℂ ⊕ ℂ) 2}
    (hx : x ∈ range place) (v : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x) : family c s t x v =
      mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place (coord x)
        (shear (c s t) (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) coord x v)) :=
  DFunLike.congr_fun (if_pos hx : family c s t x = _) v

theorem family_of_notMem (c : ℝ → ℝ → ℂ) (s t : ℝ) {x : SymmetricProductSpace (ℂ ⊕ ℂ) 2}
    (hx : x ∉ range place) (v : Fin 2 → ℂ) : family c s t x v = Complex.I • v :=
  DFunLike.congr_fun (if_neg hx : family c s t x = _) v

/-- In the coordinates of the two planes the family is the map `shear (c s t)`. -/
theorem family_place (c : ℝ → ℝ → ℂ) (s t : ℝ) (p v : Fin 2 → ℂ) :
    family c s t (place p) (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place p v) =
      mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place p (shear (c s t) v) := by
  rw [family_of_mem c s t ⟨p, rfl⟩, mfderiv_coord_mfderiv_place, coord_place]

/-- The family is a smooth family of almost complex structures. -/
theorem isAlmostComplexFamily_family {c : ℝ → ℝ → ℂ}
    (hc : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ => c a.1 a.2) (Icc 0 1 ×ˢ univ)) :
    IsAlmostComplexFamily 𝓘(ℝ, Fin 2 → ℂ) (family c) := by
  have ho := isClopen_range_place.2
  refine ⟨fun s _ t x v => ?_, ?_⟩
  · by_cases hx : x ∈ range place
    · obtain ⟨w, hw⟩ : ∃ w : Fin 2 → ℂ,
          mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place (coord x) w = v :=
        ⟨_, mfderiv_place_mfderiv_coord hx v⟩
      obtain ⟨p, rfl⟩ := hx
      rw [coord_place] at hw
      have h := family_place c s t p
      rw [← hw]
      exact (congrArg _ (h w)).trans ((h _).trans ((congrArg _ (shear_shear _ w)).trans
        (map_neg _ w)))
    · have h : ∀ w : Fin 2 → ℂ, Complex.I • Complex.I • w = -w := fun w => by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      have h1 := family_of_notMem c s t hx
      exact (h1 _).trans ((congrArg (fun w : Fin 2 → ℂ => Complex.I • w) (h1 v)).trans (h v))
  · have hT : ContMDiffOn 𝓘(ℝ, Fin 2 → ℂ).tangent 𝓘(ℝ, Fin 2 → ℂ).tangent ∞
        (tangentMap 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) coord)
        (Bundle.TotalSpace.proj ⁻¹' range place) :=
      (contMDiffOn_coord.contMDiffOn_tangentMapWithin le_rfl ho.uniqueMDiffOn).congr fun v hv =>
        (tangentMapWithin_eq_tangentMap (ho.uniqueMDiffOn _ hv)
          ((contMDiffOn_coord.contMDiffAt (ho.mem_nhds hv)).mdifferentiableAt (by simp))).symm
    have hG : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin 2 → ℂ).tangent) 𝓘(ℝ, Fin 2 → ℂ).tangent ∞
        (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) =>
          (⟨a.2.1, shear (c a.1.1 a.1.2) a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ)))
        ((Icc 0 1 ×ˢ univ) ×ˢ univ) := by
      intro a ha
      rw [Bundle.contMDiffWithinAt_totalSpace]
      refine ⟨((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 2 → ℂ))).comp
        contMDiff_snd).contMDiffAt.contMDiffWithinAt, ?_⟩
      simp only [trivializationAt_model_space_apply]
      exact (contDiff_shear.contMDiff.comp_contMDiffOn ((hc.contMDiffOn.comp contMDiffOn_fst
        fun a ha => ha.1).prodMk_space ((contMDiff_snd_tangentBundle_modelSpace (Fin 2 → ℂ)
          𝓘(ℝ, Fin 2 → ℂ)).comp contMDiff_snd).contMDiffOn)) a ha
    have hF := ((contMDiff_place.contMDiff_tangentMap le_rfl).comp_contMDiffOn hG).comp
      (contMDiffOn_fst.prodMk (hT.comp contMDiffOn_snd fun a ha => ha.2))
      (s := (Icc 0 1 ×ˢ univ) ×ˢ (Bundle.TotalSpace.proj ⁻¹' range place))
      fun a ha => ⟨ha.1, mem_univ _⟩
    have hproj : Continuous fun a : (ℝ × ℝ) ×
        TangentBundle 𝓘(ℝ, Fin 2 → ℂ) (SymmetricProductSpace (ℂ ⊕ ℂ) 2) => a.2.proj :=
      (FiberBundle.continuous_proj _ _).comp continuous_snd
    intro a ha
    by_cases hx : a.2.proj ∈ range place
    · refine ((hF a ⟨ha.1, hx⟩).congr_of_mem (fun b hb => ?_) ⟨ha.1, hx⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨_, ho.preimage hproj, hx, fun b hb => ⟨hb.2.1, hb.1⟩⟩)
      obtain ⟨p, hp⟩ := hb.2
      have h1 : place (coord b.2.proj) = b.2.proj := by rw [← hp, coord_place]
      exact (congrArg (fun w : Fin 2 → ℂ => (⟨b.2.proj, w⟩ : TangentBundle 𝓘(ℝ, Fin 2 → ℂ)
        (SymmetricProductSpace (ℂ ⊕ ℂ) 2))) (family_of_mem c _ _ hb.2 _)).trans
          (congrArg (fun y => (⟨y, _⟩ : TangentBundle 𝓘(ℝ, Fin 2 → ℂ)
            (SymmetricProductSpace (ℂ ⊕ ℂ) 2))) h1.symm)
    · refine ((HeegaardFloer.ComplexStructurePath.contMDiff_tangent_smul_I.comp
        contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(isClopen_range_place.1.isOpen_compl.preimage hproj).mem_nhds hx] with b hb
      exact congrArg (fun w : Fin 2 → ℂ => (⟨b.2.proj, w⟩ : TangentBundle 𝓘(ℝ, Fin 2 → ℂ)
        (SymmetricProductSpace (ℂ ⊕ ℂ) 2))) (family_of_notMem c _ _ hb _)

end Supplements.TwoPlanes
