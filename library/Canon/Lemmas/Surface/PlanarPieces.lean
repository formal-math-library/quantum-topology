/-
Subsets of a surface that embed in the sphere, and curves that do not separate them.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.SphereSchoenflies
import Canon.Lemmas.Surface.SphereType
import Canon.Surface.Curve
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Planar pieces of surfaces

A piece of a surface has genus zero when it embeds in the two-sphere.  A simple closed curve of
the sphere separates every open set that contains it, by the Jordan curve theorem, so a piece
with a curve that does not separate it has positive genus.

## Main results

* `Surface.not_isPreconnected_diff_sphere`: a curve of the sphere separates every open set
  around it.
* `Surface.not_isEmbedding_sphere_of_isPreconnected_diff`: an open set of a surface with a curve
  that does not separate it embeds in no sphere.
* `Surface.isPreconnected_compl_iUnion_ne`: putting one of finitely many disjoint curves with
  connected complement back leaves the complement of the others connected.
* `Surface.IsOfType.exists_isEmbedding_sphere`: the surfaces of genus zero embed in the sphere.
* `Surface.exists_isEmbedding_sphere_mono`: so does a subset of the image of an
  embedding of the plane.
* `Surface.exists_isEmbedding_compl_meridian`: so does the torus off a meridian.
-/

open Set Metric Topology

noncomputable section

namespace Surface

/-- **A simple closed curve of the sphere separates every open set around it.** -/
theorem not_isPreconnected_diff_sphere {W C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hW : IsOpen W) (hC : IsSimpleClosedCurve C)
    (hCW : C ⊆ W) : ¬ IsPreconnected (W \ C) := by
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem C).1 hC.ne_univ_sphere
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let s := stereographic' (E := EuclideanSpace ℝ (Fin 3)) 2 p
  let ψ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ :=
    s.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph
  have hs : ψ.source = {p}ᶜ := by simp [ψ, s]
  have ht : ψ.target = univ := by simp [ψ, s]
  obtain ⟨γ, hγ, rfl⟩ := hC
  have hsrc : ∀ z, γ z ∈ ψ.source := fun z => by
    rw [hs]
    exact fun e => hp ⟨z, e⟩
  let δ : Circle → ℂ := fun z => ψ (γ z)
  have hδ : Continuous δ := ψ.continuousOn.comp_continuous hγ.continuous hsrc
  have hδi : Function.Injective δ := fun a b e => hγ.injective (ψ.injOn (hsrc a) (hsrc b) e)
  obtain ⟨hio, -, hib, hoo, -, -, hdis, hun, hfi, hfo⟩ := Jordan.jordan_curve_theorem hδ hδi
  -- the inside, its compact closure, and the open set outside both
  set A : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ψ.symm '' Jordan.inside (range δ) with hA
  set B : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (ψ.symm '' closure (Jordan.inside (range δ)))ᶜ with hB
  have hsym : ∀ T : Set ℂ, ContinuousOn ψ.symm T := fun T =>
    ψ.symm.continuousOn.mono (by simp [ht])
  have hAo : IsOpen A := ψ.symm.isOpen_image_of_subset_source hio (by simp [ht])
  have hBo : IsOpen B :=
    (hib.isCompact_closure.image_of_continuousOn (hsym _)).isClosed.isOpen_compl
  have hγδ : ∀ z, ψ.symm (δ z) = γ z := fun z => ψ.left_inv (hsrc z)
  have hclo : closure (Jordan.inside (range δ)) = Jordan.inside (range δ) ∪ range δ := by
    rw [closure_eq_self_union_frontier, hfi]
  intro hpre
  -- both meet `W \ C`
  have hz : δ 1 ∈ ψ.target ∩ ψ.symm ⁻¹' W :=
    ⟨by simp [ht], by rw [mem_preimage, hγδ]; exact hCW (mem_range_self _)⟩
  have hWo : IsOpen (ψ.target ∩ ψ.symm ⁻¹' W) :=
    ψ.symm.continuousOn.isOpen_inter_preimage ψ.open_target hW
  have meet : ∀ R : Set ℂ, frontier R = range δ → ∃ w ∈ R, ψ.symm w ∈ W := fun R hR => by
    obtain ⟨w, hw, hwR⟩ := mem_closure_iff_nhds.1
      (frontier_subset_closure (hR ▸ mem_range_self (1 : Circle) : δ 1 ∈ frontier R)) _
      (hWo.mem_nhds hz)
    exact ⟨w, hwR, hw.2⟩
  have hoff : ∀ w, w ∉ range δ → ψ.symm w ∉ range γ := fun w hw ⟨z, hz⟩ => hw ⟨z, by
    simp only [δ]
    rw [hz, ψ.right_inv (by simp [ht])]⟩
  have hcover : W \ range γ ⊆ A ∪ B := fun x hx => by
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    · obtain ⟨w, hw, rfl⟩ := not_not.1 hxB
      rw [hclo] at hw
      rcases hw with hw | ⟨z, rfl⟩
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact absurd ⟨z, (hγδ z).symm⟩ hx.2
  obtain ⟨i, hi, hiW⟩ := meet _ hfi
  obtain ⟨o, ho, hoW⟩ := meet _ hfo
  have hi' : i ∉ range δ := fun h => (disjoint_left.1 (Jordan.disjoint_inside _)) hi h
  have ho' : o ∉ range δ := fun h => (disjoint_left.1 (Jordan.disjoint_outside _)) ho h
  obtain ⟨x, hx, hxA, hxB⟩ := hpre A B hAo hBo hcover
    ⟨ψ.symm i, ⟨hiW, hoff i hi'⟩, i, hi, rfl⟩
    ⟨ψ.symm o, ⟨hoW, hoff o ho'⟩, by
      rintro ⟨w, hw, e⟩
      obtain rfl := ψ.symm.injOn (by simp [ht]) (by simp [ht]) e
      rw [hclo] at hw
      exact hw.elim (fun h => disjoint_left.1 hdis h ho) ho'⟩
  exact hxB (image_mono subset_closure hxA)

/-- **An open set of a surface with a curve that does not separate it is not planar**: it embeds
in no sphere. -/
theorem not_isEmbedding_sphere_of_isPreconnected_diff {S : Type*} [TopologicalSpace S]
    (hS : ∀ x : S, IsPlanarAt x) {K C : Set S} (hK : IsOpen K) (hC : IsSimpleClosedCurve C)
    (hCK : C ⊆ K) (hconn : IsPreconnected (K \ C))
    (f : K → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ¬ IsEmbedding f := by
  intro hf
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hopen : IsOpenMap f :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2)) rfl (ι := id) continuous_id Function.injective_id
      (fun p => (isPlanarAt_subtype_iff hK).1 (hS p))
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q, mem_chart_source _ q⟩)
      hf.continuous hf.injective
  obtain ⟨γ, hγ, rfl⟩ := hC
  let δ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z =>
    f ⟨γ z, hCK (mem_range_self z)⟩
  have hδ : IsEmbedding δ := hf.comp (hγ.codRestrict K fun z => hCK (mem_range_self z))
  refine not_isPreconnected_diff_sphere hopen.isOpen_range (W := range f) ⟨δ, hδ, rfl⟩
    (range_subset_iff.2 fun z => mem_range_self _) ?_
  have hsub : IsPreconnected (Subtype.val ⁻¹' (K \ range γ) : Set K) :=
    hconn.preimage_of_isOpenMap Subtype.val_injective hK.isOpenEmbedding_subtypeVal.isOpenMap
      (by simp)
  have he : range f \ range δ = f '' (Subtype.val ⁻¹' (K \ range γ) : Set K) := by
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, ⟨x.2, fun ⟨z, e⟩ => hx ⟨z, congrArg f (Subtype.ext e)⟩⟩, rfl⟩
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact ⟨mem_range_self x, fun ⟨z, e⟩ => hx ⟨z, congrArg Subtype.val (hf.injective e)⟩⟩
  rw [he]
  exact hsub.image f hf.continuous.continuousOn

/-- If the complement of finitely many disjoint curves of a surface is connected, so is the
complement of all of them but one. -/
theorem isPreconnected_compl_iUnion_ne {S : Type*} [TopologicalSpace S] [T2Space S]
    (hS : ∀ x : S, IsPlanarAt x) {ι : Type*} [Finite ι] {c : ι → Set S}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hd : Pairwise fun i j => Disjoint (c i) (c j))
    (hconn : IsPreconnected (⋃ i, c i)ᶜ) (i : ι) :
    IsOpen (⋃ j ∈ {j | j ≠ i}, c j)ᶜ ∧ c i ⊆ (⋃ j ∈ {j | j ≠ i}, c j)ᶜ ∧
      IsPreconnected (⋃ j ∈ {j | j ≠ i}, c j)ᶜ ∧
      (⋃ j ∈ {j | j ≠ i}, c j)ᶜ \ c i = (⋃ j, c j)ᶜ := by
  have hcl : ∀ j, IsClosed (c j) := fun j => by
    obtain ⟨η, hη, hr⟩ := hc j
    exact hr ▸ (isCompact_range hη.continuous).isClosed
  have hopen : IsOpen (⋃ j ∈ {j | j ≠ i}, c j)ᶜ :=
    ((Set.toFinite _).isClosed_biUnion fun j _ => hcl j).isOpen_compl
  have hin : c i ⊆ (⋃ j ∈ {j | j ≠ i}, c j)ᶜ := fun x hx h => by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hd fun e => hj e.symm) hx hxj
  have he : (⋃ j ∈ {j | j ≠ i}, c j)ᶜ \ c i = (⋃ j, c j)ᶜ := by
    ext x
    simp only [mem_sdiff, mem_compl_iff, mem_iUnion, exists_prop, mem_ofPred_eq, not_exists,
      not_and]
    refine ⟨fun h j hj => ?_, fun h => ⟨fun j _ => h j, h i⟩⟩
    rcases eq_or_ne j i with rfl | hji
    exacts [h.2 hj, h.1 j hji hj]
  refine ⟨hopen, hin, hconn.subset_closure (he ▸ sdiff_subset) fun x hx => ?_, he⟩
  by_cases hxi : x ∈ c i
  · rw [_root_.mem_closure_iff]
    intro V hV hxV
    by_contra hem
    obtain ⟨η, hη, hr⟩ := hc i
    refine (hS x).not_subset_range
      ((hV.inter hopen).mem_nhds ⟨hxV, hx⟩) hη fun y hy => ?_
    rw [hr]
    by_contra hyi
    exact hem ⟨y, hy.1, he ▸ ⟨hy.2, hyi⟩⟩
  · exact subset_closure (he ▸ ⟨hx, hxi⟩)

/-- A surface of genus zero embeds in the sphere. -/
theorem IsOfType.exists_isEmbedding_sphere {U : Type*} [TopologicalSpace U] {n p : ℕ}
    (h : IsOfType U 0 n p) : ∃ f : U → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := h
  exact ⟨_, (Homeomorph.setCongr standard_zero_eq_sphere).isEmbedding.comp
    (IsEmbedding.subtypeVal.comp e.isEmbedding)⟩

/-- The plane embeds in the sphere. -/
theorem exists_isEmbedding_complex_sphere :
    ∃ f : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f :=
  ⟨_, ((Homeomorph.setCongr standard_zero_eq_sphere).isEmbedding.comp
    isOpenEmbedding_stereoPlane.isEmbedding).comp
      Complex.orthonormalBasisOneI.repr.toHomeomorph.isEmbedding⟩

/-- A set inside a set that embeds in the sphere embeds in the sphere. -/
theorem exists_isEmbedding_sphere_mono {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hVU : V ⊆ U) (h : ∃ f : U → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) :
    ∃ f : V → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f :=
  let ⟨f, hf⟩ := h
  ⟨f ∘ inclusion hVU, hf.comp (IsEmbedding.inclusion hVU)⟩

/-- The torus off a meridian embeds in the plane, as a round annulus. -/
theorem exists_isEmbedding_compl_meridian :
    ∃ f : ↥({p : Circle × Circle | p.2 = 1}ᶜ) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsEmbedding f := by
  obtain ⟨g, hg⟩ := exists_isEmbedding_complex_sphere
  let F : ↥({p : Circle × Circle | p.2 = 1}ᶜ) → {u : ℂ // u ≠ 0} := fun p =>
    ⟨((5 + Complex.arg (-(p.1.2 : ℂ)) : ℝ) : ℂ) * (p.1.1 : ℂ), mul_ne_zero
      (Complex.ofReal_ne_zero.2 (by
        linarith [Complex.neg_pi_lt_arg (-(p.1.2 : ℂ)), Real.pi_lt_four])) (by simp)⟩
  let G : {u : ℂ // u ≠ 0} → Circle × Circle := fun u =>
    (⟨(u.1 / (‖u.1‖ : ℂ)), mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 u.2)])⟩,
      Circle.exp (‖u.1‖ - 5 + Real.pi))
  have hslit : ∀ p : ↥({p : Circle × Circle | p.2 = 1}ᶜ),
      -(p.1.2 : ℂ) ∈ Complex.slitPlane := fun p => by
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    simp only [Complex.neg_re, Complex.neg_im, not_or, not_lt, ne_eq, not_not, neg_eq_zero] at h
    refine p.2 (Circle.ext ?_)
    have hn := Circle.normSq_coe p.1.2
    rw [Complex.normSq_apply, h.2] at hn
    refine Complex.ext ?_ (by simpa using h.2)
    simp only [Circle.coe_one, Complex.one_re]
    nlinarith [h.1]
  have hF : Continuous F := by
    refine Continuous.subtype_mk ((Complex.continuous_ofReal.comp (continuous_const.add ?_)).mul
      (by fun_prop)) _
    exact continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (f := fun q : ↥({p : Circle × Circle | p.2 = 1}ᶜ) => -(q.1.2 : ℂ))
        (Complex.continuousAt_arg (hslit p)) (by fun_prop)
  have hG : Continuous G := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
        fun u => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 u.2)
    · fun_prop
  have hGF : G ∘ F = Subtype.val := by
    funext p
    have hpos : (0 : ℝ) < 5 + Complex.arg (-(p.1.2 : ℂ)) := by
      linarith [Complex.neg_pi_lt_arg (-(p.1.2 : ℂ)), Real.pi_lt_four]
    have hnF : ‖(F p).1‖ = 5 + Complex.arg (-(p.1.2 : ℂ)) := by
      simp only [F, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
      exact abs_of_pos hpos
    refine Prod.ext (Circle.ext ?_) (Circle.ext ?_)
    · show (F p).1 / (‖(F p).1‖ : ℂ) = _
      rw [hnF]
      simp only [F]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')
    · show (Circle.exp (‖(F p).1‖ - 5 + Real.pi) : ℂ) = _
      rw [hnF, add_sub_cancel_left, Circle.exp_add]
      have := Complex.norm_mul_exp_arg_mul_I (-(p.1.2 : ℂ))
      rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at this
      simp [Circle.coe_exp, this, Complex.exp_pi_mul_I]
  refine ⟨_, hg.comp (IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hF hG ?_))⟩
  rw [hGF]
  exact IsEmbedding.subtypeVal

end Surface
