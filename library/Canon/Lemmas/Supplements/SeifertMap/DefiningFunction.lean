/-
Defining functions of oriented hypersurfaces with boundary.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Defining functions of oriented hypersurfaces

A compact subset of an oriented manifold that is an oriented manifold of one dimension less,
possibly with boundary, has a positive side.  So the functions that vanish on it locally can be
chosen with differential positive towards that side, and then they can be added up.

## Main definitions and results

* `Supplements.SeifertMap.IsPositiveNormal`: the vectors that point to the positive side.
* `Supplements.SeifertMap.exists_definingFunction`: a smooth function that vanishes on the
  hypersurface and has nonzero differential at its points.
-/

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Supplements.SeifertMap

open Manifold

section Linear

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {ι : E →L[ℝ] E'}
  {φ : E' →L[ℝ] ℝ} {R : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
  {w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))}
  {w : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {N : E'}

/-- Opposite normals give opposite orientations. -/
theorem carriesOrientation_neg_normal
    (h : CarriesOrientation (E := E × ℝ) (Orientation.prod R w₁) w (normalExtension ι N)) :
    CarriesOrientation (E := E × ℝ) (Orientation.prod R w₁) (-w) (normalExtension ι (-N)) := by
  obtain ⟨A, hA, hAw⟩ := h
  let S : (E × ℝ) ≃ₗ[ℝ] E × ℝ := (LinearEquiv.refl ℝ E).prodCongr (LinearEquiv.neg ℝ (M := ℝ))
  have hS : _root_.Orientation.map _ S (Orientation.prod R w₁) = -Orientation.prod R w₁ := by
    rw [_root_.Orientation.map_prodCongr_prod, _root_.Orientation.map_refl,
      (_root_.Orientation.map_eq_neg_iff_det_neg w₁ _ (Fintype.card_fin _)).2
        (by simp [LinearMap.det_ring]), _root_.Orientation.prod_neg_right]
    rfl
  refine ⟨S.trans A, fun v => ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, hA]
    simp [S]
  · rw [Orientation.map_trans_apply, hS, _root_.Orientation.map_neg, _root_.Orientation.reindex_neg,
      hAw]

/-- Opposite normals, after opposite orientations, give the same orientation. -/
theorem carriesOrientation_neg_neg
    (h : CarriesOrientation (E := E × ℝ) (Orientation.prod R w₁) w (normalExtension ι N)) :
    CarriesOrientation (E := E × ℝ) (Orientation.prod (-R) w₁) w (normalExtension ι (-N)) := by
  have h1 := (carriesOrientation_neg_normal h).neg
  rwa [← _root_.Orientation.prod_neg_left, _root_.Orientation.neg_neg_eq] at h1

/-- The functional that orients a hyperplane is positive on the vectors that, after the hyperplane,
give the orientation of the space. -/
theorem pos_of_carriesOrientation (hφ : ∀ v, φ (ι v) = 0) (hφ0 : φ ≠ 0)
    (hR : ∀ N, 0 < φ N →
      CarriesOrientation (E := E × ℝ) (Orientation.prod R w₁) w (normalExtension ι N))
    (hN : CarriesOrientation (E := E × ℝ) (Orientation.prod R w₁) w (normalExtension ι N)) :
    0 < φ N := by
  rcases lt_trichotomy (φ N) 0 with h | h | h
  · exact absurd (carriesOrientation_neg_normal hN) (hR (-N) (by simpa using h)).not_neg
  · obtain ⟨A, hA, -⟩ := hN
    refine absurd (ContinuousLinearMap.ext fun v => ?_) hφ0
    obtain ⟨u, rfl⟩ := A.surjective v
    simp [hA, hφ, h]
  · exact h

/-- Some vector, after an oriented hyperplane, gives the orientation of the space. -/
theorem exists_carriesOrientation_normalExtension [FiniteDimensional ℝ E'] (hι : Injective ι)
    (hdim : finrank ℝ E + 1 = finrank ℝ E') :
    ∃ N, CarriesOrientation (E := E × ℝ) (Orientation.prod R w₁) w (normalExtension ι N) := by
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range (ι : E →ₗ[ℝ] E'))
    (lt_top_iff_ne_top.2 fun h => by
      have h1 := LinearMap.finrank_range_of_inj (f := (ι : E →ₗ[ℝ] E')) hι
      rw [h, finrank_top] at h1
      omega)
  obtain ⟨N, hN⟩ : ∃ N, φ N ≠ 0 := by
    by_contra! h
    exact hφ0 (LinearMap.ext h)
  rcases carriesOrientation_or_neg (E := E × ℝ) (Orientation.prod R w₁) w
    (bijective_normalExtension (φ := φ.toContinuousLinearMap) hι
      (fun v => hφ (LinearMap.mem_range_self _ v)) hdim hN) with h | h
  · exact ⟨N, h⟩
  · exact ⟨-N, _root_.Orientation.neg_neg_eq w ▸ carriesOrientation_neg_normal h⟩

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P] [T2Space P]
  {S : Set P} [ChartedSpace H S] [IsManifold I 1 S]

/-- The vector `N` points to the positive side of the hypersurface `S` at its point `y`: after a
positive basis of the hypersurface it gives a positive basis of the manifold. -/
def IsPositiveNormal (oS : Orientation I S) (o : Orientation J P) (y : S) (N : V) : Prop :=
  CarriesOrientation (E := E × ℝ) (E' := V) (_root_.Orientation.prod (R := ℝ) (F := ℝ)
    (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from oS.toFun y) (lineOrientation.toFun 0))
    (o.toFun (y : P)) (normalExtension (E := E) (E' := V) (mfderiv I J (Subtype.val : S → P) y) N)

/-- Near a point of the hypersurface, a function that vanishes on it with nonzero differential is,
up to sign, positive towards the positive side. -/
theorem exists_local_definingFunction (oS : Orientation I S) (o : Orientation J P)
    (hι : ContMDiff I J 1 (Subtype.val : S → P))
    (hinj : ∀ y, Injective (mfderiv I J (Subtype.val : S → P) y))
    (hdim : finrank ℝ E + 1 = finrank ℝ V) {x : S} {h : P → ℝ} {O : Set P} (hO : O ∈ 𝓝 (x : P))
    (hh : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ h O)
    (h0 : ∀ y : S, (y : P) ∈ O → h y = 0 ∧ mfderiv J 𝓘(ℝ, ℝ) h y ≠ 0) :
    ∃ (g : P → ℝ) (W : Set P), ContMDiff J 𝓘(ℝ, ℝ) ∞ g ∧ IsOpen W ∧ (x : P) ∈ W ∧
      ∀ y : S, (y : P) ∈ W → g y = 0 ∧
        ∀ N, IsPositiveNormal oS o y N → 0 < (mvfderiv J g (y : P) : V →L[ℝ] ℝ) N := by
  -- a global function that agrees with the given one near the point
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := J) (x : P)).mem_iff.1
    (interior_mem_nhds.2 hO)
  set g : P → ℝ := fun y => f y * h y with hg
  have hgs : ContMDiff J 𝓘(ℝ, ℝ) ∞ g := contMDiff_of_tsupport fun y hy =>
    f.contMDiff.contMDiffAt.mul
      (hh.contMDiffAt (mem_interior_iff_mem_nhds.1 (hf (tsupport_mul_subset_left hy))))
  set W₁ : Set P := interior O ∩ interior {y | f y = 1}
  have hW₁ : IsOpen W₁ := isOpen_interior.inter isOpen_interior
  have hxW₁ : (x : P) ∈ W₁ :=
    ⟨mem_interior_iff_mem_nhds.2 hO, mem_interior_iff_mem_nhds.2 f.eventuallyEq_one⟩
  have hgh : ∀ y ∈ W₁, g =ᶠ[𝓝 y] h := fun y hy => by
    filter_upwards [hW₁.mem_nhds hy] with z hz
    have h1 : z ∈ {y | f y = 1} := interior_subset hz.2
    simp only [hg, show f z = 1 from h1, one_mul]
  have hg0 : ∀ y : S, (y : P) ∈ W₁ → g y = 0 ∧ mfderiv J 𝓘(ℝ, ℝ) g y ≠ 0 := fun y hy => by
    obtain ⟨h1, h2⟩ := h0 y (interior_subset hy.1)
    exact ⟨(hgh y hy).eq_of_nhds.trans h1, (hgh y hy).mfderiv_eq (I := J) (I' := 𝓘(ℝ, ℝ)) ▸ h2⟩
  -- its coorientation, compared with the given orientation
  let U : TopologicalSpace.Opens S := ⟨Subtype.val ⁻¹' W₁, hW₁.preimage continuous_subtype_val⟩
  have hd : ∀ y : U, (mfderiv I J (fun y : U => ((y : S) : P)) y : E →L[ℝ] V) =
      mfderiv I J (Subtype.val : S → P) (y : S) := fun y => by
    have h1 := mfderiv_comp y ((hι (y : S)).mdifferentiableAt one_ne_zero)
      ((contMDiff_subtype_val (I := I) (n := 1) (U := U) y).mdifferentiableAt one_ne_zero)
    rw [mfderiv_opens_subtype_val] at h1
    exact h1
  obtain ⟨R, hR⟩ := o.exists_coorientation (I := I) (ι := fun y : U => ((y : S) : P)) (F := g)
    (lineOrientation.toFun 0) (hι.comp contMDiff_subtype_val) (hgs.of_le (by simp))
    (fun y => (hg0 y y.2).1) (fun y => by rw [hd]; exact hinj y) (fun y => (hg0 y y.2).2) hdim
  have hpos : ∀ (y : U) (N : V), CarriesOrientation (E := E × ℝ) (E' := V)
      (_root_.Orientation.prod (R := ℝ) (F := ℝ)
        (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from R.toFun y) (lineOrientation.toFun 0))
      (o.toFun ((y : S) : P))
      (normalExtension (E := E) (E' := V) (mfderiv I J (Subtype.val : S → P) (y : S)) N) →
      0 < (mvfderiv J g ((y : S) : P) : V →L[ℝ] ℝ) N := fun y N hN =>
    pos_of_carriesOrientation (E := E) (E' := V)
      (fun v => by
        rw [← hd]
        exact mvfderiv_mfderiv_eq_zero (I := I) (J := J) (hι.comp contMDiff_subtype_val)
          (hgs.of_le (by simp)) (fun y => (hg0 y y.2).1) y v)
      (hg0 y y.2).2 (fun N hN => by rw [← hd]; exact hR y N hN) hN
  have hnhds : ∀ p : U → Prop, (∀ᶠ y in 𝓝 (⟨x, hxW₁⟩ : U), p y) → ∃ W : Set P, IsOpen W ∧
      (x : P) ∈ W ∧ ∀ y : S, (y : P) ∈ W → ∃ hy : (y : P) ∈ W₁, p ⟨y, hy⟩ := fun p hp => by
    obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 hp
    obtain ⟨t', ht', rfl⟩ := isOpen_induced_iff.1 hto
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 ht'
    exact ⟨W ∩ W₁, hW.inter hW₁, ⟨hxt, hxW₁⟩, fun y hy => ⟨hy.2, ht ⟨y, hy.2⟩ hy.1⟩⟩
  rcases R.toFun_eq_or_eq_neg (oS.restrictOpens U) ⟨x, hxW₁⟩ with h | h
  · obtain ⟨W, hW, hxW, hWR⟩ := hnhds _ (Orientation.eventually_eq_of_eq h)
    refine ⟨g, W, hgs, hW, hxW, fun y hyW => ?_⟩
    obtain ⟨hy, hyR⟩ := hWR y hyW
    exact ⟨(hg0 y hy).1, fun N hN => hpos ⟨y, hy⟩ N (by rw [hyR]; exact hN)⟩
  · obtain ⟨W, hW, hxW, hWR⟩ := hnhds _ (Orientation.eventually_eq_neg_of_eq_neg h)
    refine ⟨-g, W, hgs.neg, hW, hxW, fun y hyW => ?_⟩
    obtain ⟨hy, hyR⟩ := hWR y hyW
    refine ⟨neg_eq_zero.2 (hg0 y hy).1, fun N hN => ?_⟩
    have h1 := hpos ⟨y, hy⟩ (-N) (by rw [hyR]; exact carriesOrientation_neg_neg hN)
    rw [mvfderiv_neg]
    exact h1.trans_eq (map_neg (mvfderiv J g (y : P)) N)

/-- **Defining functions**: on a compact oriented hypersurface, possibly with boundary, of an
oriented manifold, on which functions with nonzero differential vanish locally, there vanishes a
smooth function of the manifold with nonzero differential at the points of the hypersurface. -/
theorem exists_definingFunction (hS : IsCompact S) (oS : Orientation I S) (o : Orientation J P)
    (hι : ContMDiff I J 1 (Subtype.val : S → P))
    (hinj : ∀ y, Injective (mfderiv I J (Subtype.val : S → P) y))
    (hdim : finrank ℝ E + 1 = finrank ℝ V)
    (hloc : ∀ x : S, ∃ (h : P → ℝ), ∃ O ∈ 𝓝 (x : P), ContMDiffOn J 𝓘(ℝ, ℝ) ∞ h O ∧
      ∀ y : S, (y : P) ∈ O → h y = 0 ∧ mfderiv J 𝓘(ℝ, ℝ) h y ≠ 0) :
    ∃ u : P → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ u ∧ ∀ y : S, u y = 0 ∧ mfderiv J 𝓘(ℝ, ℝ) u y ≠ 0 := by
  suffices h : ∃ u : P → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ u ∧ ∀ y : S, u y = 0 ∧
      ∀ N, IsPositiveNormal oS o y N → 0 ≤ (mvfderiv J u (y : P) : V →L[ℝ] ℝ) N ∧
        ((y : P) ∈ S → 0 < (mvfderiv J u (y : P) : V →L[ℝ] ℝ) N) by
    obtain ⟨u, hu, h⟩ := h
    refine ⟨u, hu, fun y => ⟨(h y).1, fun h0 => ?_⟩⟩
    obtain ⟨N, hN⟩ := exists_carriesOrientation_normalExtension (E := E) (E' := V) (hinj y) hdim
    exact (((h y).2 N hN).2 y.2).ne' (DFunLike.congr_fun h0 N)
  refine hS.induction_on (p := fun t => ∃ u : P → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ u ∧ ∀ y : S, u y = 0 ∧
      ∀ N, IsPositiveNormal oS o y N → 0 ≤ (mvfderiv J u (y : P) : V →L[ℝ] ℝ) N ∧
        ((y : P) ∈ t → 0 < (mvfderiv J u (y : P) : V →L[ℝ] ℝ) N)) ?_ ?_ ?_ fun x hx => ?_
  · exact ⟨0, contMDiff_const, fun y => ⟨rfl, fun N _ =>
      ⟨by rw [mvfderiv_zero]; exact le_rfl, fun h => absurd h (notMem_empty _)⟩⟩⟩
  · exact fun s t hst ⟨u, hu, h⟩ => ⟨u, hu, fun y => ⟨(h y).1, fun N hN =>
      ((h y).2 N hN).imp_right fun h hy => h (hst hy)⟩⟩
  · rintro s t ⟨u, hu, h⟩ ⟨v, hv, h'⟩
    refine ⟨u + v, hu.add hv, fun y => ⟨?_, fun N hN => ?_⟩⟩
    · rw [Pi.add_apply, (h y).1, (h' y).1, add_zero]
    · obtain ⟨h1, h2⟩ := (h y).2 N hN
      obtain ⟨h3, h4⟩ := (h' y).2 N hN
      rw [mvfderiv_add (hu.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))]
      refine ⟨add_nonneg h1 h3, fun hy => ?_⟩
      rcases hy with hy | hy
      · exact add_pos_of_pos_of_nonneg (h2 hy) h3
      · exact add_pos_of_nonneg_of_pos h1 (h4 hy)
  · obtain ⟨h, O, hO, hh, h0⟩ := hloc ⟨x, hx⟩
    obtain ⟨g, W, hg, hW, hxW, hgW⟩ := exists_local_definingFunction oS o hι hinj hdim hO hh h0
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := J) x).mem_iff.1
      (hW.mem_nhds hxW)
    have hfm : MDifferentiable J 𝓘(ℝ, ℝ) f := f.contMDiff.mdifferentiable (by simp)
    refine ⟨{y | 0 < f y}, mem_nhdsWithin_of_mem_nhds ?_, fun y => f y * g y, f.contMDiff.mul hg,
      fun y => ?_⟩
    · filter_upwards [f.eventuallyEq_one] with y hy
      exact hy.symm ▸ one_pos
    by_cases hy : (y : P) ∈ W
    · obtain ⟨h1, h2⟩ := hgW y hy
      have hd : ∀ N, (mvfderiv J (fun y => f y * g y) (y : P) : V →L[ℝ] ℝ) N =
          f y * (mvfderiv J g (y : P) : V →L[ℝ] ℝ) N := fun N => by
        have h3 := mvfderiv_mul (hfm (y : P)) ((hg (y : P)).mdifferentiableAt (by simp))
        rw [h1, zero_smul, add_zero] at h3
        exact DFunLike.congr_fun h3 N
      refine ⟨mul_eq_zero_of_right _ h1, fun N hN => ⟨?_, fun hfy => ?_⟩⟩
      · exact (mul_nonneg f.nonneg (h2 N hN).le).trans_eq (hd N).symm
      · exact (mul_pos hfy (h2 N hN)).trans_eq (hd N).symm
    · have h1 : (fun y => f y * g y) =ᶠ[𝓝 (y : P)] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds fun h => hy (hf h)] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      refine ⟨h1.eq_of_nhds, fun N _ => ⟨?_, fun hfy => absurd hfy ?_⟩⟩
      · rw [show mvfderiv J (fun y => f y * g y) (y : P) = 0 from
          (h1.mfderiv_eq (I := J) (I' := 𝓘(ℝ, ℝ))).trans mfderiv_const]
        exact le_rfl
      · exact (image_eq_zero_of_notMem_tsupport fun h => hy (hf h)).not_gt

end Supplements.SeifertMap
