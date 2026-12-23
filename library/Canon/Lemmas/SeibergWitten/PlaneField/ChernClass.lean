/-
The first Chern class of an oriented plane field transverse to a map to the two-sphere.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernRecursion
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.SeibergWitten.PlaneField.SphereValue

/-!
# The first Chern class of a transverse plane field

Let `n` be a map from a space to the unit sphere of `ℝ³` and let `V` be a complex line bundle whose
fibres are planes of `ℝ³` transverse to `n`, oriented so that `n` and the plane give the orientation
of `ℝ³`. Then the first Chern class of `V` is `n^* μ - (-n)^* μ`, where `μ` is the class of the
sphere with the value one on the fundamental class.

The class `y^* μ - (-x)^* μ` of the pairs `(x, y)` of points of the sphere vanishes where `x ≠ y`,
so it comes from a class relative to the complement of the diagonal. The radial projection of
`n + V` pulls this back to the Thom class of `V`.

## Main results

* `SeibergWitten.PlaneField.isChernClass_one`.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Manifold Module Set
open AlgebraicTopology.relativeCohomology
open Bundle hiding projection

noncomputable section

namespace SeibergWitten.PlaneField

/-- A class that restricts to zero on a subspace comes from a relative class. -/
theorem exists_forget_eq {R A X : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [TopologicalSpace X] {S : Set X} {n : ℕ} (a : singularCohomologyB R X A n)
    (h : singularCohomologyB.map R A n ((ContinuousMap.id X).restrict S) a = 0) :
    ∃ c, forget R X A S n c = a := by
  have hid : MapsTo (ContinuousMap.id X) (∅ : Set X) S := mapsTo_empty _ _
  obtain ⟨a', rfl⟩ := (forget_empty_bijective R A rfl _).2 a
  obtain ⟨c, rfl⟩ := exists_map_id_eq_of_map_restrict_eq_zero R A n hid (fun _ hx => hx) a'
    ((forget_empty_bijective R A preimage_empty n).1
      ((forget_map R A n ((ContinuousMap.id X).restrict S) (fun _ hx => hx) a').trans
        (h.trans (map_zero _).symm)))
  exact ⟨c, (forget_map_id R A n hid c).symm⟩

/-- The pairs of different points of the sphere. -/
def offDiagonal : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := {q | q.2 ≠ q.1}

/-- The antipodal map of the sphere. -/
def antipode : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun x => -x, continuous_neg⟩

variable {X : Type} [TopologicalSpace X]

/-- The radial projection of a point of the sphere. -/
theorem radial_eq_of_eq {f : C(X, EuclideanSpace ℝ (Fin 3))} {hf : ∀ x, f x ≠ 0} {x : X}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : f x = p) : radial f hf x = p :=
  radial_eq_iff.2 ⟨1, one_pos, h.trans (one_smul ℝ _).symm⟩

/-- The class of the second of two points minus that of the antipode of the first comes from a class
relative to the complement of the diagonal. -/
theorem exists_diagonalClass
    (c : singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2) :
    ∃ w, forget ℤ _ ℤ offDiagonal 2 w = singularCohomologyB.map ℤ ℤ 2 ContinuousMap.snd c -
      singularCohomologyB.map ℤ ℤ 2 (antipode.comp ContinuousMap.fst) c := by
  refine exists_forget_eq _ ?_
  let F : C(unitInterval × offDiagonal, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun q => (1 - (q.1 : ℝ)) • (q.2.1.2 : EuclideanSpace ℝ (Fin 3)) - (q.1 : ℝ) • q.2.1.1, by
      fun_prop⟩
  have hF (q) : F q ≠ 0 := fun h => by
    obtain ⟨⟨t, ht0, ht1⟩, ⟨⟨x, y⟩, hxy⟩⟩ := q
    have h1 : (1 - t) • (y : EuclideanSpace ℝ (Fin 3)) = t • x := sub_eq_zero.1 h
    have h2 := congrArg norm h1
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 ht1), Real.norm_of_nonneg ht0] at h2
    rw [h2] at h1
    exact hxy (Subtype.ext (smul_right_injective _ (by linarith : t ≠ 0) h1))
  have H : ((ContinuousMap.snd.comp ((ContinuousMap.id _).restrict offDiagonal)).Homotopic
      ((antipode.comp ContinuousMap.fst).comp ((ContinuousMap.id _).restrict offDiagonal))) :=
    ⟨{  toContinuousMap := radial F hF
        map_zero_left := fun q => radial_eq_of_eq (by simp [F])
        map_one_left := fun q => radial_eq_of_eq (by simp [F, antipode]) }⟩
  rw [map_sub, sub_eq_zero, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp, ← singularCohomologyB.map_comp,
    singularCohomologyB.map_eq_of_homotopic ℤ ℤ 2 H]

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  {n : C(B, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
  {j : C(TotalSpace F V, EuclideanSpace ℝ (Fin 3))}

variable (n j) in
/-- The vectors of the bundle, read as the planes through the points `n b` of the sphere. -/
def tangentMap : C(TotalSpace F V, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun x => n x.proj + j x, (continuous_subtype_val.comp
    (n.continuous.comp (FiberBundle.continuous_proj F V))).add j.continuous⟩

/-- **The first Chern class of a transverse plane field.** Let the fibres of a complex line bundle
be planes of `ℝ³` transverse to a map `n` to the unit sphere, such that `n`, `v` and `i v` are a
positive basis for every vector `v ≠ 0`. Then its first Chern class is `n^* μ - (-n)^* μ`, for the
class `μ` of the sphere with the value one on the fundamental class. -/
theorem isChernClass_one [FiniteDimensional ℂ F] [VectorBundle ℂ F V] (h : HasCountableCover F V)
    (hF : finrank ℂ F = 1) (hj : ∀ b, IsLinearMap ℝ fun v : V b => j ⟨b, v⟩)
    (hn : ∀ b (v : V b), v ≠ 0 → 0 < det (n b) (j ⟨b, v⟩) (j ⟨b, Complex.I • v⟩))
    {c : singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hc : ∀ m z, Submodule.Quotient.mk m = c → IsFundamentalCycle (sphereOrientation 2) z →
      Finsupp.linearCombination ℤ m.1 z = 1) :
    IsChernClass F V 1
      (singularCohomologyB.map ℤ ℤ 2 n c - singularCohomologyB.map ℤ ℤ 2 (antipode.comp n) c) := by
  obtain ⟨m, hm⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨w, hw⟩ := exists_diagonalClass c
  have hz (b : B) : j ⟨b, 0⟩ = 0 := (hj b).map_zero
  have hinj {r s : ℝ} (hs : s ≠ 0) (x : TotalSpace F V)
      (hx : (n x.proj : EuclideanSpace ℝ (Fin 3)) + s • j x = r • (n x.proj).1) : x.2 = 0 := by
    by_contra hv
    refine hs (eq_zero_of_det_ne_zero (hn x.1 x.2 hv).ne' (r := 1 - r) (s := s) (t := 0) ?_).2.1
    rw [← sub_eq_zero] at hx
    refine Eq.trans ?_ hx
    module
  have hne (s : ℝ) (x : TotalSpace F V) :
      (n x.proj : EuclideanSpace ℝ (Fin 3)) + s • j x ≠ 0 := fun hx => by
    have h0 : s • j x = 0 := by
      rcases eq_or_ne s 0 with rfl | hs
      · exact zero_smul _ _
      · have h0 : x.2 = 0 := hinj (r := 0) hs x (by rw [hx, zero_smul])
        rw [show j x = 0 from (congrArg (fun v => j ⟨x.1, v⟩) h0).trans (hz _), smul_zero]
    rw [h0, add_zero] at hx
    exact ne_zero_of_mem_unit_sphere (n x.proj) hx
  have hne1 (x : TotalSpace F V) : tangentMap n j x ≠ 0 := fun hx => hne 1 x (by
    rw [one_smul]
    exact hx)
  let Ψ : C(TotalSpace F V, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (n.comp (projection F V)).prodMk (radial (tangentMap n j) hne1)
  have hΨ : MapsTo Ψ (nonzeroVectors F V) offDiagonal := fun x hx h0 => by
    obtain ⟨r, -, hr⟩ := radial_eq_iff.1 (show radial (tangentMap n j) hne1 x = n x.proj from h0)
    exact hx (hinj one_ne_zero x (by rw [one_smul]; exact hr))
  have hu : IsThomClass F V 1 (map ℤ ℤ 2 Ψ hΨ w) := fun b φ => by
    let L : (Fin 1 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
      { toFun := fun z => j ⟨b, φ z⟩
        map_add' := fun y z => by rw [map_add, (hj b).map_add]
        map_smul' := fun r z => by
          rw [RingHom.id_apply, ← (hj b).map_smul, ← Complex.coe_smul, map_smul, Complex.coe_smul] }
    have hL (z : Fin 1 → ℂ) (hz : z ≠ 0) : 0 < det (n b) (L z) (L (Complex.I • z)) := by
      have := hn b (φ z) (fun h => hz (φ.map_eq_zero_iff.1 h))
      rwa [← map_smul] at this
    let ι : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (ContinuousMap.const _ (n b)).prodMk (ContinuousMap.id _)
    have hι : MapsTo ι {n b}ᶜ offDiagonal := fun y hy => hy
    have hp : MapsTo (radial (plane (n b) L) (plane_ne_zero hL)) {0}ᶜ {n b}ᶜ := fun z hz h0 => by
      obtain ⟨r, -, hr⟩ := radial_eq_iff.1 h0
      exact hz (eq_zero_of_eq_smul hL (r := 1) (t := r) one_ne_zero
        (by rw [one_smul, one_smul]; exact hr))
    have hw' : forget ℤ _ ℤ {n b}ᶜ 2 (map ℤ ℤ 2 ι hι w) = Submodule.Quotient.mk m := by
      rw [forget_map, hw, map_sub, singularCohomologyB.map_map, singularCohomologyB.map_map,
        show (ContinuousMap.snd.comp ι) = ContinuousMap.id _ from rfl,
        show ((antipode.comp ContinuousMap.fst).comp ι) = ContinuousMap.const _ (-n b) from rfl,
        singularCohomologyB.map_id, singularCohomologyB.map_const ℤ ℤ two_ne_zero]
      exact (sub_zero c).trans hm.symm
    rw [← map_radial_plane hL (hc m · hm) hw' hp]
    refine (map_map ℤ ℤ 2 Ψ _ hΨ _ w (hΨ.comp (mapsTo_fibreFrame F V b φ))).trans
      (Eq.trans ?_ (map_map ℤ ℤ 2 ι _ hι hp w (hι.comp hp)).symm)
    exact LinearMap.congr_fun (map_congr ℤ ℤ 2 _ _ (ContinuousMap.ext fun z => rfl)) w
  have habs : singularCohomologyB.map ℤ ℤ 2 (projection F V)
      (singularCohomologyB.map ℤ ℤ 2 n c - singularCohomologyB.map ℤ ℤ 2 (antipode.comp n) c) =
      forget ℤ _ ℤ (nonzeroVectors F V) 2 (map ℤ ℤ 2 Ψ hΨ w) := by
    have H : (ContinuousMap.snd.comp Ψ).Homotopic (n.comp (projection F V)) :=
      ⟨{  toContinuousMap := radial ⟨fun q => (n q.2.proj : EuclideanSpace ℝ (Fin 3)) +
            (1 - (q.1 : ℝ)) • j q.2, (continuous_subtype_val.comp (n.continuous.comp
              ((FiberBundle.continuous_proj F V).comp continuous_snd))).add
                ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
                  (j.continuous.comp continuous_snd))⟩ fun q => hne _ _
          map_zero_left := fun x => Subtype.ext (by simp [radial, Ψ, tangentMap])
          map_one_left := fun x => radial_eq_of_eq (by simp) }⟩
    rw [forget_map, hw, map_sub, map_sub, singularCohomologyB.map_map, singularCohomologyB.map_map,
      singularCohomologyB.map_map, singularCohomologyB.map_map,
      singularCohomologyB.map_eq_of_homotopic ℤ ℤ 2 H]
    rfl
  obtain ⟨u, hu', huniq⟩ := existsUnique_isThomClass h hF
  obtain rfl := huniq _ hu
  refine Or.inl ⟨0, hF, hF, _, fun v => ⟨huniq v, fun e => e ▸ hu⟩, fun x => ?_⟩
  exact (Eq.congr_right habs.symm).trans (bijective_map_projection (F := F) (V := V) ℤ 2).1.eq_iff

end SeibergWitten.PlaneField
