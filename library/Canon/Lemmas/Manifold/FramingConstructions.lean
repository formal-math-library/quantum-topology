import Canon.Lemmas.Manifold.FramingOrientation
import Canon.Lemmas.Tangle.Higher.SphereFraming
import Canon.Lemmas.Tangle.Higher.StableFramingTrivialization

/-!
# Constructions of framings of stabilised tangent bundles

A `D`-framing of a manifold `M` modelled on `E` (`Manifold.DFraming`) is a trivialization of the
bundle `ℝ^(D - dim E) ⊕ TM`.  This file builds such framings from fibrewise data.

## Main definitions

* `Bundle.prodSwapHomeomorph`: exchanging the summands of a direct sum of two bundles.
* `Manifold.DFraming.ofFamily`: the framing given by linear isomorphisms of the fibres that
  depend continuously on the point.
* `Manifold.DFraming.postcomp`: a framing followed by a linear automorphism of `ℝ^(D - dim E) × E`.
* `Manifold.DFraming.ofModel`: the framing of a model space over itself in which every fibre is
  `ℝ^(D - dim E) × E` itself.
* `Manifold.DFraming.sphere`: the `4`-framing of the unit sphere of `ℝ⁴`, from the position
  vector and the differential of the inclusion.

## Main results

* `Manifold.DFraming.exists_family_postcomp`: a framing is joined to its composite with the end
  of a path of linear automorphisms that starts at the identity.
* `ContinuousLinearEquiv.det_neg_lt_zero_of_odd_finrank`: in odd dimension the point reflection
  has negative determinant.
-/

open Bundle Module Set
open scoped Manifold Topology ContDiff

namespace Bundle

variable {B : Type*} [TopologicalSpace B] (F₁ : Type*) [TopologicalSpace F₁] (E₁ : B → Type*)
  [∀ b, TopologicalSpace (E₁ b)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  (F₂ : Type*) [TopologicalSpace F₂] (E₂ : B → Type*) [∀ b, TopologicalSpace (E₂ b)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]

/-- Exchanging the two summands of a direct sum of bundles is a homeomorphism of the total
spaces. -/
def prodSwapHomeomorph : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ≃ₜ TotalSpace (F₂ × F₁) (E₂ ×ᵇ E₁) where
  toFun p := ⟨p.1, (p.2.2, p.2.1)⟩
  invFun p := ⟨p.1, (p.2.2, p.2.1)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (FiberBundle.Prod.isInducing_diag F₂ E₂ F₁ E₁).continuous_iff.2
      ((FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous.snd.prodMk
        (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous.fst)
  continuous_invFun :=
    (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous_iff.2
      ((FiberBundle.Prod.isInducing_diag F₂ E₂ F₁ E₁).continuous.snd.prodMk
        (FiberBundle.Prod.isInducing_diag F₂ E₂ F₁ E₁).continuous.fst)

end Bundle

/-- The point reflection `v ↦ -v` of a real vector space of odd dimension has negative
determinant. -/
theorem ContinuousLinearEquiv.det_neg_lt_zero_of_odd_finrank {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (h : Odd (finrank ℝ V)) :
    LinearMap.det ((ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V) : V →ₗ[ℝ] V) < 0 := by
  have e : ((ContinuousLinearEquiv.neg ℝ : V ≃L[ℝ] V) : V →ₗ[ℝ] V) =
      (-1 : ℝ) • LinearMap.id := by
    ext v
    simp
  rw [e, LinearMap.det_smul, LinearMap.det_id, mul_one, h.neg_one_pow]
  norm_num

namespace Manifold.DFraming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {D : ℕ}

section Family

variable [IsManifold I ∞ M]

/-- The `D`-framing given by linear isomorphisms `τ x` of the fibres `T_x M × ℝ^(D - dim E)` with
`ℝ^(D - dim E) × E` such that `τ x (v, a)` depends continuously on the tangent vector `v` and on
`a`. -/
noncomputable def ofFamily (hD : finrank ℝ E ≤ D)
    (τ : ∀ x : M, (TangentSpace I x × EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
    (h : Continuous fun p : TangentBundle I M × EuclideanSpace ℝ (Fin (D - finrank ℝ E)) =>
      τ p.1.proj (p.1.2, p.2)) : DFraming I M D where
  finrank_le := hD
  toFraming := Bundle.Framing.ofHomeomorph
    ((Bundle.prodSwapHomeomorph (EuclideanSpace ℝ (Fin (D - finrank ℝ E)))
      (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E)))) E (TangentSpace I)).trans
        (HigherTangle.StableFraming.ofContinuous τ h).toHomeomorph)
    (fun _ => rfl)
    fun x => ⟨fun v w => map_add (τ x) (v.2, v.1) (w.2, w.1),
      fun c v => map_smul (τ x) c (v.2, v.1)⟩

/-- The framing of a family of fibre isomorphisms applies them. -/
theorem ofFamily_apply (hD : finrank ℝ E ≤ D)
    (τ : ∀ x : M, (TangentSpace I x × EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
    (h : Continuous fun p : TangentBundle I M × EuclideanSpace ℝ (Fin (D - finrank ℝ E)) =>
      τ p.1.proj (p.1.2, p.2)) (x : M) (a : EuclideanSpace ℝ (Fin (D - finrank ℝ E)))
    (v : TangentSpace I x) :
    (ofFamily hD τ h).toFraming.toTrivialization ⟨x, (a, v)⟩ = (x, τ x (v, a)) :=
  rfl

/-- The framing of a family of fibre isomorphisms which at `x` is the identity of
`ℝ^(D - dim E)` together with a linear isomorphism `e` of the tangent space at `x` with `E`
carries the product of an orientation of `ℝ^(D - dim E)` and an orientation `o` of the tangent
space to the product of the first and the image of `o` under `e`. -/
theorem map_fiberEquiv_ofFamily_prod (hD : finrank ℝ E ≤ D)
    (τ : ∀ x : M, (TangentSpace I x × EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
    (h : Continuous fun p : TangentBundle I M × EuclideanSpace ℝ (Fin (D - finrank ℝ E)) =>
      τ p.1.proj (p.1.2, p.2)) (x : M) (e : TangentSpace I x ≃ₗ[ℝ] E)
    (he : ∀ (v : TangentSpace I x) (a : EuclideanSpace ℝ (Fin (D - finrank ℝ E))),
      τ x (v, a) = (a, e v))
    (ωA : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E))))))
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    _root_.Orientation.map
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x)))
        ((ofFamily hD τ h).fiberEquiv x) (_root_.Orientation.prod ωA o) =
      _root_.Orientation.prod ωA (_root_.Orientation.map (Fin (finrank ℝ E)) e o) := by
  have h1 : (ofFamily hD τ h).fiberEquiv x =
      (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)))).prodCongr e :=
    LinearEquiv.ext fun w => he w.2 w.1
  rw [h1]
  have h2 := _root_.Orientation.map_prodCongr_prod (F := TangentSpace I x)
    (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)))) e ωA o
  rw [_root_.Orientation.map_refl] at h2
  exact h2

end Family

variable [IsManifold I 1 M]

/-- A `D`-framing followed by a linear automorphism of `ℝ^(D - dim E) × E`. -/
noncomputable def postcomp (φ : DFraming I M D)
    (T : (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) : DFraming I M D where
  finrank_le := φ.finrank_le
  toFraming := Bundle.Framing.ofHomeomorph
    (φ.toHomeomorph.trans ((Homeomorph.refl M).prodCongr T.toHomeomorph))
    (fun p => φ.toTrivialization_fst p)
    fun x => LinearMap.isLinear
      ((T : EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) ∘ₗ (φ.fiberEquiv x).toLinearMap)

/-- The value of a framing followed by a linear automorphism. -/
theorem postcomp_apply (φ : DFraming I M D)
    (T : (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
    (p : TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
      (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I)) :
    (φ.postcomp T).toFraming.toTrivialization p =
      ((φ.toFraming.toTrivialization p).1, T (φ.toFraming.toTrivialization p).2) :=
  rfl

/-- The determinant of a framing followed by a linear automorphism is the product of the
determinants. -/
theorem fiberDet_postcomp (φ : DFraming I M D)
    (T : (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) (x : M) :
    (φ.postcomp T).fiberDet x =
      LinearMap.det (T : EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E →ₗ[ℝ] _) * φ.fiberDet x := by
  rw [fiberDet, fiberDet, ← LinearMap.det_comp]
  rfl

/-- A framing followed by a linear automorphism of positive determinant carries the same
orientations of a tangent space, with an orientation of `ℝ^(D - dim E)`, to a given product
orientation. -/
theorem map_fiberEquiv_postcomp_prod_eq_iff_of_det_pos (φ : DFraming I M D)
    (T : (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
    (hT : 0 < LinearMap.det (T : EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E →ₗ[ℝ] _)) (x : M)
    (ωA : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E))))))
    (ωE : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    _root_.Orientation.map
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x)))
        ((φ.postcomp T).fiberEquiv x) (_root_.Orientation.prod ωA o) =
          _root_.Orientation.prod ωA ωE ↔
      _root_.Orientation.map
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x)))
        (φ.fiberEquiv x) (_root_.Orientation.prod ωA o) = _root_.Orientation.prod ωA ωE := by
  have h : (φ.postcomp T).fiberAut x = (φ.fiberAut x).trans T.toLinearEquiv :=
    LinearEquiv.ext fun _ => rfl
  show _root_.Orientation.map _ ((φ.postcomp T).fiberAut x) _ = _ ↔
    _root_.Orientation.map _ (φ.fiberAut x) _ = _
  rw [h]
  exact _root_.Orientation.map_trans_prod_eq_prod_iff_of_det_pos (φ.fiberAut x) T.toLinearEquiv hT
    ωA ωE o

/-- A framing followed by a linear automorphism of negative determinant, such as a reflection,
carries the opposite orientations of a tangent space, with an orientation of `ℝ^(D - dim E)`, to
a given product orientation. -/
theorem map_fiberEquiv_postcomp_prod_eq_iff_of_det_neg (φ : DFraming I M D)
    (T : (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
    (hT : LinearMap.det (T : EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E →ₗ[ℝ] _) < 0) (x : M)
    (ωA : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E))))))
    (ωE : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    _root_.Orientation.map
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x)))
        ((φ.postcomp T).fiberEquiv x) (_root_.Orientation.prod ωA o) =
          _root_.Orientation.prod ωA ωE ↔
      _root_.Orientation.map
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × TangentSpace I x)))
        (φ.fiberEquiv x) (_root_.Orientation.prod ωA (-o)) = _root_.Orientation.prod ωA ωE := by
  have h : (φ.postcomp T).fiberAut x = (φ.fiberAut x).trans T.toLinearEquiv :=
    LinearEquiv.ext fun _ => rfl
  show _root_.Orientation.map _ ((φ.postcomp T).fiberAut x) _ = _ ↔
    _root_.Orientation.map _ (φ.fiberAut x) _ = _
  rw [h]
  exact _root_.Orientation.map_trans_prod_eq_prod_iff_of_det_neg (φ.fiberAut x) T.toLinearEquiv hT
    ωA ωE o

/-- A framing followed by a family of linear automorphisms that is continuous in the parameter
and the vector together is continuous in the parameter and the vector together. -/
theorem continuous_postcomp (φ : DFraming I M D) {X : Type*} [TopologicalSpace X]
    (T : X → (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
    (hT : Continuous fun q : X × (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) => T q.1 q.2) :
    Continuous fun q : X × TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
        (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) =>
      (φ.postcomp (T q.1)).toFraming.toTrivialization q.2 := by
  have h1 : Continuous fun q : X × TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
      (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) =>
      φ.toFraming.toTrivialization q.2 :=
    φ.toFraming.continuous_toTrivialization.comp continuous_snd
  exact (continuous_fst.comp h1).prodMk
    (hT.comp (continuous_fst.prodMk (continuous_snd.comp h1)))

/-- A framing is joined to its composite with a linear automorphism `T 1` by a continuous family
of framings, if `T 1` is the end of a continuous path `T t` of linear automorphisms that starts
at the identity: the family of the composites with the `T t`. -/
theorem exists_family_postcomp (φ : DFraming I M D)
    (T : unitInterval → (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
    (hT : Continuous fun q : unitInterval × (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) =>
      T q.1 q.2) (h0 : ∀ w, T 0 w = w) :
    ∃ K : unitInterval → DFraming I M D, K 0 = φ ∧ K 1 = φ.postcomp (T 1) ∧
      (Continuous fun q : unitInterval ×
          TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
            (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) =>
        (K q.1).toFraming.toTrivialization q.2) ∧
      ∀ (t : unitInterval) (p : TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
          (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I)),
        (K t).toFraming.toTrivialization p =
          ((φ.toFraming.toTrivialization p).1, T t (φ.toFraming.toTrivialization p).2) := by
  classical
  have h10 : (1 : unitInterval) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  have key : ∀ (t : unitInterval) (p : TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
      (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I)),
      (if t = 0 then φ else φ.postcomp (T t)).toFraming.toTrivialization p =
        ((φ.toFraming.toTrivialization p).1, T t (φ.toFraming.toTrivialization p).2) := by
    intro t p
    split_ifs with ht
    · rw [ht, h0]
    · rfl
  refine ⟨fun t => if t = 0 then φ else φ.postcomp (T t), if_pos rfl, if_neg h10, ?_, key⟩
  have e : (fun q : unitInterval × TotalSpace (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E)
        (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - finrank ℝ E))) ×ᵇ TangentSpace I) =>
      (if q.1 = 0 then φ else φ.postcomp (T q.1)).toFraming.toTrivialization q.2) =
      fun q => (φ.postcomp (T q.1)).toFraming.toTrivialization q.2 :=
    funext fun q => key q.1 q.2
  rw [e]
  exact φ.continuous_postcomp T hT

/-- Multiplication by `1 + t`, for `t` in the unit interval, as a linear automorphism. -/
noncomputable def homothety (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (t : unitInterval) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.smulLeft
    (Units.mk0 (1 + (t : ℝ)) (add_pos_of_pos_of_nonneg one_pos t.2.1).ne')

/-- The value of the multiplication by `1 + t`. -/
theorem homothety_apply (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (t : unitInterval)
    (w : V) : homothety V t w = (1 + (t : ℝ)) • w :=
  rfl

/-- The multiplication by `1 + t` is continuous in `t` and the vector together. -/
theorem continuous_homothety (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Continuous fun q : unitInterval × V => homothety V q.1 q.2 :=
  (continuous_const.add (continuous_subtype_val.comp continuous_fst)).smul continuous_snd

section Model

variable (I) in
/-- The `D`-framing of a model space `H` over itself, for `D` at least its dimension: all the
fibres of `ℝ^(D - dim E) ⊕ TH` are `ℝ^(D - dim E) × E`, and the framing is the identity on
them. -/
noncomputable def ofModel (hD : finrank ℝ E ≤ D) : DFraming I H D :=
  ofFamily hD
    (fun _ => ContinuousLinearEquiv.prodComm ℝ E (EuclideanSpace ℝ (Fin (D - finrank ℝ E))))
    (continuous_snd.prodMk
      (continuous_snd.comp ((tangentBundleModelSpaceHomeomorph I).continuous.comp continuous_fst)))

/-- The framing of a model space is the identity on every fibre. -/
theorem ofModel_apply (hD : finrank ℝ E ≤ D) (x : H)
    (a : EuclideanSpace ℝ (Fin (D - finrank ℝ E))) (v : E) :
    (ofModel I hD).toFraming.toTrivialization ⟨x, (a, v)⟩ = (x, (a, v)) :=
  rfl

/-- The determinant of the framing of a model space is `1`. -/
theorem fiberDet_ofModel (hD : finrank ℝ E ≤ D) (x : H) : (ofModel I hD).fiberDet x = 1 := by
  have h : (ofModel I hD).fiberAut x =
      LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (D - finrank ℝ E)) × E) :=
    LinearEquiv.ext fun _ => rfl
  rw [fiberDet, h, LinearEquiv.refl_toLinearMap, LinearMap.det_id]

end Model

section Sphere

/-- The `4`-framing of the unit sphere `S³` of `ℝ⁴`: on the fibre over `z` it sends the tangent
vector `v` and the number `s` of the added line to `d(incl)_z v + s z`, up to fixed linear
identifications of the added line with `ℝ` and of `ℝ⁴` with `ℝ × ℝ³`. -/
noncomputable def sphere :
    DFraming (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) 4 :=
  ofFamily (by simp)
    (fun z => ((ContinuousLinearEquiv.refl ℝ (TangentSpace (𝓡 3) z)).prodCongr
        (ContinuousLinearEquiv.ofFinrankEq (by simp))).trans
      (((HigherTangle.StableFraming.sphere 3).1 z).trans
        (ContinuousLinearEquiv.ofFinrankEq (by simp))))
    ((ContinuousLinearEquiv.continuous _).comp
      ((HigherTangle.StableFraming.sphere 3).2.1.comp
        (continuous_fst.prodMk ((ContinuousLinearEquiv.continuous _).comp continuous_snd))))

end Sphere

end Manifold.DFraming
