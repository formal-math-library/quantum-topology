/-
Pull-backs of the classes of `(ℝ^n, ℝ^n ∖ 0)` along linear isomorphisms that preserve or reverse
an orientation.
-/
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.RelativeCohomology.BundleSection
import Canon.Lemmas.RelativeCohomology.CrossProduct
import Canon.Lemmas.RelativeCohomology.EuclideanGenerator
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.RelativeCohomology.LineBundle
import Canon.Lemmas.RelativeCohomology.OrientationLine

/-!
# Linear isomorphisms, orientations and the classes of `H^k(ℝ^n, ℝ^n ∖ 0)`

The real `n × n` matrices of positive determinant form a path-connected set, so a linear
isomorphism of `ℝ^n` of positive determinant is homotopic to the identity through linear
isomorphisms, which are maps of the pair `(ℝ^n, ℝ^n ∖ 0)`.  It induces the identity of the
relative cohomology.  It follows that two linear isomorphisms `V → ℝ^n` that carry an orientation
of `V` to the same orientation of `ℝ^n` induce the same homomorphism
`H^k(ℝ^n, ℝ^n ∖ 0) → H^k(V, V ∖ 0)`.

The reflection of `ℝ^(n+1)` in the last coordinate reverses the orientations and pulls the
generator `e_(n+1)`, the cross product `e_n × e`, back to its opposite, as the negation of the
line pulls `e` back to `-e`.

Over a point, a class of the trivial bundle with fibre `ℝ^n` is the pull-back, along the fibre
coordinate, of its restriction to the fibre pair.

* `Orientation.map_trans`, `Orientation.map_neg'`: the orientations carried by a composite and
  from an opposite.
* `AlgebraicTopology.relativeCohomology.map_eq_self_of_det_pos`,
  `AlgebraicTopology.relativeCohomology.map_eq_self_of_map_orientation_eq`.
* `AlgebraicTopology.relativeCohomology.map_eq_map_of_map_orientation_eq`.
* `AlgebraicTopology.relativeCohomology.reflectLast`,
  `AlgebraicTopology.relativeCohomology.map_reflectLast_euclideanGenerator`,
  `AlgebraicTopology.relativeCohomology.map_trans_reflectLast_orientation`,
  `AlgebraicTopology.relativeCohomology.map_trans_reflectLast_euclideanGenerator`.
* `AlgebraicTopology.relativeCohomology.map_euclideanGenerator_of_map_orientation_eq_neg`,
  `AlgebraicTopology.relativeCohomology.map_neg_orientation_of_odd`,
  `AlgebraicTopology.relativeCohomology.map_eq_neg_map_of_odd`: isomorphisms that reverse an
  orientation, and the negation of `ℝ^n` for `n` odd.
* `Bundle.trivialCoordinate`, `Bundle.map_fiberInclusion_eq_iff_of_unit`.
* `Bundle.fiberNeg`: the fibrewise multiplication by `-1` of a real vector bundle.
-/

universe v

open AlgebraicTopology Matrix

/-- A composite of linear isomorphisms carries an orientation to the image, under the second
isomorphism, of its image under the first. -/
theorem Orientation.map_trans {M N P : Type*} [AddCommMonoid M] [Module ℝ M] [AddCommMonoid N]
    [Module ℝ N] [AddCommMonoid P] [Module ℝ P] (ι : Type*) (e₁ : M ≃ₗ[ℝ] N) (e₂ : N ≃ₗ[ℝ] P)
    (o : Orientation ℝ M ι) :
    Orientation.map ι (e₁.trans e₂) o = Orientation.map ι e₂ (Orientation.map ι e₁ o) := by
  induction o using Module.Ray.ind with
  | h v hv =>
    rw [Orientation.map_apply, Orientation.map_apply, Orientation.map_apply]
    rfl

/-- A linear isomorphism carries the opposite of an orientation to the opposite of the image of
the orientation, for modules over `ℝ` that are not assumed to have opposites. -/
theorem Orientation.map_neg' {M N : Type*} [AddCommMonoid M] [Module ℝ M] [AddCommMonoid N]
    [Module ℝ N] (ι : Type*) (e : M ≃ₗ[ℝ] N) (o : Orientation ℝ M ι) :
    Orientation.map ι e (-o) = -Orientation.map ι e o :=
  Module.Ray.map_neg _ o

namespace AlgebraicTopology.relativeCohomology

variable (R : Type) [CommRing R] (A : Type) [AddCommGroup A] [Module R A] (n k : ℕ)

/-- A linear isomorphism of `ℝ^n` of positive determinant induces the identity of
`H^k(ℝ^n, ℝ^n ∖ 0; A)`: a path of matrices of positive determinant from its matrix to the unit
matrix is a homotopy from it to the identity through maps of the pair. -/
theorem map_eq_self_of_det_pos (φ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (hφ : 0 < LinearMap.det (φ.toLinearEquiv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    (c : relativeCohomology R (Fin n → ℝ) A ({0}ᶜ : Set (Fin n → ℝ)) k) :
    map R A k (⟨φ, φ.continuous⟩ : C(Fin n → ℝ, Fin n → ℝ)) φ.mapsTo_compl_zero c = c := by
  have hA : LinearMap.toMatrix' (φ.toLinearEquiv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ∈
      DetPos (Fin n) := by
    change 0 < det (LinearMap.toMatrix' (φ.toLinearEquiv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    rwa [LinearMap.det_toMatrix']
  obtain ⟨γ, hγ⟩ := joinedIn_detPos_one hA
  let H : C(unitInterval × (Fin n → ℝ), Fin n → ℝ) :=
    ⟨fun p => (γ p.1).mulVec p.2, (γ.continuous.comp continuous_fst).matrix_mulVec continuous_snd⟩
  have h0 : ∀ x, H (0, x) = (⟨φ, φ.continuous⟩ : C(Fin n → ℝ, Fin n → ℝ)) x := by
    intro x
    change (γ 0).mulVec x = φ x
    rw [γ.source, LinearMap.toMatrix'_mulVec]
    rfl
  have h1 : ∀ x, H (1, x) = ContinuousMap.id (Fin n → ℝ) x := by
    intro x
    change (γ 1).mulVec x = x
    rw [γ.target, one_mulVec]
  have hH : ∀ t, ∀ x ∈ ({0}ᶜ : Set (Fin n → ℝ)), H (t, x) ∈ ({0}ᶜ : Set (Fin n → ℝ)) :=
    fun t x hx h => hx (eq_zero_of_mulVec_eq_zero (ne_of_gt (hγ t)) h)
  rw [map_eq_of_homotopy R A k φ.mapsTo_compl_zero (fun _ hx => hx) H h0 h1 hH]
  exact LinearMap.congr_fun (map_id R A _ k fun _ hx => hx) c

/-- A linear isomorphism of `ℝ^n` that preserves an orientation induces the identity of
`H^k(ℝ^n, ℝ^n ∖ 0; A)`. -/
theorem map_eq_self_of_map_orientation_eq (φ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (o : Orientation ℝ (Fin n → ℝ) (Fin n))
    (h : Orientation.map (Fin n) φ.toLinearEquiv o = o)
    (c : relativeCohomology R (Fin n → ℝ) A ({0}ᶜ : Set (Fin n → ℝ)) k) :
    map R A k (⟨φ, φ.continuous⟩ : C(Fin n → ℝ, Fin n → ℝ)) φ.mapsTo_compl_zero c = c :=
  map_eq_self_of_det_pos R A n k φ ((Orientation.map_eq_iff_det_pos _ _ (by simp)).1 h) c

/-- Two linear isomorphisms `V → ℝ^n` that carry an orientation of `V` to the same orientation
of `ℝ^n` induce the same homomorphism `H^k(ℝ^n, ℝ^n ∖ 0; A) → H^k(V, V ∖ 0; A)`. -/
theorem map_eq_map_of_map_orientation_eq {V : Type} [AddCommMonoid V] [Module ℝ V]
    [TopologicalSpace V] (φ ψ : V ≃L[ℝ] (Fin n → ℝ)) (o : Orientation ℝ V (Fin n))
    (h : Orientation.map (Fin n) φ.toLinearEquiv o = Orientation.map (Fin n) ψ.toLinearEquiv o)
    (c : relativeCohomology R (Fin n → ℝ) A ({0}ᶜ : Set (Fin n → ℝ)) k) :
    map R A k (⟨φ, φ.continuous⟩ : C(V, Fin n → ℝ)) φ.mapsTo_compl_zero c =
      map R A k (⟨ψ, ψ.continuous⟩ : C(V, Fin n → ℝ)) ψ.mapsTo_compl_zero c := by
  have hχ : Orientation.map (Fin n) (φ.symm.trans ψ).toLinearEquiv
      (Orientation.map (Fin n) φ.toLinearEquiv o) =
      Orientation.map (Fin n) φ.toLinearEquiv o := by
    have h1 := Orientation.map_trans (Fin n) φ.toLinearEquiv (φ.symm.trans ψ).toLinearEquiv o
    have h2 : φ.toLinearEquiv.trans (φ.symm.trans ψ).toLinearEquiv = ψ.toLinearEquiv :=
      LinearEquiv.ext fun v => congrArg ψ (φ.symm_apply_apply v)
    rw [h2] at h1
    rw [← h1, h]
  have hc := map_eq_self_of_map_orientation_eq R A n k (φ.symm.trans ψ) _ hχ c
  have hcomp := map_map R A k (⟨φ.symm.trans ψ, (φ.symm.trans ψ).continuous⟩ :
    C(Fin n → ℝ, Fin n → ℝ)) (⟨φ, φ.continuous⟩ : C(V, Fin n → ℝ))
    (φ.symm.trans ψ).mapsTo_compl_zero φ.mapsTo_compl_zero c
    (fun _ hx => (φ.symm.trans ψ).mapsTo_compl_zero (φ.mapsTo_compl_zero hx))
  rw [hc] at hcomp
  have key : ∀ (f g : C(V, Fin n → ℝ)) (_ : f = g)
      (hf : Set.MapsTo f ({0}ᶜ : Set V) ({0}ᶜ : Set (Fin n → ℝ)))
      (hg : Set.MapsTo g ({0}ᶜ : Set V) ({0}ᶜ : Set (Fin n → ℝ))),
      map R A k f hf c = map R A k g hg c := by
    rintro f g rfl hf hg
    rfl
  exact hcomp.trans (key _ _ (ContinuousMap.ext fun v => congrArg ψ (φ.symm_apply_apply v)) _ _)

end AlgebraicTopology.relativeCohomology

namespace AlgebraicTopology.relativeCohomology

/-! ### The reflection in the last coordinate -/

variable (R : Type) [CommRing R]

/-- The negation of the line, as a continuous map. -/
def negLine : C(ℝ, ℝ) := ⟨fun x => -x, continuous_neg⟩

/-- The negation of the line maps the complement of the origin into itself. -/
theorem mapsTo_negLine : Set.MapsTo negLine ({0}ᶜ : Set ℝ) ({0}ᶜ : Set ℝ) :=
  fun _ hx h => hx (neg_eq_zero.1 h)

/-- The negation of the line pulls the class `e` back to `-e`. -/
theorem map_negLine_lineGenerator :
    map R R 1 negLine mapsTo_negLine (lineGenerator R) = -lineGenerator R := by
  have hc : Continuous ((id : ℝ → ℝ) ∘ negLine) := negLine.continuous
  have hS : ∀ x ∈ ({0}ᶜ : Set ℝ), ((id : ℝ → ℝ) ∘ negLine) x ≠ 0 := fun x hx => mapsTo_negLine hx
  have key : stepClass R hc hS = lineGenerator R := by
    obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_lineGenerator R (stepClass R hc hS)
    have hγ : Path (-1 : ℝ) 1 := ⟨⟨fun t => 2 * (t : ℝ) - 1, by fun_prop⟩, by norm_num, by norm_num⟩
    have h1 := evalPath_stepClass R hc hS (x := -1) (y := 1) (by norm_num) (by norm_num) hγ
    have h2 := evalPath_lineGenerator R (x := -1) (y := 1) (by norm_num) one_pos hγ
    rw [hr, map_smul, h2] at h1
    have h3 : r = 1 := by
      have : r • (-1 : R) = -1 := by
        rw [h1]
        simp [negLine]
      simpa using this
    rw [hr, h3, one_smul]
  rw [lineGenerator_eq_neg_stepClass, map_neg,
    map_stepClass R negLine mapsTo_negLine continuous_id id_ne_zero_of_mem_compl_zero hc hS, key,
    lineGenerator_eq_neg_stepClass]

/-- The reflection of `ℝ^(n+1)` in the last coordinate. -/
def reflectLast (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if i = Fin.last n then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

/-- The coordinates of the image of a point under the reflection in the last coordinate. -/
theorem reflectLast_apply (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    reflectLast n x i = if i = Fin.last n then -x i else x i := by
  change (if i = Fin.last n then ContinuousLinearEquiv.neg ℝ else
    ContinuousLinearEquiv.refl ℝ ℝ) (x i) = _
  split_ifs <;> rfl

/-- Splitting off the last coordinate after the reflection in the last coordinate is the
negation of the second factor after the splitting. -/
theorem euclideanSplitLast_comp_reflectLast (n : ℕ) :
    (euclideanSplitLast n).comp
        (⟨reflectLast n, (reflectLast n).continuous⟩ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)) =
      ((ContinuousMap.id (Fin n → ℝ)).prodMap negLine).comp (euclideanSplitLast n) := by
  refine ContinuousMap.ext fun x => Prod.ext (funext fun i => ?_) ?_
  · change reflectLast n x i.castSucc = x i.castSucc
    rw [reflectLast_apply, if_neg (Fin.castSucc_lt_last i).ne]
  · change reflectLast n x (Fin.last n) = -x (Fin.last n)
    rw [reflectLast_apply, if_pos rfl]

/-- The reflection of `ℝ^(n+1)` in the last coordinate pulls the generator `e_(n+1)` back to its
opposite. -/
theorem map_reflectLast_euclideanGenerator (n : ℕ) :
    map R R (n + 1)
        (⟨reflectLast n, (reflectLast n).continuous⟩ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ))
        (reflectLast n).mapsTo_compl_zero (euclideanGenerator R (n + 1)) =
      -euclideanGenerator R (n + 1) := by
  have hA : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ))) :
      Set ↥(Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) :
        Set ((Fin n → ℝ) × ℝ))) :=
    isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _
  have hB : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :
      Set ↥(Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) :
        Set ((Fin n → ℝ) × ℝ))) :=
    isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton
  have hid : Set.MapsTo (ContinuousMap.id (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ))
      ({0}ᶜ : Set (Fin n → ℝ)) := fun _ hx => hx
  have hprod := (mapsTo_prodMap_preimage_fst (ContinuousMap.id (Fin n → ℝ)) negLine
    hid).union_union (mapsTo_prodMap_preimage_snd (ContinuousMap.id (Fin n → ℝ)) negLine
    mapsTo_negLine)
  have key : ∀ (f g : C(Fin (n + 1) → ℝ, (Fin n → ℝ) × ℝ)) (_ : f = g)
      (hf : Set.MapsTo f ({0}ᶜ : Set (Fin (n + 1) → ℝ))
        (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)))
      (hg : Set.MapsTo g ({0}ᶜ : Set (Fin (n + 1) → ℝ))
        (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)))
      (c : relativeCohomology R ((Fin n → ℝ) × ℝ) R
        (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) (n + 1)),
      map R R (n + 1) f hf c = map R R (n + 1) g hg c := by
    rintro f g rfl hf hg c
    rfl
  have hc : Set.MapsTo ((euclideanSplitLast n).comp
      (⟨reflectLast n, (reflectLast n).continuous⟩ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)))
      ({0}ᶜ : Set (Fin (n + 1) → ℝ))
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :=
    fun _ hx => mapsTo_euclideanSplitLast n ((reflectLast n).mapsTo_compl_zero hx)
  have hc' : Set.MapsTo (((ContinuousMap.id (Fin n → ℝ)).prodMap negLine).comp
      (euclideanSplitLast n)) ({0}ᶜ : Set (Fin (n + 1) → ℝ))
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :=
    fun _ hx => hprod (mapsTo_euclideanSplitLast n hx)
  have h1 := map_map R R (n + 1) (euclideanSplitLast n)
    (⟨reflectLast n, (reflectLast n).continuous⟩ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ))
    (mapsTo_euclideanSplitLast n) (reflectLast n).mapsTo_compl_zero
    (crossProduct R hA hB (euclideanGenerator R n) (lineGenerator R)) hc
  have h2 := key _ _ (euclideanSplitLast_comp_reflectLast n) hc hc'
    (crossProduct R hA hB (euclideanGenerator R n) (lineGenerator R))
  have h3 := map_map R R (n + 1) ((ContinuousMap.id (Fin n → ℝ)).prodMap negLine)
    (euclideanSplitLast n) hprod (mapsTo_euclideanSplitLast n)
    (crossProduct R hA hB (euclideanGenerator R n) (lineGenerator R)) hc'
  have h4 := map_crossProduct R hA hB hA hB (ContinuousMap.id (Fin n → ℝ)) negLine hid
    mapsTo_negLine (euclideanGenerator R n) (lineGenerator R)
  rw [map_negLine_lineGenerator, LinearMap.congr_fun (map_id R R _ n hid) (euclideanGenerator R n),
    map_neg] at h4
  rw [h4, map_neg] at h3
  rw [euclideanGenerator_succ, map_smul, ← smul_neg]
  exact congrArg ((-1 : R) ^ n • ·) (h1.trans (h2.trans h3.symm))

/-- The reflection of `ℝ^(n+1)` in the last coordinate has determinant `-1`. -/
theorem det_reflectLast (n : ℕ) :
    LinearMap.det ((reflectLast n).toLinearEquiv : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      -1 := by
  have h : LinearMap.toMatrix'
      ((reflectLast n).toLinearEquiv : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      Matrix.diagonal fun i => if i = Fin.last n then (-1 : ℝ) else 1 := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    change reflectLast n (Pi.single j 1) i = _
    rw [reflectLast_apply, Pi.single_apply]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij]
    · rw [if_neg hij, if_neg hij, neg_zero, ite_self]
  rw [← LinearMap.det_toMatrix', h, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ,
    if_pos (Finset.mem_univ _)]

/-- The reflection of `ℝ^(n+1)` in the last coordinate reverses every orientation. -/
theorem map_reflectLast_orientation (n : ℕ)
    (o : Orientation ℝ (Fin (n + 1) → ℝ) (Fin (n + 1))) :
    Orientation.map (Fin (n + 1)) (reflectLast n).toLinearEquiv o = -o := by
  rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp), det_reflectLast]
  norm_num

/-- A linear isomorphism `V → ℝ^(n+1)` followed by the reflection in the last coordinate carries
an orientation of `V` to the opposite of the orientation that the isomorphism carries it to. -/
theorem map_trans_reflectLast_orientation {V : Type} [AddCommMonoid V] [Module ℝ V]
    [TopologicalSpace V] (n : ℕ) (φ : V ≃L[ℝ] (Fin (n + 1) → ℝ))
    (o : Orientation ℝ V (Fin (n + 1))) :
    Orientation.map (Fin (n + 1)) (φ.trans (reflectLast n)).toLinearEquiv o =
      -Orientation.map (Fin (n + 1)) φ.toLinearEquiv o :=
  (Orientation.map_trans (Fin (n + 1)) φ.toLinearEquiv (reflectLast n).toLinearEquiv o).trans
    (map_reflectLast_orientation n _)

/-- A linear isomorphism `V → ℝ^(n+1)` followed by the reflection in the last coordinate pulls
the generator `e_(n+1)` back to the opposite of its pull-back along the isomorphism. -/
theorem map_trans_reflectLast_euclideanGenerator {V : Type} [AddCommMonoid V] [Module ℝ V]
    [TopologicalSpace V] (n : ℕ) (φ : V ≃L[ℝ] (Fin (n + 1) → ℝ)) :
    map R R (n + 1) (⟨φ.trans (reflectLast n), (φ.trans (reflectLast n)).continuous⟩ :
        C(V, Fin (n + 1) → ℝ)) (φ.trans (reflectLast n)).mapsTo_compl_zero
        (euclideanGenerator R (n + 1)) =
      -map R R (n + 1) (⟨φ, φ.continuous⟩ : C(V, Fin (n + 1) → ℝ)) φ.mapsTo_compl_zero
        (euclideanGenerator R (n + 1)) := by
  have h := map_map R R (n + 1)
    (⟨reflectLast n, (reflectLast n).continuous⟩ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ))
    (⟨φ, φ.continuous⟩ : C(V, Fin (n + 1) → ℝ)) (reflectLast n).mapsTo_compl_zero
    φ.mapsTo_compl_zero (euclideanGenerator R (n + 1))
    (φ.trans (reflectLast n)).mapsTo_compl_zero
  rw [map_reflectLast_euclideanGenerator, map_neg] at h
  exact h.symm

/-- A linear isomorphism of `ℝ^(n+1)` that reverses an orientation pulls the generator `e_(n+1)`
back to its opposite. -/
theorem map_euclideanGenerator_of_map_orientation_eq_neg (n : ℕ)
    (φ : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (o : Orientation ℝ (Fin (n + 1) → ℝ) (Fin (n + 1)))
    (h : Orientation.map (Fin (n + 1)) φ.toLinearEquiv o = -o) :
    map R R (n + 1) (⟨φ, φ.continuous⟩ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ))
        φ.mapsTo_compl_zero (euclideanGenerator R (n + 1)) = -euclideanGenerator R (n + 1) := by
  have hχ : Orientation.map (Fin (n + 1)) (φ.trans (reflectLast n)).toLinearEquiv o = o := by
    rw [map_trans_reflectLast_orientation, h]
    exact neg_neg o
  have h1 := map_eq_self_of_map_orientation_eq R R (n + 1) (n + 1) (φ.trans (reflectLast n)) o hχ
    (euclideanGenerator R (n + 1))
  rw [map_trans_reflectLast_euclideanGenerator] at h1
  exact neg_eq_iff_eq_neg.1 h1

/-- The negation of `ℝ^n`, for `n` odd, reverses every orientation. -/
theorem map_neg_orientation_of_odd {n : ℕ} (hn : Odd n)
    (o : Orientation ℝ (Fin n → ℝ) (Fin n)) :
    Orientation.map (Fin n) (ContinuousLinearEquiv.neg ℝ (M := Fin n → ℝ)).toLinearEquiv o =
      -o := by
  have hdet : LinearMap.det ((ContinuousLinearEquiv.neg ℝ (M := Fin n → ℝ)).toLinearEquiv :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = -1 := by
    have h1 : ((ContinuousLinearEquiv.neg ℝ (M := Fin n → ℝ)).toLinearEquiv :
        (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = (-1 : ℝ) • LinearMap.id :=
      LinearMap.ext fun x => (neg_one_smul ℝ x).symm
    rw [h1, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, hn.neg_one_pow, mul_one]
  rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp), hdet]
  norm_num

/-- Let `φ : V → ℝ^n` be a linear isomorphism, for `n` odd, and let `j` and `k` be maps of pairs
`(V, V ∖ 0) → (X, S)` with `k v = j (-v)`, in the form `k v = j (φ⁻¹ (-φ v))`.  A class of
`(X, S)` that `j` pulls back to `φ^* e_n` is pulled back by `k` to `-φ^* e_n`. -/
theorem map_eq_neg_map_of_odd {V X : Type} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    [TopologicalSpace X] {S : Set X} {n : ℕ} (hn : Odd n) (φ : V ≃L[ℝ] (Fin n → ℝ))
    (j k : C(V, X)) (hj : Set.MapsTo j ({0}ᶜ : Set V) S) (hk : Set.MapsTo k ({0}ᶜ : Set V) S)
    (hjk : ∀ v, k v = j (φ.symm (-φ v))) (u : relativeCohomology R X R S n)
    (hu : map R R n j hj u = map R R n (⟨φ, φ.continuous⟩ : C(V, Fin n → ℝ))
      φ.mapsTo_compl_zero (euclideanGenerator R n)) :
    map R R n k hk u = -map R R n (⟨φ, φ.continuous⟩ : C(V, Fin n → ℝ))
      φ.mapsTo_compl_zero (euclideanGenerator R n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.pos; omega⟩
  let g : V ≃L[ℝ] V := (φ.trans (ContinuousLinearEquiv.neg ℝ)).trans φ.symm
  have hk' : k = j.comp (⟨g, g.continuous⟩ : C(V, V)) := ContinuousMap.ext hjk
  subst hk'
  have hφg : (⟨φ, φ.continuous⟩ : C(V, Fin (m + 1) → ℝ)).comp (⟨g, g.continuous⟩ : C(V, V)) =
      (⟨ContinuousLinearEquiv.neg ℝ, (ContinuousLinearEquiv.neg ℝ).continuous⟩ :
        C(Fin (m + 1) → ℝ, Fin (m + 1) → ℝ)).comp (⟨φ, φ.continuous⟩ : C(V, Fin (m + 1) → ℝ)) :=
    ContinuousMap.ext fun v => φ.apply_symm_apply _
  have h1 := map_map R R (m + 1) j (⟨g, g.continuous⟩ : C(V, V)) hj g.mapsTo_compl_zero u hk
  have h2 := map_map R R (m + 1) (⟨φ, φ.continuous⟩ : C(V, Fin (m + 1) → ℝ))
    (⟨g, g.continuous⟩ : C(V, V)) φ.mapsTo_compl_zero g.mapsTo_compl_zero
    (euclideanGenerator R (m + 1)) fun _ hx => φ.mapsTo_compl_zero (g.mapsTo_compl_zero hx)
  have h3 := map_map R R (m + 1)
    (⟨ContinuousLinearEquiv.neg ℝ, (ContinuousLinearEquiv.neg ℝ).continuous⟩ :
      C(Fin (m + 1) → ℝ, Fin (m + 1) → ℝ)) (⟨φ, φ.continuous⟩ : C(V, Fin (m + 1) → ℝ))
    (ContinuousLinearEquiv.neg ℝ).mapsTo_compl_zero φ.mapsTo_compl_zero
    (euclideanGenerator R (m + 1))
    fun _ hx => (ContinuousLinearEquiv.neg ℝ).mapsTo_compl_zero (φ.mapsTo_compl_zero hx)
  rw [map_euclideanGenerator_of_map_orientation_eq_neg R m (ContinuousLinearEquiv.neg ℝ)
    (Pi.basisFun ℝ (Fin (m + 1))).orientation (map_neg_orientation_of_odd hn _), map_neg] at h3
  have key : ∀ (f f' : C(V, Fin (m + 1) → ℝ)) (_ : f = f')
      (hf : Set.MapsTo f ({0}ᶜ : Set V) ({0}ᶜ : Set (Fin (m + 1) → ℝ)))
      (hf' : Set.MapsTo f' ({0}ᶜ : Set V) ({0}ᶜ : Set (Fin (m + 1) → ℝ))),
      map R R (m + 1) f hf (euclideanGenerator R (m + 1)) =
        map R R (m + 1) f' hf' (euclideanGenerator R (m + 1)) := by
    rintro f f' rfl hf hf'
    rfl
  rw [← h1, hu, h2]
  exact (key _ _ hφg _
    (fun _ hx => (ContinuousLinearEquiv.neg ℝ).mapsTo_compl_zero (φ.mapsTo_compl_zero hx))).trans
    h3.symm

end AlgebraicTopology.relativeCohomology

namespace Bundle

open AlgebraicTopology.relativeCohomology

variable (R : Type) [CommRing R] (A : Type) [AddCommGroup A] [Module R A] (n k : ℕ)
  (B : Type) [TopologicalSpace B]

/-- The fibre coordinate of the trivial bundle with fibre `ℝ^n`, as a continuous map of the total
space to `ℝ^n`. -/
def trivialCoordinate : C(TotalSpace (Fin n → ℝ) (Trivial B (Fin n → ℝ)), Fin n → ℝ) :=
  ⟨fun p => p.2, continuous_snd.comp (Trivial.homeomorphProd B (Fin n → ℝ)).continuous⟩

/-- The fibre coordinate of the trivial bundle maps the deleted space into `ℝ^n ∖ 0`. -/
theorem mapsTo_trivialCoordinate :
    Set.MapsTo (trivialCoordinate n B) (deletedSpace (Fin n → ℝ) (Trivial B (Fin n → ℝ)))
      ({0}ᶜ : Set (Fin n → ℝ)) :=
  fun _ hp => hp

/-- The pull-back of a class of `(ℝ^n, ℝ^n ∖ 0)` along the fibre coordinate of the trivial bundle
restricts to the class on every fibre pair. -/
theorem map_fiberInclusion_map_trivialCoordinate (b : B)
    (c : relativeCohomology R (Fin n → ℝ) A ({0}ᶜ : Set (Fin n → ℝ)) k) :
    map R A k (fiberInclusion (Fin n → ℝ) (Trivial B (Fin n → ℝ)) b)
        (mapsTo_fiberInclusion (Fin n → ℝ) (Trivial B (Fin n → ℝ)) b)
        (map R A k (trivialCoordinate n B) (mapsTo_trivialCoordinate n B) c) = c := by
  refine (map_map R A k (trivialCoordinate n B)
    (fiberInclusion (Fin n → ℝ) (Trivial B (Fin n → ℝ)) b) (mapsTo_trivialCoordinate n B)
    (mapsTo_fiberInclusion (Fin n → ℝ) (Trivial B (Fin n → ℝ)) b) c fun _ hx => hx).trans ?_
  exact LinearMap.congr_fun (map_id R A _ k fun _ hx => hx) c

/-- Over a point, a class of the trivial bundle with fibre `ℝ^n` is the pull-back, along the
fibre coordinate, of its restriction to the fibre pair. -/
theorem map_trivialCoordinate_map_fiberInclusion
    (u : relativeCohomology R (TotalSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) A
      (deletedSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) k) :
    map R A k (trivialCoordinate n Unit) (mapsTo_trivialCoordinate n Unit)
        (map R A k (fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ())
          (mapsTo_fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ()) u) = u := by
  refine (map_map R A k (fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ())
    (trivialCoordinate n Unit) (mapsTo_fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ())
    (mapsTo_trivialCoordinate n Unit) u fun _ hx => hx).trans ?_
  exact LinearMap.congr_fun (map_id R A _ k fun _ hx => hx) u

/-- Over a point, the classes of the trivial bundle with fibre `ℝ^n` with a given restriction to
the fibre pair: the pull-back of the restriction along the fibre coordinate only. -/
theorem map_fiberInclusion_eq_iff_of_unit
    (u : relativeCohomology R (TotalSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) A
      (deletedSpace (Fin n → ℝ) (Trivial Unit (Fin n → ℝ))) k)
    (c : relativeCohomology R (Fin n → ℝ) A ({0}ᶜ : Set (Fin n → ℝ)) k) :
    map R A k (fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ())
        (mapsTo_fiberInclusion (Fin n → ℝ) (Trivial Unit (Fin n → ℝ)) ()) u = c ↔
      u = map R A k (trivialCoordinate n Unit) (mapsTo_trivialCoordinate n Unit) c := by
  constructor
  · rintro rfl
    exact (map_trivialCoordinate_map_fiberInclusion R A n k u).symm
  · rintro rfl
    exact map_fiberInclusion_map_trivialCoordinate R A n k Unit () c

end Bundle

namespace Bundle

/-! ### The fibrewise multiplication by `-1` -/

variable {B : Type} (F : Type v) (E : B → Type) [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The fibrewise multiplication by `-1` of a real vector bundle, as a continuous map of the total
space. -/
def fiberNeg : C(TotalSpace F E, TotalSpace F E) :=
  ⟨fun p => ⟨p.1, (-1 : ℝ) • p.2⟩,
    (continuous_fiberSMul F E).comp (continuous_const.prodMk continuous_id)⟩

/-- The fibrewise multiplication by `-1` maps the deleted space into itself. -/
theorem mapsTo_fiberNeg : Set.MapsTo (fiberNeg F E) (deletedSpace F E) (deletedSpace F E) := by
  intro p hp h
  refine hp ?_
  have h1 : (-1 : ℝ) • ((-1 : ℝ) • p.2) = 0 := by
    rw [show (-1 : ℝ) • p.2 = 0 from h, smul_zero]
  rwa [smul_smul, show (-1 : ℝ) * -1 = 1 by norm_num, one_smul] at h1

/-- The fibrewise multiplication by `-1` fixes the zero section. -/
theorem fiberNeg_comp_zeroSectionMap :
    (fiberNeg F E).comp (zeroSectionMap F E) = zeroSectionMap F E :=
  ContinuousMap.ext fun b => congrArg (TotalSpace.mk b) (smul_zero (-1 : ℝ))

end Bundle
