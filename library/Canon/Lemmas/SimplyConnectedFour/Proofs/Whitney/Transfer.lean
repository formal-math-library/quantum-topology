/-
Framed immersed spheres and their numbers, moved into the exterior of the balls.
-/
import Canon.Lemmas.DiscEmbedding.Dual.PairSum
import Canon.Lemmas.Manifold.IntersectionPullback
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Thickening

/-!
# Spheres in the exterior

Spheres which miss the closed balls along the frontiers of Whitney discs are spheres of the
interior of the exterior.  Their numbers against each other are those in the manifold, as the
inclusion is injective with positive bijective differentials.  Their numbers against the parts of
the discs beyond the balls are those against the whole discs: the rest of the discs is in the
balls.

## Main results

* `SimplyConnectedFour.exists_spheres_exterior`: the spheres and their numbers.
-/

open Set Function Filter Topology Metric Canon HandleCalculus.Wall
open Manifold (intersectionSign sumDeriv FramedImmersedSphere)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The plane as the complex numbers. -/
private abbrev toC : P₂ ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-! ### An immersed piece of a four-manifold -/

section Piece

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 4) M']
  [IsManifold (𝓡∂ 4) ∞ M'] {j : M → M'}
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]

/-- A positive map has bijective differentials. -/
private theorem bijective_mfderiv_of_preserves {o : Manifold.Orientation (𝓡∂ 4) M}
    {o' : Manifold.Orientation (𝓡∂ 4) M'} (hp : o.Preserves o' j) (x : M) :
    Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j x) := by
  obtain ⟨P, hP, -⟩ := hp x
  exact (funext hP : ⇑P = _) ▸ P.bijective

omit [IsManifold (𝓡∂ 4) ∞ M] [IsManifold (𝓡∂ 4) ∞ M'] [FiniteDimensional ℝ EA] [IsManifold IA 1 A]
  [FiniteDimensional ℝ EB] [IsManifold IB 1 B] in
/-- The sum of two differentials, followed by that of a map. -/
private theorem sumDeriv_comp (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j) {f : A → M} {g : B → M} {a : A}
    {b : B} (hf : MDifferentiableAt IA (𝓡∂ 4) f a) (hg : MDifferentiableAt IB (𝓡∂ 4) g b)
    (he : f a = g b) (p : EA × EB) :
    sumDeriv IA IB (𝓡∂ 4) (j ∘ f) (j ∘ g) a b p =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j (f a) (sumDeriv IA IB (𝓡∂ 4) f g a b p) := by
  have h1 := mfderiv_comp a ((hj (f a)).mdifferentiableAt (by simp)) hf
  have h2 := mfderiv_comp b ((hj (g b)).mdifferentiableAt (by simp)) hg
  rw [← he] at h2
  obtain ⟨u, v⟩ := p
  rw [Manifold.sumDeriv_apply, Manifold.sumDeriv_apply, h1, h2]
  exact (map_add (mfderiv (𝓡∂ 4) (𝓡∂ 4) j (f a)) _ _).symm

omit [IsManifold (𝓡∂ 4) ∞ M] [IsManifold (𝓡∂ 4) ∞ M'] [FiniteDimensional ℝ EA] [IsManifold IA 1 A]
  [FiniteDimensional ℝ EB] [IsManifold IB 1 B] in
/-- A spanning pair in the space around is one in the piece. -/
private theorem surjective_sumDeriv_of_comp (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hb : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j x)) {f : A → M} {g : B → M} {a : A} {b : B}
    (hf : MDifferentiableAt IA (𝓡∂ 4) f a) (hg : MDifferentiableAt IB (𝓡∂ 4) g b) (he : f a = g b)
    (h : Surjective (sumDeriv IA IB (𝓡∂ 4) (j ∘ f) (j ∘ g) a b)) :
    Surjective (sumDeriv IA IB (𝓡∂ 4) f g a b) := fun z => by
  obtain ⟨p, hp⟩ := h (mfderiv (𝓡∂ 4) (𝓡∂ 4) j (f a) z)
  exact ⟨p, (hb (f a)).1 ((sumDeriv_comp hj hf hg he p).symm.trans hp)⟩

variable {o : Manifold.Orientation (𝓡∂ 4) M} {o' : Manifold.Orientation (𝓡∂ 4) M'}

/-- Signs in the piece are those in the space around. -/
private theorem intersectionSign_piece (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hp : o.Preserves o' j) (hinj : Injective j) {oA : Manifold.Orientation IA A}
    {oB : Manifold.Orientation IB B} {f : A → M} {g : B → M} {a : A} {b : B}
    (hf : MDifferentiableAt IA (𝓡∂ 4) f a) (hg : MDifferentiableAt IB (𝓡∂ 4) g b) :
    intersectionSign oA oB o f g a b = intersectionSign oA oB o' (j ∘ f) (j ∘ g) a b := by
  have h1 : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 j := hj.of_le (by simp)
  have hb := bijective_mfderiv_of_preserves hp
  rw [Manifold.Orientation.eq_comap_of_preserves h1 hb hp]
  exact Manifold.intersectionSign_comap o' h1 hb hinj hf hg

/-- The numbers of a framed sphere of the piece are those in the space around. -/
private theorem hasIntersectionNumber_piece (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hp : o.Preserves o' j) (hinj : Injective j) {g : FramedImmersedSphere M}
    {g' : FramedImmersedSphere M'} (hg : ∀ p, j (g.toFun p) = g'.toFun p)
    {oA : Manifold.Orientation IA A} {f : A → M} (hf : MDifferentiable IA (𝓡∂ 4) f) {k : ℤ}
    (h : g'.HasIntersectionNumber o' oA (j ∘ f) k) : g.HasIntersectionNumber o oA f k := by
  filter_upwards [h] with v hv
  have he : j ∘ g.pushoff v = g'.pushoff v := funext fun x => hg (x, v)
  have hd : MDifferentiable (𝓡 2) (𝓡∂ 4) (g.pushoff v) :=
    (g.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
  rw [← he] at hv
  refine ⟨fun a b hab => surjective_sumDeriv_of_comp hj (bijective_mfderiv_of_preserves hp)
    (hf a) (hd b) hab (hv.1 a b (congrArg j hab)), ?_⟩
  rw [← hv.2]
  exact finsum_congr fun p => intersectionSign_piece hj hp hinj (hf p.1) (hd p.2)

end Piece

/-! ### The part of a disc beyond the ball -/

/-- The plane squeezed onto the open disc of radius `R`. -/
private abbrev squeeze (R : ℝ) (w : P₂) : P₂ := R • OpenPartialHomeomorph.univUnitBall w

/-- The squeeze is onto the open disc and one to one. -/
private theorem bijOn_squeeze {R : ℝ} (hR : 0 < R) :
    BijOn (squeeze R) univ (ball (0 : P₂) R) := by
  refine BijOn.comp (t := ball (0 : P₂) 1) ⟨fun x hx => ?_, (smul_right_injective P₂ hR.ne').injOn,
    fun y hy => ⟨R⁻¹ • y, ?_, smul_inv_smul₀ hR.ne' y⟩⟩ DiscEmbedding.bijOn_univUnitBall
  · rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR hx
  · rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_lt_one₀ hR]
    exact hy

/-- The squeeze is positive. -/
private theorem preservesAt_squeeze {R : ℝ} (hR : 0 < R) (w : P₂) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      (squeeze R) w := by
  have hd : HasFDerivAt (fun x : P₂ => R • x) (R • ContinuousLinearMap.id ℝ P₂)
      (OpenPartialHomeomorph.univUnitBall w) := (hasFDerivAt_id _).const_smul R
  have hs : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      (fun x : P₂ => R • x) (OpenPartialHomeomorph.univUnitBall w) := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [hd.fderiv]
    show 0 < LinearMap.det (R • (LinearMap.id : P₂ →ₗ[ℝ] P₂))
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  exact hs.comp (DiscEmbedding.preservesAt_univUnitBall w) hd.differentiableAt.mdifferentiableAt
    (((OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable one_ne_zero
      w).mdifferentiableAt)

/-- The squeeze is smooth. -/
private theorem contMDiff_squeeze (R : ℝ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (squeeze R) :=
  (OpenPartialHomeomorph.contDiff_univUnitBall.const_smul R).contMDiff

variable {X : ClosedFour}

/-- A sphere which meets the disc only over the open disc of radius `R` has with that part the
number it has with the disc. -/
private theorem hasIntersectionNumber_squeeze {o : Manifold.Orientation (𝓡∂ 4) X.carrier}
    {g : FramedImmersedSphere X.carrier} {m : P₂ → X.carrier}
    (hm : MDifferentiable (𝓡 2) (𝓡∂ 4) m) {R : ℝ} (hR : 0 < R)
    (hout : ∀ w, R ≤ ‖w‖ → ∀ p, g.toFun p ≠ m w) {k : ℤ}
    (h : g.HasIntersectionNumber o (Manifold.Orientation.euclidean 2) m k) :
    g.HasIntersectionNumber o (Manifold.Orientation.euclidean 2) (m ∘ squeeze R) k := by
  filter_upwards [h] with v hv
  have hd : MDifferentiable (𝓡 2) (𝓡∂ 4) (g.pushoff v) :=
    (g.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
  have hσ : MDifferentiable (𝓡 2) (𝓡 2) (squeeze R) :=
    (contMDiff_squeeze R).mdifferentiable (by simp)
  refine ⟨fun a b hab z => ?_, ?_⟩
  · obtain ⟨⟨u, w⟩, hu⟩ := hv.1 (squeeze R a) b hab z
    obtain ⟨P, hP, -⟩ := preservesAt_squeeze hR a
    let P' : P₂ ≃ₗ[ℝ] P₂ := P
    refine ⟨(P'.symm u, w), ?_⟩
    rw [Manifold.sumDeriv_apply, mfderiv_comp a (hm _) (hσ a), ← hu, Manifold.sumDeriv_apply]
    refine congrArg (· + _) ?_
    show mfderiv (𝓡 2) (𝓡∂ 4) m (squeeze R a) (mfderiv (𝓡 2) (𝓡 2) (squeeze R) a (P'.symm u)) = _
    exact congrArg _ ((hP _).symm.trans (P'.apply_symm_apply u))
  · rw [← DiscEmbedding.pairSum_univ, DiscEmbedding.pairSum_rename (f := m) (g := g.pushoff v) 1
        (bijOn_squeeze hR) (fun a _ b _ => (DiscEmbedding.intersectionSign_comp (g := g.pushoff v)
          (τ := id) o (preservesAt_squeeze hR a)
          ((Manifold.sphereOrientation 2).preservesAt_id b) (hσ a) mdifferentiableAt_id (hm _)
          (hd b)).trans (one_mul _).symm), one_mul,
      DiscEmbedding.pairSum_congr (X' := univ) (fun a b _ hne => ?_), DiscEmbedding.pairSum_univ]
    · exact hv.2
    · refine iff_of_true (mem_ball_zero_iff.2 (not_le.1 fun hle => hne ?_)) (mem_univ a)
      exact Manifold.intersectionSign_of_ne fun he => hout a hle (b, v) he.symm

/-! ### The spheres -/

variable {S : Set X.carrier} {κ : Type} {F G : κ → SphereModel → X.carrier}
  {Φ : κ → ℂ × ℂ → X.carrier} {U N : κ → Set (ℂ × ℂ)} {δ : ℝ}

/-- Off the open disc of the radius at height zero a disc is in the closed ball. -/
private theorem modelDisc_mem_closedWedge (hδ : 0 < δ) (Φ : ℂ × ℂ → X.carrier) {w : P₂}
    (hw : beyondRadius δ 0 ≤ ‖w‖) : modelDisc Φ w ∈ Φ '' closedWedge δ := by
  refine ⟨(discPoint (toC w), 0), ⟨whitneyInterior_subset (discPoint_mem _), ?_⟩, rfl⟩
  show discHeight (discPoint (toC w)) ^ 2 + ‖(0 : ℂ)‖ ^ 2 ≤ δ * discHeight (discPoint (toC w))
  rw [discHeight_discPoint, LinearIsometryEquiv.norm_map, norm_zero, zero_pow two_ne_zero,
    add_zero, pow_two]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [beyondRadius, upperHeight_zero hδ.le] at hw
  rw [inv_le_comm₀ (by positivity) hδ]
  linarith [(Real.sqrt_le_left (norm_nonneg w)).1 hw]

/-- **Spheres in the exterior.**  Framed immersed spheres off the closed balls are framed immersed
spheres of the exterior with the same numbers, also against the discs beyond the balls. -/
theorem exists_spheres_exterior [DecidableEq κ]
    (hΦ : ∀ k, IsFullModel S (F k) (G k) (Φ k) (U k) (N k)) (hδ : 0 < δ) (hδ1 : δ < 1)
    [ChartedSpace (EuclideanHalfSpace 4) ↥(exterior S Φ δ)]
    [IsManifold (𝓡∂ 4) ∞ ↥(exterior S Φ δ)]
    (o : Manifold.Orientation (𝓡∂ 4) ↥(exterior S Φ δ))
    (hval : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (Subtype.val : ↥(exterior S Φ δ) → X.carrier))
    (hpres : o.Preserves X.orientation (Subtype.val : ↥(exterior S Φ δ) → X.carrier))
    (hbd : ∀ x : ↥(exterior S Φ δ), (𝓡∂ 4).IsBoundaryPoint x ↔
      (x : X.carrier) ∈ ⋃ k, Φ k '' (closedWedge δ \ wedge δ))
    (hlift : ∀ {E' H' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
      {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
      {f : Y → ↥(exterior S Φ δ)} {s : Set Y} {y : Y},
      ContMDiffWithinAt J (𝓡∂ 4) ∞ (Subtype.val ∘ f) s y → ContMDiffWithinAt J (𝓡∂ 4) ∞ f s y)
    (g : κ → FramedImmersedSphere X.carrier) {C : Set X.carrier}
    (hgC : ∀ k p, (g k).toFun p ∈ C) (hCS : C ⊆ S)
    (hmiss : ∀ k, Disjoint C (Φ k '' closedWedge δ))
    (f : κ → EuclideanSpace ℝ (Fin 2) → ↥(exterior S Φ δ))
    (hf : ∀ k, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (f k w : X.carrier) = modelDisc (Φ k) (beyondRadius δ 0 • w))
    (hfg : ∀ k l, (g l).HasIntersectionNumber X.orientation (Manifold.Orientation.euclidean 2)
      (modelDisc (Φ k)) (if k = l then 1 else 0))
    (hgg : ∀ k l, (g l).HasIntersectionNumber X.orientation (Manifold.sphereOrientation 2)
      (g k).core 0)
    (hμ : ∀ k, Manifold.selfIntersectionNumber (Manifold.sphereOrientation 2) X.orientation
      (g k).core = 0) :
    ∃ g' : κ → FramedImmersedSphere ↥(exterior S Φ δ),
      (∀ k p, ((g' k).toFun p : X.carrier) = (g k).toFun p) ∧
      (∀ k l, (g' l).HasIntersectionNumber o (Manifold.Orientation.euclidean 2)
        (f k ∘ OpenPartialHomeomorph.univUnitBall) (if k = l then 1 else 0)) ∧
      (∀ k l, (g' l).HasIntersectionNumber o (Manifold.sphereOrientation 2) (g' k).core 0) ∧
      ∀ k, Manifold.selfIntersectionNumber (Manifold.sphereOrientation 2) o (g' k).core = 0 := by
  have hb := bijective_mfderiv_of_preserves hpres
  have hmemE : ∀ k p, (g k).toFun p ∈ exterior S Φ δ := fun k p =>
    ⟨hCS (hgC k p), fun h => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hmiss l) (hgC k p)
        (image_mono (wedge_subset_closedWedge δ) hl)⟩
  let T : κ → (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × P₂ → ↥(exterior S Φ δ) :=
    fun k p => ⟨(g k).toFun p, hmemE k p⟩
  have hTs : ∀ k, ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ (T k) := fun k p =>
    hlift ((g k).contMDiff p)
  have hTd : ∀ k x, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun y => T k (y, 0)) x := fun k x =>
    ((hTs k).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  let g' : κ → FramedImmersedSphere ↥(exterior S Φ δ) := fun k =>
    { toFun := T k
      contMDiff := hTs k
      bijective_mfderiv := fun p => by
        have h := (g k).bijective_mfderiv p
        rw [show (g k).toFun = Subtype.val ∘ T k from rfl,
          mfderiv_comp p ((hval _).mdifferentiableAt (by simp))
            ((hTs k p).mdifferentiableAt (by simp))] at h
        exact ((hb (T k p)).of_comp_iff' _).1 h
      mem_interior := fun p => by
        refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_
        obtain ⟨l, hl⟩ := mem_iUnion.1 ((hbd _).1 h)
        exact disjoint_left.1 (hmiss l) (hgC k p) (image_mono sdiff_subset hl)
      doublePoints := by
        refine ⟨fun p => le_trans (encard_le_encard ?_) ((g k).doublePoints.1 p),
          fun x _ y _ hxy he => ?_⟩
        · exact fun x hx => ⟨hx.1, congrArg Subtype.val hx.2⟩
        · exact surjective_sumDeriv_of_comp hval hb (hTd k x) (hTd k y) he
            ((g k).doublePoints.2 x (mem_univ x) y (mem_univ y) hxy (congrArg Subtype.val he)) }
  have hg' : ∀ k p, ((g' k).toFun p : X.carrier) = (g k).toFun p := fun _ _ => rfl
  refine ⟨g', hg', fun k l => ?_, fun k l => ?_, fun k => ?_⟩
  · have hR : 0 < beyondRadius δ 0 := beyondRadius_pos hδ hδ1 0
    have hm : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (modelDisc (Φ k)) := fun w =>
      ((hΦ k).isLocalDiffeomorphAt _ ((hΦ k).disc_subset
        ⟨whitneyInterior_subset (discPoint_mem _), mem_singleton _⟩)).contMDiffAt.comp w
        ((contDiff_discPoint.comp toC.contDiff).prodMk contDiff_const).contMDiff.contMDiffAt
    have he : Subtype.val ∘ f k ∘ OpenPartialHomeomorph.univUnitBall =
        modelDisc (Φ k) ∘ squeeze (beyondRadius δ 0) :=
      funext fun w => hf k _ (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w))
    have hfd : MDifferentiable (𝓡 2) (𝓡∂ 4) (f k ∘ OpenPartialHomeomorph.univUnitBall) :=
      fun w => ContMDiffAt.mdifferentiableAt
        (hlift (he ▸ (hm.comp (contMDiff_squeeze _)) w)) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    refine hasIntersectionNumber_piece hval hpres Subtype.val_injective (hg' l) hfd ?_
    rw [he]
    refine hasIntersectionNumber_squeeze (hm.mdifferentiable (by simp)) hR (fun w hw p he' => ?_)
      (hfg k l)
    exact disjoint_left.1 (hmiss k) (hgC l p) (he' ▸ modelDisc_mem_closedWedge hδ (Φ k) hw)
  · exact hasIntersectionNumber_piece hval hpres Subtype.val_injective (hg' l) (hTd k) (hgg k l)
  · rw [← hμ k]
    refine congrArg (· / 2) (finsum_congr fun p => ?_)
    split_ifs
    · rfl
    · exact intersectionSign_piece hval hpres Subtype.val_injective (hTd k p.1) (hTd k p.2)

end SimplyConnectedFour

end
