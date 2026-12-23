import Canon.Other.Proofs.Lemmas.Manifold.Casson.HandlebodyMeeting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SecondDerivative.Handle
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SplittingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.CircleMaps
import Canon.Other.Proofs.Lemmas.Topology.DisjointSupportCup
import Mathlib.Topology.TietzeExtension

/-!
# The classes of the two angles of the handle on the splitting surface

The two collapsed angles of the torus extend by `1` to the splitting surface. Any degrees on the
generators are those of a map to the circle that extends over the two handlebodies one factor
each. One that is blind to the first handle can be made `1` on the supports of the angles, so its
cup products with them vanish, and so the angles are blind to all generators but the first two.

## Main definitions

* `Canon.CassonHeegaard.handleSlice`, `Canon.CassonHeegaard.surfaceAngle`
* `Canon.CassonHeegaard.sideEquiv`

## Main results

* `Canon.CassonHeegaard.exists_surfaceMap`
* `Canon.CassonHeegaard.windingHom_surfaceAngle`
-/

noncomputable section

open Set Topology Real Matrix
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- The rows of the matrix of homology, those of the first handlebody first. -/
def sideEquiv (g : ℕ) : Fin g ⊕ Fin g ≃ Fin g × Fin 2 :=
  finSumFinEquiv.trans ((finCongr (mul_two g).symm).trans finProdFinEquiv.symm)

theorem index_sideEquiv (s : Fin g ⊕ Fin g) :
    2 * ((sideEquiv g s).1 : ℕ) + (sideEquiv g s).2 = (finSumFinEquiv s : ℕ) := by
  simp [sideEquiv, finProdFinEquiv, Fin.divNat, Fin.modNat, Nat.div_add_mod]

variable (wU wV : Fin g × Fin 2 → FreeGroup (Fin g))

theorem homologyMatrix_inl (k : Fin g) (c : Fin g × Fin 2) :
    homologyMatrix wU wV (sideEquiv g (.inl k)) c = exponentSum k (wU c) := by
  have h := index_sideEquiv (g := g) (.inl k)
  rw [finSumFinEquiv_apply_left, Fin.val_castAdd] at h
  simp only [homologyMatrix, of_apply, h, k.2, ↓reduceDIte, Fin.eta]

theorem homologyMatrix_inr (k : Fin g) (c : Fin g × Fin 2) :
    homologyMatrix wU wV (sideEquiv g (.inr k)) c = exponentSum k (wV c) := by
  have h := index_sideEquiv (g := g) (.inr k)
  rw [finSumFinEquiv_apply_right, Fin.val_natAdd] at h
  simp only [homologyMatrix, of_apply, h, show ¬ g + (k : ℕ) < g by omega, ↓reduceDIte,
    Nat.add_sub_cancel_left, Fin.eta]

/-- A combination of the rows of the matrix of homology, split between the two handlebodies. -/
theorem sum_homologyMatrix (N : Fin g × Fin 2 → ℤ) (c : Fin g × Fin 2) :
    (N ᵥ* homologyMatrix wU wV) c = (∑ k, N (sideEquiv g (.inl k)) * exponentSum k (wU c)) +
      ∑ k, N (sideEquiv g (.inr k)) * exponentSum k (wV c) := by
  simp only [vecMul, dotProduct, ← (sideEquiv g).sum_comp
    (fun r => N r * homologyMatrix wU wV r c), Fintype.sum_sum_type, homologyMatrix_inl,
    homologyMatrix_inr]

/-- The degrees on a free group are given by exponent sums. -/
theorem windingHom_free {W : Type*} [TopologicalSpace W] {x : W} (f : C(W, Circle))
    (free : FreeGroup (Fin g) ≃* FundamentalGroup W x) (n : Fin g → ℤ)
    (hn : ∀ k, windingHom f x (free (FreeGroup.of k)) = Multiplicative.ofAdd (n k))
    (w : FreeGroup (Fin g)) :
    windingHom f x (free w) = Multiplicative.ofAdd (∑ k, n k * exponentSum k w) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one, map_one]; simp [exponentSum]
  | of i => simp [hn, exponentSum_of]
  | inv_of i _ => simp [hn, exponentSum_inv, exponentSum_of]
  | mul u v hu hv =>
    rw [map_mul, map_mul, hu, hv, ← ofAdd_add]
    simp [exponentSum_mul, mul_add, Finset.sum_add_distrib]

/-- Loops with the same values under maps to the circle have the same degrees. -/
theorem windingHom_eq_of_comp_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Circle)) (f' : C(Y, Circle)) {x : X} {y : Y} (l : Path x x) (l' : Path y y)
    (h : ∀ t, f (l t) = f' (l' t)) :
    windingHom f x (FundamentalGroup.fromPath (mk l)) =
      windingHom f' y (FundamentalGroup.fromPath (mk l')) := by
  obtain ⟨k, L, hL, hd⟩ := exists_lift_loop f l
  rw [windingHom_of_lift f l L hL hd, windingHom_of_lift f' l' L (fun s => (hL s).trans (h s)) hd]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M}
  {e : (Circle × Circle) × ℝ → M} {U V : Set M}

theorem mk_mem_thickDomain (z : openHandle) (s : ℝ) : ((z : Circle × Circle), s) ∈ thickDomain :=
  prod_closedHandle_subset_thickDomain ⟨openHandle_subset_closedHandle z.2, mem_univ s⟩

/-- The handle at height `0` in the splitting surface. -/
def handleSlice (hT : IsThickSurface o K e) (hS : SplitsAlong U V e) :
    C(openHandle, ↥(U ∩ V)) where
  toFun z := ⟨e ((z : Circle × Circle), 0),
    (hS.mem_left _ (mk_mem_thickDomain z 0)).2 le_rfl,
    (hS.mem_right _ (mk_mem_thickDomain z 0)).2 le_rfl⟩
  continuous_toFun := Continuous.subtype_mk (hT.contMDiffOn.continuousOn.comp_continuous
    (f := fun z : openHandle => ((z : Circle × Circle), (0 : ℝ))) (by fun_prop)
    fun z => mk_mem_thickDomain z 0) _

variable (hT : IsThickSurface o K e) (hS : SplitsAlong U V e)

theorem isOpenEmbedding_handleSlice : IsOpenEmbedding (handleSlice hT hS) := by
  refine .of_continuous_injective_isOpenMap (handleSlice hT hS).continuous (fun z w h => ?_)
    fun W hW => ?_
  · exact Subtype.ext (Prod.ext_iff.1 (hT.injOn (mk_mem_thickDomain z 0) (mk_mem_thickDomain w 0)
      (congrArg Subtype.val h))).1
  · have hW' : IsOpen (Subtype.val '' W) := isOpen_openHandle.isOpenMap_subtype_val W hW
    have himg : IsOpen (e '' ((Subtype.val '' W) ×ˢ Ioo (-1 : ℝ) 1)) :=
      hT.isOpen_image (hW'.prod isOpen_Ioo) (by
        rintro ⟨_, s⟩ ⟨⟨z, _, rfl⟩, -⟩
        exact mk_mem_thickDomain z s)
    convert himg.preimage (continuous_subtype_val : Continuous (Subtype.val : ↥(U ∩ V) → M))
      using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(↑z, 0), ⟨mem_image_of_mem _ hz, by norm_num⟩, rfl⟩
    · rintro ⟨⟨_, s⟩, ⟨⟨z, hz, rfl⟩, -⟩, he⟩
      obtain rfl : s = 0 := le_antisymm ((hS.mem_left _ (mk_mem_thickDomain z s)).1 (he ▸ y.2.1))
        ((hS.mem_right _ (mk_mem_thickDomain z s)).1 (he ▸ y.2.2))
      exact ⟨z, hz, Subtype.ext he⟩

/-- The part of the surface where the angle `k` is not collapsed. -/
def surfaceSupport (k : Fin 2) : Set ↥(U ∩ V) :=
  handleSlice hT hS '' (Subtype.val ⁻¹' handleSupport k)

theorem isCompact_preimage_handleSupport (k : Fin 2) :
    IsCompact (Subtype.val ⁻¹' handleSupport k : Set openHandle) := by
  rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right (handleSupport_subset k)]
  exact (isClosed_handleSupport k).isCompact

variable [T2Space M] in
theorem isClosed_surfaceSupport (k : Fin 2) : IsClosed (surfaceSupport hT hS k) :=
  ((isCompact_preimage_handleSupport k).image (handleSlice hT hS).continuous).isClosed

variable [T2Space M]

/-- The angle `k` of the handle, `1` on the rest of the surface. -/
def surfaceAngle (k : Fin 2) : C(↥(U ∩ V), Circle) where
  toFun := Function.extend (handleSlice hT hS) (fun z => handleAngle k z) 1
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ range (handleSlice hT hS)
    · obtain ⟨z, rfl⟩ := hy
      rw [← (isOpenEmbedding_handleSlice hT hS).continuousAt_iff,
        show Function.extend (handleSlice hT hS) (fun z => handleAngle k z) 1 ∘ handleSlice hT hS =
          (fun z : openHandle => handleAngle k z) from
            funext fun w => (isOpenEmbedding_handleSlice hT hS).injective.extend_apply _ _ w]
      exact ((handleAngle k).continuous.comp continuous_subtype_val).continuousAt
    · refine continuousAt_const.congr (Filter.eventuallyEq_of_mem
        ((isClosed_surfaceSupport hT hS k).isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => hy ⟨z, hz⟩)
        fun w hw => ?_ : (fun _ : ↥(U ∩ V) => (1 : Circle)) =ᶠ[𝓝 y] _)
      by_cases hw' : w ∈ range (handleSlice hT hS)
      · obtain ⟨z, rfl⟩ := hw'
        rw [(isOpenEmbedding_handleSlice hT hS).injective.extend_apply,
          handleAngle_eq_one fun hz => hw ⟨z, hz, rfl⟩]
      · rw [Function.extend_apply' _ _ _ hw', Pi.one_apply]

theorem surfaceAngle_handleSlice (k : Fin 2) (z : openHandle) :
    surfaceAngle hT hS k (handleSlice hT hS z) = handleAngle k z := by
  show Function.extend (handleSlice hT hS) (fun z => handleAngle k z) 1 _ = _
  rw [(isOpenEmbedding_handleSlice hT hS).injective.extend_apply]

theorem surfaceAngle_eq_one {k : Fin 2} {y : ↥(U ∩ V)} (hy : y ∉ surfaceSupport hT hS k) :
    surfaceAngle hT hS k y = 1 := by
  by_cases h : y ∈ range (handleSlice hT hS)
  · obtain ⟨z, rfl⟩ := h
    rw [surfaceAngle_handleSlice, handleAngle_eq_one fun hz => hy ⟨z, hz, rfl⟩]
  · show Function.extend (handleSlice hT hS) (fun z => handleAngle k z) 1 y = 1
    rw [Function.extend_apply' _ _ _ h, Pi.one_apply]

variable (m : HeegaardMarking o g U V)

omit hT hS [T2Space M] in
/-- A pair of maps of the two handlebodies gives on the surface the combination of the rows of
the matrix of homology by their degrees. -/
theorem windingHom_restrict (fU : C(U, Circle)) (fV : C(V, Circle)) (N : Fin g × Fin 2 → ℤ)
    (hU : ∀ k, windingHom fU _ (m.freeLeft (FreeGroup.of k)) =
      Multiplicative.ofAdd (N (sideEquiv g (.inl k))))
    (hV : ∀ k, windingHom fV _ (m.freeRight (FreeGroup.of k)) =
      Multiplicative.ofAdd (N (sideEquiv g (.inr k)))) (c : Fin g × Fin 2) :
    windingHom (fU.comp ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ *
        fV.comp ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩)
      m.base (![m.a c.1, m.b c.1] c.2) =
      Multiplicative.ofAdd ((N ᵥ* homologyMatrix m.leftWord m.rightWord) c) := by
  rw [windingHom_mul, MonoidHom.mul_apply, windingHom_map, windingHom_map, sum_homologyMatrix,
    ofAdd_add, ← windingHom_free fU m.freeLeft _ hU, ← windingHom_free fV m.freeRight _ hV]
  simp only [HeegaardMarking.leftWord, HeegaardMarking.rightWord, MulEquiv.apply_symm_apply]
  rfl

omit hT hS [T2Space M] in
/-- Any degrees on the generators of the surface are realised. -/
theorem exists_surfaceMap (h : IsSplittingPair m.leftWord m.rightWord)
    (d : Fin g × Fin 2 → ℤ) : ∃ η : C(↥(U ∩ V), Circle), ∀ c,
      windingHom η m.base (![m.a c.1, m.b c.1] c.2) = Multiplicative.ofAdd (d c) := by
  set H := homologyMatrix m.leftWord m.rightWord
  obtain ⟨fU, hU⟩ := m.splitting.isHandlebody_left.exists_circleMap m.freeLeft
    fun k => (d ᵥ* H⁻¹) (sideEquiv g (.inl k))
  obtain ⟨fV, hV⟩ := m.splitting.isHandlebody_right.exists_circleMap m.freeRight
    fun k => (d ᵥ* H⁻¹) (sideEquiv g (.inr k))
  refine ⟨_, fun c => (windingHom_restrict m fU fV (d ᵥ* H⁻¹) hU hV c).trans ?_⟩
  rw [vecMul_vecMul, Matrix.nonsing_inv_mul _ h.isUnit_det, vecMul_one]

variable {m}

omit [T2Space M] in
/-- The slice sends the circles of the handle to the first two generators. -/
theorem exists_path_handleLoop (hA : IsAdapted m e) (hg : 0 < g) (j : Fin 2) :
    ∃ l : Path m.base m.base,
      FundamentalGroup.fromPath (mk l) = ![m.a ⟨0, hg⟩, m.b ⟨0, hg⟩] j ∧
        ∀ t, l t = handleSlice hT hS (handleLoop j t) := by
  obtain ⟨p, q, hp, hq, hp', hq'⟩ := hA ⟨0, hg⟩ rfl
  fin_cases j
  · refine ⟨p, hp, fun t => Subtype.ext ?_⟩
    show (p t : M) = e ((handleLoop 0 t : Circle × Circle), 0)
    rw [hp', handleLoop_apply]
    rfl
  · refine ⟨q, hq, fun t => Subtype.ext ?_⟩
    show (q t : M) = e ((handleLoop 1 t : Circle × Circle), 0)
    rw [hq', handleLoop_apply]
    rfl

/-- A map to the circle blind to the first handle can be made `1` on both supports without
changing degrees. -/
theorem exists_eq_one_on_supports [CompactSpace M] (hA : IsAdapted m e) (hg : 0 < g)
    (η : C(↥(U ∩ V), Circle))
    (hη : ∀ j, windingHom η m.base (![m.a ⟨0, hg⟩, m.b ⟨0, hg⟩] j) = 1) :
    ∃ ζ : C(↥(U ∩ V), Circle), windingHom ζ m.base = windingHom η m.base ∧
      ∀ k, ∀ y ∈ surfaceSupport hT hS k, ζ y = 1 := by
  have : CompactSpace ↥(U ∩ V) := isCompact_iff_compactSpace.1
    (m.splitting.isClosed_left.inter m.splitting.isClosed_right).isCompact
  have := pathConnectedSpace_openHandle
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have := isOpen_openHandle.locallyPathConnectedSpace
  set f := η.comp (handleSlice hT hS)
  have hf : windingHom f handleBase = 1 := by
    refine MonoidHom.eq_of_eqOn_dense closure_handleLoop_eq_top ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨l, hl, hl'⟩ := exists_path_handleLoop hT hS hA hg j
    rw [MonoidHom.one_apply, windingHom_eq_of_comp_eq f η (handleLoop j) l fun t =>
      (congrArg η (hl' t)).symm, hl, hη]
  obtain ⟨θ, hθ⟩ := exists_circleLift_of_windingHom_eq_one f handleBase hf
  -- extend the lift from the supports
  set C : Set openHandle := (Subtype.val ⁻¹' handleSupport 0) ∪ (Subtype.val ⁻¹' handleSupport 1)
  have : CompactSpace C := isCompact_iff_compactSpace.1
    ((isCompact_preimage_handleSupport 0).union (isCompact_preimage_handleSupport 1))
  have hr : IsClosedEmbedding fun z : C => handleSlice hT hS z :=
    ((handleSlice hT hS).continuous.comp continuous_subtype_val).isClosedEmbedding
      ((isOpenEmbedding_handleSlice hT hS).injective.comp Subtype.val_injective)
  obtain ⟨L, hL⟩ := ContinuousMap.exists_extension hr (θ.restrict C)
  refine ⟨η * ⟨fun y => Circle.exp (-L y), by fun_prop⟩, ?_, fun k y ⟨z, hz, hy⟩ => ?_⟩
  · rw [windingHom_mul, windingHom_eq_one_of_lift ⟨fun y => Circle.exp (-L y), by fun_prop⟩ (-L)
      (fun y => rfl) m.base, mul_one]
  · have hzC : z ∈ C := by fin_cases k; exacts [Or.inl hz, Or.inr hz]
    have hLz : L y = θ z := hy ▸ DFunLike.congr_fun hL ⟨z, hzC⟩
    show η y * Circle.exp (-L y) = 1
    rw [Circle.exp_neg, hLz, hθ, show f z = η y from congrArg η hy, mul_inv_cancel]

/-- The angle `k` has degree one on the generator it runs along and zero on all others. -/
theorem windingHom_surfaceAngle [CompactSpace M] (h : IsSplittingPair m.leftWord m.rightWord)
    (hA : IsAdapted m e) (hg : 0 < g) (k : Fin 2) (c : Fin g × Fin 2) :
    windingHom (surfaceAngle hT hS k) m.base (![m.a c.1, m.b c.1] c.2) =
      Multiplicative.ofAdd (if c = (⟨0, hg⟩, k) then 1 else 0) := by
  have hfirst : ∀ k j, windingHom (surfaceAngle hT hS k) m.base
      (![m.a ⟨0, hg⟩, m.b ⟨0, hg⟩] j) = Multiplicative.ofAdd (if k = j then 1 else 0) := by
    intro k j
    obtain ⟨l, hl, hl'⟩ := exists_path_handleLoop hT hS hA hg j
    rw [← hl, ← windingHom_handleAngle k j]
    refine windingHom_eq_of_comp_eq _ _ l (handleLoop j) fun t => ?_
    rw [hl', surfaceAngle_handleSlice]
    rfl
  obtain ⟨i, j⟩ := c
  rcases eq_or_ne i ⟨0, hg⟩ with rfl | hi
  · rw [hfirst]
    simp [eq_comm]
  rw [if_neg fun he => hi (congrArg Prod.fst he)]
  -- cup with a class dual to the generator
  obtain ⟨η, hη⟩ := exists_surfaceMap m h fun c => if c = (i, 1 - j) then 1 else 0
  obtain ⟨ζ, hζ, hζ1⟩ := exists_eq_one_on_supports hT hS hA hg η fun j' => by
    rw [hη (⟨0, hg⟩, j'), if_neg fun he => hi (congrArg Prod.fst he).symm, ofAdd_zero]
  have hrel : FreeGroup.lift (fun p : Fin g × Fin 2 => ![m.a p.1, m.b p.1] p.2)
      (SurfaceWord.orientableWord g) = 1 := by
    rw [← MonoidHom.mem_ker, m.generators.ker_eq]
    exact Subgroup.subset_normalClosure rfl
  have hcup := cup_eq_zero_of_disjoint_supports (surfaceAngle hT hS k) ζ
    (fun y => (em (y ∈ surfaceSupport hT hS k)).symm.imp (surfaceAngle_eq_one hT hS) (hζ1 k y))
    m.a m.b hrel
  have ha : ∀ i', (windingHom ζ m.base (m.a i')).toAdd =
      if (i', (0 : Fin 2)) = (i, 1 - j) then 1 else 0 := fun i' => by
    rw [hζ, show m.a i' = ![m.a i', m.b i'] 0 from rfl, hη (i', 0), toAdd_ofAdd]
  have hb : ∀ i', (windingHom ζ m.base (m.b i')).toAdd =
      if (i', (1 : Fin 2)) = (i, 1 - j) then 1 else 0 := fun i' => by
    rw [hζ, show m.b i' = ![m.a i', m.b i'] 1 from rfl, hη (i', 1), toAdd_ofAdd]
  rw [ofAdd_zero, ← toAdd_eq_zero]
  fin_cases j <;> simpa [ha, hb, Prod.ext_iff, Finset.sum_ite_eq'] using hcup

omit hT hS [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The splitting surface is locally path connected. -/
theorem locallyPathConnectedSpace_inter (hsp : IsHeegaardSplitting g U V) :
    LocallyPathConnectedSpace ↥(U ∩ V) := by
  refine ⟨fun y => ?_⟩
  rw [nhds_subtype]
  refine Filter.hasBasis_self.2 fun s hs => ?_
  obtain ⟨O, hO, hOs⟩ := Filter.mem_comap.1 hs
  obtain ⟨N, hN, hyN, hNO, -, -, -, -, hc⟩ := hsp.exists_simple_nhds (y : M) O hO
  refine ⟨Subtype.val ⁻¹' N, Filter.preimage_mem_comap (hN.mem_nhds hyN), ?_,
    (preimage_mono hNO).trans hOs⟩
  rw [IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe, inter_comm]
  exact hc y.2

end Canon.CassonHeegaard

end
