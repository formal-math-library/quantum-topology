/-
A form on the boundary of a piece, read on the seam next to the boundary of a glued manifold.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.GluedPieces
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.Indicator
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.LogPullback
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.SeamTails
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph

/-!
# A form of a piece on the seam and the glued boundary

The boundary of a piece consists of a seam and a part of the boundary of the glued manifold.  A
form on configurations in it is read on the disjoint union of the seam and of the glued boundary,
there with the points of the seam first.  Against fields supported on the seam and fields
vanishing on it the integrals agree, up to the sign of the seam map for each point of the seam.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.exists_seamPieceForm`
-/

open MeasureTheory Module Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV
open _root_.BVBFV (PolarisedManifold BoundaryGluing formsOn HomForm wedgeValue wedgeForm
  PowerVector ConfigurationVector IsTopForm IsConfigurationIntegrable configurationIntegral
  configurationIntegrand configurationSign configurationTarget configurationBasis)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

section Orientations

/-- Orientations giving a basis the same sign are equal. -/
theorem orientation_eq_of_frameSign_eq {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    [DecidableEq ι] {o o' : _root_.Orientation ℝ V ι} (b : Basis ι ℝ V)
    (h : Manifold.frameSign o b = Manifold.frameSign o' b) : o = o' := by
  rcases b.orientation_eq_or_eq_neg o with ho | ho <;>
    rcases b.orientation_eq_or_eq_neg o' with ho' | ho'
  · rw [ho, ho']
  · rw [ho, ho', Manifold.frameSign_neg_basis,
      Manifold.frameSign_basis_of_eq (b := b) rfl] at h
    norm_num at h
  · rw [ho, ho', Manifold.frameSign_neg_basis,
      Manifold.frameSign_basis_of_eq (b := b) rfl] at h
    norm_num at h
  · rw [ho, ho']

variable {n k m : ℕ}
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A]
  [IsManifold (𝓡 n) ∞ A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold (𝓡 n) ∞ B]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- Reversing the orientation where a map reverses it makes it preserve orientations. -/
theorem exists_signedOrientation {oA : Manifold.Orientation (𝓡 n) A}
    {oN : Manifold.Orientation (𝓡 n) N} {σ : A → N} {ε : ℝ} (h : IsSeamMap oA oN σ ε)
    (oB : Manifold.Orientation (𝓡 n) B) :
    ∃ o : Manifold.Orientation (𝓡 n) A, IsSeamMap o oN σ (1 : ℝ) ∧
      ∀ c y, y ∈ (extChartAt (𝓡 n) c).source →
        Manifold.frameSign ((o.sum oB).toFun y) (chartFrame (𝓡 n) c y) =
          (if y.isLeft then ε else 1) *
            Manifold.frameSign ((oA.sum oB).toFun y) (chartFrame (𝓡 n) c y) := by
  rcases mul_self_eq_one_iff.1 h.mul_self with rfl | rfl
  · exact ⟨oA, h, fun c y _ => by simp⟩
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
  have hb : ∀ i, b i = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1 :=
    fun i => by simp [b]
  refine ⟨-oA, ⟨h.smooth, h.injective, h.isOpenMap, h.bijective, one_mul 1, fun c s hs => ?_⟩,
    fun c y hy => ?_⟩
  · have h1 := Manifold.frameSign_neg_tangentCoordChange (𝓡 n) oA b hs
    simp only [hb] at h1
    rw [h.frameSign c s hs, one_mul, neg_one_mul]
    exact h1.symm
  · rcases y with s | z
    · have h1 := Manifold.frameSign_neg_tangentCoordChange (𝓡 n) (oA.sum oB) b hy
      simp only [Sum.isLeft_inl, if_pos]
      rw [neg_one_mul]
      simp only [hb] at h1
      exact h1
    · simp only [Sum.isLeft_inr, if_false, one_mul, Bool.false_eq_true]
      rfl

variable [T2Space A] [CompactSpace A] [T2Space B] [CompactSpace B]

/-- The integral of a form on configurations with the first points on one component, after
changing the signs of frames there. -/
theorem configurationIntegral_signedHeads {o oA : Manifold.Orientation (𝓡 n) A}
    {oB : Manifold.Orientation (𝓡 n) B} {ε : ℝ}
    (hsign : ∀ c y, y ∈ (extChartAt (𝓡 n) c).source →
      Manifold.frameSign ((o.sum oB).toFun y) (chartFrame (𝓡 n) c y) =
        (if y.isLeft then ε else 1) *
          Manifold.frameSign ((oA.sum oB).toFun y) (chartFrame (𝓡 n) c y))
    {F : (Fin 0 → Empty) → (Fin (k + m) → A ⊕ B) →
      (Fin (0 * (n + 1) + (k + m) * n) → ConfigurationVector n 0 (k + m)) → ℂ}
    (hF : ∀ x y w, F x y w ≠ 0 → (∀ r : Fin k, (y (Fin.castAdd m r)).isLeft = true) ∧
      ∀ a : Fin m, (y (Fin.natAdd k a)).isLeft = false) :
    configurationIntegral (emptyOrientation n) (o.sum oB) F =
      (ε : ℂ) ^ k * configurationIntegral (emptyOrientation n) (oA.sum oB) F := by
  have key : ∀ ce : (Fin 0 → Empty) × (Fin (k + m) → A ⊕ B),
      Set.EqOn (configurationIntegrand (emptyOrientation n) (o.sum oB) F ce.1 ce.2)
        (fun u => (ε : ℂ) ^ k *
          configurationIntegrand (emptyOrientation n) (oA.sum oB) F ce.1 ce.2 u)
        (configurationTarget ce.1 ce.2) := by
    intro ce u hu
    simp only [configurationIntegrand]
    set x := fun v => (extChartAt (𝓡∂ (n + 1)) (ce.1 v)).symm (u.1 v)
    set y := fun v => (extChartAt (𝓡 n) (ce.2 v)).symm (u.2 v)
    set w := _root_.BVBFV.configurationFrame (n := n) ce.1 x ce.2 y
    by_cases h0 : F x y w = 0
    · simp [h0]
    obtain ⟨hl, hr⟩ := hF x y w h0
    have hs : configurationSign (emptyOrientation n) (o.sum oB) ce.1 x ce.2 y =
        ε ^ k * configurationSign (emptyOrientation n) (oA.sum oB) ce.1 x ce.2 y := by
      have hv : ∀ v, Manifold.frameSign ((o.sum oB).toFun (y v)) (fun a =>
            tangentCoordChange (𝓡 n) (ce.2 v) (y v) (y v)
              (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) =
          (if (y v).isLeft then ε else 1) *
            Manifold.frameSign ((oA.sum oB).toFun (y v)) (fun a =>
              tangentCoordChange (𝓡 n) (ce.2 v) (y v) (y v)
                (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) :=
        fun v => hsign _ _ ((extChartAt (𝓡 n) (ce.2 v)).map_target (hu.2.1 v))
      have hk : ∏ v, (if (y v).isLeft then ε else 1) = ε ^ k := by
        simp [Fin.prod_univ_add, hl, hr]
      simp only [configurationSign, hv, Finset.prod_mul_distrib, hk]
      ring
    rw [hs]
    push_cast
    ring
  simp only [configurationIntegral]
  by_cases hε : (ε : ℂ) ^ k = 0
  · rw [hε, zero_mul]
    by_cases hi : IsConfigurationIntegrable (emptyOrientation n) (o.sum oB) F
    swap
    · exact if_neg hi
    rw [if_pos hi]
    refine finsum_eq_zero_of_forall_eq_zero fun ce => ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    exact (key ce hu).trans (by simp only [hε, zero_mul])
  have hiff : IsConfigurationIntegrable (emptyOrientation n) (o.sum oB) F ↔
      IsConfigurationIntegrable (emptyOrientation n) (oA.sum oB) F := by
    have hon : ∀ (c : Fin 0 → Empty) (e : Fin (k + m) → A ⊕ B),
        IntegrableOn (configurationIntegrand (emptyOrientation n) (o.sum oB) F c e)
            (configurationTarget c e) ↔
          IntegrableOn (configurationIntegrand (emptyOrientation n) (oA.sum oB) F c e)
            (configurationTarget c e) := fun c e =>
      (integrableOn_congr_fun (key (c, e)) (_root_.BVBFV.measurableSet_target (n := n))).trans
        (integrable_const_mul_iff (IsUnit.mk0 _ hε) _)
    first
      | exact and_congr Iff.rfl (forall₂_congr hon)
      | exact forall₂_congr hon
  by_cases hi : IsConfigurationIntegrable (emptyOrientation n) (oA.sum oB) F
  · rw [if_pos (hiff.2 hi), if_pos hi, mul_finsum]
    refine finsum_congr fun ce => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun ?_ (key ce)
    exact _root_.BVBFV.measurableSet_target (n := n)
  · rw [if_neg (mt hiff.1 hi), if_neg hi, mul_zero]

end Orientations

section Read

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The seam and a part of the glued boundary, read in the boundary of a piece. -/
theorem exists_seamRead {Q : PolarisedManifold n} [Nonempty Q.N]
    {o : Manifold.Orientation (𝓡 n) G.S} {σ : G.S → Q.N}
    (hσ : IsSeamMap o Q.boundaryOrientation σ (1 : ℝ)) {j : Q.N → P₁.N ⊕ P₂.N}
    (hj : Injective j)
    (hjmap : IsPointMap Q.boundaryOrientation (P₁.boundaryOrientation.sum P₂.boundaryOrientation)
      j (range σ)ᶜ 1)
    (hjd : ∀ z v, mfderiv (𝓡 n) (𝓡 n) j z v = v) (hjopen : IsClopen (G.outer ⁻¹' range j))
    (hrange : j '' (range σ)ᶜ = range G.outer ∩ range j) :
    ∃ g : G.S ⊕ P.N → Q.N,
      IsPointMap (o.sum P.boundaryOrientation) Q.boundaryOrientation g
        (range Sum.inl ∪ Sum.inr '' (G.outer ⁻¹' range j)) 1 ∧
      g '' (range Sum.inl ∪ Sum.inr '' (G.outer ⁻¹' range j)) = univ ∧
      (∀ s, g (Sum.inl s) = σ s) ∧
      (∀ z, G.outer z ∈ range j → j (g (Sum.inr z)) = G.outer z ∧ g (Sum.inr z) ∉ range σ) ∧
      (∀ s (v : EuclideanSpace ℝ (Fin n)),
        mfderiv (𝓡 n) (𝓡 n) g (Sum.inl s) v = mfderiv (𝓡 n) (𝓡 n) σ s v) ∧
      (∀ z, G.outer z ∈ range j → ∀ v : EuclideanSpace ℝ (Fin n),
        mfderiv (𝓡 n) (𝓡 n) g (Sum.inr z) v = mfderiv (𝓡 n) (𝓡 n) G.outer z v) ∧
      ∀ z, G.outer z ∉ range j → ∀ v : EuclideanSpace ℝ (Fin n),
        mfderiv (𝓡 n) (𝓡 n) g (Sum.inr z) v = 0 := by
  classical
  set U := G.outer ⁻¹' range j with hU
  have hjbij : ∀ q, Bijective (mfderiv (𝓡 n) (𝓡 n) j q) := fun q => by
    rw [show ⇑(mfderiv (𝓡 n) (𝓡 n) j q) = id from funext (hjd q)]
    exact bijective_id
  have hjo : Topology.IsOpenEmbedding j :=
    .of_continuous_injective_isOpenMap hjmap.smooth.continuous hj
      (Manifold.isOpenMap_of_bijective_mfderiv (hjmap.smooth.of_le (by simp)) hjbij)
  set e := hjo.toOpenPartialHomeomorph j
  let h : P.N → Q.N := fun z => if z ∈ U then e.symm (G.outer z) else Classical.arbitrary Q.N
  have hjh : ∀ z ∈ U, j (h z) = G.outer z := fun z hz => by
    simp only [h, if_pos hz]
    exact e.right_inv (by rw [hjo.toOpenPartialHomeomorph_target]; exact hz)
  have hoff : ∀ z ∈ U, h z ∉ range σ := fun z hz hmem => by
    obtain ⟨q, hq, hqz⟩ := hrange.symm.subset
      (show G.outer z ∈ range G.outer ∩ range j from ⟨mem_range_self z, hz⟩)
    exact hq (hj (hqz.trans (hjh z hz).symm) ▸ hmem)
  have heq1 : ∀ z ∈ U, h =ᶠ[𝓝 z] ⇑e.symm ∘ G.outer := fun z hz =>
    eventually_of_mem (hjopen.isOpen.mem_nhds hz) fun w hw => by simp [h, hw]
  have heq0 : ∀ z ∉ U, h =ᶠ[𝓝 z] fun _ => Classical.arbitrary Q.N := fun z hz =>
    eventually_of_mem (hjopen.compl.isOpen.mem_nhds hz) fun w hw => if_neg hw
  have hh : ContMDiff (𝓡 n) (𝓡 n) ∞ h := fun z => by
    by_cases hz : z ∈ U
    · refine ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp z ?_ (G.outer_spec.1 z))
        (heq1 z hz)
      exact e.contMDiffAt_symm_of_bijective_mfderiv
        (by rw [hjo.toOpenPartialHomeomorph_target]; exact hz) (by simp) (hjmap.smooth _)
        (hjbij _)
    · exact contMDiffAt_const.congr_of_eventuallyEq (heq0 z hz)
  set g : G.S ⊕ P.N → Q.N := Sum.elim σ h
  have hg : ContMDiff (𝓡 n) (𝓡 n) ∞ g := hσ.smooth.sumElim hh
  have hgd := hg.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hdl : ∀ s (v : EuclideanSpace ℝ (Fin n)),
      mfderiv (𝓡 n) (𝓡 n) g (Sum.inl s) v = mfderiv (𝓡 n) (𝓡 n) σ s v := fun s v => by
    have h1 := DFunLike.congr_fun (mfderiv_comp s (hgd (Sum.inl s))
      (ContMDiff.inl.mdifferentiable (n := ∞) (by simp) s)) v
    exact (h1.trans (congrArg (⇑(mfderiv (𝓡 n) (𝓡 n) g (Sum.inl s)))
      (DFunLike.congr_fun (mfderiv_sumInl (I := 𝓡 n) (M := G.S)
      (M' := P.N) (p := Sum.inl s)) v))).symm
  have hdh : ∀ z (v : EuclideanSpace ℝ (Fin n)),
      mfderiv (𝓡 n) (𝓡 n) g (Sum.inr z) v = mfderiv (𝓡 n) (𝓡 n) h z v := fun z v => by
    have h1 := DFunLike.congr_fun (mfderiv_comp z (hgd (Sum.inr z))
      (ContMDiff.inr.mdifferentiable (n := ∞) (by simp) z)) v
    exact (h1.trans (congrArg (⇑(mfderiv (𝓡 n) (𝓡 n) g (Sum.inr z)))
      (DFunLike.congr_fun (mfderiv_sumInr (I := 𝓡 n) (M := G.S)
      (M' := P.N) (q' := z)) v))).symm
  have hdr : ∀ z ∈ U, ∀ v : EuclideanSpace ℝ (Fin n),
      mfderiv (𝓡 n) (𝓡 n) g (Sum.inr z) v = mfderiv (𝓡 n) (𝓡 n) G.outer z v := fun z hz v => by
    have h1 : j ∘ h =ᶠ[𝓝 z] G.outer :=
      eventually_of_mem (hjopen.isOpen.mem_nhds hz) fun w hw => hjh w hw
    have h2 := DFunLike.congr_fun (mfderiv_comp z (hjmap.smooth.mdifferentiable (by simp) (h z))
      (hh.mdifferentiable (by simp) z)) v
    rw [hdh z v, ← h1.mfderiv_eq]
    exact (hjd _ _).symm.trans h2.symm
  have hd0 : ∀ z ∉ U, ∀ v : EuclideanSpace ℝ (Fin n),
      mfderiv (𝓡 n) (𝓡 n) g (Sum.inr z) v = 0 := fun z hz v => by
    rw [hdh z v, (heq0 z hz).mfderiv_eq, mfderiv_const]
    rfl
  have hor : ∀ q ∉ range σ, (P₁.boundaryOrientation.sum P₂.boundaryOrientation).toFun (j q) =
      Q.boundaryOrientation.toFun q := fun q hq => by
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
    have hb : chartFrame (𝓡 n) q q = ⇑b := funext fun i => by
      rw [chartFrame, tangentCoordChange_self (mem_extChartAt_source q)]
      simp [b]
      rfl
    have h1 := hjmap.frameSign q q ⟨mem_extChartAt_source q, hq⟩
    rw [one_mul, show (fun i => mfderiv (𝓡 n) (𝓡 n) j q (chartFrame (𝓡 n) q q i)) =
      chartFrame (𝓡 n) q q from funext fun i => hjd q _, hb] at h1
    exact orientation_eq_of_frameSign_eq b h1
  refine ⟨g, ⟨isOpen_range_inl.union (isOpenMap_inr _ hjopen.isOpen), hg, ?_, ?_, one_mul 1, ?_⟩,
    ?_, fun _ => rfl, fun z hz => ⟨hjh z hz, hoff z hz⟩, hdl, hdr, hd0⟩
  · rintro (s | z) hx (s' | z') hy hxy
    · exact congrArg Sum.inl (hσ.injective hxy)
    · exact absurd ⟨s, hxy⟩ (hoff z' (by simpa using hy))
    · exact absurd ⟨s', hxy.symm⟩ (hoff z (by simpa using hx))
    · have hz : z ∈ U := by simpa using hx
      have hz' : z' ∈ U := by simpa using hy
      refine congrArg Sum.inr (G.outer_spec.2.1 ?_)
      rw [← hjh z hz, ← hjh z' hz']
      exact congrArg j hxy
  · rintro (s | z) hx
    · rw [show ⇑(mfderiv (𝓡 n) (𝓡 n) g (Sum.inl s)) = ⇑(mfderiv (𝓡 n) (𝓡 n) σ s) from
        funext (hdl s)]
      exact hσ.bijective s
    · rw [show ⇑(mfderiv (𝓡 n) (𝓡 n) g (Sum.inr z)) = ⇑(mfderiv (𝓡 n) (𝓡 n) G.outer z) from
        funext (hdr z (by simpa using hx))]
      exact G.bijective_mfderiv_outer z
  · rintro c (s | z) ⟨hc, hx⟩
    · rcases c with c | c
      · have hs : s ∈ (extChartAt (𝓡 n) c).source := by
          simpa [extChartAt, ChartedSpace.sum_chartAt_inl] using hc
        have hf : chartFrame (𝓡 n) (Sum.inl c : G.S ⊕ P.N) (Sum.inl s) =
            chartFrame (𝓡 n) c s := funext fun i =>
          DFunLike.congr_fun
            (Manifold.tangentCoordChange_inl (I := 𝓡 n) (M := G.S) (M' := P.N) c s s) _
        rw [hf, show (fun i => mfderiv (𝓡 n) (𝓡 n) g (Sum.inl s) (chartFrame (𝓡 n) c s i)) =
          fun i => mfderiv (𝓡 n) (𝓡 n) σ s (chartFrame (𝓡 n) c s i) from funext fun i => hdl s _]
        exact hσ.frameSign c s hs
      · simp [extChartAt, ChartedSpace.sum_chartAt_inr] at hc
    · rcases c with c | c
      · simp [extChartAt, ChartedSpace.sum_chartAt_inl] at hc
      · have hzU : z ∈ U := by simpa using hx
        have hs : z ∈ (extChartAt (𝓡 n) c).source := by
          simpa [extChartAt, ChartedSpace.sum_chartAt_inr] using hc
        have hf : chartFrame (𝓡 n) (Sum.inr c : G.S ⊕ P.N) (Sum.inr z) =
            chartFrame (𝓡 n) c z := funext fun i =>
          DFunLike.congr_fun
            (Manifold.tangentCoordChange_inr (I := 𝓡 n) (M := G.S) (M' := P.N) c z z) _
        rw [hf, show (fun i => mfderiv (𝓡 n) (𝓡 n) g (Sum.inr z) (chartFrame (𝓡 n) c z i)) =
          fun i => mfderiv (𝓡 n) (𝓡 n) G.outer z (chartFrame (𝓡 n) c z i) from
            funext fun i => hdr z hzU _]
        have h1 := (isPointMap_outer G hjopen.isOpen).frameSign c z ⟨hs, hzU⟩
        rw [← hjh z hzU, hor (h z) (hoff z hzU)] at h1
        exact h1
  · refine eq_univ_of_forall fun q => ?_
    by_cases hq : q ∈ range σ
    · obtain ⟨s, rfl⟩ := hq
      exact ⟨Sum.inl s, Or.inl (mem_range_self s), rfl⟩
    · obtain ⟨⟨z, hz⟩, hzj⟩ := hrange.subset (mem_image_of_mem j hq)
      have hzU : z ∈ U := by rw [hU, mem_preimage, hz]; exact hzj
      exact ⟨Sum.inr z, Or.inr (mem_image_of_mem _ hzU), hj ((hjh z hzU).trans hz)⟩

end Read

section Piece

variable {n k m D : ℕ}

/-- A form of top degree vanishes on vectors in the range of a map which is not surjective. -/
theorem alternatingMap_comp_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    (b : Basis (Fin N) ℝ V) (Ω : V [⋀^Fin N]→ₗ[ℝ] ℂ) (L : V →ₗ[ℝ] V)
    (hL : ¬ Surjective L) (w : Fin N → V) : Ω (L ∘ w) = 0 := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  refine Ω.map_linearDependent _ fun hw => hL fun v => ?_
  have hspan := hw.span_eq_top_of_card_eq_finrank'
    (by rw [Module.finrank_eq_card_basis b])
  have hle : Submodule.span ℝ (range (⇑L ∘ w)) ≤ LinearMap.range L :=
    Submodule.span_le.2 (range_comp_subset_range _ _)
  exact hle (hspan ▸ Submodule.mem_top)

/-- A form on configurations of no points is a constant, so has logarithmic corners. -/
theorem isLogForm_noPoints {N M : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (γ : (Fin 0 → M) → PowerVector n 0 [⋀^Fin D]→L[ℝ] ℝ) :
    IsLogForm (N := N) fun _ : Fin 0 → N => γ Fin.elim0 := by
  rcases D with _ | D
  · convert isLogForm_const (n := n) (N := N) (m := 0) (γ Fin.elim0 ![]) using 1
    funext y
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [ContinuousAlternatingMap.constOfIsEmpty_apply]
    exact congrArg _ (Subsingleton.elim _ _)
  · convert isLogForm_zero (n := n) (N := N) (m := 0) (q := D + 1) using 1
    funext y
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact (γ Fin.elim0).map_coord_zero 0 (Subsingleton.elim _ _)

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- A form on the boundary of a piece, read on the seam next to the boundary of the glued
manifold. -/
theorem exists_seamPieceForm (hn : 1 ≤ n) {Q : PolarisedManifold n} {σ : G.S → Q.N} {ε : ℝ}
    (hσ : IsSeamMap G.seamOrientation Q.boundaryOrientation σ ε) {j : Q.N → P₁.N ⊕ P₂.N}
    (hj : Injective j)
    (hjmap : IsPointMap Q.boundaryOrientation (P₁.boundaryOrientation.sum P₂.boundaryOrientation)
      j (range σ)ᶜ 1)
    (hjd : ∀ z v, mfderiv (𝓡 n) (𝓡 n) j z v = v) (hjopen : IsClopen (G.outer ⁻¹' range j))
    (hrange : j '' (range σ)ᶜ = range G.outer ∩ range j)
    {γ : (Fin (k + m) → Q.N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ} (hγ : IsLogForm γ) :
    ∃ δ : (Fin (k + m) → G.S ⊕ P.N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ,
      IsLogForm δ ∧ (∀ y, δ y ≠ 0 → IsHeadTail (fun _ => G.outer ⁻¹' range j) y) ∧
      ∀ (u : Fin k → ℕ) (β : ∀ r, formsOn Q (range σ) (u r)) (q : Fin m → ℕ)
        (θ : ∀ a, (x : Q.N) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ)
        (α : ∀ a, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ),
        (∀ a, Manifold.IsSmoothForm (𝓡 n) (θ a)) → (∀ a, Manifold.IsSmoothForm (𝓡 n) (α a)) →
        (∀ a s, θ a (σ s) = 0) →
        (∀ a z x, G.outer z = j x → ∀ v : Fin (q a) → EuclideanSpace ℝ (Fin n),
          α a z v = θ a x fun i => mfderiv (𝓡 n) (𝓡 n) G.outer z (v i)) →
        formIntegral Q.boundaryOrientation γ (fun y =>
            List.ofFn (fun r => ⟨u r, pointForm (Fin.castAdd m r) (β r).1 y⟩) ++
              List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (θ a) y⟩) =
          (ε : ℂ) ^ k * formIntegral (G.seamOrientation.sum P.boundaryOrientation) δ (fun y =>
            List.ofFn (fun r => ⟨u r, pointForm (Fin.castAdd m r) (joinForm
                (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1)
                (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (u r)]→L[ℝ] ℝ)) y⟩) ++
              List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (joinForm
                (0 : (x : G.S) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ) (α a)) y⟩) := by
  classical
  rcases isEmpty_or_nonempty Q.N with hQ | hQ
  · by_cases hkm : k + m = 0
    · obtain ⟨rfl, rfl⟩ := Nat.eq_zero_of_add_eq_zero hkm
      refine ⟨fun _ => γ Fin.elim0, isLogForm_noPoints γ,
        fun y _ => ⟨fun r => r.elim0, fun a => a.elim0⟩, fun u β q θ α _ _ _ _ => ?_⟩
      rw [pow_zero, one_mul]
      simp only [formIntegral, List.ofFn_zero, List.append_nil]
      refine ((configurationIntegral_empty _ _ _).trans ?_).trans
        (configurationIntegral_empty _ _ _).symm
      rfl
    · refine ⟨0, isLogForm_zero, fun y hy => absurd rfl hy, fun u β q θ α _ _ _ _ => ?_⟩
      have : IsEmpty ((Fin 0 → Empty) × (Fin (k + m) → Q.N)) :=
        ⟨fun ce => isEmptyElim (ce.2 ⟨0, Nat.pos_of_ne_zero hkm⟩)⟩
      have h1 : ∀ (L : (Fin (k + m) → G.S ⊕ P.N) → List (HomForm (PowerVector n (k + m)))),
          formIntegral (G.seamOrientation.sum P.boundaryOrientation)
            (0 : (Fin (k + m) → G.S ⊕ P.N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ) L = 0 :=
        fun L => by
          simp [formIntegral, configurationIntegral, configurationIntegrand,
            _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := D)]
      rw [h1, mul_zero, formIntegral, configurationIntegral, finsum_of_isEmpty, ite_self]
  obtain ⟨o, hσo, hsign⟩ := exists_signedOrientation hσ P.boundaryOrientation
  obtain ⟨g, hg, himg, hgl, hgr, hdl, hdr, hd0⟩ :=
    exists_seamRead G hσo hj hjmap hjd hjopen hrange
  set U := G.outer ⁻¹' range j
  set W : Set (G.S ⊕ P.N) := range Sum.inl ∪ Sum.inr '' U
  have hW : IsClopen W := isClopen_range_inl.union
    ⟨Topology.IsClosedEmbedding.inr.isClosedMap _ hjopen.1, isOpenMap_inr _ hjopen.2⟩
  let V : Fin (k + m) → Set (G.S ⊕ P.N) :=
    Fin.append (fun _ => range Sum.inl) fun _ => Sum.inr '' U
  have hV : ∀ a, IsClopen (V a) := fun a => Fin.addCases
    (fun r => by simp only [V, Fin.append_left]; exact isClopen_range_inl)
    (fun r => by
      simp only [V, Fin.append_right]
      exact ⟨Topology.IsClosedEmbedding.inr.isClosedMap _ hjopen.1,
        isOpenMap_inr _ hjopen.2⟩) a
  have hmem : ∀ y : Fin (k + m) → G.S ⊕ P.N,
      (∀ a, y a ∈ V a) ↔ IsHeadTail (fun _ => U) y := fun y => by
    refine ⟨fun h => ⟨fun r => ?_, fun a => ?_⟩, fun h a => ?_⟩
    · have h1 := h (Fin.castAdd m r)
      simp only [V, Fin.append_left] at h1
      obtain ⟨s, hs⟩ := h1
      rw [← hs]
      rfl
    · have h1 := h (Fin.natAdd k a)
      simp only [V, Fin.append_right] at h1
      exact h1
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) a
      · obtain ⟨s, hs⟩ := Sum.isLeft_iff.1 (h.1 r)
        simp only [V, Fin.append_left]
        exact ⟨s, hs.symm⟩
      · simp only [V, Fin.append_right]
        exact h.2 r
  set δ : (Fin (k + m) → G.S ⊕ P.N) → PowerVector n (k + m) [⋀^Fin D]→L[ℝ] ℝ := fun y =>
    if ∀ a, y a ∈ V a then clopenPullback g W γ y else 0
  have hδ0 : ∀ y, ¬ IsHeadTail (fun _ => U) y → δ y = 0 := fun y hy =>
    if_neg (mt (hmem y).1 hy)
  refine ⟨δ, (isLogForm_clopenPullback hW hg.smooth hg.injOn hg.bijective hγ).indicator hV,
    fun y hy => by_contra fun h => hy (hδ0 y h), fun u β q θ α hθ hα hθ0 hαθ => ?_⟩
  set LQ : (Fin (k + m) → Q.N) → List (HomForm (PowerVector n (k + m))) := fun y =>
    List.ofFn (fun r => ⟨u r, pointForm (Fin.castAdd m r) (β r).1 y⟩) ++
      List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (θ a) y⟩
  set LG : (Fin (k + m) → G.S ⊕ P.N) → List (HomForm (PowerVector n (k + m))) := fun y =>
    List.ofFn (fun r => ⟨u r, pointForm (Fin.castAdd m r) (joinForm
        (Manifold.pullback (𝓡 n) (𝓡 n) σ (β r).1)
        (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (u r)]→L[ℝ] ℝ)) y⟩) ++
      List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (joinForm
        (0 : (x : G.S) → TangentSpace (𝓡 n) x [⋀^Fin (q a)]→L[ℝ] ℝ) (α a)) y⟩
  set F : (Fin 0 → Empty) → (Fin (k + m) → Q.N) →
      (Fin (0 * (n + 1) + (k + m) * n) → ConfigurationVector n 0 (k + m)) → ℂ :=
    fun _ y w => (wedgeValue (⟨D, γ y⟩ :: LQ y) (fun r => (w r).2) : ℂ)
  set H : (Fin 0 → Empty) → (Fin (k + m) → G.S ⊕ P.N) →
      (Fin (0 * (n + 1) + (k + m) * n) → ConfigurationVector n 0 (k + m)) → ℂ :=
    fun _ y w => (wedgeValue (⟨D, δ y⟩ :: LG y) (fun r => (w r).2) : ℂ)
  show configurationIntegral (emptyOrientation n) Q.boundaryOrientation F =
    (ε : ℂ) ^ k *
      configurationIntegral (emptyOrientation n) (G.seamOrientation.sum P.boundaryOrientation) H
  have hint : IsConfigurationIntegrable (emptyOrientation n) Q.boundaryOrientation F := by
    let L : List (Σ d : ℕ, (Fin (k + m) → Q.N) →
        (Fin (k + m) → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ) :=
      ⟨D, γ⟩ :: (List.ofFn (fun r => ⟨u r, pointForm (Fin.castAdd m r) (β r).1⟩) ++
        List.ofFn fun a => ⟨q a, pointForm (Fin.natAdd k a) (θ a)⟩)
    have hL : ∀ f ∈ L, IsLogForm f.2 := by
      intro f hf
      simp only [L, List.mem_cons, List.mem_append, List.mem_ofFn] at hf
      rcases hf with rfl | ⟨r, rfl⟩ | ⟨a, rfl⟩
      · exact hγ
      · exact isLogForm_pointForm _ (β r).2.1
      · exact isLogForm_pointForm _ (hθ a)
    convert isConfigurationIntegrable_of_isLogForm Q.boundaryOrientation
      (isLogForm_wedgeForm L hL (0 * (n + 1) + (k + m) * n)) using 1
    funext x y w
    simp only [F, LQ, L, _root_.BVBFV.wedgeForm_apply, List.map_cons, List.map_append,
      List.map_ofFn, Function.comp_def]
  have hdom : ∀ (x : Fin 0 → Empty) y w, piecePullback id g F x y w ≠ 0 →
      (∀ i, x i ∈ (univ : Set Empty)) ∧ ∀ i, y i ∈ W := fun x y w hne =>
    ⟨fun i => i.elim0, fun i => by_contra fun hi => hne <| by
      obtain ⟨Ω, hΩ⟩ := isTopForm_wedgeValue (fun y => ⟨D, γ y⟩ :: LQ y) (id ∘ x) (g ∘ y)
      refine (hΩ _).trans (alternatingMap_comp_eq_zero (configurationBasis n 0 (k + m)) Ω
        (pointsTangent id g x y).toLinearMap (fun hs => ?_) w)
      cases hz : y i with
      | inl s => exact hi (hz ▸ Or.inl (mem_range_self s))
      | inr z =>
        have hzU : z ∉ U := fun h => hi (hz ▸ Or.inr (mem_image_of_mem _ h))
        obtain ⟨p, hp⟩ := hs (0, fun _ => EuclideanSpace.single ⟨0, hn⟩ 1)
        have h1 := congrFun (congrArg Prod.snd hp) i
        change mfderiv (𝓡 n) (𝓡 n) g (y i) (p.2 i) = _ at h1
        rw [hz, hd0 z hzU] at h1
        have h2 : (0 : EuclideanSpace ℝ (Fin n)) = EuclideanSpace.single ⟨0, hn⟩ 1 := h1
        simp [eq_comm] at h2⟩
  have hpull := (configurationIntegral_piecePullback
    (isPointMap_id (emptyOrientation n) isOpen_univ) hg (isTopForm_wedgeValue _)
    (fun x y w _ => ⟨fun i => i.elim0, fun i => himg.symm.subset (mem_univ _)⟩) hdom).2 hint
  rw [hpull]
  have hcongr := (_root_.BVBFV.configurationIntegral_congr (oM := emptyOrientation n)
    (oN := o.sum P.boundaryOrientation) (F := piecePullback id g F) (F' := H)
    fun x y _ _ _ w => ?_).2
  · rw [hcongr]
    refine configurationIntegral_signedHeads hsign fun x y w hne => ?_
    have hht : IsHeadTail (fun _ => U) y := by_contra fun h => hne <| by
      simp only [H, hδ0 y h]
      rw [_root_.BVBFV.wedgeValue_eq_zero_of_mem (q := D) (List.mem_cons_self ..)]
      simp
    exact ⟨hht.1, fun a => by
      obtain ⟨z, -, hz⟩ := hht.2 a
      rw [← hz]
      rfl⟩
  by_cases hht : IsHeadTail (fun _ => U) y
  · have hyW : ∀ a, y a ∈ W := fun a => Fin.addCases
      (fun r => Or.inl (Sum.isLeft_iff.1 (hht.1 r) |>.imp fun _ h => h.symm))
      (fun r => Or.inr (hht.2 r)) a
    have hδy : δ y = (γ (g ∘ y)).compContinuousLinearMap (powerDeriv g y) := by
      simp only [δ]
      rw [if_pos ((hmem y).2 hht), clopenPullback, if_pos hyW]
    have hlist : (⟨D, δ y⟩ :: LG y : List (HomForm (PowerVector n (k + m)))) =
        (⟨D, γ (g ∘ y)⟩ :: LQ (g ∘ y)).map (·.comp (powerDeriv g y)) := by
      simp only [LG, LQ, List.map_cons, List.map_append, List.map_ofFn, Function.comp_def]
      refine congrArg₂ List.cons (congrArg (Sigma.mk D) hδy)
        (congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun r => congrArg (Sigma.mk (u r)) ?_))
          (congrArg List.ofFn (funext fun a => congrArg (Sigma.mk (q a)) ?_)))
      · obtain ⟨s, hs⟩ := Sum.isLeft_iff.1 (hht.1 r)
        refine ContinuousAlternatingMap.ext fun v => ?_
        show joinForm _ _ (y (Fin.castAdd m r)) _ = (β r).1 (g (y (Fin.castAdd m r))) fun i =>
          mfderiv (𝓡 n) (𝓡 n) g (y (Fin.castAdd m r)) (v i (Fin.castAdd m r))
        rw [hs]
        simp only [hdl]
        exact (congrArg (fun x => (β r).1 x fun i =>
          mfderiv (𝓡 n) (𝓡 n) σ s (v i (Fin.castAdd m r))) (hgl s)).symm
      · obtain ⟨z, hzU, hz⟩ := hht.2 a
        refine ContinuousAlternatingMap.ext fun v => ?_
        show joinForm _ _ (y (Fin.natAdd k a)) _ = θ a (g (y (Fin.natAdd k a))) fun i =>
          mfderiv (𝓡 n) (𝓡 n) g (y (Fin.natAdd k a)) (v i (Fin.natAdd k a))
        rw [← hz]
        simp only [hdr z hzU]
        exact hαθ a z _ (hgr z hzU).1.symm _
    simp only [piecePullback, F, H]
    rw [hlist, _root_.BVBFV.wedgeValue_map_comp]
    rfl
  · simp only [piecePullback, F, H]
    rw [_root_.BVBFV.wedgeValue_eq_zero_of_mem (q := D)
      (l := ⟨D, δ y⟩ :: LG y) (by rw [hδ0 y hht]; exact List.mem_cons_self ..)]
    by_contra hne
    have hyW := (hdom x y w hne).2
    apply hne
    rw [Complex.ofReal_zero, Complex.ofReal_eq_zero]
    simp only [IsHeadTail, not_and_or, not_forall] at hht
    rcases hht with ⟨r, hr⟩ | ⟨a, ha⟩
    · refine _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := u r)
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨r, ?_⟩))) _
      rcases hyW (Fin.castAdd m r) with ⟨s, hs⟩ | ⟨z, hzU, hz⟩
      · simp [← hs] at hr
      refine congrArg (Sigma.mk (u r)) (ContinuousAlternatingMap.ext fun v => ?_)
      have h0 : (β r).1 (g (y (Fin.castAdd m r))) = 0 :=
        (β r).2.2 _ (hz ▸ (hgr z hzU).2)
      exact DFunLike.congr_fun h0 _
    · refine _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := q a)
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨a, ?_⟩))) _
      rcases hyW (Fin.natAdd k a) with ⟨s, hs⟩ | h
      · refine congrArg (Sigma.mk (q a)) (ContinuousAlternatingMap.ext fun v => ?_)
        have h0 : θ a (g (y (Fin.natAdd k a))) = 0 := by
          rw [← hs, hgl]
          exact hθ0 a s
        exact DFunLike.congr_fun h0 _
      · exact absurd h ha

end Piece

end QuantisationTheory.BVBFV.GluedRegular

end
