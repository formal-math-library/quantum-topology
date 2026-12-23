/-
Rational cocycles of degree two on the handles of a surgery which are exact at one end.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureCover
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleModelExists
import Canon.Lemmas.BordismPresentation.Signature.SignatureIn
import Canon.Lemmas.CassonGordon.StarFilling.CircleProduct
import Canon.Lemmas.CassonGordon.StarFilling.Transfer
import Canon.Lemmas.Duality.PairingCohomology
import Canon.Lemmas.Topology.AnnulusCore

/-!
# Handles without second cohomology relative to an end

Two-handles are glued to a product with the line along circles. If maps of the manifold to the
circle detect these circles, a rational cocycle of degree two which is exact at the end of the
product is exact on the whole: the product slides into its end, the handles are contractible, and
multiples of the pull-backs of the winding class kill the periods of the difference of the two
primitives on the circles where they meet.

## Main results

* `Manifold3.KKT.mem_coboundariesOn_univ_of_chart`: handles on any product with the line.
* `Manifold3.KKT.mem_coboundariesOn_univ_of_inMap`: the incoming end of a surgery, the maps
  detecting the old cores.
* `Manifold3.KKT.mem_coboundariesOn_univ_of_outMap`: the outgoing end, the maps detecting the new
  cores.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology TopologicalSpace AlgebraicTopology BordismB BordismPresentation.Signature
open Canon (IsFramedSurgeryGluing coreCircle circleDir exchangeCircles)
open Canon.RokhlinTrace (handleTube handleUntube handleUntube_handleTube)

noncomputable section

namespace Manifold3.KKT

section Cochains

variable {X : Type} [TopologicalSpace X] {ι : Type}

/-- A cochain exact on disjoint open sets is exact on their union. -/
theorem mem_coboundariesOn_iUnion_of_disjoint {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Disjoint on U)) {k : ℕ} {φ : singularCochain X ℚ (k + 1)}
    (h : ∀ i, φ ∈ coboundariesOn (U i) (k + 1)) : φ ∈ coboundariesOn (⋃ i, U i) (k + 1) := by
  classical
  choose β hβ using fun i => mem_coboundariesOn_succ.1 (h i)
  let β' : singularCochain X ℚ k := fun σ =>
    if hσ : ∃ i, ∀ t, SingularSimplex.toMap σ t ∈ U i then β hσ.choose σ else 0
  refine mem_coboundariesOn_succ.2 ⟨β', fun σ hσ => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ t, SingularSimplex.toMap σ t ∈ U i := by
    have : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1 + 1))) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (k + 1 + 1))).isPreconnected
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hσ (stdSimplex.vertex 0))
    refine ⟨i, fun t => ?_⟩
    refine (isPreconnected_range (SingularSimplex.toMap σ).continuous).subset_left_of_subset_union
      (hU i) (isOpen_iUnion fun j : {j // j ≠ i} => hU j) ?_ ?_ ⟨_, mem_range_self _, hi⟩
      (mem_range_self t)
    · exact disjoint_iUnion_right.2 fun j => hd (Ne.symm j.2)
    · rintro _ ⟨s, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hσ s)
      by_cases hji : j = i
      · exact .inl (hji ▸ hj)
      · exact .inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  have hv : IsVanishingOn (β' - β i) (U i) := fun ρ hρ => by
    have he : ∃ j, ∀ t, SingularSimplex.toMap ρ t ∈ U j := ⟨i, hρ⟩
    have hji : he.choose = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne) (he.choose_spec (stdSimplex.vertex 0)) (hρ _)
    simp only [Pi.sub_apply, β', dif_pos he, hji, sub_self]
  have h1 := hβ i σ hi
  have h2 := hv.singularCoboundary ℚ σ hi
  simp only [map_sub, Pi.sub_apply] at h1 h2 ⊢
  linarith

/-- The value of a closed cochain of the circle on a loop is the degree times that on the circle. -/
theorem loopValue_circle (h : C(Circle, Circle)) {w : singularCochain Circle ℚ 1}
    (hw : w ∈ singularCocyclesB ℚ Circle ℚ 1) :
    CassonGordon.loopValue h w =
      Circle.degree h * CassonGordon.loopValue (ContinuousMap.id Circle) w := by
  rw [← cocyclesOn_univ] at hw
  have hh : h.Homotopic (Circle.zpowMap (Circle.degree h)) :=
    Circle.homotopic_of_degree_eq (Circle.degree_zpow _).symm
  rw [CassonGordon.loopValue_eq_of_homotopic (fun _ => mem_univ _) (fun _ => mem_univ _)
    ((ContinuousMap.Homotopic.refl
      (CassonGordon.mapInto (ContinuousMap.id Circle) fun _ => mem_univ _)).comp hh) hw]
  exact CassonGordon.loopValue_zpow (ContinuousMap.id Circle) (fun _ => mem_univ _) _ hw

/-- An open set and contractible ones meeting it in circles: the periods are killed by closed
cochains of the first. -/
theorem mem_coboundariesOn_univ_of_cover [Finite ι] {G : Set X} {H : ι → Set X} (hG : IsOpen G)
    (hH : ∀ i, IsOpen (H i)) (hd : Pairwise (Disjoint on H)) (hcov : G ∪ ⋃ i, H i = univ)
    (hH2 : ∀ i, cocyclesOn (H i) 2 ≤ coboundariesOn (H i) 2) (γ : ι → C(Circle, X))
    (h1 : ∀ i, ∀ η ∈ cocyclesOn (G ∩ H i) 1, CassonGordon.loopValue (γ i) η = 0 →
      η ∈ coboundariesOn (G ∩ H i) 1)
    (w : ι → singularCochain X ℚ 1) (hw : ∀ b, w b ∈ cocyclesOn G 1)
    (hdiag : ∀ a, CassonGordon.loopValue (γ a) (w a) ≠ 0)
    (hoff : ∀ a b, a ≠ b → CassonGordon.loopValue (γ a) (w b) = 0)
    {φ : singularCochain X ℚ 2} (hφ : φ ∈ singularCocyclesB ℚ X ℚ 2)
    (hφG : φ ∈ coboundariesOn G 2) : φ ∈ coboundariesOn univ 2 := by
  cases nonempty_fintype ι
  rw [← cocyclesOn_univ] at hφ
  obtain ⟨α, hα⟩ := mem_coboundariesOn_succ.1 hφG
  obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 (mem_coboundariesOn_iUnion_of_disjoint hH hd
    fun i => hH2 i (cocyclesOn_anti (subset_univ _) 2 hφ))
  let c : ι → ℚ := fun a =>
    CassonGordon.loopValue (γ a) (α - β) / CassonGordon.loopValue (γ a) (w a)
  have hδ : IsVanishingOn (singularCoboundary ℚ X ℚ 1 (∑ b, c b • w b)) G :=
    mem_cocyclesOn.1 (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hw b))
  have hα' : IsVanishingOn (φ - singularCoboundary ℚ X ℚ 1 (α - ∑ b, c b • w b)) G := by
    rw [map_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    exact hα.add hδ
  have key : ∀ a, α - (∑ b, c b • w b) - β ∈ coboundariesOn (G ∩ H a) 1 := fun a => by
    refine h1 a _ ?_ ?_
    · refine mem_cocyclesOn.2 fun σ hσ => ?_
      have e1 := hα' σ fun t => (hσ t).1
      have e2 := hβ σ fun t => mem_iUnion.2 ⟨a, (hσ t).2⟩
      simp only [map_sub, Pi.sub_apply] at e1 e2 ⊢
      linarith
    · rw [sub_right_comm, map_sub, map_sum, Finset.sum_eq_single a]
      · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (hdiag a), sub_self]
      · intro b _ hba
        rw [map_smul, hoff a b (Ne.symm hba), smul_zero]
      · exact fun h => absurd (Finset.mem_univ a) h
  rw [← hcov] at hφ ⊢
  refine mem_coboundariesOn_union_of_sub_mem_coboundariesOn hG (isOpen_iUnion hH) hφ hα' hβ ?_
  rw [inter_iUnion]
  exact mem_coboundariesOn_iUnion_of_disjoint (fun i => hG.inter (hH i))
    (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right) key

end Cochains

section Chart

/-- The pairs with non-zero first number, as a line, a plane and a circle. -/
def axisCoords : (↥(univ : Set (ℝ × ℂ)) × Circle) ≃ₜ {p : ℂ × ℂ // p.1 ≠ 0} where
  toFun q := ⟨(Real.exp q.1.1.1 * q.2, q.1.1.2),
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero _)⟩
  invFun p := (⟨(Real.log ‖p.1.1‖, p.1.2), mem_univ _⟩,
    ⟨(‖p.1.1‖ : ℂ)⁻¹ * p.1.1, mem_sphere_zero_iff_norm.2 (by simp [p.2])⟩)
  left_inv q := by
    refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) (Circle.ext ?_)
    · simp [Circle.norm_coe, Real.log_exp, Complex.norm_exp]
    · have := Complex.exp_ne_zero (q.1.1.1 : ℂ)
      simp [Circle.norm_coe, Complex.norm_exp]
  right_inv p := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    simp [Real.exp_log (norm_pos_iff.2 p.2), p.2]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hn : ∀ p : {p : ℂ × ℂ // p.1 ≠ 0}, ‖p.1.1‖ ≠ 0 := fun p => norm_ne_zero_iff.2 p.2
    have hc : Continuous fun p : {p : ℂ × ℂ // p.1 ≠ 0} => ‖p.1.1‖ := by fun_prop
    refine ((((hc.log hn).prodMk (by fun_prop)).subtype_mk _).prodMk (Continuous.subtype_mk ?_ _))
    exact ((Complex.continuous_ofReal.comp hc).inv₀ fun p =>
      Complex.ofReal_ne_zero.2 (hn p)).mul (by fun_prop)

variable {X M ι : Type} [TopologicalSpace X] [TopologicalSpace M] [Finite ι]

/-- **Handles on a product with the line.** If the circles along which they are glued are
detected by maps to the circle, a cocycle of degree two which is exact far down the line is
exact. -/
theorem mem_coboundariesOn_univ_of_chart {D : Set (ℝ × M)} (L : ℝ × M → X)
    (hL : IsOpenEmbedding (D.domRestrict L)) (hD : ∀ q ∈ D, ∀ v ≤ q.1, (v, q.2) ∈ D)
    (h : ι → C(ℂ × ℂ, X)) (hh : ∀ i, IsOpenEmbedding (h i))
    (hd : Pairwise (Disjoint on fun i => range (h i)))
    (hcov : ∀ x, x ∈ L '' D ∨ ∃ i, x ∈ range (h i))
    (hmeet : ∀ i p, h i p ∈ L '' D ↔ p.1 ≠ 0) (γ : ι → C(Circle, M))
    (hγD : ∀ i z, ((-1 : ℝ), γ i z) ∈ D)
    (hγ : ∀ i (z : Circle), h i ((z : ℂ), 0) = L (-1, γ i z))
    (f : ι → C(M, Circle)) (hdiag : ∀ a, Circle.degree ((f a).comp (γ a)) ≠ 0)
    (hoff : ∀ a b, a ≠ b → Circle.degree ((f b).comp (γ a)) = 0)
    {U : Set X} (hU : IsOpen U) (hend : ∃ c : ℝ, ∀ q ∈ D, q.1 < c → L q ∈ U)
    {φ : singularCochain X ℚ 2} (hφ : φ ∈ singularCocyclesB ℚ X ℚ 2)
    (hφU : φ ∈ coboundariesOn U 2) : φ ∈ coboundariesOn univ 2 := by
  obtain ⟨c, hc⟩ := hend
  have hr : range (D.domRestrict L) = L '' D := Set.range_domRestrict L D
  have hG : IsOpen (L '' D) := hr ▸ hL.isOpen_range
  let j : C(D, X) := ⟨D.domRestrict L, hL.continuous⟩
  let e := hL.isEmbedding.toHomeomorph
  -- the product slides down
  let slide : C(unitInterval × range (D.domRestrict L), X) :=
    ⟨fun p => j ⟨((1 - (p.1 : ℝ)) * (e.symm p.2).1.1 +
        (p.1 : ℝ) * min (e.symm p.2).1.1 (c - 1), (e.symm p.2).1.2),
      hD _ (e.symm p.2).2 _ (by
        nlinarith [p.1.2.1, min_le_left (e.symm p.2).1.1 (c - 1)])⟩,
      j.continuous.comp ((by fun_prop : Continuous _).subtype_mk _)⟩
  have hφG : φ ∈ coboundariesOn (L '' D) 2 := by
    rw [← hr]
    refine BordismPresentation.SignatureLayer.mem_coboundariesOn_of_homotopy hU isOpen_empty
      (disjoint_empty U) (G := slide) (fun x => ?_) (fun x => .inl (hc _ ?_ ?_)) hφ hφU
      (mem_coboundariesOn_of_isVanishingOn fun σ hσ => (hσ (stdSimplex.vertex 0)).elim)
    · refine (congrArg j ?_).trans
        (show j (e.symm x) = x from congrArg Subtype.val (e.apply_symm_apply x))
      exact Subtype.ext (Prod.ext (by simp) rfl)
    · exact hD _ (e.symm x).2 _ (by simp)
    · simp
  -- the circle classes, on the product
  obtain ⟨⟨w₀, hw₀⟩, hval⟩ :=
    singularCohomologyB.exists_mk_eq ((singularCohomologyOneCircle ℚ ℚ).symm 1)
  have hone : CassonGordon.loopValue (ContinuousMap.id Circle) w₀ = 1 := by
    rw [CassonGordon.loopValue_apply, singularCochainMap_id]
    exact (singularCohomologyOneCircle_mk ⟨w₀, hw₀⟩).symm.trans (by rw [hval]; simp)
  let pr : C(D, M) := ⟨fun q => q.1.2, by fun_prop⟩
  have hpb : ∀ b, ∃ ψ ∈ cocyclesOn (range j) 1, singularCochainMap ℚ ℚ 1 j ψ =
      singularCochainMap ℚ ℚ 1 ((f b).comp pr) w₀ := fun b =>
    CassonGordon.exists_mem_cocyclesOn_range_map_eq j hL.isEmbedding
      (CassonGordon.singularCochainMap_mem_cocyclesB ((f b).comp pr) (fun _ => mem_univ _)
        ((cocyclesOn_univ 1).ge hw₀))
  choose w hw hwj using hpb
  let g : ι → C(Circle, D) := fun a =>
    ⟨fun z => ⟨(-1, γ a z), hγD a z⟩, by fun_prop⟩
  let Φ : ι → C(↥(univ : Set (ℝ × ℂ)) × Circle, X) := fun a =>
    (h a).comp ⟨fun q => (axisCoords q).1, by fun_prop⟩
  have hΦr : ∀ a, range (Φ a) = L '' D ∩ range (h a) := fun a => by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(hmeet a _).2 (axisCoords q).2, mem_range_self _⟩
    · rintro ⟨hx, p, rfl⟩
      exact ⟨axisCoords.symm ⟨p, (hmeet a p).1 hx⟩,
        congrArg (h a) (congrArg Subtype.val (axisCoords.apply_symm_apply _))⟩
  have hloop : ∀ a, CassonGordon.circleLoop (Φ a) ⟨0, mem_univ _⟩ = j.comp (g a) := fun a =>
    ContinuousMap.ext fun z => by
      refine Eq.trans (congrArg (h a) ?_) (hγ a z)
      exact Prod.ext (by simp [axisCoords]) rfl
  have hper : ∀ a b, CassonGordon.loopValue (j.comp (g a)) (w b) =
      Circle.degree ((f b).comp (γ a)) := fun a b => by
    rw [← CassonGordon.loopValue_singularCochainMap, hwj, CassonGordon.loopValue_singularCochainMap,
      loopValue_circle _ hw₀, hone, mul_one]
    rfl
  refine mem_coboundariesOn_univ_of_cover hG (fun i => (hh i).isOpen_range) hd
    (eq_univ_of_forall fun x => (hcov x).imp id mem_iUnion.2) (fun i => ?_)
    (fun a => j.comp (g a)) (fun a η hη h0 => ?_) w (fun b => hr ▸ hw b)
    (fun a => by rw [hper]; exact_mod_cast hdiag a)
    (fun a b hab => by rw [hper, hoff a b hab, Int.cast_zero]) hφ hφG
  · have : ContractibleSpace (range (h i)) :=
      (hh i).isEmbedding.toHomeomorph.symm.contractibleSpace
    exact cocyclesOn_le_coboundariesOn_of_contractible _
  · rw [← hΦr] at hη ⊢
    exact CassonGordon.mem_coboundariesOn_of_circleLoop (Φ a)
      ((hh a).isEmbedding.comp (Topology.IsEmbedding.subtypeVal.comp axisCoords.isEmbedding))
      (q := ⟨0, mem_univ _⟩) (starConvex_univ _) hη (by rwa [hloop])

end Chart

section Surgery

variable {N N' : ClosedOrientedManifold 3} [Nonempty N.carrier] {ι : Type}
  {τ : ι → Circle × ℂ → N.carrier} {σ : ι → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}
  (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)

open HandleCobordism

/-- The charts of the handles. -/
theorem isOpenEmbedding_handle (i : ι) : IsOpenEmbedding (handle g i) :=
  (isLocalDiffeomorph_handle g i).isLocalHomeomorph.isOpenEmbedding_of_injective
    fun _ _ e => ((handle_eq_iff g).1 e).2

/-- An injective local diffeomorphism on an open set is an open embedding of it. -/
theorem isOpenEmbedding_restrict_of_isLocalDiffeomorphAt {M : ClosedOrientedManifold 3}
    (D : Opens (ℝ × M.carrier)) {L : ℝ × M.carrier → Carrier g}
    (hd : ∀ q ∈ D, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ L q)
    (hi : InjOn L D) : IsOpenEmbedding ((D : Set (ℝ × M.carrier)).domRestrict L) := by
  have h : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (L ∘ (Subtype.val : D → ℝ × M.carrier)) :=
    fun q => (Manifold.isLocalDiffeomorph_subtype_val D q).comp _ _ (hd q q.2)
  exact h.isLocalHomeomorph.isOpenEmbedding_of_injective fun q q' e => Subtype.ext (hi q.2 q'.2 e)

/-- **The incoming end.** If maps of the surgered manifold to the circle detect the old cores, a
rational cocycle of degree two on the handles which is exact on the incoming end is exact. -/
theorem mem_coboundariesOn_univ_of_inMap (γ : ι → C(Circle, N.carrier))
    (hγ : ∀ a z, γ a z = τ a (z, 0)) (f : ι → C(N.carrier, Circle))
    (hdiag : ∀ a, Circle.degree ((f a).comp (γ a)) ≠ 0)
    (hoff : ∀ a b, a ≠ b → Circle.degree ((f b).comp (γ a)) = 0)
    {φ : singularCochain (handleCobordism g).carrier ℚ 2}
    (hφ : φ ∈ singularCocyclesB ℚ (handleCobordism g).carrier ℚ 2)
    (hend : φ ∈ coboundariesOn ((handleCobordism g).inMap '' {p | p.1 < 0}) 2) :
    φ ∈ coboundariesOn univ 2 := by
  have := g.link.finite
  refine mem_coboundariesOn_univ_of_chart (X := Carrier g) (D := (levelDomain g : Set _)) (level g)
    (isOpenEmbedding_restrict_of_isLocalDiffeomorphAt g (levelDomain g)
      (fun q => isLocalDiffeomorphAt_level g) (injOn_level g))
    (fun q hq v hv => hq.imp_left hv.trans_lt) (fun i => ⟨handle g i, (isOpenEmbedding_handle g i).continuous⟩)
    (isOpenEmbedding_handle g) (fun i k hik => ?_) (fun x => ?_) (fun i p => ?_) γ
    (fun i z => .inl neg_one_lt_zero) (fun i z => ?_) f hdiag hoff
    ((isLocalDiffeomorph_inPoint g).isLocalHomeomorph.isOpenMap _
      (isOpen_lt continuous_fst continuous_const)) ⟨-endProfile 0, fun q hq hv => ?_⟩ hφ hend
  · rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨p', e⟩
    exact hik ((handle_eq_iff g).1 e).1.symm
  · exact (exists_level_or_cocore g x).imp id fun ⟨i, w, e⟩ => ⟨i, _, e⟩
  · refine ⟨fun ⟨q, hq, e⟩ => ((level_eq_handle_iff g hq).1 e).1, fun hp => ?_⟩
    exact ⟨_, timeTube_mem_levelDomain g i hp, (handle_eq_level g i hp).symm⟩
  · show handle g i _ = _
    rw [handle_eq_level g i (Circle.coe_ne_zero z), hγ]
    refine congrArg (level g) (Prod.ext (by simp [handleTube, Circle.norm_coe]) (congrArg (τ i) (Prod.ext ?_ ?_)))
    · exact Circle.ext (by simp [handleTube, Canon.circleDir_coe, Circle.norm_coe])
    · simp [handleTube]
  · refine (image_inPoint g (Iio 0)).symm.subset ?_
    obtain ⟨s, hs⟩ := isEndProfile_endProfile.range_eq.symm.subset
      (show -q.1 ∈ Ioi 0 from neg_pos.2 (hv.trans (neg_lt_zero.2 (isEndProfile_endProfile.pos 0))))
    refine ⟨-s, neg_lt_zero.2 (isEndProfile_endProfile.strictMono.lt_iff_lt.1 ?_), ?_⟩
    · rw [hs]
      linarith
    · show -endProfile (- -s) = height g (level g q)
      rw [height_level g hq, neg_neg, hs, neg_neg]

/-- **The outgoing end.** If maps of the result of the surgery to the circle detect the new
cores, a rational cocycle of degree two on the handles which is exact on the outgoing end is
exact. -/
theorem mem_coboundariesOn_univ_of_outMap (γ : ι → C(Circle, N'.carrier))
    (hγ : ∀ a z, γ a z = σ a (z, 0)) (f : ι → C(N'.carrier, Circle))
    (hdiag : ∀ a, Circle.degree ((f a).comp (γ a)) ≠ 0)
    (hoff : ∀ a b, a ≠ b → Circle.degree ((f b).comp (γ a)) = 0)
    {φ : singularCochain (handleCobordism g).carrier ℚ 2}
    (hφ : φ ∈ singularCocyclesB ℚ (handleCobordism g).carrier ℚ 2)
    (hend : φ ∈ coboundariesOn ((handleCobordism g).outMap '' {p | 0 < p.1}) 2) :
    φ ∈ coboundariesOn univ 2 := by
  have := g.link.finite
  let C : Set N'.carrier := ⋃ i, coreCircle (σ i)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((g.newTube_isOpenEmbedding i).continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  -- the product over the surgered manifold, with the time reversed
  let D : Opens (ℝ × N'.carrier) := ⟨{q | q.1 < 0 ∨ q.2 ∉ C},
    (isOpen_lt continuous_fst continuous_const).union
      (hC.isOpen_compl.preimage continuous_snd)⟩
  let L : ℝ × N'.carrier → Carrier g := fun q => topPoint g (-q.1, q.2)
  have hoffC : ∀ y ∉ C, ∃ x ∉ ⋃ i, coreCircle (τ i), ψ x = y := fun y hy =>
    (exists_image_or_core g y).resolve_right fun ⟨i, z, e⟩ => hy (mem_iUnion.2 ⟨i, z, e⟩)
  have hd : ∀ q ∈ D, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ L q := by
    rintro ⟨T, y⟩ hq
    have hflip : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun q : ℝ × N'.carrier => (-q.1, q.2)) (T, y) :=
      ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph T).prodMap
        ((Diffeomorph.refl (𝓡 3) N'.carrier ∞).isLocalDiffeomorph y)
    refine IsLocalDiffeomorphAt.comp (g := topPoint g) (𝓡 4) (Carrier g) hflip ?_
    show IsLocalDiffeomorphAt _ _ ∞ (topPoint g) (-T, y)
    rcases hq with hT | hy
    · exact isLocalDiffeomorphAt_topPoint g (neg_pos.2 hT)
    · obtain ⟨x, hx, rfl⟩ := hoffC y hy
      refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := (-T, x))
        (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph (-T)).prodMap
          (isLocalDiffeomorphAt_surgeryMap g hx))
        (isLocalDiffeomorphAt_level g (show (-T, x) ∈ levelDomain g from .inr hx)) ?_
      filter_upwards [((isClosed_cores g).isOpen_compl.preimage continuous_snd).mem_nhds
        (show (-T, x).2 ∉ ⋃ i, coreCircle (τ i) from hx)] with u hu
      exact topPoint_image g u.1 hu
  have hcoreD : ∀ q ∈ D, q.2 ∈ C → q.1 < 0 := fun q hq hq2 => hq.resolve_right fun h => h hq2
  have hht : ∀ q ∈ D, height g (L q) = -q.1 := by
    rintro ⟨T, y⟩ hq
    by_cases hy : y ∈ C
    · exact height_topPoint g (neg_pos.2 (hcoreD _ hq hy))
    · obtain ⟨x, hx, rfl⟩ := hoffC y hy
      show height g (topPoint g (-T, ψ x)) = -T
      rw [topPoint_image g _ hx, height_level g (show (-T, x) ∈ levelDomain g from .inr hx)]
  have hinj : InjOn L D := by
    rintro ⟨T, y⟩ hq ⟨T', y'⟩ hq' e
    obtain rfl : T = T' := neg_injective (((hht _ hq).symm.trans (congrArg _ e)).trans (hht _ hq'))
    by_cases hT : T < 0
    · exact congrArg (Prod.mk T)
        (Prod.ext_iff.1 (injOn_topPoint g (neg_pos.2 hT) (neg_pos.2 hT) e)).2
    · obtain ⟨x, hx, rfl⟩ := hoffC y (hq.resolve_left hT)
      obtain ⟨x', hx', rfl⟩ := hoffC y' (hq'.resolve_left hT)
      simp only [L, topPoint_image g _ hx, topPoint_image g _ hx'] at e
      exact congrArg (fun u => (T, ψ u)) (Prod.ext_iff.1 (injOn_level g (.inr hx) (.inr hx') e)).2
  have hfor : ∀ i (p : ℂ × ℂ), p.1 ≠ 0 →
      ((handleTube p).2, σ i (handleTube p).1) ∈ D ∧
        handle g i p.swap = L ((handleTube p).2, σ i (handleTube p).1) := by
    intro i p hp
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne p.2 0 with h0 | h0
      · exact .inl (by simp [handleTube, h0, hp])
      · have hq : (handleTube p).1.2 ≠ 0 := by simp [handleTube, hp, h0]
        refine .inr fun hm => ?_
        rw [g.newTube_eq i hq] at hm
        exact g.image_compl.subset (mem_image_of_mem ψ
          (tube_notMem_cores g i (Canon.exchangeCircles_snd_ne_zero hq))) hm
    · show _ = topPoint g (-(handleTube p).2, σ i (handleTube p).1)
      rw [topPoint_newTube]
      simp only [newTubePoint, neg_neg, Prod.mk.eta, handleUntube_handleTube hp]
  refine mem_coboundariesOn_univ_of_chart (X := Carrier g) (D := (D : Set _)) L
    (isOpenEmbedding_restrict_of_isLocalDiffeomorphAt g D hd hinj)
    (fun q hq v hv => hq.imp_left hv.trans_lt)
    (fun i => ⟨fun p => handle g i p.swap,
      (isOpenEmbedding_handle g i).continuous.comp continuous_swap⟩)
    (fun i => (isOpenEmbedding_handle g i).comp (Homeomorph.prodComm ℂ ℂ).isOpenEmbedding)
    (fun i k hik => ?_) (fun x => ?_) (fun i p => ?_) γ
    (fun i z => .inl neg_one_lt_zero) (fun i z => ?_) f hdiag hoff
    ((isLocalDiffeomorph_outPoint g).isLocalHomeomorph.isOpenMap _
      (isOpen_lt continuous_const continuous_fst)) ⟨-endProfile 0, fun q hq hv => ?_⟩ hφ hend
  · rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨p', e⟩
    exact hik ((handle_eq_iff g).1 e).1.symm
  · rcases (isHandleModel_handleCobordism g).cover x with ⟨v, y, hy, rfl⟩ | ⟨i, p, -, rfl⟩
    · refine .inl ⟨(-v, ψ y), .inr ?_, ?_⟩
      · exact g.image_compl.subset (mem_image_of_mem ψ hy)
      · show topPoint g (- -v, ψ y) = level g (v, y)
        rw [neg_neg, topPoint_image g v hy]
    · exact .inr ⟨i, p.swap, congrArg (handle g i) p.swap_swap⟩
  · refine ⟨fun ⟨⟨T, y⟩, hq, e⟩ hp => ?_, fun hp => ⟨_, (hfor i p hp).1, (hfor i p hp).2.symm⟩⟩
    obtain ⟨a, b⟩ := p
    obtain rfl : a = 0 := hp
    replace e : topPoint g (-T, y) = handle g i (b, 0) := e
    by_cases hy : y ∈ C
    · have h := congrArg (height g) e
      have hT : T < 0 := hcoreD _ hq hy
      rw [height_topPoint g (neg_pos.2 hT), height_handle] at h
      simp only [norm_zero] at h
      nlinarith [sq_nonneg ‖b‖]
    · obtain ⟨x, hx, rfl⟩ := hoffC y hy
      rw [topPoint_image g _ hx] at e
      obtain ⟨-, hxe⟩ := (level_eq_handle_iff g (.inr hx)).1 e
      refine hx (mem_iUnion.2 ⟨i, (handleTube (b, 0)).1.1, ?_⟩)
      refine Eq.trans ?_ (Prod.ext_iff.1 hxe).2.symm
      exact congrArg (τ i) (Prod.ext rfl (by simp [handleTube]))
  · show handle g i _ = _
    refine (hfor i ((z : ℂ), 0) (Circle.coe_ne_zero z)).2.trans ?_
    rw [hγ]
    refine congrArg L (Prod.ext (by simp [handleTube, Circle.norm_coe]) (congrArg (σ i) (Prod.ext ?_ ?_)))
    · exact Circle.ext (by simp [handleTube, Canon.circleDir_coe, Circle.norm_coe])
    · simp [handleTube]
  · refine (image_outPoint g (Ioi 0)).symm.subset ?_
    obtain ⟨s, hs⟩ := isEndProfile_endProfile.range_eq.symm.subset
      (show -q.1 ∈ Ioi 0 from neg_pos.2 (hv.trans (neg_lt_zero.2 (isEndProfile_endProfile.pos 0))))
    refine ⟨s, isEndProfile_endProfile.strictMono.lt_iff_lt.1 ?_, ?_⟩
    · rw [hs]
      linarith
    · rw [hs, hht q hq]

end Surgery

end Manifold3.KKT
