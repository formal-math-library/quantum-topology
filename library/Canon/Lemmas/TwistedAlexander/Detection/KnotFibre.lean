/-
The fibre group of a fibred knot and the genus of the fibre.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.DegreeBound
import Canon.Lemmas.Knot.FibreCommutator
import Canon.Lemmas.Knot.KnotCarrier
import Canon.Lemmas.Knot.SeifertAlexanderModule
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.SeifertUnimodular
import Canon.Lemmas.Knot.SpaceComplementGroup
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.LaurentPolynomial.BreadthMul
import Canon.Lemmas.LaurentPolynomial.FreeOrder
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.Surface.FirstHomology

/-!
# The fibre group of a fibred knot

The commutator subgroup of the group of a fibred knot of the 3-sphere is the fundamental group
of a compact surface of genus `g(K)` with one boundary circle.  It is that of the fibre; that the
fibre has least genus follows from the Alexander module: it is free abelian of rank twice the
genus of the fibre, while `det (T S - Sᵀ)` is an order for a Seifert matrix `S` of twice the genus
of the knot, so the rank, the breadth of an order, is at most `2 g(K)`.

## Main results

* `Surface.exists_isOfType_homotopyEquiv_compl_closedBall`: the complement of a closed disc in
  the standard surface of genus `g` is homotopy equivalent to a surface of type `(g, 1, 0)`.
* `Knot.exists_isOrderB_breadth_le_two_mul_genus`: the bound on the Alexander module.
* `Knot.IsFibred.exists_isOfType_mulEquiv_commutator`: the fibre group, of the genus of the knot.
-/

open Set Metric Topology unitInterval LaurentPolynomial
open scoped Manifold ContDiff LaurentPolynomial Pointwise

/-- An isomorphism of groups restricts to the commutator subgroups. -/
theorem MulEquiv.nonempty_commutator_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Nonempty (↥(commutator G) ≃* ↥(commutator G')) := by
  have h : (commutator G).map (e : G →* G') = commutator G' := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective,
      ← commutator_def]
  exact ⟨(e.subgroupMap (commutator G)).trans (MulEquiv.subgroupCongr h)⟩

namespace Surface

/-- The complement of a closed disc in the standard surface of genus `g` is homotopy equivalent
to the complement of a larger open disc, a surface of genus `g` with one boundary circle. -/
theorem exists_isOfType_homotopyEquiv_compl_closedBall {g : ℕ}
    {D : EuclideanSpace ℝ (Fin 2) → standard g} (hD : IsOpenEmbedding D) :
    ∃ C : Set (standard g), IsOfType ↥C g 1 0 ∧
      Nonempty (ContinuousMap.HomotopyEquiv ↥C ↥(D '' closedBall 0 1)ᶜ) := by
  have hinj := hD.injective
  let C : Set (standard g) := (D '' ball 0 2)ᶜ
  refine ⟨C, ?_, ?_⟩
  · let D' : EuclideanSpace ℝ (Fin 2) → standard g :=
      D ∘ Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero
    have hD' : IsOpenEmbedding D' :=
      hD.comp (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isOpenEmbedding
    have him : D' '' ball 0 1 = D '' ball 0 2 := by
      rw [image_comp]
      congr 1
      show (fun v : EuclideanSpace ℝ (Fin 2) => (2 : ℝ) • v) '' ball 0 1 = ball 0 2
      rw [image_smul, _root_.smul_ball two_ne_zero]
      norm_num
    refine ⟨fun _ => D', ∅, fun _ => hD', fun i j hij => absurd (Subsingleton.elim i j) hij,
      by simp, rfl, ⟨Homeomorph.setCongr ?_⟩⟩
    simp [C, him, iUnion_const]
  · have hCU : C ⊆ (D '' closedBall 0 1)ᶜ :=
      compl_subset_compl.2 (image_mono (closedBall_subset_ball (by norm_num)))
    let U : Set (standard g) := (D '' closedBall 0 1)ᶜ
    let ι : C(↥C, ↥U) := ⟨fun c => ⟨c.1, hCU c.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hpush : Continuous fun q : ℝ × ↥U => discPush D q.1 (q.2 : standard g) :=
      (continuousOn_discPush hD).comp_continuous
        (f := fun q : ℝ × ↥U => (q.1, (q.2 : standard g))) (by fun_prop) fun q => q.2.2
    let r : C(↥U, ↥C) := ⟨fun y => ⟨discPush D 1 y, discPush_one_notMem_image_ball hinj y.2⟩,
      (hpush.comp (by fun_prop : Continuous fun y : ↥U => ((1 : ℝ), y))).subtype_mk _⟩
    have hrι : r.comp ι = ContinuousMap.id _ := ContinuousMap.ext fun c =>
      Subtype.ext (discPush_of_notMem_image_ball hinj c.2 1)
    let H : ContinuousMap.Homotopy (ContinuousMap.id ↥U) (ι.comp r) :=
      { toFun := fun q => ⟨discPush D (q.1 : ℝ) (q.2 : standard g),
          discPush_notMem_image_closedBall hinj q.1.2.1 q.2.2⟩
        continuous_toFun := (hpush.comp (by fun_prop :
          Continuous fun q : I × ↥U => ((q.1 : ℝ), q.2))).subtype_mk _
        map_zero_left := fun y => Subtype.ext (discPush_zero hinj _)
        map_one_left := fun y => rfl }
    exact ⟨{ toFun := ι
             invFun := r
             left_inv := by rw [hrι]
             right_inv := ContinuousMap.Homotopic.symm ⟨H⟩ }⟩

end Surface

namespace Knot

/-- A knot of `ℝ³` has a surjection of its group onto the integers, with the commutator subgroup
as kernel, whose Alexander module has an order of breadth at most twice the genus. -/
theorem exists_isOrderB_breadth_le_two_mul_genus
    (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (x : ↥(range (k 0))ᶜ) (n : FundamentalGroup ↥(range (k 0))ᶜ x →* Multiplicative ℤ)
      (hn : Function.Surjective n) (d : ℤ[T;T⁻¹]),
      n.ker = commutator (FundamentalGroup ↥(range (k 0))ᶜ x) ∧
        Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module n hn) d ∧
        breadth d ≤ ((2 * genus k : ℕ) : WithBot ℕ) := by
  obtain ⟨F₀, hF₀⟩ := exists_isSeifertSurface k
  obtain ⟨F, hF, hg⟩ := exists_isSeifertSurface_genus hF₀
  obtain ⟨ν, S, ⟨-, hint, hedge, hν, hunit, ho⟩, hOn⟩ := hF.exists_isSeifertMatrixOn hg
  have hB := hF.isPathConnected_diff
  have hFc := hF.isCompact
  rw [carrier_eq_range_of_knot k] at hint hedge hB
  have hK : IsClosed (range (k 0)) := (k.isCompact_range_component 0).isClosed
  have ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w h1 h2 => (ho γ w h1 h2).1
  have hdet : (S - S.transpose).det = 1 := by
    obtain ⟨x₀, a, b, hsm, hb, hSev⟩ := hOn
    exact (det_seifertMatrix_sub_transpose hK hFc hint hedge hν hunit ho' hg
      (fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
        fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩) a hsm b hb S hSev).2
  obtain ⟨x, n, hn, hker, hord⟩ := exists_isOrder_module_of_surface hK (range_nonempty _)
    hFc hint hedge hν hunit ho' hg hB (isCyclic_abelianization_fundamentalGroup_compl_range k)
    hOn hdet
  refine ⟨x, n, hn, _, hker, hord, ?_⟩
  set d := ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det with hd
  have hd' : d = (-S.transpose).seifertAlexander := by
    rw [hd, Matrix.seifertAlexander]
    congr 1
    ext i j
    simp [sub_eq_neg_add, add_comm]
  rcases eq_or_ne d 0 with h | h
  · rw [h]
    simp [breadth]
  · obtain ⟨a, b, hab, ha, hb, -, hbr⟩ := exists_extremes_breadth h
    have hmem : ∀ e, d.coeff e ≠ 0 → 0 ≤ e ∧ e ≤ (2 * genus k : ℕ) := fun e he => by
      by_contra hcon
      refine he ?_
      rw [hd']
      exact CrowellMurasugi.coeff_seifertAlexander_eq_zero _
        (by rw [Fintype.card_fin]; omega)
    rw [hbr]
    have := hmem a ha
    have := hmem b hb
    exact Nat.cast_le.2 (by omega)

/-- **The fibre group of a fibred knot.**  The commutator subgroup of the group of a fibred knot
of the 3-sphere is, at every base point, the fundamental group of a compact surface of the genus
of the knot with one boundary circle. -/
theorem IsFibred.exists_isOfType_mulEquiv_commutator
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsFibred K)
    (y : ↥K.complement) :
    ∃ (S : Type) (_ : TopologicalSpace S) (s : S), Surface.IsOfType S (genus K) 1 0 ∧
      Nonempty (FundamentalGroup S s ≃* ↥(commutator (FundamentalGroup ↥K.complement y))) := by
  have hKp := K.pathConnectedSpace_complement_knot
  obtain ⟨F, hF⟩ := isFibred_iff_exists_isFibreSurface.1 h
  obtain ⟨g, D, hD, hFg, ⟨Φ⟩⟩ := hF.isSeifertSurface.exists_homeomorph_diff
  obtain ⟨C, hC, ⟨he⟩⟩ := Surface.exists_isOfType_homotopyEquiv_compl_closedBall hD
  have hCc := hC.connectedSpace
  obtain ⟨c⟩ : Nonempty ↥C := inferInstance
  -- the loops of the fibre
  let x := Φ.symm (he c)
  let j := FundamentalGroup.map
    (⟨Set.inclusion (sdiff_subset_compl F K.carrier), continuous_inclusion _⟩ :
      C(↥(F \ K.carrier), ↥(K.carrierᶜ))) x
  obtain ⟨ε⟩ : Nonempty (FundamentalGroup ↥C c ≃*
      ↥(commutator (FundamentalGroup ↥K.complement y))) := by
    let e₁ := FundamentalGroup.mulEquivOfHomotopyEquiv he c
    let e₂ := MulEquiv.ofBijective
      (FundamentalGroup.map (Φ.symm : C(↥(D '' closedBall 0 1)ᶜ, ↥(F \ K.carrier))) (he c))
      (FundamentalGroup.map_homeomorph_bijective Φ.symm (he c))
    have hj : Function.Injective j :=
      hF.injective_fundamentalGroup_map_inclusion x
    let e₃ := (MonoidHom.ofInjective hj).trans
      (MulEquiv.subgroupCongr (hF.range_map_inclusion_eq_commutator x))
    let p : Path (Set.inclusion (sdiff_subset_compl F K.carrier) x) y := hKp.somePath _ _
    obtain ⟨e₄⟩ :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p).nonempty_commutator_mulEquiv
    exact ⟨(e₁.trans e₂).trans (e₃.trans e₄)⟩
  -- the genus of the fibre is the least one
  suffices hgen : g = genus K by
    subst hgen
    exact ⟨↥C, inferInstance, c, hC, ⟨ε⟩⟩
  refine le_antisymm ?_ (genus_le hF.isSeifertSurface hFg)
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  rw [genus_eq_of_isotopic_sphere hk, genus_toSphere]
  obtain ⟨u, n, hn, d, hker, hord, hbr⟩ := exists_isOrderB_breadth_le_two_mul_genus k
  obtain ⟨Ψ, hΨ⟩ := hk.exists_mapDiffeo_sphere
  have hcar : Ψ.toHomeomorph '' K.carrier = k.toSphere.carrier := by
    rw [← hΨ, Link.carrier_mapDiffeo]
    rfl
  let E : ↥K.complement ≃ₜ ↥k.toSphere.complement :=
    Ψ.toHomeomorph.subtype fun z => by
      show z ∉ K.carrier ↔ Ψ.toHomeomorph z ∉ k.toSphere.carrier
      rw [← hcar, Ψ.toHomeomorph.injective.mem_set_image]
  obtain ⟨f⟩ := nonempty_mulEquiv_fundamentalGroup_complement_toSphere k u (E y)
  obtain ⟨δ⟩ := ((MulEquiv.ofBijective (FundamentalGroup.map E y)
    (FundamentalGroup.map_homeomorph_bijective E y)).trans f).nonempty_commutator_mulEquiv
  obtain ⟨r, ⟨a⟩, hr, -⟩ := hC.exists_addEquiv_abelianization c
  let b : (Fin r → ℤ) ≃+ Alexander.Module n hn :=
    a.symm.trans (MulEquiv.toAdditive
      (((ε.trans δ).trans (MulEquiv.subgroupCongr hker.symm)).abelianizationCongr))
  have : Module.Free ℤ (Alexander.Module n hn) :=
    Module.Free.of_equiv b.toIntLinearEquiv
  have : Module.Finite ℤ (Alexander.Module n hn) :=
    Module.Finite.equiv b.toIntLinearEquiv
  obtain ⟨Δ, hΔ, -, hΔb⟩ :=
    TwistedAlexanderB.exists_isOrderB_isMonic_breadth_of_free (Alexander.Module n hn)
  rw [← breadth_congr_of_associated (hΔ.associated hord), hΔb, ← b.toIntLinearEquiv.finrank_eq,
    Module.finrank_pi, Fintype.card_fin] at hbr
  have h1 := (Nat.cast_le (α := WithBot ℕ)).1 hbr
  have h2 := hr one_pos
  omega

end Knot
