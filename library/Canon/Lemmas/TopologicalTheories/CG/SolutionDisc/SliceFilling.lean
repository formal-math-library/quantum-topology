/-
A solvable knot concordant to a knot gives a filling of the sphere in which that knot is slice.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.CapHomology
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.CoreDisc
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.CylinderExtension
import Canon.Lemmas.Knot.Solvable.Concordance
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Lemmas.TopManifold.FlatModels
import Canon.Topology.Knot.Concordance.Topological
import Canon.TopManifold.SliceDisc

/-!
# The sphere filled by a solution

Let the knot `k` be topologically concordant to a knot `J` with a solution `W`.  Capping `W` by
the handle along the new solid torus gives a manifold bounded by the sphere in which `J` bounds
the core disc, and gluing on the cylinder with the concordance gives a compact connected oriented
topological 4-manifold bounded by the sphere, without first homology and with the second homology
of `W`, in which `k` bounds a slice disc off `W`.

## Main results

* `FarTopology.CG.exists_sliceFilling`.
-/

open CategoryTheory AlgebraicTopology Set Metric Topology Function
open TopManifold TopManifold.SolidTorusGluing
open scoped Manifold unitInterval

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

/-- A disc made of a disc of half the radius and an annulus. -/
theorem exists_disc_of_disc_of_annulus {X : Type*} [TopologicalSpace X] [T2Space X]
    {a : closedBall (0 : ℂ) 1 → X} (ha : Continuous a) (hai : Injective a)
    {b : Circle × I → X} (hb : Continuous b) (hbi : Injective b)
    (hab : ∀ p q, a p = b q ↔ q.2 = 0 ∧ (p : ℂ) = (q.1 : ℂ)) :
    ∃ d : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ ↥(range a ∪ range b),
      (fun p => (d p : X)) '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
        range fun u => b (u, 1) := by
  classical
  let inner : {p : closedBall (0 : ℂ) 1 // ‖(p : ℂ)‖ ≤ 1 / 2} → closedBall (0 : ℂ) 1 := fun p =>
    ⟨(2 : ℝ) • p.1.1, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith [p.2])⟩
  have hpos : ∀ p : {p : closedBall (0 : ℂ) 1 // 1 / 2 ≤ ‖(p : ℂ)‖}, 0 < ‖p.1.1‖ := fun p =>
    lt_of_lt_of_le one_half_pos p.2
  have hdm : ∀ p : {p : closedBall (0 : ℂ) 1 // 1 / 2 ≤ ‖(p : ℂ)‖},
      ‖p.1.1‖⁻¹ • p.1.1 ∈ Submonoid.unitSphere ℂ := fun p => by
    simp [Submonoid.unitSphere, (hpos p).ne']
  have htm : ∀ p : {p : closedBall (0 : ℂ) 1 // 1 / 2 ≤ ‖(p : ℂ)‖},
      2 * ‖p.1.1‖ - 1 ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨by linarith [p.2], by linarith [mem_closedBall_zero_iff.1 p.1.2]⟩
  let outer : {p : closedBall (0 : ℂ) 1 // 1 / 2 ≤ ‖(p : ℂ)‖} → Circle × I := fun p =>
    (⟨_, hdm p⟩, ⟨_, htm p⟩)
  have houter : Continuous outer :=
    ((((by fun_prop : Continuous fun p : {p : closedBall (0 : ℂ) 1 // 1 / 2 ≤ ‖(p : ℂ)‖} =>
      ‖p.1.1‖).inv₀ fun p => (hpos p).ne').smul (by fun_prop)).subtype_mk hdm).prodMk
        ((by fun_prop : Continuous fun p : {p : closedBall (0 : ℂ) 1 // 1 / 2 ≤ ‖(p : ℂ)‖} =>
          2 * ‖p.1.1‖ - 1).subtype_mk htm)
  let F : closedBall (0 : ℂ) 1 → X := fun p =>
    if h : ‖(p : ℂ)‖ ≤ 1 / 2 then a (inner ⟨p, h⟩) else b (outer ⟨p, (not_le.1 h).le⟩)
  have hin : ∀ (p : closedBall (0 : ℂ) 1) (h : ‖(p : ℂ)‖ ≤ 1 / 2), F p = a
      (inner ⟨p, h⟩) := fun p h => dif_pos h
  have hout : ∀ (p : closedBall (0 : ℂ) 1) (h : 1 / 2 ≤ ‖(p : ℂ)‖), F p = b (outer ⟨p, h⟩) := by
    intro p h
    by_cases h' : ‖(p : ℂ)‖ ≤ 1 / 2
    · rw [hin p h']
      have hn : ‖(p : ℂ)‖ = 1 / 2 := le_antisymm h' h
      refine (hab _ _).2 ⟨Subtype.ext (by show 2 * ‖(p : ℂ)‖ - 1 = 0; rw [hn]; norm_num), ?_⟩
      show (2 : ℝ) • (p : ℂ) = ‖(p : ℂ)‖⁻¹ • (p : ℂ)
      rw [hn]
      norm_num
    · exact dif_neg h'
  have hcont : Continuous F := by
    have h₁ : IsClosed {p : closedBall (0 : ℂ) 1 | ‖(p : ℂ)‖ ≤ 1 / 2} :=
      isClosed_le (by fun_prop) continuous_const
    have h₂ : IsClosed {p : closedBall (0 : ℂ) 1 | 1 / 2 ≤ ‖(p : ℂ)‖} :=
      isClosed_le continuous_const (by fun_prop)
    have c₁ : ContinuousOn F {p | ‖(p : ℂ)‖ ≤ 1 / 2} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (ha.comp (by fun_prop : Continuous inner)).congr fun p => (hin p.1 p.2).symm
    have c₂ : ContinuousOn F {p | 1 / 2 ≤ ‖(p : ℂ)‖} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hb.comp houter).congr fun p => (hout p.1 p.2).symm
    rw [← continuousOn_univ]
    exact (c₁.union_of_isClosed c₂ h₁ h₂).mono fun p _ => le_total ‖(p : ℂ)‖ (1 / 2)
  have hinj : Injective F := by
    have hmix : ∀ p q : closedBall (0 : ℂ) 1, ‖(p : ℂ)‖ ≤ 1 / 2 → 1 / 2 < ‖(q : ℂ)‖ →
        F p ≠ F q := fun p q hp hq he => by
      rw [hin p hp, hout q hq.le] at he
      have h := congrArg Subtype.val ((hab _ _).1 he).1
      change 2 * ‖(q : ℂ)‖ - 1 = 0 at h
      linarith
    intro p q he
    rcases le_or_gt ‖(p : ℂ)‖ (1 / 2) with hp | hp <;>
      rcases le_or_gt ‖(q : ℂ)‖ (1 / 2) with hq | hq
    · rw [hin p hp, hin q hq] at he
      exact Subtype.ext (smul_right_injective ℂ (two_ne_zero (α := ℝ))
        (congrArg Subtype.val (hai he)))
    · exact absurd he (hmix p q hp hq)
    · exact absurd he.symm (hmix q p hq hp)
    · rw [hout p hp.le, hout q hq.le] at he
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hbi he)
      have h₂' : 2 * ‖(p : ℂ)‖ - 1 = 2 * ‖(q : ℂ)‖ - 1 := congrArg Subtype.val h₂
      have hn : ‖(p : ℂ)‖ = ‖(q : ℂ)‖ := by linarith
      have h₁' : ‖(p : ℂ)‖⁻¹ • (p : ℂ) = ‖(q : ℂ)‖⁻¹ • (q : ℂ) := congrArg Subtype.val h₁
      rw [hn] at h₁'
      exact Subtype.ext (smul_right_injective ℂ
        (inv_ne_zero (lt_trans one_half_pos hq).ne') h₁')
  have hmid : ∀ (u : Circle) (t : I), ∃ p : closedBall (0 : ℂ) 1,
      ‖(p : ℂ)‖ = (1 + (t : ℝ)) / 2 ∧ F p = b (u, t) := by
    intro u t
    have hn : ‖((1 + (t : ℝ)) / 2) • (u : ℂ)‖ = (1 + (t : ℝ)) / 2 := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [t.2.1])]
    refine ⟨⟨_, mem_closedBall_zero_iff.2 (hn.trans_le (by linarith [t.2.2]))⟩, hn, ?_⟩
    rw [hout _ (show 1 / 2 ≤ ‖((1 + (t : ℝ)) / 2) • (u : ℂ)‖ by rw [hn]; linarith [t.2.1])]
    refine congrArg b (Prod.ext (Circle.ext ?_) (Subtype.ext ?_))
    · show ‖((1 + (t : ℝ)) / 2) • (u : ℂ)‖⁻¹ • (((1 + (t : ℝ)) / 2) • (u : ℂ)) = _
      rw [hn, inv_smul_smul₀ (by linarith [t.2.1])]
    · show 2 * ‖((1 + (t : ℝ)) / 2) • (u : ℂ)‖ - 1 = _
      rw [hn]
      ring
  have hrange : range F = range a ∪ range b := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      rcases le_total ‖(p : ℂ)‖ (1 / 2) with h | h
      · exact Or.inl ⟨_, (hin p h).symm⟩
      · exact Or.inr ⟨_, (hout p h).symm⟩
    · rintro _ (⟨p, rfl⟩ | ⟨⟨u, t⟩, rfl⟩)
      · have hn : ‖(2 : ℝ)⁻¹ • (p : ℂ)‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith [mem_closedBall_zero_iff.1 p.2]
        refine ⟨⟨_, mem_closedBall_zero_iff.2 (hn.trans (by norm_num))⟩, ?_⟩
        rw [hin _ hn]
        exact congrArg a (Subtype.ext (smul_inv_smul₀ two_ne_zero _))
      · obtain ⟨p, -, hp⟩ := hmid u t
        exact ⟨p, hp⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨Complex.closedBallHomeomorphEuclidean.symm.trans
    ((hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)),
    ?_⟩
  ext x
  have hsym : ∀ p, ‖(Complex.closedBallHomeomorphEuclidean.symm p : ℂ)‖ =
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ := fun p => by
    rw [← Complex.norm_closedBallHomeomorphEuclidean, Homeomorph.apply_symm_apply]
  constructor
  · rintro ⟨p, hp : ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1, rfl⟩
    set q := Complex.closedBallHomeomorphEuclidean.symm p
    have hq : ‖(q : ℂ)‖ = 1 := (hsym p).trans hp
    refine ⟨(outer ⟨q, by rw [hq]; norm_num⟩).1, ?_⟩
    show b (_, 1) = F q
    rw [hout q (by rw [hq]; norm_num)]
    refine congrArg b (Prod.ext rfl (Subtype.ext ?_))
    show (1 : ℝ) = 2 * ‖(q : ℂ)‖ - 1
    rw [hq]
    norm_num
  · rintro ⟨u, rfl⟩
    obtain ⟨p, hn, hp⟩ := hmid u 1
    refine ⟨Complex.closedBallHomeomorphEuclidean p, ?_, ?_⟩
    · show ‖(Complex.closedBallHomeomorphEuclidean p : EuclideanSpace ℝ (Fin 2))‖ = 1
      rw [Complex.norm_closedBallHomeomorphEuclidean, hn]
      norm_num
    · show F (Complex.closedBallHomeomorphEuclidean.symm
        (Complex.closedBallHomeomorphEuclidean p)) = _
      rw [Homeomorph.symm_apply_apply, hp]

/-- **The sphere filled by a solution, with a slice disc.** -/
theorem exists_sliceFilling {m : ℕ}
    {J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hJ : IsSolvable m J)
    {j k : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hj : ∀ i t, j (i, Circle.exp t) = J i t) (hjk : TopologicallyConcordant j k) :
    ∃ (T : Tube J) (W : Type) (_ : TopologicalSpace W) (i : C(T.ZeroSurgerySpace, W)) (Q : Type)
      (_ : TopologicalSpace Q) (_ : CompactSpace Q)
      (e : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Q)) (ι : C(W, Q)) (D : Set Q),
      T.IsZeroFramed ∧ IsSolution m i ∧ IsTopologicalManifold 4 Q ∧ ConnectedSpace Q ∧
      Nonempty (Orientation 4 Q) ∧ IsEmbedding e ∧ range e = boundary 4 Q ∧
      IsSliceDisc D (e '' range k) ∧ IsClosedEmbedding ι ∧
      IsOpenEmbedding (fun x : ↥(boundary 4 W)ᶜ => ι x) ∧ Disjoint (range ι) D ∧
      Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Q)) ∧
      Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)) := by
  obtain ⟨c, hc0, hc1, hcend, hcflat⟩ := hjk
  obtain ⟨T, M', tM', W', tW', i', hT, hM', hi'⟩ := id hJ
  obtain ⟨W, tW, i, hsol⟩ := hJ.exists_isSolution hT T.isDehnSurgery_zeroSurgerySpace
  obtain ⟨hspin, hconn, hi, hib, hiH⟩ := hsol.isH1Bordism
  obtain ⟨hW, hWc, ⟨o⟩, -⟩ := id hspin
  obtain ⟨z, hz, hzn, hze⟩ := exists_surgeryTorus T (exists_chart_of_range_eq_boundary hi hib)
  have hjW : IsEmbedding (i ∘ z) := hi.comp hz.isEmbedding
  have hsW : range (i ∘ z) ⊆ boundary 4 W := (range_comp_subset_range _ _).trans hib.subset
  have hH := isTopologicalManifold_handle
  have hQ₀ := isTopologicalManifold_glued hW hjW hsW hH isEmbedding_handleTorus
    range_handleTorus_subset
  have : T2Space (Glued (i ∘ z) handleTorus) := hQ₀.t2Space
  obtain ⟨e₀, he₀, he₀b, hext, htube⟩ := exists_capSphere hW hi hib hz.isEmbedding hzn hze
  obtain ⟨hDc, hDflat, hDb, hΨ, hΨ0, hΨb, hΨD⟩ :=
    exists_coreDisc_collar hW hi hib hz.isEmbedding e₀ he₀b hext htube
  set D₀ : Set (Glued (i ∘ z) handleTorus) := inrMap _ _ '' {p : Handle | p.1.2 = 0}
  have hcore : ∀ u, T.circleTubeMap (u, 0) = j (0, u) := fun u => by
    rw [← Circle.exp_arg u, T.circleTubeMap_exp, T.core, hj]
  have hbot : ∀ x, cylinderBottom x ∈ range c ↔ ∃ u, j (0, u) = x := by
    intro x
    constructor
    · rintro ⟨⟨i', u, t⟩, h⟩
      obtain rfl : i' = 0 := Subsingleton.elim _ _
      have h2 : (c (0, u, t)).2 = 0 := congrArg Prod.snd h
      rcases hcend _ (Or.inl h2) with ht | ht
      · obtain rfl : t = 0 := ht
        exact ⟨u, (congrArg Prod.fst ((hc0 0 u).symm.trans h))⟩
      · obtain rfl : t = 1 := ht
        exact absurd ((congrArg Prod.snd (hc1 0 u)).symm.trans h2) one_ne_zero
    · rintro ⟨u, rfl⟩
      exact ⟨(0, u, 0), hc0 0 u⟩
  have hDb' : ∀ x, e₀ x ∈ D₀ ↔ cylinderBottom x ∈ range c := fun x => by
    rw [hDb, hbot]
    simp only [hcore]
  have hcτ : ∀ x, cylinderBottom x ∈ range c → x ∈ range (tubeInDisc T) := by
    intro x hx
    obtain ⟨u, rfl⟩ := (hbot x).1 hx
    exact ⟨(u, 0), by simp [tubeInDisc, hcore]⟩
  have hsub := isProperSubmanifold_concatenation hQ₀ he₀ hDc hDflat
    (isOpenEmbedding_tubeInDisc T) hΨ hΨ0 hΨb hΨD hcflat hDb' hcτ
  obtain ⟨hQ, hQb⟩ := isTopologicalManifold_collarExtension hQ₀ he₀ he₀b
  have hec : IsClosedEmbedding e₀ := e₀.continuous.isClosedEmbedding he₀.injective
  have hbc : IsClosedEmbedding cylinderBottom :=
    cylinderBottom.continuous.isClosedEmbedding isEmbedding_cylinderBottom.injective
  have : CompactSpace (GluedSpace e₀ cylinderBottom) := inferInstance
  set l := GluedSpace.inl e₀ cylinderBottom
  set r := GluedSpace.inr e₀ cylinderBottom
  have hl : IsClosedEmbedding l := GluedSpace.isClosedEmbedding_inl hec hbc
  have hr : IsClosedEmbedding r := GluedSpace.isClosedEmbedding_inr hec hbc
  have hlr : ∀ {x w}, l x = r w ↔ ∃ y, e₀ y = x ∧ cylinderBottom y = w := fun {x w} =>
    (GluedSpace.inl_eq_inr_iff hec.injective hbc.injective).trans
      (exists_congr fun _ => and_congr eq_comm eq_comm)
  -- the disc
  have := hQ.t2Space
  have hmem : ∀ p : closedBall (0 : ℂ) 1, ((p : ℂ), (0 : ℂ)) ∈ closedBall (0 : ℂ × ℂ) 1 :=
    fun p => mem_closedBall_zero_iff.2 (by
      simpa [Prod.norm_mk] using mem_closedBall_zero_iff.1 p.2)
  let core : closedBall (0 : ℂ) 1 → Handle := fun p => ⟨_, hmem p⟩
  let a : closedBall (0 : ℂ) 1 → GluedSpace e₀ cylinderBottom := fun p =>
    l (inrMap (i ∘ z) handleTorus (core p))
  let b : Circle × I → GluedSpace e₀ cylinderBottom := fun q => r (c (0, q.1, q.2))
  have hrc := isClosedEmbedding_inrMap hW hjW hH isEmbedding_handleTorus
  have ha : Continuous a := hl.continuous.comp (hrc.continuous.comp
    ((by fun_prop : Continuous fun p : closedBall (0 : ℂ) 1 => ((p : ℂ), (0 : ℂ))).subtype_mk hmem))
  have hai : Injective a := fun p q h => by
    have h' : ((p : ℂ), (0 : ℂ)) = ((q : ℂ), (0 : ℂ)) :=
      congrArg Subtype.val (hrc.injective (hl.injective h))
    exact Subtype.ext (Prod.ext_iff.1 h').1
  have hb : Continuous b := hr.continuous.comp (hcflat.1.continuous.comp (by fun_prop))
  have hbi : Injective b := fun p q h => by
    exact (Prod.ext_iff.1 (hcflat.1.injective (hr.injective h))).2
  have hab : ∀ p q, a p = b q ↔ q.2 = 0 ∧ (p : ℂ) = (q.1 : ℂ) := by
    intro p q
    have hu : ∀ u, e₀ (j (0, u)) = inrMap (i ∘ z) handleTorus (capPoint (u, 0)) := fun u => by
      rw [← hcore, htube _ (by simp)]
    constructor
    · intro h
      obtain ⟨y, hy, hy'⟩ := hlr.1 h
      obtain ⟨u, rfl⟩ := (hbot y).1 ⟨_, hy'.symm⟩
      have hp : (0, q.1, q.2) = ((0 : Fin 1), u, (0 : I)) :=
        hcflat.1.injective (hy'.symm.trans (hc0 0 u).symm)
      have h' := congrArg Subtype.val (hrc.injective ((hu u).symm.trans hy))
      rw [coe_capPoint (by simp)] at h'
      obtain ⟨rfl, hq2⟩ := Prod.ext_iff.1 (Prod.ext_iff.1 hp).2
      exact ⟨hq2, (Prod.ext_iff.1 h').1.symm⟩
    · rintro ⟨h0, hpq⟩
      refine hlr.2 ⟨j (0, q.1), ?_, ?_⟩
      · rw [hu]
        refine congrArg _ (Subtype.ext ?_)
        rw [coe_capPoint (by simp)]
        exact Prod.ext hpq.symm rfl
      · rw [h0, hc0]; rfl
  obtain ⟨d, hd⟩ := exists_disc_of_disc_of_annulus ha hai hb hbi hab
  have hD : range a ∪ range b = l '' D₀ ∪ r '' range c := by
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨_, ⟨core p, rfl, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp : p.1.2 = 0, rfl⟩, rfl⟩
        refine ⟨⟨p.1.1, mem_closedBall_zero_iff.2 (norm_fst_handle p)⟩, congrArg (fun w => l
          (inrMap (i ∘ z) handleTorus w)) (Subtype.ext (Prod.ext rfl hp.symm))⟩
    · ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨_, mem_range_self _, rfl⟩
      · rintro ⟨_, ⟨⟨i', u, t⟩, rfl⟩, rfl⟩
        obtain rfl : i' = 0 := Subsingleton.elim _ _
        exact ⟨(u, t), rfl⟩
  let e : C(Sphere₃, GluedSpace e₀ cylinderBottom) :=
    ⟨r ∘ cylinderTop, hr.continuous.comp cylinderTop.continuous⟩
  let ι : C(W, GluedSpace e₀ cylinderBottom) :=
    ⟨l ∘ inlMap (i ∘ z) handleTorus, hl.continuous.comp (inlMap _ _).continuous⟩
  have hlc := isClosedEmbedding_inlMap hW hjW hH isEmbedding_handleTorus
  have hιo : IsOpenEmbedding (fun x : ↥(boundary 4 W)ᶜ => ι x) := by
    have hf := isOpenEmbedding_inlMap_interior hW hjW hsW hH isEmbedding_handleTorus
    have ho : IsOpen (boundary 4 W)ᶜ :=
      (isClosed_boundary_of_forall_exists_chart hW.exists_halfSpace_chart).isOpen_compl
    have hout : ∀ x : ↥(boundary 4 W)ᶜ, inlMap (i ∘ z) handleTorus x ∈ (range e₀)ᶜ := by
      intro x hx
      rw [he₀b] at hx
      have h := (mem_boundary_iff_of_isOpenEmbedding hf x).1 hx
      rw [boundary_subtype_of_isOpen ho] at h
      exact x.2 h
    exact (GluedSpace.isOpenEmbedding_inl_compl hec hbc).comp
      (IsOpenEmbedding.of_comp (fun x => (⟨_, hout x⟩ : ↥(range e₀)ᶜ))
        hec.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal hf)
  obtain ⟨hconn₀, hH1, hH2⟩ := homology_cap hT hW hi hib hiH hz hzn
  obtain ⟨he, hhe⟩ := exists_homotopyEquiv_collarExtension he₀
  set M₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hmap : ∀ n, Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj M₀).map
      (TopCat.ofHom (⟨l, hl.continuous⟩ : C(_, GluedSpace e₀ cylinderBottom)))) := fun n => by
    rw [show (⟨l, hl.continuous⟩ : C(_, GluedSpace e₀ cylinderBottom)) = he.toFun from
      ContinuousMap.ext fun x => (hhe x).symm]
    exact (singularHomologyLinearEquivOfHomotopyEquiv M₀ n he).bijective
  have hH1Q : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).obj
      (TopCat.of (GluedSpace e₀ cylinderBottom))) := (hmap 1).2.subsingleton
  have : ConnectedSpace Sphere₃ := isConnected_iff_connectedSpace.1
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _
      zero_le_one)
  have hQconn : ConnectedSpace (GluedSpace e₀ cylinderBottom) := connectedSpace_gluedSpace
  refine ⟨T, W, tW, i, GluedSpace e₀ cylinderBottom, inferInstance, inferInstance, e, ι,
    l '' D₀ ∪ r '' range c, hT, hsol, hQ, hQconn,
    nonempty_orientation_of_surjective_homology hQ hW o ι hιo (fun y => ⟨0, Subsingleton.elim _ _⟩),
    hr.isEmbedding.comp isEmbedding_cylinderTop, hQb.symm, ⟨hsub, ?_⟩, hl.comp hlc, hιo, ?_,
    hH1Q, ?_⟩
  · refine ⟨d.trans (Homeomorph.setCongr hD), hd.trans ?_⟩
    rw [← range_comp]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(0, u), (congrArg r (hc1 0 u)).symm⟩
    · rintro ⟨⟨i', u⟩, rfl⟩
      obtain rfl : i' = 0 := Subsingleton.elim _ _
      exact ⟨u, congrArg r (hc1 0 u)⟩
  · rw [disjoint_left]
    rintro _ ⟨w, rfl⟩ h
    have hne : ∀ p : Handle, p.1.2 = 0 → inlMap (i ∘ z) handleTorus w ≠ inrMap _ _ p := by
      intro p hp he'
      obtain ⟨q, hq, -, rfl⟩ :=
        (inlMap_eq_inrMap_iff hjW.injective isEmbedding_handleTorus.injective).1 he'
      rw [handleTorus_of_norm_le hq] at hp
      exact Circle.coe_ne_zero _ hp
    rcases h with ⟨x, ⟨p, hp, rfl⟩, hx⟩ | ⟨w', hw', hx⟩
    · exact hne p hp (hl.injective hx).symm
    · obtain ⟨y, hy, hy'⟩ := hlr.1 hx.symm
      obtain ⟨p, hp, hpe⟩ := (hDb' y).2 (hy'.symm ▸ hw')
      exact hne p hp (hy.symm.trans hpe.symm)
  · rw [show TopCat.ofHom ι = TopCat.ofHom (inlMap (i ∘ z) handleTorus) ≫
      TopCat.ofHom (⟨l, hl.continuous⟩ : C(_, GluedSpace e₀ cylinderBottom)) from rfl,
      Functor.map_comp, ConcreteCategory.coe_comp]
    exact (hmap 2).comp hH2

end FarTopology.CG
