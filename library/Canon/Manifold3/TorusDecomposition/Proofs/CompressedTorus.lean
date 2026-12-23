/-
A compressible torus in an irreducible 3-manifold bounds a solid torus or lies in a ball.
-/
import Canon.Manifold3.Incompressible
import Canon.Manifold3.TorusDecomposition.Proofs.ThickDisc
import Canon.Manifold3.TorusDecomposition.Proofs.TorusTube
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image
import Canon.Other.Proofs.Lemmas.Manifold.Compressing.SlabHeight
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.FibreClass
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Range
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Other.Proofs.Lemmas.Topology.DiscKernel
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedKernel

/-!
# Compressible tori in irreducible 3-manifolds

A bicollared torus in an irreducible 3-manifold without boundary points that is not injective on
fundamental groups bounds a solid torus or lies in a ball: the loop theorem gives a thick disc
with essential rim on a parallel torus, which carries the dichotomy back along the collar.

## Main results

* `NormalSurfaces.CompressedTorus.exists_tube_or_ball`
* `NormalSurfaces.CompressedTorus.exists_tube_or_nullhomotopic`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff
open Canon (SolidTorus)

namespace NormalSurfaces.CompressedTorus

variable {X : Type} [TopologicalSpace X] [T2Space X] {e : Canon.Torus × ℝ → X}

omit [T2Space X] in
/-- A loop in the closed ball of an open cell is null-homotopic. -/
theorem nullhomotopic_of_subset_ball {φ : (EuclideanSpace ℝ (Fin 3)) → X}
    (hφ : IsOpenEmbedding φ) (γ : C(Circle, X)) (hγ : range γ ⊆ φ '' closedBall 0 1) :
    γ.Nullhomotopic := by
  choose f _ hf using fun z => hγ (mem_range_self z)
  let γ' : C(Circle, (EuclideanSpace ℝ (Fin 3))) :=
    ⟨f, hφ.isEmbedding.continuous_iff.2 (γ.continuous.congr fun z => (hf z).symm)⟩
  rw [show γ = (⟨φ, hφ.continuous⟩ : C(_, X)).comp γ' from ContinuousMap.ext fun z => (hf z).symm]
  exact ((contractible_iff_id_nullhomotopic _).1 inferInstance |>.comp_left γ').comp_right _

/-- A homeomorphism of the line that fixes everything outside `[-1, 1]` moves the levels of a
bicollar by a homeomorphism of the space. -/
theorem exists_homeomorph_levels (he : IsOpenEmbedding e) (k : ℝ ≃ₜ ℝ)
    (hk : ∀ t, 1 ≤ |t| → k t = t) : ∃ Φ : X ≃ₜ X, ∀ x t, Φ (e (x, t)) = e (x, k t) := by
  let move : (ℝ ≃ₜ ℝ) → X → X := fun k => Function.extend e (fun p => e (p.1, k p.2)) id
  have hon : ∀ (k : ℝ ≃ₜ ℝ) (x : Canon.Torus) (t : ℝ), move k (e (x, t)) = e (x, k t) :=
    fun k x t => he.injective.extend_apply _ _ (x, t)
  have hoff : ∀ (k : ℝ ≃ₜ ℝ) y, y ∉ range e → move k y = y := fun k y hy =>
    Function.extend_apply' _ _ y hy
  let S : Set X := e '' (univ ×ˢ Icc (-1) 1)
  have hS : IsClosed S :=
    ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed
  have hout : ∀ k : ℝ ≃ₜ ℝ, (∀ t, 1 ≤ |t| → k t = t) → EqOn (move k) id Sᶜ := by
    intro k hk y hy
    rcases em (y ∈ range e) with ⟨⟨x, t⟩, rfl⟩ | h
    · rw [hon, hk t (le_of_lt (not_le.1 fun h => hy ⟨(x, t), ⟨trivial, abs_le.1 h⟩, rfl⟩))]
      rfl
    · exact hoff k y h
  have hcont : ∀ k : ℝ ≃ₜ ℝ, (∀ t, 1 ≤ |t| → k t = t) → Continuous (move k) := by
    refine fun k hk => continuous_iff_continuousAt.2 fun y => ?_
    rcases em (y ∈ range e) with ⟨p, rfl⟩ | h
    · refine he.continuousAt_iff.1 (Continuous.continuousAt ?_)
      exact (he.continuous.comp (continuous_fst.prodMk (k.continuous.comp continuous_snd))).congr
        fun q => (hon k q.1 q.2).symm
    · have hy : y ∈ Sᶜ := fun hy => h (image_subset_range _ _ hy)
      exact continuousAt_id.congr_of_eventuallyEq
        ((hout k hk).eventuallyEq_of_mem (hS.isOpen_compl.mem_nhds hy))
  have hinv : ∀ k : ℝ ≃ₜ ℝ, ∀ y, move k.symm (move k y) = y := by
    intro k y
    rcases em (y ∈ range e) with ⟨⟨x, t⟩, rfl⟩ | h
    · rw [hon, hon, k.symm_apply_apply]
    · rw [hoff k y h, hoff _ y h]
  have hk' : ∀ t, 1 ≤ |t| → k.symm t = t := fun t ht => k.injective (by simp [hk t ht])
  exact ⟨⟨⟨move k, move k.symm, hinv k, hinv k.symm⟩, hcont k hk, hcont k.symm hk'⟩,
    fun x t => hon k x t⟩

/-- The levels of a bicollar are carried to one another by homeomorphisms of the space. -/
theorem exists_homeomorph_level (he : IsOpenEmbedding e) {u : ℝ} (hu : |u| < 1) :
    ∃ Φ : X ≃ₜ X, ∀ x, Φ (e (x, 0)) = e (x, u) := by
  have hm := Canon.CompanionTorus.taper_strictMono (η := 1) (κ := u) one_pos hu
  have hs : Surjective (Canon.CompanionTorus.taper 1 u) := fun t => by
    rcases le_total 1 |t| with h | h
    · exact ⟨t, Canon.CompanionTorus.taper_of_le u one_pos h⟩
    · obtain ⟨v, -, hv⟩ := Canon.CompanionTorus.exists_taper_eq (κ := u) one_pos h
      exact ⟨v, hv⟩
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_levels he (hm.orderIsoOfSurjective _ hs).toHomeomorph
    fun t ht => Canon.CompanionTorus.taper_of_le u one_pos ht
  refine ⟨Φ, fun x => (hΦ x 0).trans ?_⟩
  show e (x, Canon.CompanionTorus.taper 1 u 0) = e (x, u)
  simp [Canon.CompanionTorus.taper]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [SecondCountableTopology X]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [SecondCountableTopology X] in
/-- A closed slab of a bicollar of the torus is closed. -/
theorem isClosed_slab (he : IsOpenEmbedding e) {a : ℝ} (ha : a < 1) :
    IsClosed ((fun p : Canon.Torus × Ioo (-1 : ℝ) 1 => e (p.1, (p.2 : ℝ))) ''
      {p | |(p.2 : ℝ)| ≤ a}) := by
  convert ((isCompact_univ (X := Canon.Torus)).prod
    (isCompact_Icc (a := -a) (b := a))).image he.continuous |>.isClosed using 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, (p.2 : ℝ)), ⟨trivial, abs_le.1 hp⟩, rfl⟩
  · rintro ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(x, ⟨s, by linarith [hs.1], by linarith [hs.2]⟩), abs_le.2 hs, rfl⟩

/-- A continuous real function of constant nonzero absolute value on a preconnected space is
constant. -/
theorem eq_of_abs_eq {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {f : Z → ℝ}
    (hf : Continuous f) {a : ℝ} (ha : 0 < a) (habs : ∀ z, |f z| = a) (z z' : Z) : f z = f z' := by
  have hord := (isPreconnected_range hf).ordConnected
  by_contra hne
  obtain ⟨w, hw⟩ : (0 : ℝ) ∈ range f := by
    rcases (abs_eq ha.le).1 (habs z) with e1 | e1 <;>
      rcases (abs_eq ha.le).1 (habs z') with e2 | e2
    · exact absurd (e1.trans e2.symm) hne
    · exact hord.out (mem_range_self z') (mem_range_self z) ⟨by linarith, by linarith⟩
    · exact hord.out (mem_range_self z) (mem_range_self z') ⟨by linarith, by linarith⟩
    · exact absurd (e1.trans e2.symm) hne
  have := habs w
  rw [hw, abs_zero] at this
  exact ha.ne this

/-- A bicollared torus that is not injective on fundamental groups has a thick disc whose rim is
essential on one of the parallel tori at heights `1 / 2` and `-1 / 2`. -/
theorem exists_thickDisc_parallel (he : IsOpenEmbedding e) (x₀ : Canon.Torus)
    (hinj : ¬ Injective (FundamentalGroup.map
      (⟨fun x => e (x, 0), by fun_prop⟩ : C(Canon.Torus, X)) x₀)) :
    ∃ (u : ℝ) (d : ℂ × ℝ → X) (δ : C(Circle, Canon.Torus)), |u| < 1 ∧ IsOpenEmbedding d ∧
      (∀ p, d p ∈ range (fun x => e (x, u)) ↔ ‖p.1‖ = 1) ∧
      (∀ z : Circle, e (δ z, u) = d ((z : ℂ), 0)) ∧ ¬ δ.Nullhomotopic := by
  classical
  let c : Canon.Torus × Ioo (-1 : ℝ) 1 → X := fun p => e (p.1, (p.2 : ℝ))
  have hc : IsOpenEmbedding c :=
    he.comp (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hslab : ∀ a : ℝ, a < 1 → IsClosed (c '' {p | |(p.2 : ℝ)| ≤ a}) := fun a ha =>
    isClosed_slab he ha
  have hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source :=
    fun x => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩
  let i : C(Canon.Torus, X) := ⟨fun x => e (x, 0), by fun_prop⟩
  obtain ⟨y, ε, hε, hside⟩ := Canon.exists_side_not_injective hc (hslab (1 / 2) (by norm_num))
    (fun x O hO => Canon.exists_simplyConnected_nhds_of_manifoldInterior
      (Canon.manifoldInterior_eq_univ_of_chartedSpace) x hO) i (fun x => rfl) hinj
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  let t₀ : Ioo (-1 : ℝ) 1 := ⟨ε / 2, abs_lt.1 (by rw [abs_div, hε]; norm_num)⟩
  have ht₀ : |(t₀ : ℝ)| = 1 / 2 := by simp [t₀, abs_div, hε]
  let P : C(Canon.Torus, ↥(c '' {p | |(p.2 : ℝ)| < |(t₀ : ℝ)|})ᶜ) :=
    ⟨fun z => ⟨c (z, t₀), fun ⟨p, hp, h⟩ => by
      rw [hc.injective h] at hp
      exact lt_irrefl |(t₀ : ℝ)| hp⟩, (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨F, R, hR, hRn⟩ := Canon.exists_disc_of_not_injective
    (IsEmbedding.of_comp P.continuous continuous_subtype_val
      (hc.isEmbedding.comp (isEmbedding_prodMkLeft t₀)) : IsEmbedding P)
    (hside t₀ (by show 0 < ε * (ε / 2); rw [← mul_div_assoc, hεε]; norm_num)
      (by show ε * (ε / 2) ≤ 1 / 2; rw [← mul_div_assoc, hεε]) P fun _ => rfl)
  let F' : C(closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1, X) := ⟨fun z => (F z).1, by fun_prop⟩
  obtain ⟨h, h0, hn, W, _, O, _, hO, hFO, hh, hd⟩ := Canon.exists_smooth_slabHeight
    Canon.Smoothing.handleStraightens hX
    (Canon.hasPlaneCharts_of_manifoldInterior_eq_univ Canon.manifoldInterior_torus) hc
    (hslab (3 / 4) (by norm_num)) (isCompact_range F'.continuous)
  choose G hGO hG using fun z => hFO (mem_range_self (f := F') z)
  let G' : (EuclideanSpace ℝ (Fin 2)) → W := fun v =>
    if hv : v ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1 then G ⟨v, hv⟩ else G ⟨0,
        mem_closedBall_self zero_le_one⟩
  have hG' : ∀ (v : (EuclideanSpace ℝ (Fin 2))) (hv : v ∈ closedBall (0 :
      (EuclideanSpace ℝ (Fin 2))) 1), G' v = G ⟨v, hv⟩ := fun v hv => dif_pos hv
  have hGc : Continuous G := IsInducing.subtypeVal.continuous_iff.2
    (F'.continuous.congr fun z => (hG z).symm)
  let L := {w : W // w ∈ O ∧ h w = 0}
  have hLc : ∀ w : L, (w.1 : X) ∈ range c := fun w => by
    obtain ⟨p, hp, -⟩ := (h0 _).1 w.2.2
    exact ⟨p, hp⟩
  let q : C(L, Canon.Torus × Ioo (-1 : ℝ) 1) :=
    ⟨fun w => hc.isEmbedding.toHomeomorph.symm ⟨_, hLc w⟩,
      hc.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  have hq : ∀ w, c (q w) = w.1 := fun w =>
    congrArg Subtype.val (hc.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hLc w⟩)
  have hqh : ∀ w, |((q w).2 : ℝ)| = 1 / 2 := fun w => by
    obtain ⟨p, hp, hpt⟩ := (h0 _).1 w.2.2
    rwa [hc.injective ((hq w).trans hp.symm)]
  let ρ : C(L, Canon.Torus) := ⟨fun w => (q w).1, by fun_prop⟩
  have hsph : ∀ z : sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1, h (G ⟨z,
      sphere_subset_closedBall z.2⟩) = 0 := fun z =>
    (h0 _).2 ⟨(R z, t₀), (congrArg Subtype.val (hR z)).symm.trans (hG _).symm, ht₀⟩
  let γ : C(sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1, L) :=
    ⟨fun z => ⟨G ⟨z, sphere_subset_closedBall z.2⟩, hGO _, hsph z⟩,
      (hGc.comp (continuous_inclusion sphere_subset_closedBall)).subtype_mk _⟩
  have hργ : ρ.comp γ = R := ContinuousMap.ext fun z => by
    show (q (γ z)).1 = R z
    rw [hc.injective ((hq (γ z)).trans ((hG _).trans (congrArg Subtype.val (hR z))))]
  have : LocallyCompactSpace W :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) W
  obtain ⟨d, δ, hdo, hdO, hd0, hδ, hδn⟩ := exists_thickDisc hO hh hd (F := G')
    (continuousOn_iff_continuous_domRestrict.2 (hGc.congr fun v => (hG' v v.2).symm))
    (fun v hv => by
      rw [hG' v hv]
      refine ⟨hGO _, (hn _).2 ?_⟩
      rw [hG]
      exact fun ⟨p, hp, hpe⟩ => (F ⟨v, hv⟩).2 ⟨p, lt_of_lt_of_eq hp ht₀.symm, hpe⟩)
    γ (fun z => (hG' _ (sphere_subset_closedBall z.2)).symm) ρ (hργ.symm ▸ hRn)
  -- the rim band lies in one level
  let w : C(Circle × ℝ, L) := ⟨fun p => ⟨d ((p.1 : ℂ), p.2), hdO (mem_range_self _),
    (hd0 _).2 (Circle.norm_coe _)⟩, (hdo.continuous.comp (by fun_prop)).subtype_mk _⟩
  set u : ℝ := ((q (w (1, 0))).2 : ℝ)
  have hlev : ∀ p, ((q (w p)).2 : ℝ) = u := fun p =>
    eq_of_abs_eq (f := fun p => ((q (w p)).2 : ℝ)) (by fun_prop) (a := 1 / 2) (by norm_num)
      (fun p => hqh (w p)) p (1, 0)
  have hu : |u| = 1 / 2 := hqh _
  refine ⟨u, fun p => d p, ρ.comp δ, by rw [hu]; norm_num,
    W.isOpen.isOpenEmbedding_subtypeVal.comp hdo, fun p => ⟨?_, fun hp => ?_⟩,
    fun z => ?_, hδn⟩
  · rintro ⟨x, hx⟩
    exact (hd0 p).1 ((h0 _).2 ⟨(x, ⟨u, abs_lt.1 (by rw [hu]; norm_num)⟩), hx, hu⟩)
  · have hz := hq (w (⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, p.2))
    exact ⟨(q (w (⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, p.2))).1,
      (congrArg (fun t => e (_, t)) (hlev _).symm).trans hz⟩
  · have hz : (w (z, 0)) = δ z := Subtype.ext (hδ z).symm
    show e ((q (δ z)).1, u) = _
    rw [← hz, ← hlev (z, 0)]
    exact hq _

/-- A bicollared torus in an irreducible 3-manifold without boundary points that is not injective
on fundamental groups bounds a solid torus or lies in a ball. -/
theorem exists_tube_or_ball (hirr : Manifold3.IsIrreducible X) (he : IsOpenEmbedding e)
    (x₀ : Canon.Torus) (hinj : ¬ Injective (FundamentalGroup.map
      (⟨fun x => e (x, 0), by fun_prop⟩ : C(Canon.Torus, X)) x₀)) :
    (∃ σ : SolidTorus → X, Canon.IsTube σ ∧
      σ '' range SolidTorus.boundaryMap = range fun x => e (x, 0)) ∨
    ∃ φ : (EuclideanSpace ℝ (Fin 3)) → X, IsOpenEmbedding φ ∧
      range (fun x => e (x, 0)) ⊆ φ '' closedBall 0 1 := by
  obtain ⟨u, d, δ, hu, hd, hmeet, hδ, hδn⟩ := exists_thickDisc_parallel he x₀ hinj
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_level he hu
  have heu : (fun x => (Φ ∘ e) (x, 0)) = fun x => e (x, u) := funext hΦ
  rcases exists_tube_or_ball_of_thickDisc hirr (e := Φ ∘ e) (Φ.isOpenEmbedding.comp he) hd
    (fun p => by rw [heu]; exact hmeet p) δ (fun z => (hΦ _).trans (hδ z)) hδn
    with ⟨σ, hσ, hσb⟩ | ⟨b, hb, hbT⟩
  · refine Or.inl ⟨Φ.symm ∘ σ, hσ.homeomorph_comp Φ.symm, ?_⟩
    rw [image_comp, hσb, ← range_comp]
    exact congrArg range (funext fun x => Φ.symm_apply_apply _)
  · refine Or.inr ⟨Φ.symm ∘ b, Φ.symm.isOpenEmbedding.comp hb, range_subset_iff.2 fun x => ?_⟩
    obtain ⟨v, hv, hv'⟩ := hbT (mem_range_self x)
    exact ⟨v, hv, by simp [hv']⟩

/-- A bicollared torus in an irreducible 3-manifold without boundary points is injective on
fundamental groups, bounds a solid torus, or has all its loops null-homotopic in the manifold. -/
theorem exists_tube_or_nullhomotopic (hirr : Manifold3.IsIrreducible X) (he : IsOpenEmbedding e) :
    Manifold3.IsPi1Injective (range fun x => e (x, 0)) ∨
    (∃ σ : SolidTorus → X, Canon.IsTube σ ∧
      σ '' range SolidTorus.boundaryMap = range fun x => e (x, 0)) ∨
    ∀ γ : C(Circle, X), range γ ⊆ range (fun x => e (x, 0)) → γ.Nullhomotopic := by
  by_cases hinj : ∀ x₀, Injective (FundamentalGroup.map
      (⟨fun x => e (x, 0), by fun_prop⟩ : C(Canon.Torus, X)) x₀)
  · exact Or.inl (Canon.isPi1Injective_range (he.isEmbedding.comp (isEmbedding_prodMkLeft 0))
      fun a l hl => Path.Homotopic.Quotient.eq.1
        ((Canon.fundamentalGroup_map_injective_iff _ _).1 (hinj a) _
          (Path.Homotopic.Quotient.eq.2 hl)))
  push Not at hinj
  obtain ⟨x₀, hx₀⟩ := hinj
  rcases exists_tube_or_ball hirr he x₀ hx₀ with h | ⟨b, hb, hbT⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr fun γ hγ => nullhomotopic_of_subset_ball hb γ (hγ.trans hbT))

end NormalSurfaces.CompressedTorus

end
